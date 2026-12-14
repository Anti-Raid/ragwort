//! The wasm host's [`Engine`] on wasmtime.
//!
//! [`Wasmtime`] instantiates the runtime module and defines the import `ragwort.host_call`, which runs host calls through
//! [`HostDispatch`]. Modules linked to the runtime later import it as `gc`. Cranelift inlines across modules, so compiled code
//! inlines the runtime's small exports. It also defines `ragwort.host_object`, which the runtime imports to ask about the tables
//! and vectors that the host keeps.

use std::cell::RefCell;
use std::rc::Rc;

use ragwort_wasm_host::{Access, Engine, EngineError, Export, HostDispatch, HostState, Trap, Ty};
use wasmtime::{AsContextMut, Caller, Config, Func, Inlining, Linker, Memory, Module, Store, Val};

#[cfg(test)]
#[path = "tests/host.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/objects.rs"]
mod objects;

/// The wasmtime engine, configured for the runtime.
pub struct Wasmtime {
    engine: wasmtime::Engine,
}

impl Wasmtime {
    pub fn new() -> Result<Self, EngineError> {
        let mut config = Config::new();
        config.compiler_inlining(Inlining::Yes);
        let engine = wasmtime::Engine::new(&config).map_err(|error| EngineError::Module(error.to_string()))?;
        Ok(Self { engine })
    }
}

/// What the store of an instance holds.
pub struct Data {
    state: Rc<RefCell<HostState>>,
    hosts: HostDispatch,
    /// The runtime's memory and exports, by [`Export`] number. Set once the runtime is instantiated.
    runtime: Option<Runtime>,
}

#[derive(Clone)]
struct Runtime {
    memory: Memory,
    funcs: Vec<Func>,
}

/// An instance of the runtime, with the linker that links later modules to it.
pub struct WasmtimeInstance {
    pub store: Store<Data>,
    pub linker: Linker<Data>,
}

impl Engine for Wasmtime {
    type Module = Module;
    type Instance = WasmtimeInstance;

    fn load(&self, bytes: &[u8]) -> Result<Module, EngineError> {
        Module::new(&self.engine, bytes).map_err(|error| EngineError::Module(error.to_string()))
    }

    fn instantiate(&self, runtime: &Module, hosts: HostDispatch, state: Rc<RefCell<HostState>>) -> Result<WasmtimeInstance, EngineError> {
        let refused = |error: wasmtime::Error| EngineError::Module(error.to_string());
        let mut store = Store::new(&self.engine, Data { state, hosts, runtime: None });
        let mut linker = Linker::new(&self.engine);
        linker.func_wrap("ragwort", "host_call", host_call).map_err(refused)?;
        linker.func_wrap("ragwort", "host_object", host_object).map_err(refused)?;
        let instance = linker.instantiate(&mut store, runtime).map_err(refused)?;
        linker.instance(&mut store, "gc", instance).map_err(refused)?;
        let memory = instance.get_memory(&mut store, "memory").ok_or(EngineError::Missing("memory"))?;
        let mut funcs = Vec::with_capacity(Export::ALL.len());
        for export in Export::ALL {
            funcs.push(instance.get_func(&mut store, export.name()).ok_or(EngineError::Missing(export.name()))?);
        }
        store.data_mut().runtime = Some(Runtime { memory, funcs });
        Ok(WasmtimeInstance { store, linker })
    }
}

/// The import `ragwort.host_call(index, base, count) -> status`. See `ABI.md`, section 4.9.
fn host_call(mut caller: Caller<'_, Data>, index: i32, base: i32, count: i32) -> i32 {
    let state = Rc::clone(&caller.data().state);
    let hosts = caller.data().hosts;
    // A host call that is already running holds the state: compiled code cannot call the host from inside a host call.
    let Ok(mut held) = state.try_borrow_mut() else { return ragwort_wasm_host::HOST_FAULT };
    hosts.run(&mut Context(&mut caller), &mut held, index, base, count)
}

/// The import `ragwort.host_object(op, handle, exchange) -> answer`. See `ABI.md`, section 4.10.
fn host_object(mut caller: Caller<'_, Data>, op: i32, handle: i64, exchange: i32) -> i64 {
    let state = Rc::clone(&caller.data().state);
    // A host call holds the state, and it reaches the host's objects without the runtime. Anything else that asks then is
    // refused as a wrong type.
    let Ok(mut held) = state.try_borrow_mut() else { return -3 };
    ragwort_wasm_host::host_object(&mut Context(&mut caller), &mut held, op, handle, exchange)
}

/// The runtime of a store or of a call into the host.
struct Context<C>(C);

impl<C: AsContextMut<Data = Data>> Context<C> {
    fn runtime(&self) -> Result<Runtime, Trap> {
        self.0.as_context().data().runtime.clone().ok_or_else(|| Trap("the runtime is not instantiated".to_string()))
    }
}

impl<C: AsContextMut<Data = Data>> Access for Context<C> {
    fn read(&self, address: u32, bytes: &mut [u8]) -> Result<(), Trap> {
        let runtime = self.runtime()?;
        runtime.memory.read(&self.0, address as usize, bytes).map_err(|error| Trap(error.to_string()))
    }

    fn write(&mut self, address: u32, bytes: &[u8]) -> Result<(), Trap> {
        let runtime = self.runtime()?;
        runtime.memory.write(&mut self.0, address as usize, bytes).map_err(|error| Trap(error.to_string()))
    }

    fn call(&mut self, export: Export, args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        let runtime = self.runtime()?;
        let func = runtime.funcs[export as usize];
        let mut params = Vec::with_capacity(args.len());
        for (ty, arg) in export.params().iter().zip(args) {
            params.push(match ty {
                Ty::I32 => Val::I32(*arg as u32 as i32),
                Ty::I64 => Val::I64(*arg as i64),
                Ty::F64 => Val::F64(*arg),
            });
        }
        let mut returned = [Val::I32(0)];
        let count = usize::from(export.result().is_some());
        func.call(&mut self.0, &params, &mut returned[..count]).map_err(|error| Trap(error.to_string()))?;
        if count == 1
            && let Some(result) = results.first_mut()
        {
            *result = match returned[0] {
                Val::I32(value) => i64::from(value) as u64,
                Val::I64(value) => value as u64,
                Val::F64(bits) => bits,
                _ => return Err(Trap(format!("{} returned an unexpected type", export.name()))),
            };
        }
        Ok(())
    }
}

impl Access for WasmtimeInstance {
    fn read(&self, address: u32, bytes: &mut [u8]) -> Result<(), Trap> {
        Context(&self.store).read_only(address, bytes)
    }

    fn write(&mut self, address: u32, bytes: &[u8]) -> Result<(), Trap> {
        Context(&mut self.store).write(address, bytes)
    }

    fn call(&mut self, export: Export, args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        Context(&mut self.store).call(export, args, results)
    }
}

impl Context<&Store<Data>> {
    /// Reads memory through a shared borrow of the store.
    fn read_only(&self, address: u32, bytes: &mut [u8]) -> Result<(), Trap> {
        let runtime = self.0.data().runtime.clone().ok_or_else(|| Trap("the runtime is not instantiated".to_string()))?;
        runtime.memory.read(self.0, address as usize, bytes).map_err(|error| Trap(error.to_string()))
    }
}
