//! The wasm host's [`Engine`] on wasmtime.
//!
//! [`Wasmtime`] instantiates the runtime module and defines the import `ragwort.host_call`, which runs host calls through the
//! host's [`HostCallbacks`], and a typed import `ragwort.host` / `<name>` for each host call that has one. Modules linked to the
//! runtime later import it as `gc`. Cranelift inlines across modules, so compiled code
//! inlines the runtime's small exports.
//!
//! Compiled code and the support module go into the function table that the runtime exports, which they import as
//! `env.table`. [`Engine::link_code`] grows it and defines each module's own `env.table_base`.
//!
//! The runtime also imports `ragwort.host_link`, through which an export of the runtime links compiled code. The linker and the
//! table are in the store's data, so compiled code links from inside an import as from the host.

#![cfg_attr(not(feature = "precompile"), forbid(unsafe_code))]

use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;
use std::sync::{Arc, Mutex};

use ragwort_wasm_engine::{Access, Engine, EngineError, Export, HOST_MODULE, HostCallbacks, RUNTIME_MODULE, RUNTIME_TABLE, TABLE_MODULE, Trap, Ty};
use wasmtime::{
    AsContext, AsContextMut, Caller, Config, Extern, ExternType, Func, Global, GlobalType, ImportType, Inlining, Instance, InstanceAllocationStrategy, Linker,
    Memory, Module, Mutability, PoolingAllocationConfig, Ref, Store, StoreContextMut, Table, TypedFunc, Val, ValType,
};

#[cfg(test)]
#[path = "tests/copy.rs"]
mod copy;
#[cfg(test)]
#[path = "tests/imports.rs"]
mod imports;
#[cfg(test)]
#[path = "tests/memo.rs"]
mod memo;
#[cfg(all(test, feature = "precompile"))]
#[path = "tests/precompile.rs"]
mod precompile;
#[cfg(test)]
#[path = "tests/support.rs"]
mod support;

/// An epoch deadline far enough ahead not to fire until a caller sets one, while staying well below `u64::MAX` so adding
/// to the engine's current epoch cannot wrap.
const UNLIMITED_EPOCH: u64 = u64::MAX / 2;

/// How an embedder configures the engine. [`EngineOptions::DEFAULT`] is what [`Wasmtime::new`] uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineOptions {
    /// Whether Cranelift inlines across functions. Loops around calls of very small procedures run up to 1.7 times as fast with
    /// it, and most other code runs at the same speed. Every compile takes at least twice the time, and wasmtime holds about
    /// 0.5 MB for each function of a module until the module is compiled, so a script of a few KB can take gigabytes of the
    /// host's memory. Leave it off for untrusted scripts.
    pub inlining: bool,
    /// Whether compiles use a thread for each core, from the process's global `rayon` pool. It covers the runtime and the code
    /// of every module that a runtime loads, so with it on, one tenant's large script can keep every core busy while it compiles.
    pub parallel_compilation: bool,
    /// Reuses the memory of dropped runtimes from a pool, or with `None` maps new memory for each. See [`Pooling`].
    pub pooling: Option<Pooling>,
    /// Whether wasmtime's own fuel bounds every call into wasm. It is a hard stop: see [`Wasmtime::with_limits`].
    pub hard_fuel: bool,
    /// Whether an epoch deadline can interrupt every call into wasm. It is a hard stop: see [`Wasmtime::with_limits`].
    pub hard_epoch: bool,
}

impl EngineOptions {
    /// Inlining off, and no hard stops: the runtime's own fuel and the cancel token are the normal limits.
    pub const DEFAULT: EngineOptions =
        EngineOptions { inlining: false, parallel_compilation: true, pooling: None, hard_fuel: false, hard_epoch: false };
}

/// The pool that an engine takes the linear memories of its runtimes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pooling {
    /// The most runtimes that may live at once. Starting one more fails. The pool reserves 4 GB of address space for each when
    /// the engine starts, though none of it uses memory until a runtime does.
    pub runtimes: u32,
}

impl Pooling {
    fn strategy(self) -> InstanceAllocationStrategy {
        let mut config = PoolingAllocationConfig::new();
        config.total_memories(self.runtimes);
        config.total_tables(self.runtimes);
        // Every module that a runtime loads is an instance. Only the heap limit bounds how many a script may load.
        config.total_core_instances(u32::MAX);
        InstanceAllocationStrategy::Pooling(config)
    }
}

impl Default for EngineOptions {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// The most bytes of wasm and machine code that a [`Memo`] keeps for modules that no instance uses. The libraries of a runtime take
/// about 3 MB. Wasmtime's own tables for a module are not counted, and take about as much again.
const UNUSED_BYTES: usize = 32 << 20;

/// The bytes that [`copy_range`] copies at once: a page of memory on most systems.
const COPIED_CHUNK: usize = 4 << 10;

/// The modules that compiled code of an engine's runtimes loaded, by their bytes. A runtime that loads the same source as
/// another, such as the prebuilt modules that every new runtime loads, gets the module that is already compiled. Nothing is
/// written to disk.
///
/// A module stays while an instance uses it. The ones that none uses stay up to [`UNUSED_BYTES`], and the one loaded longest ago goes first.
#[derive(Default)]
struct Memo {
    modules: HashMap<Box<[u8]>, Compiled>,
    /// The number of loads so far, which tells the older of two modules.
    loads: u64,
    /// The modules that the embedder loaded ahead of time. They always stay.
    preloaded: HashMap<Box<[u8]>, Module>,
}

/// A module of a [`Memo`].
struct Compiled {
    module: Module,
    /// One for the memo and one for each instance that loaded it and is still there.
    users: Arc<()>,
    /// The bytes of the module's wasm and of its machine code.
    bytes: usize,
    /// The number of its last load.
    loaded: u64,
}

impl Compiled {
    fn is_unused(&self) -> bool {
        Arc::strong_count(&self.users) == 1
    }
}

impl Memo {
    /// Returns the module of `bytes`, compiling it with `engine` the first time. `held` gets the claim that keeps the module in the
    /// memo.
    fn module(memo: &Mutex<Memo>, engine: &wasmtime::Engine, bytes: &[u8], held: &mut Vec<Claim>) -> Result<Module, EngineError> {
        if let Ok(mut kept) = memo.lock() {
            if let Some(module) = kept.preloaded.get(bytes) {
                return Ok(module.clone());
            }
            if let Some(module) = kept.claim(bytes, held) {
                return Ok(module);
            }
        }
        let module = Module::new(engine, bytes).map_err(|error| EngineError::Module(error.to_string()))?;
        if let Ok(mut kept) = memo.lock() {
            // Another thread may have compiled the same bytes meanwhile.
            if let Some(module) = kept.claim(bytes, held) {
                return Ok(module);
            }
            let compiled = Compiled { module: module.clone(), users: Arc::new(()), bytes: bytes.len() + module.text().len(), loaded: 0 };
            kept.modules.insert(bytes.into(), compiled);
            kept.claim(bytes, held);
            kept.drop_unused(UNUSED_BYTES);
        }
        Ok(module)
    }

    /// Returns the module of `bytes` if a load compiled it, and adds a claim on it to `held` if there is none.
    fn claim(&mut self, bytes: &[u8], held: &mut Vec<Claim>) -> Option<Module> {
        let compiled = self.modules.get_mut(bytes)?;
        self.loads += 1;
        compiled.loaded = self.loads;
        if !held.iter().any(|claim| Module::same(&claim.module, &compiled.module)) {
            held.push(Claim { module: compiled.module.clone(), _users: Arc::clone(&compiled.users) });
        }
        Some(compiled.module.clone())
    }

    /// Drops modules that no instance uses until those left take at most `limit` bytes.
    fn drop_unused(&mut self, limit: usize) {
        let mut unused = Vec::new();
        let mut bytes = 0;
        for compiled in self.modules.values() {
            if compiled.is_unused() {
                unused.push((compiled.loaded, compiled.bytes));
                bytes += compiled.bytes;
            }
        }
        if bytes <= limit {
            return;
        }
        unused.sort_unstable();
        let mut newest = 0;
        for (loaded, size) in unused {
            if bytes <= limit {
                break;
            }
            bytes -= size;
            newest = loaded;
        }
        self.modules.retain(|_, compiled| !compiled.is_unused() || compiled.loaded > newest);
    }
}

/// Keeps a module in the [`Memo`] while an instance uses it.
#[derive(Clone)]
struct Claim {
    module: Module,
    _users: Arc<()>,
}

/// The modules of an engine's [`Memo`] that one instance uses.
struct Claims {
    memo: Arc<Mutex<Memo>>,
    held: Vec<Claim>,
}

impl Drop for Claims {
    fn drop(&mut self) {
        self.held.clear();
        if let Ok(mut memo) = self.memo.lock() {
            memo.drop_unused(UNUSED_BYTES);
        }
    }
}

/// The form of [`Engine::precompiled_code`]: this mark, then for each module its wasm bytes and its machine code, each after its
/// length as a little-endian `u64`.
#[cfg(feature = "precompile")]
const CODE_MARK: &[u8; 8] = b"rgwcode1";

/// Appends `part` to `bytes` after its length.
#[cfg(feature = "precompile")]
fn write_part(bytes: &mut Vec<u8>, part: &[u8]) {
    bytes.extend_from_slice(&(part.len() as u64).to_le_bytes());
    bytes.extend_from_slice(part);
}

/// Takes the part that [`write_part`] wrote from the start of `rest`, or returns `None` if `rest` is too short.
#[cfg(feature = "precompile")]
fn read_part<'a>(rest: &mut &'a [u8]) -> Option<&'a [u8]> {
    let (length, after) = rest.split_first_chunk::<8>()?;
    let length = usize::try_from(u64::from_le_bytes(*length)).ok()?;
    let (part, after) = after.split_at_checked(length)?;
    *rest = after;
    Some(part)
}

/// Returns the wasm bytes and the machine code of each module in `bytes`, or `None` if they have another form.
#[cfg(feature = "precompile")]
fn read_code(bytes: &[u8]) -> Option<Vec<(&[u8], &[u8])>> {
    let mut rest = bytes.strip_prefix(CODE_MARK)?;
    let mut modules = Vec::new();
    while !rest.is_empty() {
        modules.push((read_part(&mut rest)?, read_part(&mut rest)?));
    }
    Some(modules)
}

/// The wasmtime engine, configured for the runtime. A clone is the same engine and shares its compiled modules.
#[derive(Clone)]
pub struct Wasmtime {
    engine: wasmtime::Engine,
    /// The compiled modules of this engine's runtimes, shared by them.
    memo: Arc<Mutex<Memo>>,
}

impl Wasmtime {
    pub fn new() -> Result<Self, EngineError> {
        Self::with_limits(false, false)
    }

    /// Makes the engine with optional wasmtime fuel metering and epoch-based interruption. Both bound every call into Wasm,
    /// including in-runtime compilation (`gch_load_module`).
    ///
    /// A wasmtime fuel or epoch trap aborts the active Wasm frame without unwinding runtime state, so an instance that traps
    /// inside an export should be discarded and replaced by a new one.
    ///
    /// After a trap, every later call into the instance fails, and [`Access::trapped`] gives the trap's message.
    pub fn with_limits(fuel: bool, epoch: bool) -> Result<Self, EngineError> {
        Self::with_options(EngineOptions { hard_fuel: fuel, hard_epoch: epoch, ..EngineOptions::DEFAULT })
    }

    /// Makes the engine with `options`.
    pub fn with_options(options: EngineOptions) -> Result<Self, EngineError> {
        let mut config = Config::new();
        if options.inlining {
            config.compiler_inlining(Inlining::Yes);
        } else {
            config.compiler_inlining(Inlining::No);
        }
        config.parallel_compilation(options.parallel_compilation);
        if let Some(pooling) = options.pooling {
            config.allocation_strategy(pooling.strategy());
        }
        config.consume_fuel(options.hard_fuel);
        config.epoch_interruption(options.hard_epoch);
        Self::with_config(config)
    }

    /// Makes the engine from `config`, such as one with another compiler strategy for a measurement. [`Wasmtime::new`]
    /// gives the default.
    pub fn with_config(mut config: Config) -> Result<Self, EngineError> {
        // Compiled code needs tail calls (`docs/wasm-abi/module-and-memory.md`, section 1).
        config.wasm_tail_call(true);
        let engine = wasmtime::Engine::new(&config).map_err(|error| EngineError::Module(error.to_string()))?;
        Ok(Self { engine, memo: Arc::new(Mutex::new(Memo::default())) })
    }

    /// Returns how many compiled modules of loaded code this engine keeps for its runtimes to share.
    pub fn compiled_modules(&self) -> usize {
        match self.memo.lock() {
            Ok(memo) => memo.modules.len() + memo.preloaded.len(),
            Err(_) => 0,
        }
    }

    /// Returns the underlying wasmtime engine, e.g. to clone into a watchdog thread that calls `increment_epoch`.
    pub fn engine(&self) -> &wasmtime::Engine {
        &self.engine
    }

    /// Advances the engine's epoch counter by one tick. Instances whose epoch deadline has been reached trap on their next
    /// epoch check.
    pub fn increment_epoch(&self) {
        self.engine.increment_epoch();
    }
}

/// The most modules that can be linked to an instance over its lifetime. A wasmtime store holds up to 10,000 instances, one of which is the runtime, and never
/// drops one.
pub const MODULES_MAX: usize = 9_999;

/// What the store of an instance holds.
pub struct Data {
    /// What the host gave the instance, which the functions that the runtime and compiled code import run.
    callbacks: Rc<dyn HostCallbacks<Wasmtime>>,
    /// The runtime's memory and exports, by [`Export`] number. Set once the runtime is instantiated. It is shared, so a call
    /// takes it without copying the exports.
    runtime: Option<Rc<Runtime>>,
    /// The linker that links compiled code to the runtime.
    linker: Rc<RefCell<Linker<Data>>>,
    /// The runtime's function table, which compiled code goes into. Set once the runtime is instantiated.
    table: Option<Table>,
    /// The message of the first trap of a call into the runtime or its compiled code. Every later call is refused.
    trapped: Option<String>,
    /// The engine's compiled modules, which loads of compiled code reuse.
    claims: Claims,
    /// How many modules were linked to the runtime. wasmtime counts failed links too.
    linked: usize,
    /// The ticks of the epoch deadline that the host set last, if it did not clear it. wasmtime does not tell how many are left.
    deadline: Option<u64>,
}

struct Runtime {
    module: Module,
    memory: Memory,
    funcs: Vec<Exported>,
}

/// An export of the runtime, typed by its signature so that a call checks no types and allocates nothing. A signature that
/// no variant has is called untyped.
enum Exported {
    UnitToI32(TypedFunc<(), i32>),
    UnitToI64(TypedFunc<(), i64>),
    I32ToI32(TypedFunc<i32, i32>),
    I32ToI64(TypedFunc<i32, i64>),
    I64ToI32(TypedFunc<i64, i32>),
    I64ToI64(TypedFunc<i64, i64>),
    I64ToF64(TypedFunc<i64, f64>),
    F64ToI64(TypedFunc<f64, i64>),
    I32I32ToI32(TypedFunc<(i32, i32), i32>),
    I32I64ToI32(TypedFunc<(i32, i64), i32>),
    I32I64ToI64(TypedFunc<(i32, i64), i64>),
    I64I32ToI32(TypedFunc<(i64, i32), i32>),
    I64I32ToI64(TypedFunc<(i64, i32), i64>),
    I64I64ToI32(TypedFunc<(i64, i64), i32>),
    I64I64ToI64(TypedFunc<(i64, i64), i64>),
    I64I32I64ToI32(TypedFunc<(i64, i32, i64), i32>),
    I64I64I64ToI32(TypedFunc<(i64, i64, i64), i32>),
    Untyped(Func),
}

impl Exported {
    /// Types `func`, the runtime's `export`.
    fn of(store: impl AsContext, export: Export, func: Func) -> Result<Self, EngineError> {
        let store = store.as_context();
        let typed = match (export.params(), export.result()) {
            ([], Some(Ty::I32)) => Self::UnitToI32(typed(&store, export, func)?),
            ([], Some(Ty::I64)) => Self::UnitToI64(typed(&store, export, func)?),
            ([Ty::I32], Some(Ty::I32)) => Self::I32ToI32(typed(&store, export, func)?),
            ([Ty::I32], Some(Ty::I64)) => Self::I32ToI64(typed(&store, export, func)?),
            ([Ty::I64], Some(Ty::I32)) => Self::I64ToI32(typed(&store, export, func)?),
            ([Ty::I64], Some(Ty::I64)) => Self::I64ToI64(typed(&store, export, func)?),
            ([Ty::I64], Some(Ty::F64)) => Self::I64ToF64(typed(&store, export, func)?),
            ([Ty::F64], Some(Ty::I64)) => Self::F64ToI64(typed(&store, export, func)?),
            ([Ty::I32, Ty::I32], Some(Ty::I32)) => Self::I32I32ToI32(typed(&store, export, func)?),
            ([Ty::I32, Ty::I64], Some(Ty::I32)) => Self::I32I64ToI32(typed(&store, export, func)?),
            ([Ty::I32, Ty::I64], Some(Ty::I64)) => Self::I32I64ToI64(typed(&store, export, func)?),
            ([Ty::I64, Ty::I32], Some(Ty::I32)) => Self::I64I32ToI32(typed(&store, export, func)?),
            ([Ty::I64, Ty::I32], Some(Ty::I64)) => Self::I64I32ToI64(typed(&store, export, func)?),
            ([Ty::I64, Ty::I64], Some(Ty::I32)) => Self::I64I64ToI32(typed(&store, export, func)?),
            ([Ty::I64, Ty::I64], Some(Ty::I64)) => Self::I64I64ToI64(typed(&store, export, func)?),
            ([Ty::I64, Ty::I32, Ty::I64], Some(Ty::I32)) => Self::I64I32I64ToI32(typed(&store, export, func)?),
            ([Ty::I64, Ty::I64, Ty::I64], Some(Ty::I32)) => Self::I64I64I64ToI32(typed(&store, export, func)?),
            _ => Self::Untyped(func),
        };
        Ok(typed)
    }

    /// Calls the export with `args`, as [`Access::call`] passes them, and returns its result as [`Access::call`] does.
    fn call(&self, mut store: impl AsContextMut, export: Export, args: &[u64]) -> Result<u64, wasmtime::Error> {
        let result = match self {
            Self::UnitToI32(func) => i64::from(func.call(&mut store, ())?) as u64,
            Self::UnitToI64(func) => func.call(&mut store, ())? as u64,
            Self::I32ToI32(func) => i64::from(func.call(&mut store, int(args, 0))?) as u64,
            Self::I32ToI64(func) => func.call(&mut store, int(args, 0))? as u64,
            Self::I64ToI32(func) => i64::from(func.call(&mut store, long(args, 0))?) as u64,
            Self::I64ToI64(func) => func.call(&mut store, long(args, 0))? as u64,
            Self::I64ToF64(func) => func.call(&mut store, long(args, 0))?.to_bits(),
            Self::F64ToI64(func) => func.call(&mut store, f64::from_bits(long(args, 0) as u64))? as u64,
            Self::I32I32ToI32(func) => i64::from(func.call(&mut store, (int(args, 0), int(args, 1)))?) as u64,
            Self::I32I64ToI32(func) => i64::from(func.call(&mut store, (int(args, 0), long(args, 1)))?) as u64,
            Self::I32I64ToI64(func) => func.call(&mut store, (int(args, 0), long(args, 1)))? as u64,
            Self::I64I32ToI32(func) => i64::from(func.call(&mut store, (long(args, 0), int(args, 1)))?) as u64,
            Self::I64I32ToI64(func) => func.call(&mut store, (long(args, 0), int(args, 1)))? as u64,
            Self::I64I64ToI32(func) => i64::from(func.call(&mut store, (long(args, 0), long(args, 1)))?) as u64,
            Self::I64I64ToI64(func) => func.call(&mut store, (long(args, 0), long(args, 1)))? as u64,
            Self::I64I32I64ToI32(func) => i64::from(func.call(&mut store, (long(args, 0), int(args, 1), long(args, 2)))?) as u64,
            Self::I64I64I64ToI32(func) => i64::from(func.call(&mut store, (long(args, 0), long(args, 1), long(args, 2)))?) as u64,
            Self::Untyped(func) => return untyped(func, store, export, args),
        };
        Ok(result)
    }
}

/// Types `func`, the runtime's `export`, as `P -> R`.
fn typed<P: wasmtime::WasmParams, R: wasmtime::WasmResults>(store: &wasmtime::StoreContext<'_, impl Sized>, export: Export, func: Func) -> Result<TypedFunc<P, R>, EngineError> {
    func.typed(store).map_err(|error| EngineError::Module(format!("{}: {error}", export.name())))
}

/// Returns argument `index` as an `i32`: the low 32 bits of its `u64`.
fn int(args: &[u64], index: usize) -> i32 {
    args.get(index).copied().unwrap_or(0) as u32 as i32
}

/// Returns argument `index` as an `i64`.
fn long(args: &[u64], index: usize) -> i64 {
    args.get(index).copied().unwrap_or(0) as i64
}

/// Calls `func`, the runtime's `export`, with values checked by the engine. No export of the runtime takes more than six.
fn untyped(func: &Func, mut store: impl AsContextMut, export: Export, args: &[u64]) -> Result<u64, wasmtime::Error> {
    let mut params = [Val::I32(0), Val::I32(0), Val::I32(0), Val::I32(0), Val::I32(0), Val::I32(0)];
    let count = export.params().len().min(params.len()).min(args.len());
    for (index, ty) in export.params().iter().take(count).enumerate() {
        params[index] = match ty {
            Ty::I32 => Val::I32(args[index] as u32 as i32),
            Ty::I64 => Val::I64(args[index] as i64),
            Ty::F64 => Val::F64(args[index]),
        };
    }
    let mut returned = [Val::I32(0)];
    let results = usize::from(export.result().is_some());
    func.call(&mut store, &params[..count], &mut returned[..results])?;
    if results == 0 {
        return Ok(0);
    }
    match returned[0] {
        Val::I32(value) => Ok(i64::from(value) as u64),
        Val::I64(value) => Ok(value as u64),
        Val::F64(bits) => Ok(bits),
        _ => Err(wasmtime::Error::msg(format!("{} returned an unexpected type", export.name()))),
    }
}

/// An instance of the runtime, with the linker that links later modules to it and the funcref table that they share.
pub struct WasmtimeInstance {
    pub store: Store<Data>,
    pub linker: Rc<RefCell<Linker<Data>>>,
    pub table: Table,
}

impl Engine for Wasmtime {
    type Module = Module;
    type Instance = WasmtimeInstance;
    type Code = Instance;
    type Cx<'a> = Context<StoreContextMut<'a, Data>>;

    fn cx(instance: &mut WasmtimeInstance) -> Self::Cx<'_> {
        Context(instance.store.as_context_mut())
    }

    fn define(instance: &mut WasmtimeInstance, name: &str, arity: u32, number: u32) -> Result<(), EngineError> {
        define(&mut instance.linker.borrow_mut(), name, arity, number).map_err(module_refused)
    }

    fn load(&self, bytes: &[u8]) -> Result<Module, EngineError> {
        Module::new(&self.engine, bytes).map_err(|error| EngineError::Module(error.to_string()))
    }

    #[cfg(feature = "precompile")]
    fn precompile_runtime(&self, runtime: &[u8]) -> Result<Vec<u8>, EngineError> {
        self.engine.precompile_module(runtime).map_err(|error| EngineError::Module(error.to_string()))
    }

    #[cfg(feature = "precompile")]
    #[allow(unsafe_code)]
    unsafe fn load_precompiled_runtime(&self, bytes: &[u8]) -> Result<Module, EngineError> {
        // SAFETY: the caller vouches that `bytes` are the unchanged output of `precompile_runtime`, which is wasmtime's own.
        // Wasmtime refuses those of another version, target or configuration.
        let module = unsafe { Module::deserialize(&self.engine, bytes) };
        module.map_err(|error| EngineError::Module(error.to_string()))
    }

    #[cfg(feature = "precompile")]
    fn precompiled_code(&self) -> Result<Vec<u8>, EngineError> {
        let memo = self.memo.lock().map_err(|_| EngineError::Module("a thread panicked with the engine's modules".to_string()))?;
        let mut modules: Vec<(&Box<[u8]>, &Module)> = memo.preloaded.iter().collect();
        for (wasm, compiled) in &memo.modules {
            modules.push((wasm, &compiled.module));
        }
        // In a fixed order, so the same modules give the same bytes.
        modules.sort_by_key(|(wasm, _)| *wasm);
        let mut bytes = CODE_MARK.to_vec();
        for (wasm, module) in modules {
            let code = module.serialize().map_err(|error| EngineError::Module(error.to_string()))?;
            write_part(&mut bytes, wasm);
            write_part(&mut bytes, &code);
        }
        Ok(bytes)
    }

    #[cfg(feature = "precompile")]
    #[allow(unsafe_code)]
    unsafe fn load_precompiled_code(&self, bytes: &[u8]) -> Result<(), EngineError> {
        let parts = read_code(bytes).ok_or_else(|| EngineError::Module("these bytes hold no precompiled code".to_string()))?;
        let mut loaded = Vec::with_capacity(parts.len());
        for (wasm, code) in parts {
            // SAFETY: the caller vouches that `bytes` are the unchanged output of `precompiled_code`, so `code` is that of
            // `Module::serialize`.
            let module = unsafe { Module::deserialize(&self.engine, code) };
            loaded.push((wasm.into(), module.map_err(|error| EngineError::Module(error.to_string()))?));
        }
        let mut memo = self.memo.lock().map_err(|_| EngineError::Module("a thread panicked with the engine's modules".to_string()))?;
        memo.preloaded.extend(loaded);
        Ok(())
    }

    fn instantiate(&self, runtime: &Module, callbacks: Rc<dyn HostCallbacks<Self>>) -> Result<WasmtimeInstance, EngineError> {
        let refused = |error: wasmtime::Error| EngineError::Module(error.to_string());
        let shared = Rc::new(RefCell::new(Linker::new(&self.engine)));
        let data = Data { callbacks, runtime: None, linker: Rc::clone(&shared), table: None, trapped: None, claims: Claims { memo: Arc::clone(&self.memo), held: Vec::new() }, linked: 0, deadline: None };
        let mut store = Store::new(&self.engine, data);
        // Start with unlimited fuel and epoch deadline so instantiation and `gch_init` succeed;
        // callers set tighter budgets per compile or run via `WasmtimeInstance`.
        let _ = store.set_fuel(u64::MAX);
        store.set_epoch_deadline(UNLIMITED_EPOCH);
        let mut linker = shared.borrow_mut();
        linker.func_wrap("ragwort", "host_call", host_call).map_err(refused)?;
        linker.func_wrap("ragwort", "host_link", host_link).map_err(refused)?;
        let instance = linker.instantiate(&mut store, runtime).map_err(refused)?;
        linker.instance(&mut store, RUNTIME_MODULE, instance).map_err(refused)?;
        let table = instance.get_table(&mut store, RUNTIME_TABLE).ok_or(EngineError::Missing(RUNTIME_TABLE))?;
        linker.define(&store, TABLE_MODULE, "table", table).map_err(refused)?;
        let memory = instance.get_memory(&mut store, "memory").ok_or(EngineError::Missing("memory"))?;
        let mut funcs = Vec::with_capacity(Export::ALL.len());
        for export in Export::ALL {
            let func = instance.get_func(&mut store, export.name()).ok_or(EngineError::Missing(export.name()))?;
            funcs.push(Exported::of(&store, *export, func)?);
        }
        drop(linker);
        store.data_mut().runtime = Some(Rc::new(Runtime { module: runtime.clone(), memory, funcs }));
        store.data_mut().table = Some(table);
        Ok(WasmtimeInstance { store, linker: shared, table })
    }

    fn copy(instance: &WasmtimeInstance, modules: &[&Module], unused: &[Range<u32>]) -> Result<WasmtimeInstance, EngineError> {
        refuse_after_trap(&instance.store)?;
        let data = instance.store.data();
        let runtime = data.runtime.as_ref().ok_or_else(not_instantiated)?;
        let engine = Wasmtime { engine: instance.store.engine().clone(), memo: Arc::clone(&data.claims.memo) };
        let mut copy = engine.instantiate(&runtime.module, Rc::clone(&data.callbacks))?;
        // Only an engine with fuel metering has fuel to pass on.
        if let Ok(fuel) = instance.store.get_fuel() {
            copy.set_fuel(fuel)?;
        }
        if let Some(ticks) = data.deadline {
            copy.set_epoch_deadline(ticks);
        }
        copy.copy_memory(runtime.memory.data(&instance.store), unused)?;
        let (slots, made) = (instance.table.size(&instance.store), copy.table.size(&copy.store));
        if made < slots {
            copy.table.grow(&mut copy.store, slots - made, Ref::Func(None)).map_err(module_refused)?;
        }
        for claim in &data.claims.held {
            if modules.iter().any(|module| Module::same(module, &claim.module)) {
                copy.store.data_mut().claims.held.push(claim.clone());
            }
        }
        Ok(copy)
    }

    fn code_size(module: &Module) -> usize {
        module.text().len()
    }

    fn load_code(runtime: &mut Self::Cx<'_>, bytes: &[u8]) -> Result<Module, EngineError> {
        let engine = runtime.0.engine().clone();
        let claims = &mut runtime.0.data_mut().claims;
        Memo::module(&claims.memo, &engine, bytes, &mut claims.held)
    }

    fn prepare_code(&self, bytes: &[u8]) -> Result<(), EngineError> {
        Memo::module(&self.memo, &self.engine, bytes, &mut Vec::new()).map(|_| ())
    }

    fn table_size(runtime: &Self::Cx<'_>) -> Result<u32, EngineError> {
        let table = runtime.0.data().table.ok_or(EngineError::Missing(RUNTIME_TABLE))?;
        u32::try_from(table.size(&runtime.0)).map_err(|_| EngineError::Module("the function table is too large".to_string()))
    }

    fn link_code(runtime: &mut Self::Cx<'_>, module: &Module, base: u32, slots: u32) -> Result<Instance, EngineError> {
        let store = &mut runtime.0;
        let table = store.data().table.ok_or(EngineError::Missing(RUNTIME_TABLE))?;
        let wanted = u64::from(base) + u64::from(slots);
        let size = table.size(&*store);
        if size < wanted {
            table.grow(&mut *store, wanted - size, Ref::Func(None)).map_err(module_refused)?;
        }
        let ty = GlobalType::new(ValType::I32, Mutability::Const);
        let table_base = Global::new(&mut *store, ty, Val::I32(base as i32)).map_err(module_refused)?;
        let linker = Rc::clone(&store.data().linker);
        link(store, &linker.borrow(), module, Some(table_base))
    }

    fn call_code(runtime: &mut Self::Cx<'_>, code: &Instance, name: &str, args: &[u64]) -> Result<u64, Trap> {
        refuse_after_trap(&runtime.0)?;
        let store = &mut runtime.0;
        let func = code.get_func(&mut *store, name).ok_or_else(|| Trap::other(format!("compiled code does not export {name}")))?;
        let ty = func.ty(&*store);
        let mut params = Vec::with_capacity(args.len());
        for (index, param) in ty.params().enumerate() {
            let bits = args.get(index).copied().unwrap_or(0);
            let value = match param {
                ValType::I32 => Val::I32(bits as u32 as i32),
                ValType::I64 => Val::I64(bits as i64),
                ValType::F64 => Val::F64(bits),
                _ => return Err(Trap::other(format!("{name} takes a parameter that the host cannot pass"))),
            };
            params.push(value);
        }
        let mut results = [Val::I32(0)];
        let count = ty.results().len().min(1);
        if let Err(error) = func.call(&mut *store, &params, &mut results[..count]) {
            return Err(record_trap(store, trap_from_error(error)));
        }
        if count == 0 {
            return Ok(0);
        }
        match results[0] {
            Val::I32(value) => Ok(i64::from(value) as u64),
            Val::I64(value) => Ok(value as u64),
            Val::F64(bits) => Ok(bits),
            _ => Err(Trap::other(format!("{name} returned a value that the host cannot read"))),
        }
    }
}

/// The error of a module that wasmtime refused to link.
fn module_refused(error: wasmtime::Error) -> EngineError {
    EngineError::Module(error.to_string())
}

/// The import `ragwort.host_call(index, base, count) -> status`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
fn host_call(mut caller: Caller<'_, Data>, index: i32, base: i32, count: i32) -> Result<i32, wasmtime::Error> {
    let callbacks = Rc::clone(&caller.data().callbacks);
    let ran = catch_unwind(AssertUnwindSafe(|| callbacks.host_call(&mut Context(caller.as_context_mut()), index, base, count)));
    pass_on(&mut caller, ran)
}

/// Returns the result of a host function. Traps if a call into the runtime trapped meanwhile, since the code that called the function must not go
/// on then.
///
/// Passes a panic of the function on. The panic leaves the runtime inside a run, so later calls are refused
/// as after a trap. That is also why the state that the function leaves behind needs no check for unwind safety.
#[inline]
fn pass_on<T>(caller: &mut Caller<'_, Data>, ran: std::thread::Result<T>) -> Result<T, wasmtime::Error> {
    match ran {
        Ok(result) => match &caller.data().trapped {
            Some(message) => Err(wasmtime::Error::msg(message.clone())),
            None => Ok(result),
        },
        Err(panic) => {
            let _recorded = record_trap(&mut *caller, Trap::other("a host function panicked"));
            resume_unwind(panic)
        }
    }
}

/// Does the work of [`Engine::define`]. Wasmtime's [`Linker::func_wrap`] takes a closure with one parameter for each of the import's.
fn define(linker: &mut Linker<Data>, name: &str, arity: u32, number: u32) -> Result<(), wasmtime::Error> {
    macro_rules! define_with {
        ($($arg:ident),*) => {
            linker.func_wrap(HOST_MODULE, name, move |mut caller: Caller<'_, Data>, $($arg: i64),*| -> Result<(i32, i64), wasmtime::Error> {
                host_import(&mut caller, number, &[$($arg as u64),*])
            })
        };
    }
    match arity {
        0 => define_with!(),
        1 => define_with!(a0),
        2 => define_with!(a0, a1),
        3 => define_with!(a0, a1, a2),
        4 => define_with!(a0, a1, a2, a3),
        5 => define_with!(a0, a1, a2, a3, a4),
        6 => define_with!(a0, a1, a2, a3, a4, a5),
        7 => define_with!(a0, a1, a2, a3, a4, a5, a6),
        8 => define_with!(a0, a1, a2, a3, a4, a5, a6, a7),
        _ => return Err(wasmtime::Error::msg(format!("{name} takes {arity} arguments, more than an import of a host call does"))),
    }?;
    Ok(())
}

/// Runs the import of number `number` on `args`.
#[inline]
fn host_import(caller: &mut Caller<'_, Data>, number: u32, args: &[u64]) -> Result<(i32, i64), wasmtime::Error> {
    let callbacks = Rc::clone(&caller.data().callbacks);
    let ran = catch_unwind(AssertUnwindSafe(|| callbacks.host_import(&mut Context(caller.as_context_mut()), number, args)));
    pass_on(caller, ran)
}

/// The import `ragwort.host_link(program, module) -> slot`. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
fn host_link(mut caller: Caller<'_, Data>, program: i64, module: i64) -> Result<i32, wasmtime::Error> {
    let callbacks = Rc::clone(&caller.data().callbacks);
    let linked = callbacks.host_link(&mut Context(caller.as_context_mut()), program as u64, module as u64);
    pass_on(&mut caller, Ok(linked))
}

/// The runtime of a store or of a call into the host.
pub struct Context<C>(C);

/// The trap of a use of the runtime before it is instantiated.
fn not_instantiated() -> Trap {
    Trap::other("the runtime is not instantiated")
}

/// Classifies a wasmtime call error into a host [`Trap`], distinguishing fuel exhaustion and epoch interruption.
fn trap_from_error(error: wasmtime::Error) -> Trap {
    match error.downcast_ref::<wasmtime::Trap>() {
        Some(wasmtime::Trap::OutOfFuel) => Trap::out_of_fuel(error.to_string()),
        Some(wasmtime::Trap::Interrupt) => Trap::interrupted(error.to_string()),
        _ => Trap::other(error.to_string()),
    }
}

/// Returns the runtime's memory in `store`.
#[inline]
fn memory_of(store: &impl AsContext<Data = Data>) -> Result<Memory, Trap> {
    Ok(store.as_context().data().runtime.as_ref().ok_or_else(not_instantiated)?.memory)
}

impl<C: AsContextMut<Data = Data>> Access for Context<C> {
    #[inline]
    fn memory(&self) -> Result<&[u8], Trap> {
        Ok(memory_of(&self.0)?.data(&self.0))
    }

    #[inline]
    fn memory_mut(&mut self) -> Result<&mut [u8], Trap> {
        Ok(memory_of(&self.0)?.data_mut(&mut self.0))
    }

    fn call(&mut self, export: Export, args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        refuse_after_trap(&self.0)?;
        let runtime = Rc::clone(self.0.as_context().data().runtime.as_ref().ok_or_else(not_instantiated)?);
        let func = runtime.funcs.get(export as usize).ok_or_else(not_instantiated)?;
        let result = match func.call(&mut self.0, export, args) {
            Ok(result) => result,
            Err(error) => return Err(record_trap(&mut self.0, trap_from_error(error))),
        };
        if let Some(first) = results.first_mut() {
            *first = result;
        }
        Ok(())
    }

    fn trapped(&self) -> Option<&str> {
        self.0.as_context().data().trapped.as_deref()
    }
}

/// Fails if a call into the runtime of `store` trapped before: the runtime may have stopped inside an export.
fn refuse_after_trap(store: &impl AsContext<Data = Data>) -> Result<(), Trap> {
    match &store.as_context().data().trapped {
        Some(message) => Err(Trap::other(format!("the runtime trapped before: {message}"))),
        None => Ok(()),
    }
}

/// Records `trap`, the first of the runtime of `store`, and returns it.
fn record_trap(mut store: impl AsContextMut<Data = Data>, trap: Trap) -> Trap {
    let mut context = store.as_context_mut();
    let data = context.data_mut();
    if data.trapped.is_none() {
        data.trapped = Some(trap.message.clone());
    }
    trap
}

impl WasmtimeInstance {
    /// Makes the memory of this instance, which has run no code yet, equal to `source`. `unused` are the parts of `source` that nothing has
    /// written, in ascending order.
    fn copy_memory(&mut self, source: &[u8], unused: &[Range<u32>]) -> Result<(), EngineError> {
        let memory = memory_of(&self.store)?;
        let first = memory.data_size(&self.store);
        let missing = source.len().saturating_sub(first) as u64 / memory.page_size(&self.store);
        memory.grow(&mut self.store, missing).map_err(module_refused)?;
        let target = memory.data_mut(&mut self.store);
        if target.len() != source.len() {
            return Err(EngineError::Module("the memory of the copy has another size".to_string()));
        }
        let mut start = 0;
        for range in unused {
            copy_range(target, source, start..range.start as usize, first)?;
            start = range.end as usize;
        }
        copy_range(target, source, start..source.len(), first)
    }

    /// Instantiates `module`, compiled code, with the runtime as `gc` and the host's imports.
    pub fn link(&mut self, module: &Module) -> Result<wasmtime::Instance, EngineError> {
        link(&mut self.store, &self.linker.borrow(), module, None)
    }

    /// Sets the remaining wasmtime fuel for this instance. Fails unless the engine was created with fuel metering enabled
    /// ([`Wasmtime::with_limits`]).
    pub fn set_fuel(&mut self, fuel: u64) -> Result<(), EngineError> {
        self.store.set_fuel(fuel).map_err(|error| EngineError::Module(error.to_string()))
    }

    /// Returns the remaining wasmtime fuel for this instance. Fails unless fuel metering is enabled.
    pub fn fuel(&self) -> Result<u64, EngineError> {
        self.store.get_fuel().map_err(|error| EngineError::Module(error.to_string()))
    }

    /// Sets this instance to trap after `ticks_beyond_current` calls to [`Wasmtime::increment_epoch`]. Takes effect when
    /// the engine was created with epoch interruption enabled ([`Wasmtime::with_limits`]).
    pub fn set_epoch_deadline(&mut self, ticks_beyond_current: u64) {
        self.store.set_epoch_deadline(ticks_beyond_current);
        self.store.data_mut().deadline = Some(ticks_beyond_current);
    }

    /// Clears any tight epoch deadline on this instance so calls run until a new deadline is set.
    pub fn clear_epoch_deadline(&mut self) {
        self.store.set_epoch_deadline(UNLIMITED_EPOCH);
        self.store.data_mut().deadline = None;
    }
}

/// Copies the bytes at `range` from `source` to `target`, the memory of a new instance that started with `first` bytes.
fn copy_range(target: &mut [u8], source: &[u8], range: Range<usize>, first: usize) -> Result<(), EngineError> {
    let start = range.start;
    let (Some(to), Some(from)) = (target.get_mut(range.clone()), source.get(range)) else {
        return Err(EngineError::Module("the unused parts of the memory are out of order or out of range".to_string()));
    };
    // A chunk that is all zero already is not written, so that it takes no real memory. Only the memory that a new instance starts with has
    // other bytes.
    for (number, (to, from)) in to.chunks_mut(COPIED_CHUNK).zip(from.chunks(COPIED_CHUNK)).enumerate() {
        if start + number * COPIED_CHUNK < first || from.iter().any(|byte| *byte != 0) {
            to.copy_from_slice(from);
        }
    }
    Ok(())
}

/// Returns whether `found` is a function with as many parameters as `import` asks for.
fn has_params_of(store: &impl AsContext<Data = Data>, found: Option<&Extern>, import: &ImportType<'_>) -> bool {
    match (found, import.ty()) {
        (Some(Extern::Func(func)), ExternType::Func(wanted)) => func.ty(store).params().len() == wanted.params().len(),
        _ => false,
    }
}

/// Instantiates `module`, compiled code, in `store` with `linker`: the runtime as `gc` and the host's imports. `table_base` is the
/// module's own `env.table_base`, which the linker does not hold because it differs for each module. A typed
/// host-call import that the host lacks, or has with another number of parameters, fails with [`EngineError::UnknownHost`];
/// any other refusal with [`EngineError::Module`].
fn link(mut store: impl AsContextMut<Data = Data>, linker: &Linker<Data>, module: &Module, table_base: Option<Global>) -> Result<wasmtime::Instance, EngineError> {
    if store.as_context().data().linked >= MODULES_MAX {
        return Err(EngineError::TooManyModules);
    }
    let mut linked = Vec::with_capacity(module.imports().len());
    for import in module.imports() {
        if let Some(base) = table_base
            && import.module() == TABLE_MODULE
            && import.name() == "table_base"
        {
            linked.push(Extern::Global(base));
            continue;
        }
        let found = linker.try_get_by_import(&mut store, &import).map_err(module_refused)?;
        if import.module() == HOST_MODULE && !has_params_of(&store, found.as_ref(), &import) {
            return Err(EngineError::UnknownHost(import.name().to_string()));
        }
        linked.push(found.ok_or_else(|| EngineError::Module(format!("unknown import {} {}", import.module(), import.name())))?);
    }
    store.as_context_mut().data_mut().linked += 1;
    wasmtime::Instance::new(&mut store, module, &linked).map_err(module_refused)
}

impl Access for WasmtimeInstance {
    fn memory(&self) -> Result<&[u8], Trap> {
        Ok(memory_of(&self.store)?.data(&self.store))
    }

    fn memory_mut(&mut self) -> Result<&mut [u8], Trap> {
        Ok(memory_of(&self.store)?.data_mut(&mut self.store))
    }

    fn call(&mut self, export: Export, args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        Context(&mut self.store).call(export, args, results)
    }

    fn trapped(&self) -> Option<&str> {
        self.store.data().trapped.as_deref()
    }
}
