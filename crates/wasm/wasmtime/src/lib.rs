//! The wasm host's [`Engine`] on wasmtime.
//!
//! [`Wasmtime`] instantiates the runtime module and defines the import `ragwort.host_call`, which runs host calls through
//! [`HostDispatch`], and a typed import `ragwort.host` / `<name>` for each host call that has one. Modules linked to the
//! runtime later import it as `gc`. Cranelift inlines across modules, so compiled code
//! inlines the runtime's small exports. It also defines `ragwort.host_object`, which the runtime imports to ask about the tables
//! and vectors that the host keeps.
//!
//! Each instance of the runtime has one shared funcref table, which compiled code and the support module import as
//! `env.table`. [`Engine::link_code`] grows it and defines each module's own `env.table_base`.
//!
//! The runtime also imports `ragwort.host_code`, through which an export of the runtime runs compiled code. The linker and the
//! table are in the store's data, so compiled code links and runs from inside an import as from the host.

#![cfg_attr(not(feature = "precompile"), forbid(unsafe_code))]

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

use ragwort_wasm_engine::{Access, Engine, EngineError, Export, RUNTIME_MODULE, TABLE_MODULE, Trap, Ty};
use ragwort_wasm_host_old::{HOST_FAULT, HOST_MODULE, HostAccess, HostDispatch, HostEngine, HostObjects, HostState, Links};
use ragwort_embedding_host::Fault;
use ragwort_embedding_host::host::Called;
use wasmtime::{
    AsContext, AsContextMut, Caller, Config, ExternType, Func, Global, GlobalType, Inlining, Instance, InstanceAllocationStrategy, Linker,
    Memory, Module, Mutability, PoolingAllocationConfig, Ref, RefType, Store, StoreContextMut, Table, TableType, TypedFunc, Val, ValType,
};

#[cfg(test)]
#[path = "tests/host.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/objects.rs"]
mod objects;

#[cfg(test)]
#[path = "tests/typed.rs"]
mod typed;

#[cfg(test)]
#[path = "tests/direct.rs"]
mod direct;

#[cfg(test)]
#[path = "tests/programs.rs"]
mod programs;

#[cfg(test)]
#[path = "tests/spills.rs"]
mod spills;

#[cfg(test)]
#[path = "tests/values.rs"]
mod values;

#[cfg(test)]
#[path = "tests/traps.rs"]
mod traps;

#[cfg(test)]
#[path = "tests/loading.rs"]
mod loading;

#[cfg(all(test, feature = "precompile"))]
#[path = "tests/precompile.rs"]
mod precompile;

#[cfg(test)]
#[path = "tests/held.rs"]
mod held;

#[cfg(test)]
#[path = "tests/embedder.rs"]
mod embedder;

#[cfg(test)]
#[path = "tests/vm_recorded.rs"]
mod vm_recorded;

/// Reads the runtime that the tests run: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names, such as the stress
/// build that `scripts/build-wasm-gc.sh --stress` writes.
#[cfg(test)]
pub(crate) fn runtime_asset() -> Vec<u8> {
    let shipped = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");
    let path = match std::env::var_os("RAGWORT_TEST_RUNTIME") {
        Some(path) => std::path::PathBuf::from(path),
        None => std::path::PathBuf::from(shipped),
    };
    std::fs::read(&path).unwrap_or_else(|error| panic!("the runtime asset {}: {error}", path.display()))
}

#[cfg(test)]
fn test_engine() -> &'static (Wasmtime, Module) {
    use std::sync::OnceLock;
    static SHARED: OnceLock<(Wasmtime, Module)> = OnceLock::new();
    SHARED.get_or_init(|| {
        let engine = Wasmtime::new().expect("the engine starts");
        let bytes = runtime_asset();
        let module = engine.load(&bytes).expect("the runtime compiles");
        (engine, module)
    })
}

#[cfg(test)]
fn test_runtime(heap: u32, hosts: HostDispatch) -> ragwort_wasm_host_old::WasmRuntime<Wasmtime> {
    let (engine, module) = test_engine();
    ragwort_wasm_host_old::WasmRuntime::with_module(engine, module, heap, hosts).expect("the runtime starts")
}

/// Returns the bits of the fixnum `number`, by the layout facts.
#[cfg(test)]
fn fixnum(number: i64) -> u64 {
    use ragwort_wasm_host_old::layout::FIXNUM_MASK;
    let bits = (number as u64) << FIXNUM_MASK.trailing_ones();
    assert_eq!(as_fixnum(bits), Some(number), "{number} needs a bignum");
    bits
}

/// Returns the integer of the fixnum `bits`, or `None` if they are none.
#[cfg(test)]
fn as_fixnum(bits: u64) -> Option<i64> {
    use ragwort_wasm_host_old::layout::FIXNUM_MASK;
    if bits & FIXNUM_MASK != 0 {
        return None;
    }
    Some(bits as i64 >> FIXNUM_MASK.trailing_ones())
}

/// Loads `source` as the module `main` with `gc_load_module` on `fuel`, with no libraries, and returns the last form's value in
/// a root slot. Fails the test if the source does not load or a form raises.
#[cfg(test)]
fn load_last(runtime: &mut ragwort_wasm_host_old::WasmRuntime<Wasmtime>, source: &str, fuel: u64) -> ragwort_wasm_host_old::WasmHandle {
    let libraries = runtime.make_libraries().expect("a table of libraries");
    match runtime.load_source("main", &[("main", source)], &libraries, &[], fuel).expect("the load runs") {
        ragwort_wasm_host_old::Loaded::Ran { last, .. } => last,
        ragwort_wasm_host_old::Loaded::Raised { message, .. } => panic!("a form raised: {message}"),
        ragwort_wasm_host_old::Loaded::Failed { message, .. } => panic!("the source does not load: {message}"),
    }
}

/// Runs `body`, a procedure of no arguments, as a new coroutine in the session, going on after each pause, and returns how it
/// ended.
#[cfg(test)]
fn run_body<'gc>(session: &mut ragwort_wasm_host_old::WasmSession<'_, 'gc, Wasmtime>, body: ragwort_wasm_host_old::WasmValue<'gc>) -> ragwort_wasm_host_old::Ran<'gc> {
    use ragwort_wasm_host_old::{Ran, Wasm};
    let coroutine = Wasm::<Wasmtime>::make_coroutine(session, body).expect("a coroutine");
    let mut ran = Wasm::<Wasmtime>::resume(session, coroutine, &[]).expect("the run starts");
    while matches!(ran, Ran::Paused) {
        ran = Wasm::<Wasmtime>::run(session).expect("the run goes on");
    }
    ran
}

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

/// The most bytes of module code that a [`Memo`] keeps. Past them it starts again empty, so loads of untrusted source cannot
/// grow it without bound.
const MEMO_BYTES: usize = 32 << 20;

/// The modules that compiled code of an engine's runtimes loaded, by their bytes. A runtime that loads the same source as
/// another, such as the prebuilt modules that every new runtime loads, gets the module that is already compiled. It lasts
/// as long as the process holds the engine; nothing is written to disk.
#[derive(Default)]
struct Memo {
    modules: HashMap<Box<[u8]>, Module>,
    /// The bytes of the keys, which [`MEMO_BYTES`] bounds.
    bytes: usize,
    /// The modules that the embedder loaded ahead of time. They stay when `modules` starts again empty.
    preloaded: HashMap<Box<[u8]>, Module>,
}

impl Memo {
    /// Returns the module of `bytes`, compiling it with `engine` the first time.
    fn module(memo: &Mutex<Memo>, engine: &wasmtime::Engine, bytes: &[u8]) -> Result<Module, EngineError> {
        if let Ok(kept) = memo.lock()
            && let Some(module) = kept.preloaded.get(bytes).or_else(|| kept.modules.get(bytes))
        {
            return Ok(module.clone());
        }
        let module = Module::new(engine, bytes).map_err(|error| EngineError::Module(error.to_string()))?;
        if bytes.len() <= MEMO_BYTES
            && let Ok(mut kept) = memo.lock()
        {
            if kept.bytes + bytes.len() > MEMO_BYTES {
                kept.modules.clear();
                kept.bytes = 0;
            }
            kept.bytes += bytes.len();
            kept.modules.insert(bytes.into(), module.clone());
        }
        Ok(module)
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
    /// including in-runtime compilation (`gc_load_module`).
    ///
    /// A wasmtime fuel or epoch trap aborts the active Wasm frame without unwinding runtime state, so an instance that traps
    /// inside an export should be discarded and replaced via `WasmRuntime::with_module`.
    ///
    /// A trap while compiled code runs or a form's `init` runs marks the `WasmRuntime` broken: it makes no more export calls,
    /// every later call fails with `Fault::Finished`, and `HostState::broken` gives the trap's message.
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

/// What the store of an instance holds.
pub struct Data {
    state: Rc<RefCell<HostState>>,
    /// The host's tables and vectors, which the import `ragwort.host_object` reads.
    objects: Rc<RefCell<HostObjects>>,
    hosts: HostDispatch,
    /// The runtime's memory and exports, by [`Export`] number. Set once the runtime is instantiated. It is shared, so a call
    /// takes it without copying the exports.
    runtime: Option<Rc<Runtime>>,
    /// What the runtime has linked, which the import `ragwort.host_code` runs compiled code with.
    links: Links<Wasmtime>,
    /// The linker that links compiled code to the runtime.
    linker: Rc<RefCell<Linker<Data>>>,
    /// The funcref table that compiled code shares. Set once the runtime is instantiated.
    table: Option<Table>,
    /// The message of the first trap of a call into the runtime or its compiled code. Every later call is refused.
    trapped: Option<String>,
    /// The engine's compiled modules, which loads of compiled code reuse.
    memo: Arc<Mutex<Memo>>,
}

struct Runtime {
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
        let mut modules: Vec<(&Box<[u8]>, &Module)> = memo.preloaded.iter().chain(&memo.modules).collect();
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

    fn load_code(runtime: &mut Self::Cx<'_>, bytes: &[u8]) -> Result<Module, EngineError> {
        let memo = Arc::clone(&runtime.0.data().memo);
        Memo::module(&memo, runtime.0.engine(), bytes)
    }

    fn link_code(runtime: &mut Self::Cx<'_>, module: &Module, base: u32, slots: u32) -> Result<Instance, EngineError> {
        let store = &mut runtime.0;
        let table = store.data().table.ok_or(EngineError::Missing("table"))?;
        let wanted = u64::from(base) + u64::from(slots);
        let size = table.size(&*store);
        if size < wanted {
            table.grow(&mut *store, wanted - size, Ref::Func(None)).map_err(module_refused)?;
        }
        let ty = GlobalType::new(ValType::I32, Mutability::Const);
        let table_base = Global::new(&mut *store, ty, Val::I32(base as i32)).map_err(module_refused)?;
        let linker = Rc::clone(&store.data().linker);
        linker.borrow_mut().define(&*store, TABLE_MODULE, "table_base", table_base).map_err(module_refused)?;
        link(store, &linker.borrow(), module)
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

impl HostEngine for Wasmtime {
    fn instantiate(&self, runtime: &Module, hosts: HostDispatch, state: Rc<RefCell<HostState>>, links: Links<Self>) -> Result<WasmtimeInstance, EngineError> {
        let refused = |error: wasmtime::Error| EngineError::Module(error.to_string());
        let objects = state.borrow().objects();
        let shared = Rc::new(RefCell::new(Linker::new(&self.engine)));
        let data = Data { state, objects, hosts, runtime: None, links, linker: Rc::clone(&shared), table: None, trapped: None, memo: Arc::clone(&self.memo) };
        let mut store = Store::new(&self.engine, data);
        // Start with unlimited fuel and epoch deadline so instantiation and `gc_init` succeed;
        // callers set tighter budgets per compile or run via `WasmtimeInstance`.
        let _ = store.set_fuel(u64::MAX);
        store.set_epoch_deadline(UNLIMITED_EPOCH);
        let mut linker = shared.borrow_mut();
        linker.func_wrap("ragwort", "host_call", host_call).map_err(refused)?;
        linker.func_wrap("ragwort", "host_object", host_object).map_err(refused)?;
        linker.func_wrap("ragwort", "host_code", host_code).map_err(refused)?;
        for entry in hosts.entries() {
            if let Some(arity) = entry.typed_arity() {
                define_typed(&mut linker, entry.name, arity, entry.library, entry.entry).map_err(refused)?;
            }
        }
        let instance = linker.instantiate(&mut store, runtime).map_err(refused)?;
        linker.instance(&mut store, RUNTIME_MODULE, instance).map_err(refused)?;
        // Each module that links later defines its own `env.table_base`.
        linker.allow_shadowing(true);
        let table_type = TableType::new(RefType::FUNCREF, 0, None).map_err(refused)?;
        let table = Table::new(&mut store, table_type, Ref::Func(None)).map_err(refused)?;
        linker.define(&store, TABLE_MODULE, "table", table).map_err(refused)?;
        let memory = instance.get_memory(&mut store, "memory").ok_or(EngineError::Missing("memory"))?;
        let mut funcs = Vec::with_capacity(Export::ALL.len());
        for export in Export::ALL {
            let func = instance.get_func(&mut store, export.name()).ok_or(EngineError::Missing(export.name()))?;
            funcs.push(Exported::of(&store, *export, func)?);
        }
        drop(linker);
        store.data_mut().runtime = Some(Rc::new(Runtime { memory, funcs }));
        store.data_mut().table = Some(table);
        Ok(WasmtimeInstance { store, linker: shared, table })
    }
}

/// The error of a module that wasmtime refused to link.
fn module_refused(error: wasmtime::Error) -> EngineError {
    EngineError::Module(error.to_string())
}

/// The import `ragwort.host_call(index, base, count) -> status`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
fn host_call(mut caller: Caller<'_, Data>, index: i32, base: i32, count: i32) -> i32 {
    let state = Rc::clone(&caller.data().state);
    let hosts = caller.data().hosts;
    // A host call that is already running holds the state: compiled code cannot call the host from inside a host call.
    let Ok(mut held) = state.try_borrow_mut() else { return ragwort_wasm_host_old::HOST_FAULT };
    hosts.run(&mut Context(&mut caller), &mut held, index, base, count)
}

/// Defines `ragwort.host` / `name`, the typed import of entry `entry` of library `library`, which takes `arity` `i64`s. See
/// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
///
/// Each import is a closure that holds where its host call is, since wasmtime's [`Linker::func_wrap`] takes the import as
/// a closure, one per number of parameters.
fn define_typed(linker: &mut Linker<Data>, name: &str, arity: u32, library: usize, entry: u16) -> Result<(), wasmtime::Error> {
    macro_rules! typed {
        ($($arg:ident),*) => {
            linker.func_wrap(HOST_MODULE, name, move |mut caller: Caller<'_, Data>, $($arg: i64),*| -> (i32, i64, i64) {
                typed_call(&mut caller, library, entry, &[$($arg as u64),*])
            })
        };
    }
    match arity {
        0 => typed!(),
        1 => typed!(a0),
        2 => typed!(a0, a1),
        3 => typed!(a0, a1, a2),
        4 => typed!(a0, a1, a2, a3),
        5 => typed!(a0, a1, a2, a3, a4),
        6 => typed!(a0, a1, a2, a3, a4, a5),
        7 => typed!(a0, a1, a2, a3, a4, a5, a6),
        8 => typed!(a0, a1, a2, a3, a4, a5, a6, a7),
        _ => return Err(wasmtime::Error::msg(format!("{name} takes {arity} arguments, more than a typed import does"))),
    }?;
    Ok(())
}

/// Runs a typed host-call import: entry `entry` of library `library` on `args`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
fn typed_call(caller: &mut Caller<'_, Data>, library: usize, entry: u16, args: &[u64]) -> (i32, i64, i64) {
    let state = Rc::clone(&caller.data().state);
    let hosts = caller.data().hosts;
    // A host call that is already running holds the state: compiled code cannot call the host from inside a host call.
    let Ok(mut held) = state.try_borrow_mut() else { return (HOST_FAULT, 0, 0) };
    hosts.run_typed(&mut Context(caller), &mut held, library, entry, args)
}

/// The import `ragwort.host_object(op, handle, exchange) -> answer`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
fn host_object(mut caller: Caller<'_, Data>, op: i32, handle: i64, exchange: i32) -> i64 {
    let Some(memory) = caller.data().runtime.as_ref().map(|runtime| runtime.memory) else { return -3 };
    let (memory, data) = memory.data_and_store_mut(&mut caller);
    // The objects are apart from the state, which a host call that reads a host table holds. A host object never asks the
    // runtime, so nothing else holds them; a question that finds them held is refused as a wrong type.
    let Ok(mut objects) = data.objects.try_borrow_mut() else { return -3 };
    ragwort_wasm_host_old::host_object(memory, &mut objects, op, handle, exchange)
}

/// The import `ragwort.host_code(op, a, b, exchange) -> status`. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
fn host_code(mut caller: Caller<'_, Data>, op: i32, a: i64, b: i64, exchange: i32) -> i32 {
    let state = Rc::clone(&caller.data().state);
    let links = caller.data().links.clone();
    let mut runtime = Context(caller.as_context_mut());
    ragwort_wasm_host_old::host_code::<Wasmtime>(&mut runtime, &state, &links, op as u32, a as u64, b as u64, exchange as u32)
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
fn memory_of(store: &impl AsContext<Data = Data>) -> Result<Memory, Trap> {
    Ok(store.as_context().data().runtime.as_ref().ok_or_else(not_instantiated)?.memory)
}

impl<C: AsContextMut<Data = Data>> Access for Context<C> {
    fn memory(&self) -> Result<&[u8], Trap> {
        Ok(memory_of(&self.0)?.data(&self.0))
    }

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

impl<C: AsContextMut<Data = Data>> HostAccess for Context<C> {
    /// Runs the callback on a state of its own. The host call that asks holds the store's state, so the callback's host calls
    /// could not borrow it: the state moves into a new cell that the store names until the callback ends, and back.
    fn call_procedure(&mut self, state: &mut HostState, procedure: u64, args: u64) -> Result<Called<u64>, Fault> {
        let (lent, running) = state.lend()?;
        let lent = Rc::new(RefCell::new(lent));
        let links = self.0.as_context().data().links.clone();
        let outer = std::mem::replace(&mut self.0.as_context_mut().data_mut().state, Rc::clone(&lent));
        let called = ragwort_wasm_host_old::call_procedure::<Wasmtime>(&mut Context(self.0.as_context_mut()), &lent, &links, procedure, args);
        self.0.as_context_mut().data_mut().state = outer;
        // Nothing holds the cell once the callback has ended; a cell still held leaves the stand-in, which refuses every use.
        let Ok(mut back) = lent.try_borrow_mut() else { return Err(Fault::Malformed) };
        let back = std::mem::replace(&mut *back, HostState::new());
        state.take_back(back, running);
        called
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
    /// Instantiates `module`, compiled code, with the runtime as `gc` and the host's imports.
    pub fn link(&mut self, module: &Module) -> Result<wasmtime::Instance, EngineError> {
        link(&mut self.store, &self.linker.borrow(), module)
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
    }

    /// Clears any tight epoch deadline on this instance so calls run until a new deadline is set.
    pub fn clear_epoch_deadline(&mut self) {
        self.store.set_epoch_deadline(UNLIMITED_EPOCH);
    }
}

/// Instantiates `module`, compiled code, in `store` with `linker`: the runtime as `gc` and the host's imports. A typed
/// host-call import that the host lacks, or has with another number of parameters, fails with [`EngineError::UnknownHost`];
/// any other refusal with [`EngineError::Module`].
fn link(mut store: impl AsContextMut<Data = Data>, linker: &Linker<Data>, module: &Module) -> Result<wasmtime::Instance, EngineError> {
    let entries = store.as_context().data().hosts.entries();
    for import in module.imports() {
        if import.module() != HOST_MODULE {
            continue;
        }
        let params = match import.ty() {
            ExternType::Func(func) => Some(func.params().len()),
            _ => None,
        };
        let mut known = false;
        for entry in &entries {
            if entry.name == import.name() && entry.typed_arity().map(|arity| arity as usize) == params && params.is_some() {
                known = true;
            }
        }
        if !known {
            return Err(EngineError::UnknownHost(import.name().to_string()));
        }
    }
    linker.instantiate(&mut store, module).map_err(|error| EngineError::Module(error.to_string()))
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

impl HostAccess for WasmtimeInstance {}
