//! What the host needs of a wasm engine: load the runtime, instantiate it with the host-call import, read and write its
//! memory, and call its exports. To run compiled code it also links modules to the runtime and calls their exports.

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use crate::dispatch::HostDispatch;
use crate::program::Links;
use crate::state::HostState;
use ragwort_embedding_host::Fault;
use ragwort_embedding_host::host::Called;

/// The module that compiled code and the support module import the runtime's exports and memory from. See
/// `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
pub const RUNTIME_MODULE: &str = "gc";

/// The module that compiled code and the support module import the shared funcref table and their own table base from.
pub const TABLE_MODULE: &str = "env";

/// A wasm engine that runs the runtime module (`ragwort_wasm_gc.wasm`).
pub trait Engine: Sized + 'static {
    type Module;
    type Instance: Access;
    /// An instance of compiled code or of the support module, linked to an instance of the runtime.
    type Code;
    /// An instance of the runtime as compiled code is linked and called through: from the host, by [`Engine::cx`], or from
    /// inside an export of the runtime, in the import `ragwort.host_code`.
    type Cx<'a>: Access;

    /// Returns `instance` as compiled code is linked and called through.
    fn cx(instance: &mut Self::Instance) -> Self::Cx<'_>;

    /// Compiles a module.
    fn load(&self, bytes: &[u8]) -> Result<Self::Module, EngineError>;

    /// Compiles the runtime module `runtime` ahead of time, and returns bytes that [`Engine::load_precompiled_runtime`] loads
    /// in place of compiling it again. The caller keeps them where it likes: the engine has no cache of its own.
    ///
    /// An engine that compiles nothing ahead of time refuses.
    #[cfg(feature = "precompile")]
    fn precompile_runtime(&self, runtime: &[u8]) -> Result<Vec<u8>, EngineError> {
        let _ = runtime;
        Err(EngineError::Module("this engine compiles nothing ahead of time".to_string()))
    }

    /// Loads the runtime from the output of [`Engine::precompile_runtime`]. Refuses bytes that an engine of another version,
    /// target or configuration made.
    ///
    /// # Safety
    ///
    /// `bytes` must be the unchanged output of [`Engine::precompile_runtime`] of this engine type, of any version of it. They
    /// hold machine code that the process runs with no sandbox, and the engine checks little of it. Bytes read from a file
    /// are only as safe as the file: nobody untrusted may be able to write it.
    #[cfg(feature = "precompile")]
    #[allow(unsafe_code)]
    unsafe fn load_precompiled_runtime(&self, bytes: &[u8]) -> Result<Self::Module, EngineError> {
        let _ = bytes;
        Err(EngineError::Module("this engine compiles nothing ahead of time".to_string()))
    }

    /// Returns the machine code of every module that [`Engine::load_code`] has compiled for this engine and still keeps, such as
    /// the libraries that its runtimes loaded, for [`Engine::load_precompiled_code`]. It does not hold the runtime itself.
    #[cfg(feature = "precompile")]
    fn precompiled_code(&self) -> Result<Vec<u8>, EngineError> {
        Err(EngineError::Module("this engine compiles nothing ahead of time".to_string()))
    }

    /// Gives [`Engine::load_code`] the machine code in `bytes`, the output of [`Engine::precompiled_code`]. The engine uses the
    /// code of a module only for the same wasm bytes, so code of a module that has changed since is never run. Refuses all
    /// of it if an engine of another version, target or configuration made it.
    ///
    /// # Safety
    ///
    /// `bytes` must be the unchanged output of [`Engine::precompiled_code`], as for [`Engine::load_precompiled_runtime`].
    #[cfg(feature = "precompile")]
    #[allow(unsafe_code)]
    unsafe fn load_precompiled_code(&self, bytes: &[u8]) -> Result<(), EngineError> {
        let _ = bytes;
        Err(EngineError::Module("this engine compiles nothing ahead of time".to_string()))
    }

    /// Compiles a module from inside a call into the host, where the engine is reached through `runtime`.
    fn load_code(runtime: &mut Self::Cx<'_>, bytes: &[u8]) -> Result<Self::Module, EngineError>;

    /// Instantiates `module`, compiled code or the support module, against `runtime`: its exports as `gc`, the runtime's
    /// shared funcref table as `env.table`, and `base` as `env.table_base`. The table grows to hold `slots` slots from
    /// `base`. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15, and `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    fn link_code(runtime: &mut Self::Cx<'_>, module: &Self::Module, base: u32, slots: u32) -> Result<Self::Code, EngineError>;

    /// Calls export `name` of `code` with `args`, one per parameter, as [`Access::call`] passes them, and returns its result
    /// as [`Access::call`] does, or 0 if it has none.
    fn call_code(runtime: &mut Self::Cx<'_>, code: &Self::Code, name: &str, args: &[u64]) -> Result<u64, Trap>;

    /// Instantiates the runtime module. Modules linked to it later import `ragwort.host_call`, which runs [`HostDispatch::run`]
    /// with `hosts` and `state`, and `ragwort.host` / `<name>` for each host call that has a typed import
    /// ([`HostDispatch::entries`]), which runs [`HostDispatch::run_typed`]. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    ///
    /// The runtime imports `ragwort.host_object`, which runs [`host_object`](crate::host_object) with the objects of `state`
    /// ([`HostState::objects`]), and `ragwort.host_code`, which runs [`host_code`](crate::host_code) with `state` and `links`. See
    /// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10, and
    /// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
    fn instantiate(&self, runtime: &Self::Module, hosts: HostDispatch, state: Rc<RefCell<HostState>>, links: Links<Self>) -> Result<Self::Instance, EngineError>;
}

/// The memory and exports of an instance of the runtime. It is `dyn`, so a host call compiles once for every engine.
///
/// The host reads and writes most values in the runtime's memory directly, so an engine gives it a view of the whole memory.
/// A view is valid until the next export call, which may grow the memory.
pub trait Access {
    /// Returns the runtime's memory.
    fn memory(&self) -> Result<&[u8], Trap>;
    /// Returns the runtime's memory to change.
    fn memory_mut(&mut self) -> Result<&mut [u8], Trap>;

    /// Reads `bytes.len()` bytes of the runtime's memory at `address`.
    fn read(&self, address: u32, bytes: &mut [u8]) -> Result<(), Trap> {
        let start = address as usize;
        let source = self.memory()?.get(start..start + bytes.len()).ok_or_else(out_of_bounds)?;
        bytes.copy_from_slice(source);
        Ok(())
    }

    /// Writes `bytes` to the runtime's memory at `address`.
    fn write(&mut self, address: u32, bytes: &[u8]) -> Result<(), Trap> {
        let start = address as usize;
        let target = self.memory_mut()?.get_mut(start..start + bytes.len()).ok_or_else(out_of_bounds)?;
        target.copy_from_slice(bytes);
        Ok(())
    }

    /// Calls `export` with `args`, one per parameter as [`Export::params`] gives them. Writes its result to `results[0]`, if it
    /// has one. An `i32` is passed in the low 32 bits and returned sign-extended, and an `f64` as its bits.
    ///
    /// A trap may stop the runtime inside the export, so after one the engine refuses every later call with a trap.
    fn call(&mut self, export: Export, args: &[u64], results: &mut [u64]) -> Result<(), Trap>;

    /// Returns the message of the first trap of a call into the runtime or its compiled code, if one trapped. The engine
    /// records it however deep the call was, such as an export that a host call called.
    fn trapped(&self) -> Option<&str>;

    /// Calls `procedure` with the items of the list `args` from inside a host call that holds `state`, and returns how it
    /// ended. The values that the host holds stay below the run. An engine that cannot run compiled code from inside a host
    /// call fails with [`Fault::NotPending`]. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    fn call_procedure(&mut self, _state: &mut HostState, _procedure: u64, _args: u64) -> Result<Called<u64>, Fault> {
        Err(Fault::NotPending)
    }
}

impl<A: Access + ?Sized> Access for &mut A {
    fn memory(&self) -> Result<&[u8], Trap> {
        (**self).memory()
    }

    fn memory_mut(&mut self) -> Result<&mut [u8], Trap> {
        (**self).memory_mut()
    }

    fn call(&mut self, export: Export, args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        (**self).call(export, args, results)
    }

    fn trapped(&self) -> Option<&str> {
        (**self).trapped()
    }

    fn call_procedure(&mut self, state: &mut HostState, procedure: u64, args: u64) -> Result<Called<u64>, Fault> {
        (**self).call_procedure(state, procedure, args)
    }
}

/// The trap of an access past the end of the runtime's memory.
fn out_of_bounds() -> Trap {
    Trap::other("an access past the end of the runtime's memory")
}

/// A value type of the runtime's exports.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    I32,
    I64,
    F64,
}

/// Declares the exports that the host calls, one per line: `Variant = "name" (params) -> result;`.
macro_rules! exports {
    ($($variant:ident = $name:literal ($($param:ident),*) $(-> $result:ident)?;)*) => {
        /// An export of the runtime that the host calls. `docs/wasm-abi/exports.md` documents each one.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Export {
            $($variant),*
        }

        impl Export {
            pub const ALL: &'static [Export] = &[$(Export::$variant),*];

            pub const fn name(self) -> &'static str {
                match self {
                    $(Export::$variant => $name),*
                }
            }

            pub const fn params(self) -> &'static [Ty] {
                match self {
                    $(Export::$variant => &[$(Ty::$param),*]),*
                }
            }

            pub const fn result(self) -> Option<Ty> {
                match self {
                    $(Export::$variant => exports!(@result $($result)?)),*
                }
            }
        }
    };
    (@result) => {
        None
    };
    (@result $result:ident) => {
        Some(Ty::$result)
    };
}

exports! {
    Init = "gc_init" (I32, I32) -> I32;
    SupportModule = "gc_support_module" () -> I32;
    SupportModuleLen = "gc_support_module_len" () -> I32;
    BeginStep = "gc_begin_step" () -> I32;
    EndStep = "gc_end_step" () -> I32;
    Collect = "gc_collect" () -> I32;
    LastErrorAddr = "gc_last_error_addr" () -> I32;
    LayoutStamp = "gc_layout_stamp" () -> I64;
    SetWork = "gc_set_work" (I64) -> I32;
    WorkAddr = "gc_work_addr" () -> I32;
    RootWindow = "gc_root_window" () -> I32;
    GrowRoots = "gc_grow_roots" (I32) -> I32;
    CollectInStep = "gc_collect_in_step" () -> I32;
    StackWindow = "gc_stack_window" () -> I32;
    StackGrow = "gc_stack_grow" (I32) -> I32;
    HeapBase = "gc_heap_base" () -> I32;
    ScratchReserve = "gc_scratch_reserve" (I32) -> I32;
    StringFromScratch = "gc_string_from_scratch" (I32) -> I64;
    StringToScratch = "gc_string_to_scratch" (I64) -> I32;
    Cons = "gc_cons" (I64, I64) -> I64;
    Car = "gc_car" (I64) -> I64;
    Cdr = "gc_cdr" (I64) -> I64;
    MakeVector = "gc_make_vector" (I32, I64) -> I64;
    VectorLen = "gc_vector_len" (I64) -> I32;
    VectorRef = "gc_vector_ref" (I64, I32) -> I64;
    VectorSet = "gc_vector_set" (I64, I32, I64) -> I32;
    Flonum = "gc_flonum" (F64) -> I64;
    AsFlonum = "gc_as_flonum" (I64) -> F64;
    NumFromI64 = "gc_num_from_i64" (I64) -> I64;
    MakeExternal = "gc_make_external" (I32, I64) -> I64;
    ExternalKind = "gc_external_kind" (I64) -> I32;
    ExternalHandle = "gc_external_handle" (I64) -> I64;
    DeadHandle = "gc_dead_handle" () -> I64;
    MakeHostTable = "gc_make_host_table" (I64, I64, I32, I32, I32) -> I64;
    MakeHostVector = "gc_make_host_vector" (I64, I32, I32, I32, I32) -> I64;
    MakeHostString = "gc_make_host_string" (I64, I32, I32) -> I64;
    StringHostText = "gc_string_host_text" (I64) -> I64;
    HostTextAddr = "gc_host_text_addr" () -> I32;
    MakeCoroutine = "gc_make_coroutine" (I64, I32) -> I64;
    CoroutineCurrent = "gc_coroutine_current" () -> I64;
    MakeTable = "gc_make_table" () -> I64;
    TableLen = "gc_table_len" (I64) -> I32;
    TableGet = "gc_table_get" (I64, I64) -> I64;
    TableGetHinted = "gc_table_get_hinted" (I64, I64, I32) -> I64;
    HintCells = "gc_hint_cells" (I32) -> I32;
    HintEpochAddr = "gc_hint_epoch_addr" () -> I32;
    TableHas = "gc_table_has" (I64, I64) -> I32;
    TableSet = "gc_table_set" (I64, I64, I64) -> I32;
    TableDelete = "gc_table_delete" (I64, I64) -> I32;
    TableKeys = "gc_table_keys" (I64) -> I64;
    MakeShape = "gc_make_shape" (I64) -> I64;
    MakeShapedTable = "gc_make_shaped_table" (I64, I64) -> I64;
    InternFromScratch = "gc_intern_from_scratch" (I32) -> I64;
    SymbolToScratch = "gc_symbol_to_scratch" (I64) -> I32;
    StringLen = "gc_string_len" (I64) -> I32;
    StringByteLen = "gc_string_byte_len" (I64) -> I32;
    MakeClosure = "gc_make_closure" (I32, I32, I32) -> I64;
    SetPause = "gc_set_pause" (I64) -> I32;
    UnwindRun = "gc_unwind_run" () -> I32;
    MakeErrorObject = "gc_make_error_object" (I32, I64, I64, I64) -> I64;
    ErrorKind = "gc_error_kind" (I64) -> I32;
    ErrorMessage = "gc_error_message" (I64) -> I64;
    ErrorIrritants = "gc_error_irritants" (I64) -> I64;
    Call = "gc_call" (I64, I64) -> I64;
    LoadModule = "gc_load_module" (I64, I64, I64, I64) -> I64;
    SetHosts = "gc_set_hosts" (I64) -> I32;
    HostClash = "gc_host_clash" () -> I32;
    CompilerOptionsAddr = "gc_compiler_options_addr" () -> I32;
    ModuleGet = "gc_module_get" (I64, I64) -> I64;
    Print = "gc_print" (I64, I32, I32) -> I64;
    RenderError = "gc_render_error" (I64, I32) -> I64;
    Program = "gc_program" (I64, I64) -> I64;
    ProgramCode = "gc_program_code" (I64) -> I32;
    ProgramLinked = "gc_program_linked" (I64, I32) -> I32;
}

/// An engine could not load or instantiate a module.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EngineError {
    /// The engine refused the module. The text is the engine's.
    Module(String),
    /// The runtime module lacks this export.
    Missing(&'static str),
    /// The runtime's layout stamp differs from this build's: the asset was built from other sources. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section
    /// 4.6.
    Stamp { runtime: u64, host: u64 },
    /// Compiled code imports a host call that the host does not have, or has with another arity. The text is its name.
    UnknownHost(String),
    /// Compiled code was built against another layout: its `init` refused the runtime's stamp. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    CodeStamp,
    /// The runtime failed to start, with this status code.
    Start(i32),
    /// The runtime refused the host call of this name, which a standard primitive or an earlier host call has.
    HostName(&'static str),
    /// The engine trapped.
    Trap(Trap),
}

impl fmt::Display for EngineError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Module(message) => write!(formatter, "module refused: {message}"),
            Self::Missing(name) => write!(formatter, "the runtime does not export {name}"),
            Self::Stamp { runtime, host } => {
                write!(formatter, "the runtime's layout stamp {runtime:#x} is not this host's {host:#x}: build both from one source")
            }
            Self::UnknownHost(name) => write!(formatter, "the host has no host call {name} with a typed import"),
            Self::CodeStamp => write!(formatter, "compiled code was built against another layout of the runtime"),
            Self::Start(status) => write!(formatter, "the runtime did not start: status {status}"),
            Self::HostName(name) => write!(formatter, "host call {name} has the name of a standard primitive or another host call"),
            Self::Trap(trap) => write!(formatter, "{trap}"),
        }
    }
}

impl From<Trap> for EngineError {
    fn from(trap: Trap) -> Self {
        Self::Trap(trap)
    }
}

/// Why a call into the engine trapped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TrapKind {
    /// The engine's fuel allowance ran out.
    OutOfFuel,
    /// The engine's epoch deadline expired.
    Interrupted,
    /// Any other trap or failed call.
    Other,
}

/// A trap or failed call in the engine. The text is the engine's.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Trap {
    pub kind: TrapKind,
    pub message: String,
}

impl Trap {
    pub fn other(message: impl Into<String>) -> Self {
        Self { kind: TrapKind::Other, message: message.into() }
    }

    pub fn out_of_fuel(message: impl Into<String>) -> Self {
        Self { kind: TrapKind::OutOfFuel, message: message.into() }
    }

    pub fn interrupted(message: impl Into<String>) -> Self {
        Self { kind: TrapKind::Interrupted, message: message.into() }
    }
}

impl fmt::Display for Trap {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "trap: {}", self.message)
    }
}
