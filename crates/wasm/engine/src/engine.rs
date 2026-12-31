//! What the host needs of a wasm engine: load the runtime, read and write its memory, and call its exports. To run compiled
//! code it also links modules to the runtime and calls their exports.

use std::fmt;
use std::ops::Range;
use std::rc::Rc;

use crate::imports::HostCallbacks;

#[cfg(test)]
#[path = "tests/engine.rs"]
mod tests;

/// The module that compiled code and the support module import the runtime's exports and memory from. See
/// `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
pub const RUNTIME_MODULE: &str = "gc";

/// The export of the runtime that is its function table. The runtime calls compiled code through it, so the support module and compiled code go
/// into it. The name is the one that Rust's linker gives.
pub const RUNTIME_TABLE: &str = "__indirect_function_table";

/// The module that compiled code and the support module import that table and their own table base from.
pub const TABLE_MODULE: &str = "env";

/// A wasm engine that runs the runtime module (`ragwort_wasm_gc.wasm`).
pub trait Engine: Sized + 'static {
    type Module;
    type Instance: Access;
    /// An instance of compiled code or of the support module, linked to an instance of the runtime.
    type Code;
    /// An instance of the runtime as compiled code is linked and called through: from the host, by [`Engine::cx`], or from
    /// inside an export of the runtime, in the import `ragwort.host_link`.
    type Cx<'a>: Access;

    /// Returns `instance` as compiled code is linked and called through.
    fn cx(instance: &mut Self::Instance) -> Self::Cx<'_>;

    /// Defines the import `ragwort.host` / `name` of `arity` parameters, [`MAX_FLAT_HOST`](crate::MAX_FLAT_HOST) or fewer, for the modules
    /// that are linked to `instance` later. It calls [`HostCallbacks::host_import`] with `number`. A module that imports another name, or
    /// one with another number of parameters, does not link.
    fn define(instance: &mut Self::Instance, name: &str, arity: u32, number: u32) -> Result<(), EngineError>;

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

    /// Instantiates the runtime module with the host's `callbacks`. Modules that are linked to it later get the same ones.
    fn instantiate(&self, runtime: &Self::Module, callbacks: Rc<dyn HostCallbacks<Self>>) -> Result<Self::Instance, EngineError>;

    /// Makes another instance of the runtime with the same callbacks and a copy of the memory of `instance`, in which no code may be running.
    /// The function table of the copy has as many slots as that of `instance`, but only the runtime's own functions are in it, and the copy has no host
    /// imports. So the caller calls [`Engine::define`] and links its modules again. The copy keeps `modules`, the ones that are linked to it again, as `instance` does.
    ///
    /// `unused` are the parts of the memory that nothing has written since `instance` was made, in ascending order. The engine does not read
    /// them, because reading memory that was never used can already take real memory.
    ///
    /// The copy has the limits of `instance` too, such as the fuel that is left. A time limit may start anew.
    ///
    /// An engine that never frees the code of a linked module while the instance lives can let go of the rest in this way. Fails
    /// after a trap, since the memory may be broken.
    fn copy(instance: &Self::Instance, modules: &[&Self::Module], unused: &[Range<u32>]) -> Result<Self::Instance, EngineError>;

    /// Returns how many bytes of machine code `module` has.
    fn code_size(module: &Self::Module) -> usize;

    /// Compiles a module from inside a call into the host, where the engine is reached through `runtime`.
    fn load_code(runtime: &mut Self::Cx<'_>, bytes: &[u8]) -> Result<Self::Module, EngineError>;

    /// Compiles the module `bytes` ahead of its [`Engine::load_code`], which then finds it done. Clones of an engine share what is compiled, so another thread can
    /// do this while a runtime goes on. The engine may let go of a module that no instance uses, and then the load compiles it again.
    ///
    /// An engine that keeps no compiled modules only checks `bytes`.
    fn prepare_code(&self, bytes: &[u8]) -> Result<(), EngineError> {
        self.load(bytes).map(|_| ())
    }

    /// Returns how many slots the function table of `runtime` has now. The runtime grows the table for functions of its own too, so new code goes
    /// above this size or into slots that dead code had.
    fn table_size(runtime: &Self::Cx<'_>) -> Result<u32, EngineError>;

    /// Instantiates `module`, compiled code or the support module, against `runtime`: its exports as `gc`, the runtime's
    /// function table as `env.table`, and `base` as `env.table_base`. The table grows to hold `slots` slots from
    /// `base`. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15, and `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    fn link_code(runtime: &mut Self::Cx<'_>, module: &Self::Module, base: u32, slots: u32) -> Result<Self::Code, EngineError>;

    /// Calls export `name` of `code` with `args`, one per parameter, as [`Access::call`] passes them, and returns its result
    /// as [`Access::call`] does, or 0 if it has none.
    fn call_code(runtime: &mut Self::Cx<'_>, code: &Self::Code, name: &str, args: &[u64]) -> Result<u64, Trap>;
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
    Init = "gch_init" (I32, I32, I64) -> I32;
    Collect = "gch_collect" () -> I32;
    LastErrorAddr = "gc_last_error_addr" () -> I32;
    LayoutStamp = "gc_layout_stamp" () -> I64;
    SetWork = "gch_set_work" (I64) -> I32;
    WorkAddr = "gc_work_addr" () -> I32;
    RootWindow = "gc_root_window" () -> I32;
    GrowRoots = "gch_grow_roots" (I32) -> I32;
    MaybeCollect = "gch_maybe_collect" () -> I32;
    StackWindow = "gc_stack_window" () -> I32;
    AllocWindow = "gc_alloc_window" () -> I32;
    MarkingAddr = "gc_marking_addr" () -> I32;
    RecordsBase = "gc_records_base" () -> I32;
    StackGrow = "gc_stack_grow" (I32) -> I32;
    HeapBase = "gc_heap_base" () -> I32;
    UnusedMemory = "gch_unused_memory" () -> I32;
    FillTable = "gch_fill_table" () -> I32;
    ScratchReserve = "gch_scratch_reserve" (I32) -> I32;
    ScratchWindow = "gch_scratch_window" () -> I32;
    StringFromScratch = "gch_string_from_scratch" (I32) -> I64;
    StringsFromScratch = "gch_strings_from_scratch" (I32, I32) -> I32;
    StringToScratch = "gch_string_to_scratch" (I64) -> I32;
    Cons = "gc_cons" (I64, I64) -> I64;
    MakeBox = "gc_make_box" (I64) -> I64;
    Vector = "gch_vector" (I32) -> I64;
    VectorSet = "gch_vector_set" (I64, I32, I64) -> I32;
    Flonum = "gc_flonum" (F64) -> I64;
    NumFromI64 = "gch_num_from_i64" (I64) -> I64;
    MakeExternal = "gch_make_external" (I32, I32) -> I64;
    Charge = "gch_charge" (I64, I32) -> I32;
    ExternalMarks = "gch_external_marks" () -> I32;
    GrowExternalMarks = "gch_grow_external_marks" (I32) -> I32;
    MakeCoroutine = "gc_make_coroutine" (I64, I32) -> I64;
    MainCoroutine = "gch_main_coroutine" () -> I64;
    MakeTable = "gch_make_table" () -> I64;
    TableLen = "gch_table_len" (I64) -> I32;
    TableGet = "gch_table_get" (I64, I64) -> I64;
    TableGetHinted = "gc_table_get_hinted" (I64, I64, I32) -> I64;
    TableSetHinted = "gc_table_set_hinted" (I32) -> I64;
    HintCells = "gc_hint_cells" (I32) -> I32;
    HintEpochAddr = "gc_hint_epoch_addr" () -> I32;
    TableHas = "gch_table_has" (I64, I64) -> I32;
    TableSet = "gch_table_set" (I64, I64, I64) -> I32;
    TableDelete = "gch_table_delete" (I64, I64) -> I32;
    TableKeys = "gch_table_keys" (I64) -> I64;
    TableFreeze = "gch_table_freeze" (I64) -> I32;
    ShapeFromScratch = "gch_shape_from_scratch" (I32, I32) -> I64;
    ShapedTable = "gch_shaped_table" (I64, I32) -> I64;
    ShapeFreezeKeys = "gch_shape_freeze_keys" (I64, I64) -> I64;
    TableType = "gch_table_type" (I32, I32, I64, I64) -> I64;
    EnumType = "gch_enum_type" (I64, I64) -> I64;
    VariantType = "gch_variant_type" (I64, I32, I32) -> I64;
    InternFromScratch = "gch_intern_from_scratch" (I32) -> I64;
    SymbolToScratch = "gch_symbol_to_scratch" (I64) -> I32;
    StringLen = "gch_string_len" (I64) -> I32;
    StringByteLen = "gch_string_byte_len" (I64) -> I32;
    HostFault = "gch_host_fault" (I32, I32) -> I64;
    MakeErrorObject = "gch_make_error_object" (I32, I64, I64, I64) -> I64;
    ErrorKind = "gch_error_kind" (I64) -> I32;
    ErrorMessage = "gch_error_message" (I64) -> I64;
    ErrorIrritants = "gc_error_irritants" (I64) -> I64;
    RunInCoroutine = "gch_run_in_coroutine" (I64, I32) -> I32;
    ResumeCoroutine = "gch_resume_coroutine" (I64, I32) -> I32;
    ResumeCoroutineError = "gch_resume_coroutine_error" (I64, I64) -> I32;
    RunClose = "gch_run_close" (I64, I64) -> I32;
    LoadModule = "gch_load_module" (I64, I64, I64, I64) -> I64;
    ExpandModule = "gch_expand_module" (I64, I64, I64, I64) -> I64;
    TypeModule = "gch_type_module" (I64, I32, I32) -> I64;
    HotCode = "gch_hot_code" () -> I64;
    InstallCode = "gch_install_code" (I64) -> I32;
    SetHosts = "gch_set_hosts" (I64) -> I32;
    HostClash = "gch_host_clash" () -> I32;
    CompilerOptionsAddr = "gch_compiler_options_addr" () -> I32;
    ModuleGet = "gch_module_get" (I64, I64) -> I64;
    Print = "gch_print" (I64, I32) -> I64;
    RenderError = "gch_render_error" (I64, I64, I32) -> I64;
    Traceback = "gch_traceback" (I64, I64) -> I64;
    Program = "gch_program" (I64, I64) -> I64;
    ProgramCode = "gch_program_code" (I64) -> I32;
    ProgramLinked = "gch_program_linked" (I64, I32) -> I32;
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
    /// The instance has as many modules of compiled code as the engine allows, including those that nothing can run any more.
    TooManyModules,
    /// The runtime failed to start, with this status code.
    Start(i32),
    /// The runtime refused the host call of this name, which an earlier host call has.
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
            Self::TooManyModules => write!(formatter, "too many linked modules"),
            Self::Start(status) => write!(formatter, "the runtime did not start: status {status}"),
            Self::HostName(name) => write!(formatter, "host call {name} has the name of another host call"),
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
