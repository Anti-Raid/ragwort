//! The runtime: an instance of the wasm runtime with its own arena, and the bundle that a process shares between runtimes.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use ragwort_embedding_host::host::{HostCx, HostDef};
use ragwort_embedding_host::{CancelToken, Fault};
use ragwort_embedding_modules::bundle::PrebuiltModule;
use ragwort_wasm_host_old::layout::{VALUE_NIL, VALUE_NONE, VALUE_NULL, VALUE_VOID};
use ragwort_wasm_host_old::{Engine, EngineError, HostDispatch, CompilerOptions, Loaded, MAX_NESTED, WasmCx, WasmHandle, WasmHostLib, WasmRuntime, WasmValue};
use ragwort_wasm_wasmtime::{EngineOptions, Wasmtime};

use crate::module::{Module, ModuleBuilder};
use crate::{Error, Shown, Value};

/// The runtime asset that [`Bundle`] compiles (`ragwort_wasm_gc.wasm`).
pub static RUNTIME: &[u8] = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm"));

/// The fuel that loading the bundle's modules into a new runtime may use. The modules are the embedder's, not untrusted code.
const BUNDLE_FUEL: u64 = 1 << 40;

/// The arena of the instance that [`Hosts::check`] makes to try the declarations.
const PROBE_HEAP: u32 = 8 << 20;

/// The number of the next runtime. A module knows its runtime by it.
static RUNTIMES: AtomicU64 = AtomicU64::new(0);

/// The limits of a [`Ragwort`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most memory the arena may use, in bytes. It must fit the runtime's region: 64 MB, unless the asset was built with
    /// another `RAGWORT_REGION_MB`.
    pub heap: usize,
    /// The fuel of one run. The run fails with [`Error::OutOfFuel`] when it is used up.
    pub fuel: u64,
    /// The fuel of one compile of a module: reading, macro expansion and the compiler's passes. A module's compile and its top
    /// level share one allowance: `fuel` plus `compile_fuel`.
    pub compile_fuel: u64,
    /// How deep host calls may call back into the runtime, one inside another. A deeper callback fails with an `out-of-range`
    /// error that the script can catch. The runtime allows at most [`Limits::DEPTH`], and a larger value counts as that.
    pub depth: usize,
}

impl Limits {
    /// The deepest nesting of callbacks that the runtime allows. Each level holds native frames of the host and the engine.
    pub const DEPTH: usize = MAX_NESTED as usize;
}

/// The host libraries of a runtime: what host calls run from, and the declarations that its modules compile against, in the
/// same order. [`hosts!`](crate::hosts) makes one from the library types.
#[derive(Clone, Copy, Debug)]
pub struct Hosts {
    pub wasm: &'static [WasmHostLib],
    pub defs: &'static [&'static [HostDef]],
}

impl Hosts {
    /// No host calls.
    pub const NONE: Hosts = Hosts { wasm: &[], defs: &[] };

    /// Checks that the declarations are those of the libraries, and that no host call hides a standard primitive or another call.
    pub(crate) fn check(self, engine: &Wasmtime, runtime: &<Wasmtime as Engine>::Module) -> Result<(), Error> {
        let mut same = self.wasm.len() == self.defs.len();
        for (library, defs) in self.wasm.iter().zip(self.defs) {
            if library.defs != *defs {
                same = false;
            }
        }
        if !same {
            return Err(Error::Hosts("the declarations are not those of the host libraries".to_string()));
        }
        let mut seen = std::collections::HashSet::new();
        for defs in self.defs {
            for def in defs.iter() {
                if !seen.insert(def.name) {
                    return Err(Error::Hosts(format!("host call `{}` has the name of another host call", def.name)));
                }
            }
        }
        if self.defs.is_empty() {
            return Ok(());
        }
        // Only the runtime knows the names of the standard primitives. An instance refuses declarations that take one.
        match WasmRuntime::with_module(engine, runtime, PROBE_HEAP, HostDispatch { libs: self.wasm }) {
            Ok(_) => Ok(()),
            Err(EngineError::HostName(name)) => Err(Error::Hosts(format!("host call `{name}` has the name of a standard primitive"))),
            Err(error) => Err(Error::of_engine(error)),
        }
    }
}

/// What a process shares between its runtimes: the engine, the compiled runtime, the host calls and the prebuilt modules,
/// in an order in which each loads after those it requires.
pub struct Bundle {
    engine: Wasmtime,
    runtime: <Wasmtime as Engine>::Module,
    modules: Vec<&'static PrebuiltModule>,
    hosts: Hosts,
    compiler_options: CompilerOptions,
}

impl Bundle {
    /// Compiles the runtime with `options` and collects `modules` and the prebuilt modules they require. Their code calls no
    /// host calls.
    ///
    /// Compiling the runtime takes a second or more. A process builds one bundle and shares it, with `Rc`, between its runtimes.
    pub fn build(modules: &[&'static PrebuiltModule], options: EngineOptions) -> Result<Self, Error> {
        Self::build_with_hosts(modules, options, Hosts::NONE)
    }

    /// Like [`Bundle::build`], for runtimes whose code calls the host calls of `hosts` by name with `rg/intr`.
    ///
    /// Fails with [`Error::Hosts`] if a host call has the name of a standard primitive or of an earlier host call, or if the
    /// declarations of `hosts` are not those of its libraries. See [`hosts!`](crate::hosts).
    pub fn build_with_hosts(modules: &[&'static PrebuiltModule], options: EngineOptions, hosts: Hosts) -> Result<Self, Error> {
        Self::build_runtime(RUNTIME, modules, options, hosts)
    }

    /// Like [`Bundle::build_with_hosts`], with the runtime asset `runtime`, such as a test build of it.
    pub(crate) fn build_runtime(runtime: &[u8], modules: &[&'static PrebuiltModule], options: EngineOptions, hosts: Hosts) -> Result<Self, Error> {
        let engine = Wasmtime::with_options(options).map_err(Error::of_engine)?;
        let runtime = engine.load(runtime).map_err(Error::of_engine)?;
        Self::with_runtime(engine, runtime, modules, hosts)
    }

    /// Returns the machine code of the runtime and of the modules that this bundle's runtimes have loaded so far, for
    /// [`Bundle::build_precompiled`]. Start one [`Ragwort`] first, so that the bundle's own modules are among them.
    ///
    /// An embedder can save it once, such as when it is installed, and keep it where it likes: ragwort has no cache of its own.
    /// It fits this version of wasmtime, this kind of machine and the options of the bundle. Keep it under a name that changes
    /// with the build of the program, since the runtime of another build of ragwort may load.
    ///
    /// Modules that untrusted code loaded are among them too, so save it before running any.
    #[cfg(feature = "precompile")]
    pub fn precompiled(&self) -> Result<Vec<u8>, Error> {
        let runtime = self.runtime.serialize().map_err(|error| Error::of_engine(EngineError::Module(error.to_string())))?;
        let code = self.engine.precompiled_code().map_err(Error::of_engine)?;
        let mut bytes = PRECOMPILED_MARK.to_vec();
        bytes.extend_from_slice(&(runtime.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&runtime);
        bytes.extend_from_slice(&code);
        Ok(bytes)
    }

    /// Like [`Bundle::build_with_hosts`], with the machine code from `precompiled`, the output of [`Bundle::precompiled`], in
    /// place of compiling it. A module that has changed since is compiled as usual.
    ///
    /// The bytes are copied and not needed afterwards. A program can map the file into memory in place of reading it, so that no
    /// buffer of its size stays in the process.
    ///
    /// Fails if `precompiled` is from another version of wasmtime, another kind of machine or `options` that give other code.
    /// The caller then builds the bundle as usual and saves it again:
    ///
    /// ```
    /// use std::rc::Rc;
    /// use ragwort::{Bundle, EngineOptions, Hosts, Limits, ModuleBuilder, Ragwort, SCHEME, Shown, Value};
    ///
    /// let options = EngineOptions::DEFAULT;
    /// let limits = Limits { heap: 16 << 20, fuel: 1_000_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
    ///
    /// // Once: a program would write `kept` to a file that only it can write.
    /// let bundle = Rc::new(Bundle::build(&[&SCHEME], options).unwrap());
    /// Ragwort::new(Rc::clone(&bundle), limits).unwrap();
    /// let kept = bundle.precompiled().unwrap();
    ///
    /// // At each later start.
    /// // SAFETY: `kept` is the unchanged output of `precompiled`.
    /// let bundle = unsafe { Bundle::build_precompiled(&kept, &[&SCHEME], options, Hosts::NONE) }.unwrap();
    /// let ragwort = Ragwort::new(Rc::new(bundle), limits).unwrap();
    /// let (_, value) = ModuleBuilder::new("main").file("main.rg", "(require scheme) (+ 40 2)").run(&ragwort).unwrap();
    /// assert_eq!(value, Shown::Value(Value::Integer(42)));
    /// ```
    ///
    /// # Safety
    ///
    /// `precompiled` must be the unchanged output of [`Bundle::precompiled`]. It holds machine code that the process runs with no
    /// sandbox, and wasmtime checks little of it. Bytes read from a file are only as safe as the file: nobody untrusted may be
    /// able to write it. Write it under another name and rename it, so that a crash leaves no half-written file. If the file
    /// comes from another machine, such as a build server, check a signature of it first: ragwort checks none.
    #[cfg(feature = "precompile")]
    #[allow(unsafe_code)]
    pub unsafe fn build_precompiled(
        precompiled: &[u8],
        modules: &[&'static PrebuiltModule],
        options: EngineOptions,
        hosts: Hosts,
    ) -> Result<Self, Error> {
        let mut parts = None;
        if let Some(marked) = precompiled.strip_prefix(PRECOMPILED_MARK)
            && let Some((length, rest)) = marked.split_first_chunk::<8>()
            && let Ok(length) = usize::try_from(u64::from_le_bytes(*length))
        {
            parts = rest.split_at_checked(length);
        }
        let Some((runtime, code)) = parts else {
            return Err(Error::of_engine(EngineError::Module("these bytes hold no precompiled bundle of this version of ragwort".to_string())));
        };
        let engine = Wasmtime::with_options(options).map_err(Error::of_engine)?;
        // SAFETY: the caller vouches for the bytes, and both parts are as `precompiled` wrote them.
        let runtime = unsafe {
            engine.load_precompiled_code(code).map_err(Error::of_engine)?;
            engine.load_precompiled_runtime(runtime).map_err(Error::of_engine)?
        };
        Self::with_runtime(engine, runtime, modules, hosts)
    }

    /// Makes the bundle of the compiled runtime `runtime`.
    pub(crate) fn with_runtime(engine: Wasmtime, runtime: <Wasmtime as Engine>::Module, modules: &[&'static PrebuiltModule], hosts: Hosts) -> Result<Self, Error> {
        hosts.check(&engine, &runtime)?;
        let mut ordered = Vec::new();
        for module in modules {
            Self::visit(module, &mut ordered);
        }
        Ok(Self { engine, runtime, modules: ordered, hosts, compiler_options: CompilerOptions::DEFAULT })
    }

    /// Sets the options with which the modules that [`ModuleBuilder::run`] loads compile, unless a module sets its own with
    /// [`ModuleBuilder::compiler_options`]. The default is [`CompilerOptions::DEFAULT`]. The bundle's prebuilt modules always
    /// compile with the default.
    ///
    /// Every set of options gives code that runs the same; they trade compile time for speed. For large scripts,
    /// [`CompilerOptions::own_inline_limit`] bounds the compile time that inlining calls of a module's own procedures takes:
    /// `Some(0)` turns it off.
    ///
    /// ```
    /// use ragwort::{Bundle, CompilerOptions, EngineOptions, SCHEME};
    ///
    /// let options = CompilerOptions { own_inline_limit: Some(20_000), ..CompilerOptions::DEFAULT };
    /// let bundle = Bundle::build(&[&SCHEME], EngineOptions::DEFAULT).unwrap().with_compiler_options(options);
    /// ```
    pub fn with_compiler_options(mut self, options: CompilerOptions) -> Self {
        self.compiler_options = options;
        self
    }

    /// Adds `module` to `ordered` after the modules it requires and sees implicitly, once.
    fn visit(module: &'static PrebuiltModule, ordered: &mut Vec<&'static PrebuiltModule>) {
        for seen in ordered.iter() {
            if seen.name == module.name {
                return;
            }
        }
        for required in module.implicit {
            Self::visit(required, ordered);
        }
        for required in module.requires {
            Self::visit(required, ordered);
        }
        ordered.push(module);
    }
}

/// The start of the output of [`Bundle::precompiled`]. After it come the length of the runtime's machine code as a little-endian
/// `u64`, that code, and the output of [`Engine::precompiled_code`]. The number at its end changes with this form.
#[cfg(feature = "precompile")]
const PRECOMPILED_MARK: &[u8; 8] = b"rgwpack1";

/// A runtime: one arena with the bundle's modules loaded, and the modules that its code loaded since.
///
/// It is a reference-counted handle. A clone refers to the same runtime.
#[derive(Clone)]
pub struct Ragwort {
    raw: Rc<RawRagwort>,
}

/// The state behind a [`Ragwort`]. A [`Module`] refers to it weakly.
pub(crate) struct RawRagwort {
    /// The number that tells this runtime's modules from those of others.
    pub(crate) id: u64,
    runtime: RefCell<WasmRuntime<Wasmtime>>,
    /// The bundle's modules, by name, that every module can require.
    libraries: WasmHandle,
    /// The modules of the bundle, as they loaded.
    loaded: Vec<(&'static str, WasmHandle)>,
    limits: Limits,
    token: RefCell<CancelToken>,
    /// Set when a call panicked part way, which can leave the runtime's state half changed. Every later call fails.
    poisoned: Cell<bool>,
    bundle: Rc<Bundle>,
}

/// Poisons the runtime if a call panics while it holds the runtime.
struct PanicGuard<'a>(&'a Cell<bool>);

impl Drop for PanicGuard<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.set(true);
        }
    }
}

/// A module that a run may see without a `require`. See [`ModuleBuilder::implicit`].
pub(crate) enum Implicit {
    Prebuilt(String),
    Module(Module),
}

impl Ragwort {
    /// Starts a runtime of the bundle with the arena and fuel of `limits`, and loads the bundle's modules from source.
    pub fn new(bundle: impl Into<Rc<Bundle>>, limits: Limits) -> Result<Self, Error> {
        let bundle = bundle.into();
        let heap = u32::try_from(limits.heap).map_err(|_| Error::OutOfMemory)?;
        let dispatch = HostDispatch { libs: bundle.hosts.wasm };
        let mut runtime = WasmRuntime::with_module(&bundle.engine, &bundle.runtime, heap, dispatch).map_err(Error::of_engine)?;
        let depth = u8::try_from(limits.depth).unwrap_or(u8::MAX);
        runtime.set_max_nested(depth);
        let libraries = runtime.make_libraries().map_err(Error::of_fault)?;
        let loaded = Self::load_bundle(&mut runtime, &bundle.modules, &libraries)?;
        let raw = RawRagwort {
            id: RUNTIMES.fetch_add(1, Ordering::Relaxed),
            runtime: RefCell::new(runtime),
            libraries,
            loaded,
            limits,
            token: RefCell::new(CancelToken::new()),
            poisoned: Cell::new(false),
            bundle,
        };
        Ok(Self { raw: Rc::new(raw) })
    }

    /// Loads `modules` in order into `libraries`. A module whose `require` names a module that has not loaded yet goes to the
    /// back of the line, so a module may come before one that it requires by name only.
    fn load_bundle(runtime: &mut WasmRuntime<Wasmtime>, modules: &[&'static PrebuiltModule], libraries: &WasmHandle) -> Result<Vec<(&'static str, WasmHandle)>, Error> {
        let mut loaded: Vec<(&'static str, WasmHandle)> = Vec::with_capacity(modules.len());
        let mut pending: Vec<&'static PrebuiltModule> = modules.to_vec();
        let mut misses = 0;
        while !pending.is_empty() {
            let module = pending.remove(0);
            let mut implicit = Vec::with_capacity(module.implicit.len());
            for wanted in module.implicit {
                for (name, handle) in &loaded {
                    if *name == wanted.name {
                        implicit.push(handle);
                    }
                }
            }
            let mut files = Vec::with_capacity(module.files.len());
            for file in module.files {
                files.push((file.path, file.text));
            }
            match runtime.load_source(module.name, &files, libraries, &implicit, BUNDLE_FUEL).map_err(Error::of_fault)? {
                Loaded::Ran { module: handle, .. } => {
                    runtime.add_to_libraries(libraries, module.name, &handle).map_err(Error::of_fault)?;
                    loaded.push((module.name, handle));
                    misses = 0;
                }
                Loaded::Raised { message, .. } | Loaded::Failed { message, .. } => {
                    misses += 1;
                    if misses > pending.len() {
                        return Err(Error::Compile(message));
                    }
                    pending.push(module);
                }
            }
        }
        Ok(loaded)
    }

    pub(crate) fn from_raw(raw: Rc<RawRagwort>) -> Self {
        Self { raw }
    }

    pub(crate) fn raw(&self) -> &Rc<RawRagwort> {
        &self.raw
    }

    /// Returns the bundle that the runtime started from.
    pub fn bundle(&self) -> &Rc<Bundle> {
        &self.raw.bundle
    }

    /// Returns the token that cancels the runtime's runs. A clone shares its flag, and any thread can set it.
    ///
    /// A run checks the flag at each pause; compiled code pauses at least every slice of work. If the flag is set, the run
    /// ends with [`Error::Cancelled`]. Its `dynamic-wind` exits do not run. A call that starts while the flag is set fails with
    /// the same error and runs nothing, until [`CancelToken::reset`].
    pub fn cancel_token(&self) -> CancelToken {
        self.raw.token.borrow().clone()
    }

    /// Replaces the runtime's cancel token, such as with a new one for each run or one that several runtimes share.
    pub fn set_cancel_token(&self, token: CancelToken) {
        *self.raw.token.borrow_mut() = token;
    }

    /// Does nothing: a suspended coroutine keeps its stack segment until it is collected. The runtime does not compact idle
    /// coroutines yet.
    pub fn set_idle_coroutines(&self, _limit: Option<usize>) -> Result<(), Error> {
        self.raw.usable()
    }
}

impl RawRagwort {
    /// Fails with [`Error::Poisoned`] once the runtime cannot be used again.
    pub(crate) fn usable(&self) -> Result<(), Error> {
        if self.poisoned.get() {
            return Err(Error::Poisoned);
        }
        Ok(())
    }

    /// Loads the module that `builder` describes and runs its top level. Returns the module and the value of its last form.
    pub(crate) fn load(self: &Rc<Self>, builder: ModuleBuilder) -> Result<(Module, Shown), Error> {
        self.usable()?;
        // A run would stop at its first pause. The call fails here, so that the compile before the run is skipped too.
        let token = self.token.borrow().clone();
        if token.is_cancelled() {
            return Err(Error::Cancelled);
        }
        for module in builder.requires.iter() {
            module.check_runtime(self.id)?;
        }
        let mut runtime = self.runtime.try_borrow_mut().map_err(|_| Error::Busy)?;
        let _guard = PanicGuard(&self.poisoned);
        runtime.set_cancel_token(Some(token));
        // A run before this one may have used up the fuel, and building the table spends some.
        runtime.set_fuel(self.limits.fuel).map_err(Error::of_fault)?;
        let own_table = if builder.requires.is_empty() {
            None
        } else {
            let table = runtime.make_libraries().map_err(Error::of_fault)?;
            for (library, module) in &self.loaded {
                runtime.add_to_libraries(&table, library, module).map_err(Error::of_fault)?;
            }
            // A later module of a name replaces the entry of an earlier one.
            for module in &builder.requires {
                runtime.add_to_libraries(&table, module.name(), module.handle()).map_err(Error::of_fault)?;
            }
            Some(table)
        };
        let table = match &own_table {
            Some(table) => table,
            None => &self.libraries,
        };
        let mut implicit = Vec::with_capacity(builder.implicit.len());
        for entry in &builder.implicit {
            implicit.push(self.implicit_handle(entry)?);
        }
        let mut files = Vec::with_capacity(builder.files.len());
        for (path, text) in &builder.files {
            files.push((path.as_ref(), text.as_ref()));
        }
        let fuel = self.limits.fuel.saturating_add(self.limits.compile_fuel);
        let options = builder.compiler_options.unwrap_or(self.bundle.compiler_options);
        let loaded = runtime.load_source_with(&builder.name, &files, table, &implicit, fuel, &options).map_err(Error::of_fault)?;
        match loaded {
            Loaded::Ran { module, last, warnings } => {
                let shown = self.shown(&mut runtime, &last)?;
                Ok((Module::new(builder.name, module, warnings, self), shown))
            }
            Loaded::Raised { raised, message } => {
                let value = self.shown(&mut runtime, &raised)?;
                Err(Error::Raised { message, value })
            }
            Loaded::Failed { message, span } => Err(Error::Compile(builder.failure_message(message, span))),
        }
    }

    /// Returns the module of `entry`: a module of this runtime, or one of the bundle's by name.
    fn implicit_handle<'a>(&'a self, entry: &'a Implicit) -> Result<&'a WasmHandle, Error> {
        match entry {
            Implicit::Module(module) => {
                module.check_runtime(self.id)?;
                Ok(module.handle())
            }
            Implicit::Prebuilt(name) => {
                for (library, handle) in &self.loaded {
                    if library == name {
                        return Ok(handle);
                    }
                }
                Err(Error::UnknownModule(name.clone()))
            }
        }
    }

    /// Returns the value that `module` provides as `name`, or `None` if it provides no such value.
    pub(crate) fn module_get(&self, module: &WasmHandle, name: &str) -> Result<Option<Shown>, Error> {
        self.usable()?;
        let mut runtime = self.runtime.try_borrow_mut().map_err(|_| Error::Busy)?;
        let _guard = PanicGuard(&self.poisoned);
        runtime.set_fuel(self.limits.fuel).map_err(Error::of_fault)?;
        match runtime.module_get(module, name).map_err(Error::of_fault)? {
            Some(value) => Ok(Some(self.shown(&mut runtime, &value)?)),
            None => Ok(None),
        }
    }

    /// Returns `value` as an immediate, or as the text that `write` gives it. Printing spends fuel of its own, as the run may have
    /// used up its fuel.
    fn shown(&self, runtime: &mut WasmRuntime<Wasmtime>, value: &WasmHandle) -> Result<Shown, Error> {
        let immediate = runtime
            .step(|session| {
                session.with_cx(|cx| {
                    let value = cx.root_value(value)?;
                    Ok::<Option<Value>, Fault>(Self::immediate(cx, value))
                })
            })
            .map_err(Error::of_fault)?
            .map_err(Error::of_fault)?;
        if let Some(value) = immediate {
            return Ok(Shown::Value(value));
        }
        runtime.set_fuel(self.limits.fuel).map_err(Error::of_fault)?;
        let text = runtime.print(value, true).map_err(Error::of_fault)?;
        Ok(Shown::Written(text))
    }

    /// Returns `value` as a [`Value`] if it is an immediate, or a flonum or an integer that fits an `i64`.
    fn immediate<'gc>(cx: &mut WasmCx<'_, 'gc>, value: WasmValue<'gc>) -> Option<Value> {
        let bits = value.bits();
        if bits == VALUE_NULL {
            return Some(Value::Null);
        }
        if bits == VALUE_NIL {
            return Some(Value::Nil);
        }
        if bits == VALUE_NONE {
            return Some(Value::None);
        }
        if bits == VALUE_VOID {
            return Some(Value::Void);
        }
        if let Some(boolean) = cx.as_boolean(value) {
            return Some(Value::Boolean(boolean));
        }
        if let Some(character) = cx.as_char(value) {
            return Some(Value::Char(character));
        }
        if let Some(integer) = cx.as_integer(value) {
            return Some(Value::Integer(integer));
        }
        if value.is_flonum() {
            return cx.as_real(value).map(Value::Float);
        }
        None
    }
}

impl Error {
    /// The error of a fault of the runtime.
    pub(crate) fn of_fault(fault: Fault) -> Self {
        match fault {
            Fault::OutOfFuel => Self::OutOfFuel,
            Fault::OutOfMemory => Self::OutOfMemory,
            Fault::Cancelled => Self::Cancelled,
            // An engine trap broke the runtime part way.
            Fault::Finished => Self::Poisoned,
            fault => Self::Fault(fault),
        }
    }

    /// The error of an engine that could not compile or start the runtime.
    fn of_engine(error: EngineError) -> Self {
        match error {
            EngineError::Start(_) => Self::OutOfMemory,
            error => Self::Compile(format!("the wasm runtime: {error}")),
        }
    }
}
