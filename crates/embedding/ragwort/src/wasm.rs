//! The wasm back end, as a preview of what [`Ragwort`](crate::Ragwort) runs on once the bytecode VM goes.
//!
//! A [`WasmBundle`] is the part that a process shares: the wasmtime engine, the compiled runtime and the sources of the prebuilt
//! modules. A [`WasmRagwort`] is one runtime: an instance of the compiled runtime with its own arena, into which it loads the
//! bundle's modules from source when it starts. Modules compile inside the runtime (`gc_load_module`), so procedural macros
//! work and errors come back with their file, line and column.
//!
//! Until handles over the runtime exist, a value comes back as a [`Shown`]: an immediate as a [`Value`], and anything else as
//! the text that `write` gives. The VM stays the default back end of [`Ragwort`](crate::Ragwort) for now.
//!
//! ```
//! use ragwort::wasm::{EngineOptions, Shown, WasmBundle, WasmRagwort};
//! use ragwort::{Limits, SCHEME, Value};
//!
//! let bundle = WasmBundle::build(&[&SCHEME], EngineOptions::DEFAULT).unwrap();
//! let limits = Limits { heap: 16 << 20, fuel: 10_000_000, cleanup_fuel: 0, compile_fuel: 10_000_000, depth: Limits::DEPTH };
//! let ragwort = WasmRagwort::new(bundle, limits).unwrap();
//! let (util, _) = ragwort.run("util", &[("util.rg", "(require scheme) (provide twice) (define (twice x) (* 2 x))")], &[]).unwrap();
//! let (_, value) = ragwort.run("main", &[("main.rg", "(require util) (twice 21)")], &[&util]).unwrap();
//! assert_eq!(value, Shown::Value(Value::Integer(42)));
//! ```

use std::cell::RefCell;
use std::rc::Rc;

use ragwort_common_core::host::HostCx;
use ragwort_common_core::{CancelToken, Fault};
use ragwort_common_types::gc::Value as GcValue;
use ragwort_modules_core::bundle::PrebuiltModule;
use ragwort_wasm_host::{Engine, EngineError, HostDispatch, Loaded, WasmCx, WasmHandle, WasmRuntime, WasmValue};
use ragwort_wasm_wasmtime::Wasmtime;

pub use ragwort_wasm_wasmtime::EngineOptions;

use crate::static_types::Value;
use crate::{Error, Hosts, Limits};

/// The runtime asset that [`WasmBundle`] compiles (`ragwort_wasm_gc.wasm`).
pub static RUNTIME: &[u8] = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm"));

/// The fuel that loading the bundle's modules into a new runtime may use. The modules are the embedder's, not untrusted code.
const BUNDLE_FUEL: u64 = 1 << 40;

/// What a process shares between its wasm runtimes: the engine, the compiled runtime, the host calls and the prebuilt modules,
/// in an order in which each loads after those it requires.
pub struct WasmBundle {
    engine: Wasmtime,
    runtime: <Wasmtime as Engine>::Module,
    modules: Vec<&'static PrebuiltModule>,
    hosts: Hosts,
}

impl WasmBundle {
    /// Compiles the runtime with `options` and collects `modules` and the prebuilt modules they require. Their top levels call
    /// no host calls.
    ///
    /// Compiling the runtime takes a second or more. A process builds one bundle and shares it, with `Rc`, between its runtimes.
    pub fn build(modules: &[&'static PrebuiltModule], options: EngineOptions) -> Result<Self, Error> {
        Self::build_with_hosts(modules, options, Hosts::NONE)
    }

    /// Like [`WasmBundle::build`], for runtimes whose code calls the host calls of `hosts` by name.
    pub fn build_with_hosts(modules: &[&'static PrebuiltModule], options: EngineOptions, hosts: Hosts) -> Result<Self, Error> {
        Self::build_runtime(RUNTIME, modules, options, hosts)
    }

    /// Like [`WasmBundle::build_with_hosts`], with the runtime asset `runtime`, such as a test build of it.
    pub(crate) fn build_runtime(runtime: &[u8], modules: &[&'static PrebuiltModule], options: EngineOptions, hosts: Hosts) -> Result<Self, Error> {
        hosts.check()?;
        let engine = Wasmtime::with_options(options).map_err(engine_error)?;
        let runtime = engine.load(runtime).map_err(engine_error)?;
        let mut ordered = Vec::new();
        for module in modules {
            visit(module, &mut ordered);
        }
        Ok(Self { engine, runtime, modules: ordered, hosts })
    }
}

/// Adds `module` to `ordered` after the modules it requires and sees implicitly, once.
fn visit(module: &'static PrebuiltModule, ordered: &mut Vec<&'static PrebuiltModule>) {
    for seen in ordered.iter() {
        if seen.name == module.name {
            return;
        }
    }
    for required in module.implicit {
        visit(required, ordered);
    }
    for required in module.requires {
        visit(required, ordered);
    }
    ordered.push(module);
}

/// A value that a [`WasmRagwort`] gave: an immediate as a [`Value`], and anything else as the text that `write` gives it.
#[derive(Clone, Debug, PartialEq)]
pub enum Shown {
    Value(Value),
    Written(String),
}

/// A module that a [`WasmRagwort`] loaded.
#[derive(Clone)]
pub struct WasmModuleRef {
    name: String,
    module: Rc<WasmHandle>,
    warnings: Vec<String>,
}

impl std::fmt::Debug for WasmModuleRef {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("WasmModuleRef").field("name", &self.name).field("warnings", &self.warnings).finish()
    }
}

impl WasmModuleRef {
    /// Returns the name of the module.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the warnings of the module's compile, as `file:line:column: warning: message`.
    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }
}

/// One wasm runtime: an arena with the bundle's modules loaded.
pub struct WasmRagwort {
    runtime: RefCell<WasmRuntime<Wasmtime>>,
    /// The bundle's modules, by name, that every module can require.
    libraries: WasmHandle,
    /// The modules of the bundle, as they loaded.
    loaded: Vec<(&'static str, WasmHandle)>,
    limits: Limits,
    token: RefCell<CancelToken>,
    _bundle: Rc<WasmBundle>,
}

impl WasmRagwort {
    /// Starts a runtime of the bundle with the arena and fuel of `limits`, and loads the bundle's modules from source.
    ///
    /// `limits.heap` must fit the runtime's region (64 MB unless the asset was built with another `RAGWORT_REGION_MB`).
    pub fn new(bundle: impl Into<Rc<WasmBundle>>, limits: Limits) -> Result<Self, Error> {
        let bundle = bundle.into();
        let heap = u32::try_from(limits.heap).map_err(|_| Error::OutOfMemory)?;
        let dispatch = HostDispatch { libs: bundle.hosts.wasm };
        let mut runtime = WasmRuntime::with_module(&bundle.engine, &bundle.runtime, heap, dispatch).map_err(engine_error)?;
        let libraries = runtime.make_libraries().map_err(fault_error)?;
        let loaded = load_bundle(&mut runtime, &bundle.modules, &libraries)?;
        let token = RefCell::new(CancelToken::new());
        Ok(Self { runtime: RefCell::new(runtime), libraries, loaded, limits, token, _bundle: bundle })
    }

    /// Loads the module `name` from `files`, each a file name and its text, and runs its top level. It can require the
    /// bundle's modules and those of `requires`. Returns the module and the value of its last top-level form.
    ///
    /// Reading, expanding, compiling and running share one allowance: [`Limits::fuel`] plus [`Limits::compile_fuel`].
    pub fn run(&self, name: &str, files: &[(&str, &str)], requires: &[&WasmModuleRef]) -> Result<(WasmModuleRef, Shown), Error> {
        let mut runtime = self.runtime.try_borrow_mut().map_err(|_| Error::Busy)?;
        runtime.set_cancel_token(Some(self.token.borrow().clone()));
        let libraries = if requires.is_empty() {
            None
        } else {
            let table = runtime.make_libraries().map_err(fault_error)?;
            for (library, module) in &self.loaded {
                runtime.add_to_libraries(&table, library, module).map_err(fault_error)?;
            }
            for module in requires {
                runtime.add_to_libraries(&table, &module.name, &module.module).map_err(fault_error)?;
            }
            Some(table)
        };
        let table = match &libraries {
            Some(table) => table,
            None => &self.libraries,
        };
        let fuel = self.limits.fuel.saturating_add(self.limits.compile_fuel);
        let loaded = runtime.load_source(name, files, table, &[], fuel).map_err(fault_error)?;
        match loaded {
            Loaded::Ran { module, last, warnings } => {
                let shown = shown(&mut runtime, &last)?;
                Ok((WasmModuleRef { name: name.to_string(), module: Rc::new(module), warnings }, shown))
            }
            Loaded::Raised { raised, message } => {
                let value = match shown(&mut runtime, &raised)? {
                    Shown::Value(value) => value,
                    Shown::Written(_) => Value::Void,
                };
                Err(Error::Raised { message, value })
            }
            Loaded::Failed { message } => Err(Error::Compile(message)),
        }
    }

    /// Returns the value of the variable `name` of `module`. Fails with [`Error::NotProvided`] if the module has no such
    /// variable.
    pub fn get(&self, module: &WasmModuleRef, name: &str) -> Result<Shown, Error> {
        let mut runtime = self.runtime.try_borrow_mut().map_err(|_| Error::Busy)?;
        match runtime.module_get(&module.module, name).map_err(fault_error)? {
            Some(value) => shown(&mut runtime, &value),
            None => Err(Error::NotProvided(name.to_string())),
        }
    }

    /// Returns the token that cancels the runtime's runs. A run that pauses after it is set ends with [`Error::Cancelled`].
    pub fn cancel_token(&self) -> CancelToken {
        self.token.borrow().clone()
    }

    /// Replaces the runtime's cancel token.
    pub fn set_cancel_token(&self, token: CancelToken) {
        *self.token.borrow_mut() = token;
    }

    /// Does nothing on wasm, where a suspended coroutine keeps its stack segment until it is collected. The bytecode VM's
    /// [`Ragwort::set_idle_coroutines`](crate::Ragwort::set_idle_coroutines) compacts idle coroutines; the wasm runtime does not
    /// compact them yet.
    pub fn set_idle_coroutines(&self, _limit: Option<usize>) -> Result<(), Error> {
        Ok(())
    }
}

/// Loads `modules` in order into `libraries`. A module whose `require` names a module that has not loaded yet goes to the back
/// of the line, so a module may come before one that it requires by name only.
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
        match runtime.load_source(module.name, &files, libraries, &implicit, BUNDLE_FUEL).map_err(fault_error)? {
            Loaded::Ran { module: handle, .. } => {
                runtime.add_to_libraries(libraries, module.name, &handle).map_err(fault_error)?;
                loaded.push((module.name, handle));
                misses = 0;
            }
            Loaded::Raised { message, .. } | Loaded::Failed { message } => {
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

/// Returns `value` as an immediate, or as the text that `write` gives it.
fn shown(runtime: &mut WasmRuntime<Wasmtime>, value: &WasmHandle) -> Result<Shown, Error> {
    let immediate = runtime
        .step(|session| {
            session.with_cx(|cx| {
                let value = cx.root_value(value)?;
                Ok::<Option<Value>, Fault>(immediate(cx, value))
            })
        })
        .map_err(fault_error)?
        .map_err(fault_error)?;
    if let Some(value) = immediate {
        return Ok(Shown::Value(value));
    }
    let text = runtime.print(value, true).map_err(fault_error)?;
    Ok(Shown::Written(text))
}

/// Returns `value` as a [`Value`] if it is an immediate, or a flonum or an integer that fits an `i64`.
fn immediate<'gc>(cx: &mut WasmCx<'_, 'gc>, value: WasmValue<'gc>) -> Option<Value> {
    let bits = value.bits();
    if bits == GcValue::NULL.to_bits() {
        return Some(Value::Null);
    }
    if bits == GcValue::NIL.to_bits() {
        return Some(Value::Nil);
    }
    if bits == GcValue::NONE.to_bits() {
        return Some(Value::None);
    }
    if bits == GcValue::VOID.to_bits() {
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
    if GcValue::from_bits(bits).is_flonum() {
        return cx.as_real(value).map(Value::Float);
    }
    None
}

/// The error of a fault of the runtime.
fn fault_error(fault: Fault) -> Error {
    match fault {
        Fault::OutOfFuel => Error::OutOfFuel,
        Fault::OutOfMemory => Error::OutOfMemory,
        Fault::Cancelled => Error::Cancelled,
        fault => Error::Fault(fault),
    }
}

/// The error of an engine that could not compile or start the runtime.
fn engine_error(error: EngineError) -> Error {
    match error {
        EngineError::Start(_) => Error::OutOfMemory,
        error => Error::Compile(format!("the wasm runtime: {error}")),
    }
}
