//! What the tests of this crate share.

use std::sync::OnceLock;

use ragwort_wasm_engine::{Engine, EngineError};
use ragwort_wasm_engine::layout::{FIXNUM_MASK, VALUE_FALSE, VALUE_NULL, VALUE_TRUE};
use ragwort_wasm_wasmtime::Wasmtime;

use crate::host::base::objects::{Pair, Vector};
use crate::host::base::{Export, Word};
use crate::host::{CompilerOptions, Fault, Host, HostFunctions, LoadProblem, Loaded, PrintMode, Raised, Root, Runtime};
use crate::host::{Args, Failure, HostCall, Reply};
use crate::host::modules::{MODULES, SCHEME};

type Module = <Wasmtime as Engine>::Module;

/// Fuel enough for every test.
pub const FUEL: u64 = 1 << 34;

/// Starts the runtime that the tests share the code of: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names.
pub fn runtime(heap: u32) -> Runtime<Wasmtime> {
    start(heap, &[]).expect("the runtime starts")
}

/// As [`runtime`], with the host functions that `tables` define.
pub fn start(heap: u32, tables: &[fn(&mut HostFunctions)]) -> Result<Runtime<Wasmtime>, EngineError> {
    static SHARED: OnceLock<(Wasmtime, Module)> = OnceLock::new();
    let (engine, module) = SHARED.get_or_init(|| {
        let bytes = asset();
        let engine = Wasmtime::new().expect("the engine starts");
        let module = engine.load(&bytes).expect("the runtime compiles");
        (engine, module)
    });
    let mut functions = HostFunctions::new();
    for define in tables {
        define(&mut functions);
    }
    Runtime::start(engine, module, heap, &functions)
}

/// Returns the bytes of the runtime: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names.
pub fn asset() -> Vec<u8> {
    let shipped = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");
    let path = std::env::var_os("RAGWORT_TEST_RUNTIME").unwrap_or_else(|| shipped.into());
    std::fs::read(&path).unwrap_or_else(|error| panic!("the runtime asset {path:?}: {error}"))
}

/// Runs `source` and returns its last value.
pub fn run(runtime: &mut Runtime<Wasmtime>, source: &str) -> Root {
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let libraries = host.push_table().expect("a table of libraries");
    let main = host.main_coroutine().expect("room");
    let loaded = host.load("main", &[("main", source)], libraries, &[], &main).expect("the load runs");
    ran(&mut host, loaded).1
}

/// Returns the module and the last value of a load whose forms must all have run.
fn ran(host: &mut Host<'_>, loaded: Loaded) -> (Root, Root) {
    match loaded {
        Loaded::Ran { module, last, .. } => (module, last),
        Loaded::Yielded { .. } | Loaded::HostYielded { .. } => panic!("a form yielded"),
        Loaded::Raised(raised) => {
            panic!("a form raised: {}", host.render_raised(&raised).expect("the report"));
        }
        Loaded::Failed(error) => {
            let error = host.push_root(&error).expect("room");
            panic!("the source does not load: {}", host.load_problem(error).expect("the problem"));
        }
    }
}

/// A runtime with a table of the modules that a source can require.
pub struct Loader {
    pub runtime: Runtime<Wasmtime>,
    libraries: Root,
}

impl Loader {
    /// Takes `runtime`, with no library.
    pub fn over(mut runtime: Runtime<Wasmtime>) -> Self {
        let mut step = runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let table = host.push_table().expect("room");
        let libraries = host.root_slot(table).expect("room");
        drop(step);
        Self { runtime, libraries }
    }

    /// Starts a runtime with no library.
    pub fn bare(heap: u32) -> Self {
        Self::over(runtime(heap))
    }

    /// Starts a runtime with every library of Scheme, and the module `scheme` that passes them on.
    pub fn scheme(heap: u32) -> Self {
        let mut loader = Self::bare(heap);
        loader.add_scheme();
        loader
    }

    pub fn add_scheme(&mut self) {
        for (name, source) in MODULES {
            self.add(name, source);
        }
        self.add(SCHEME.0, SCHEME.1);
    }

    /// Loads the module `name`, which later loads can require.
    pub fn add(&mut self, name: &str, source: &str) -> Root {
        let loaded = self.load(name, source);
        let (module, _) = self.ran(loaded);
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let libraries = host.push_root(&self.libraries).expect("room");
        let name = host.push_string(name).expect("room");
        let value = host.push_root(&module).expect("room");
        host.table_set(libraries, name, value).expect("room");
        module
    }

    pub fn load(&mut self, name: &str, source: &str) -> Loaded {
        self.load_with(name, &[(name, source)], &[], FUEL).expect("the load runs")
    }

    pub fn load_with(&mut self, name: &str, files: &[(&str, &str)], implicit: &[&Root], fuel: u64) -> Result<Loaded, Fault> {
        let main = {
            let mut step = self.runtime.step()?;
            step.host()?.main_coroutine()?
        };
        self.load_on(name, files, implicit, &main, fuel)
    }

    /// Loads the module `name` and runs its forms on the coroutine `co`.
    pub fn load_on(&mut self, name: &str, files: &[(&str, &str)], implicit: &[&Root], co: &Root, fuel: u64) -> Result<Loaded, Fault> {
        let mut step = self.runtime.step()?;
        let mut host = step.host()?;
        host.set_fuel(fuel)?;
        host.set_compiler_options(&CompilerOptions::DEFAULT)?;
        let libraries = host.push_root(&self.libraries)?;
        host.load(name, files, libraries, implicit, co)
    }

    /// Runs `source` as the module `main` and returns its last value.
    pub fn last(&mut self, source: &str) -> Root {
        let loaded = self.load("main", source);
        self.ran(loaded).1
    }

    /// Returns the module and the last value of a load whose forms must all have run.
    pub fn ran(&mut self, loaded: Loaded) -> (Root, Root) {
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        ran(&mut host, loaded)
    }

    /// Returns the report of `raised`.
    pub fn report(&mut self, raised: &Raised) -> String {
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        host.render_raised(raised).expect("the report")
    }

    /// Returns what the error of a load that failed says.
    pub fn problem(&mut self, error: &Root) -> LoadProblem {
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let error = host.push_root(error).expect("room");
        host.load_problem(error).expect("the problem")
    }

    /// Returns the texts of a list of strings.
    pub fn strings(&mut self, list: &Root) -> Vec<String> {
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let list = host.push_root(list).expect("room");
        host.read_strings(list).expect("a list of strings")
    }

    /// Runs `source` as the module `main`, whose last value must be a fixnum.
    pub fn number(&mut self, source: &str) -> i64 {
        let last = self.last(source);
        self.word(&last).as_fixnum().unwrap_or_else(|| panic!("no number: {}", self.print(&last, PrintMode::Write)))
    }

    /// Returns the bits of the value of `root`, which are only good for a value that is no object.
    pub fn word(&mut self, root: &Root) -> Word {
        let mut step = self.runtime.step().expect("a step");
        let host = step.host().expect("memory");
        host.read_root(root).expect("the root").word()
    }

    pub fn print(&mut self, value: &Root, mode: PrintMode) -> String {
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let value = host.push_root(value).expect("room");
        host.print(value, mode).expect("the value prints")
    }

    /// Returns the name of the kind of the error object `error`.
    pub fn error_kind(&mut self, error: &Root) -> &'static str {
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let error = host.read_root(error).expect("the root").word().bits();
        let number = host.base_mut().call(Export::ErrorKind, &[error]).expect("a running runtime");
        let facts = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.layout.json"));
        for line in facts.lines() {
            if let Some(fact) = line.strip_prefix("  \"fault_kind.")
                && let Some((name, value)) = fact.split_once("\": { \"type\": \"u32\", \"value\": ")
                && value.trim_end_matches([' ', '}', ',']) == number.to_string()
            {
                return name;
            }
        }
        panic!("{number} is no kind of error")
    }

    /// Compiles `source` as the module `name`, and returns the procedure that runs its forms.
    pub fn procedure(&mut self, name: &str, source: &str) -> Root {
        let mut step = self.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        host.set_fuel(FUEL).expect("a running runtime");
        let name = host.push_string(name).expect("room");
        let source = host.push_string(source).expect("room");
        let libraries = host.push_root(&self.libraries).expect("room");
        let mut args = [VALUE_FALSE; 4];
        for (arg, slot) in args.iter_mut().zip([name, source, libraries]) {
            *arg = host.base().slot(slot).expect("the slot").word().bits();
        }
        let loaded = host.base_mut().call_value(Export::LoadModule, &args).expect("the load runs");
        let loaded = loaded.view_cells::<Pair>().expect("memory").expect("a pair");
        assert_eq!(loaded.head().word().bits(), VALUE_TRUE, "the source compiles");
        let parts = loaded.tail().view_cells::<Vector>().expect("memory").expect("a vector");
        let procedure = parts.item(1).expect("the procedure").word();
        host.root_word(procedure).expect("room")
    }

    /// Calls `procedure` with the numbers `args` through `gc_call`. Returns whether it returned, and what it returned or raised.
    pub fn call(&mut self, procedure: &Root, args: &[i64], fuel: u64) -> Result<(bool, Root), Fault> {
        let mut step = self.runtime.step()?;
        let mut host = step.host()?;
        host.set_fuel(fuel)?;
        let top = host.base().stack_top()?;
        let mut list = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
        for arg in args.iter().rev() {
            let arg = host.base_mut().push_args(&[fixnum(*arg)])?;
            list = host.push_cons(arg, list)?;
        }
        let procedure = host.read_root(procedure)?.word().bits();
        let list = host.base().slot(list)?.word().bits();
        host.base_mut().pop_to(top)?;
        let pair = host.base_mut().call_value(Export::Call, &[procedure, list])?;
        let pair = pair.view_cells::<Pair>()?.ok_or(Fault::Malformed)?;
        let (returned, value) = (pair.head().word().bits() == VALUE_TRUE, pair.tail().word());
        // The call leaves nothing on the stack.
        assert_eq!(host.base().stack_top()?, top);
        let value = host.base_mut().push_args(&[value])?;
        Ok((returned, host.root_slot(value)?))
    }
}

pub fn fixnum(number: i64) -> Word {
    Word::from_bits((number as u64) << FIXNUM_MASK.trailing_ones())
}

/// Returns `run` as a host function that takes its arguments on the stack.
pub fn stack(run: OnStack) -> impl Fn(HostCall<'_>) -> Result<Reply, Failure> + 'static {
    move |call| {
        let (mut host, args) = call.push_args()?;
        run(&mut host, args)
    }
}

pub type OnStack = fn(&mut Host<'_>, Args) -> Result<Reply, Failure>;
