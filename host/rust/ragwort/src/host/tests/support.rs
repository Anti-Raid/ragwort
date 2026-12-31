//! What the tests of this crate share.

use std::sync::OnceLock;

use ragwort_wasm_engine::{Engine, EngineError};
use ragwort_wasm_engine::layout::{FIXNUM_MASK, VALUE_FALSE, VALUE_NULL, VALUE_TRUE};
use ragwort_wasm_wasmtime::Wasmtime;

use crate::host::base::objects::{Pair, Vector};
use crate::host::base::{Export, Slot, Word};
use crate::host::{CompilerOptions, Fault, Host, HostFunctions, LoadProblem, Loaded, PrintMode, Raised, Root, RunResult, Runtime};
use crate::host::{Args, Failure, HostCall, Reply};
use crate::host::modules::{MODULES, SCHEME};

type Module = <Wasmtime as Engine>::Module;

/// Fuel enough for every test.
pub const FUEL: u64 = 1 << 34;

/// Starts the runtime that the tests share the code of: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names.
pub fn runtime(heap: u32) -> Runtime<Wasmtime> {
    start(heap, &[]).expect("the runtime starts")
}

/// Returns the engine that the tests share, and the runtime that it compiled.
pub fn shared() -> &'static (Wasmtime, Module) {
    static SHARED: OnceLock<(Wasmtime, Module)> = OnceLock::new();
    SHARED.get_or_init(|| {
        let bytes = asset();
        let engine = Wasmtime::new().expect("the engine starts");
        let module = engine.load(&bytes).expect("the runtime compiles");
        (engine, module)
    })
}

/// As [`runtime`], with the host functions that `tables` define.
pub fn start(heap: u32, tables: &[fn(&mut HostFunctions)]) -> Result<Runtime<Wasmtime>, EngineError> {
    let (engine, module) = shared();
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

/// How a load and the run of its forms ended.
#[derive(Debug)]
pub enum Outcome {
    /// Every form ran. `last` is the first value of the last one.
    Ran { module: Root, last: Root, warnings: Root },
    /// A form yielded this list of values.
    Yielded(Root),
    HostYielded(Root),
    /// A form raised a value that nothing caught.
    Raised(Raised),
    /// The source did not compile.
    Failed(Root),
}

impl Outcome {
    /// Loads the module `name`, and runs its forms in the coroutine `co`.
    pub fn of(host: &mut Host<'_>, name: &str, files: &[(&str, &str)], libraries: Slot, implicit: &[&Root], co: &Root) -> Result<Self, Fault> {
        let chunk = match host.load(name, files, libraries, implicit)? {
            Loaded::Compiled(chunk) => chunk,
            Loaded::Failed(error) => return Ok(Outcome::Failed(error)),
        };
        match host.run_in_coroutine(co, 0)? {
            RunResult::Returned(values) => {
                let last = if values.is_empty() {
                    host.push_void()?
                } else {
                    values.at(0)?
                };
                let last = host.root_slot(last)?;
                host.base_mut().pop_to(values.first())?;
                Ok(Outcome::Ran { module: chunk.module, last, warnings: chunk.warnings })
            }
            RunResult::Yielded(values) => Ok(Outcome::Yielded(Ended::list(host, values)?)),
            RunResult::HostYielded(values) => Ok(Outcome::HostYielded(Ended::list(host, values)?)),
            RunResult::Raised(raised) => Ok(Outcome::Raised(raised)),
        }
    }
}

/// How a run ended, with its values as a list off the stack.
#[derive(Debug)]
pub enum Ended {
    Returned(Root),
    Yielded(Root),
    HostYielded(Root),
    Raised(Raised),
}

impl Ended {
    /// Calls the procedure at `procedure` with the values at `args` in the coroutine `co`, and leaves the stack as it was.
    pub fn call(host: &mut Host<'_>, co: &Root, procedure: Slot, args: &[Slot]) -> Result<Self, Fault> {
        let top = host.base().stack_top()?;
        host.base_mut().push_slot(procedure)?;
        for arg in args {
            host.base_mut().push_slot(*arg)?;
        }
        let ended = host.run_in_coroutine(co, args.len() as u32);
        Self::of(host, top, ended)
    }

    /// Resumes the coroutine `co` with `values`, and leaves the stack as it was.
    pub fn resume(host: &mut Host<'_>, co: &Root, values: &[&Root]) -> Result<Self, Fault> {
        let top = host.base().stack_top()?;
        for value in values {
            host.push_root(value)?;
        }
        let ended = host.resume(co, values.len() as u32);
        Self::of(host, top, ended)
    }

    /// Resumes the coroutine `co` by raising `error` in it, and leaves the stack as it was.
    pub fn raise(host: &mut Host<'_>, co: &Root, error: &Root) -> Result<Self, Fault> {
        let top = host.base().stack_top()?;
        let ended = host.resume_error(co, error);
        Self::of(host, top, ended)
    }

    /// Takes what a run left above `top`, where the stack ended before anything was pushed for it. A run that was refused leaves nothing.
    fn of(host: &mut Host<'_>, top: Slot, ended: Result<RunResult, Fault>) -> Result<Self, Fault> {
        if ended.is_err() {
            assert_eq!(host.base().stack_top(), Ok(top), "{ended:?}");
        }
        Ok(match ended? {
            RunResult::Returned(values) => Self::Returned(Self::list(host, values)?),
            RunResult::Yielded(values) => Self::Yielded(Self::list(host, values)?),
            RunResult::HostYielded(values) => Self::HostYielded(Self::list(host, values)?),
            RunResult::Raised(raised) => Self::Raised(raised),
        })
    }

    /// Pops `values`, and returns them as a list.
    pub fn list(host: &mut Host<'_>, values: Args) -> Result<Root, Fault> {
        let mut list = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
        let end = list;
        for index in (0..values.len()).rev() {
            let longer = host.push_cons(values.at(index)?, list)?;
            host.base_mut().move_to_top(end, longer)?;
            list = end;
        }
        let list = host.root_slot(list)?;
        host.base_mut().pop_to(values.first())?;
        Ok(list)
    }
}

/// Runs `source` and returns its last value.
pub fn run(runtime: &mut Runtime<Wasmtime>, source: &str) -> Root {
    let mut host = runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let libraries = host.push_table().expect("a table of libraries");
    let main = host.main_coroutine().expect("room");
    let loaded = Outcome::of(&mut host, "main", &[("main", source)], libraries, &[], &main).expect("the load runs");
    ran(&mut host, loaded).1
}

/// Returns the module and the last value of a load whose forms must all have run.
fn ran(host: &mut Host<'_>, loaded: Outcome) -> (Root, Root) {
    match loaded {
        Outcome::Ran { module, last, .. } => (module, last),
        Outcome::Yielded(_) | Outcome::HostYielded(_) => panic!("a form yielded"),
        Outcome::Raised(raised) => {
            panic!("a form raised: {}", host.render_raised(&raised).expect("the report"));
        }
        Outcome::Failed(error) => {
            let error = host.push_root(&error).expect("room");
            panic!("the source does not load: {}", host.load_problem(error).expect("the problem"));
        }
    }
}

/// A runtime with a table of the modules that a source can require.
pub struct Loader {
    pub runtime: Runtime<Wasmtime>,
    pub libraries: Root,
    /// What the loads are compiled with.
    pub options: CompilerOptions,
}

impl Loader {
    /// Takes `runtime`, with no library.
    pub fn over(mut runtime: Runtime<Wasmtime>) -> Self {
        let mut host = runtime.host().expect("memory");
        let table = host.push_table().expect("room");
        let libraries = host.root_slot(table).expect("room");
        Self { runtime, libraries, options: CompilerOptions::DEFAULT }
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
        let mut host = self.runtime.host().expect("memory");
        let libraries = host.push_root(&self.libraries).expect("room");
        let name = host.push_string(name).expect("room");
        let value = host.push_root(&module).expect("room");
        host.table_set(libraries, name, value).expect("room");
        module
    }

    pub fn load(&mut self, name: &str, source: &str) -> Outcome {
        self.load_with(name, &[(name, source)], &[], FUEL).expect("the load runs")
    }

    pub fn load_with(&mut self, name: &str, files: &[(&str, &str)], implicit: &[&Root], fuel: u64) -> Result<Outcome, Fault> {
        let main = {
            self.runtime.host()?.main_coroutine()?
        };
        self.load_on(name, files, implicit, &main, fuel)
    }

    /// Loads the module `name` and runs its forms on the coroutine `co`.
    pub fn load_on(&mut self, name: &str, files: &[(&str, &str)], implicit: &[&Root], co: &Root, fuel: u64) -> Result<Outcome, Fault> {
        let mut host = self.runtime.host()?;
        host.set_fuel(fuel)?;
        host.set_compiler_options(&self.options)?;
        let libraries = host.push_root(&self.libraries)?;
        Outcome::of(&mut host, name, files, libraries, implicit, co)
    }

    /// Runs `source` as the module `main` and returns its last value.
    pub fn last(&mut self, source: &str) -> Root {
        let loaded = self.load("main", source);
        self.ran(loaded).1
    }

    /// Returns the module and the last value of a load whose forms must all have run.
    pub fn ran(&mut self, loaded: Outcome) -> (Root, Root) {
        let mut host = self.runtime.host().expect("memory");
        ran(&mut host, loaded)
    }

    /// Returns the report of `raised`.
    pub fn report(&mut self, raised: &Raised) -> String {
        let mut host = self.runtime.host().expect("memory");
        host.render_raised(raised).expect("the report")
    }

    /// Returns what the error of a load that failed says.
    pub fn problem(&mut self, error: &Root) -> LoadProblem {
        let mut host = self.runtime.host().expect("memory");
        let error = host.push_root(error).expect("room");
        host.load_problem(error).expect("the problem")
    }

    /// Returns the texts of a list of strings.
    pub fn strings(&mut self, list: &Root) -> Vec<String> {
        let mut host = self.runtime.host().expect("memory");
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
        let host = self.runtime.host().expect("memory");
        host.read_root(root).expect("the root").word()
    }

    pub fn print(&mut self, value: &Root, mode: PrintMode) -> String {
        let mut host = self.runtime.host().expect("memory");
        let value = host.push_root(value).expect("room");
        host.print(value, mode).expect("the value prints")
    }

    /// Returns the name of the kind of the error object `error`.
    pub fn error_kind(&mut self, error: &Root) -> &'static str {
        let mut host = self.runtime.host().expect("memory");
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
        let mut host = self.runtime.host().expect("memory");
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

    /// Calls `procedure` with the numbers `args` in a coroutine of its own. Returns whether it returned, and its first result or what it raised.
    pub fn call(&mut self, procedure: &Root, args: &[i64], fuel: u64) -> Result<(bool, Root), Fault> {
        let mut host = self.runtime.host()?;
        host.set_fuel(fuel)?;
        let top = host.base().stack_top()?;
        let co = host.new_coroutine()?;
        let procedure = host.push_root(procedure)?;
        for arg in args {
            host.base_mut().push_args(&[fixnum(*arg)])?;
        }
        let called = host.run_in_coroutine(&co, args.len() as u32)?;
        let called = match called {
            // The results are where the procedure was.
            RunResult::Returned(values) => {
                assert_eq!((values.first(), host.base().stack_top()?), (procedure, procedure.above(values.len())));
                Ok((true, host.root_slot(values.at(0)?)?))
            }
            RunResult::Raised(raised) => {
                assert_eq!(host.base().stack_top()?, procedure);
                Ok((false, raised.value))
            }
            RunResult::Yielded(_) | RunResult::HostYielded(_) => Err(Fault::Suspended),
        };
        host.base_mut().pop_to(top)?;
        called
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
