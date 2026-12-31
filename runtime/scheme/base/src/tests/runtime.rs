//! The runtime that the tests load their sources into, through the crate `ragwort`.

use std::sync::OnceLock;

use ragwort::host::base::Export;
use ragwort::host::{CompilerOptions, Expanded, LoadProblem, Loaded, PrintMode, Raised, Root, RunResult, Runtime};
use ragwort_common_core::Fault;
use ragwort_common_types::num::NumError;
use ragwort_common_types::string::StrError;
use ragwort_wasm_engine::Engine;
use ragwort_wasm_wasmtime::Wasmtime;

/// The engine and the compiled runtime, shared by every test: the runtime compiles once per run of the tests.
static ENGINE: OnceLock<(Wasmtime, <Wasmtime as Engine>::Module)> = OnceLock::new();

/// Returns the shared engine and runtime. The runtime is the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names.
fn engine() -> &'static (Wasmtime, <Wasmtime as Engine>::Module) {
    ENGINE.get_or_init(|| {
        let path = match std::env::var("RAGWORT_TEST_RUNTIME") {
            Ok(path) => path,
            Err(_) => concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm").to_string(),
        };
        let bytes = std::fs::read(path).expect("the runtime asset");
        let engine = Wasmtime::new().expect("an engine");
        let module = engine.load(&bytes).expect("the runtime compiles");
        (engine, module)
    })
}

/// The fault of each kind of [`Fault::KINDS`], in its order: what a raised error object of that kind stands for here.
const FAULTS: [Fault; 27] = [
    Fault::Malformed,
    Fault::OutOfMemory,
    Fault::WrongType,
    Fault::OutOfRange,
    Fault::Immutable,
    Fault::Arity,
    Fault::NotProcedure,
    Fault::Unbound,
    Fault::Finished,
    Fault::OutOfFuel,
    Fault::Error,
    Fault::NotPending,
    Fault::Num(NumError::DivideByZero),
    Fault::Num(NumError::NoExactValue),
    Fault::Num(NumError::NotInteger),
    Fault::Str(StrError::TooLong),
    Fault::Syntax,
    Fault::Str(StrError::NotUtf8),
    Fault::ValueCount,
    Fault::ContinuationUsed,
    Fault::NoField,
    Fault::NoCoroutine,
    Fault::Cancelled,
    Fault::CheckedField,
    Fault::ImproperList,
    Fault::UnhandledEffect,
    Fault::CannotCopy,
];

/// Returns the fault of the runtime's side that a call of the host failed with.
fn fault_of(fault: ragwort::host::Fault) -> Fault {
    match fault {
        ragwort::host::Fault::Malformed => Fault::Malformed,
        ragwort::host::Fault::OutOfMemory => Fault::OutOfMemory,
        ragwort::host::Fault::OutOfFuel => Fault::OutOfFuel,
        ragwort::host::Fault::WrongType => Fault::WrongType,
        ragwort::host::Fault::OutOfRange
        | ragwort::host::Fault::Duplicate
        | ragwort::host::Fault::NoVariants
        | ragwort::host::Fault::TooManyModules
        | ragwort::host::Fault::TooDeep => Fault::OutOfRange,
        ragwort::host::Fault::Immutable => Fault::Immutable,
        ragwort::host::Fault::NoField => Fault::NoField,
        ragwort::host::Fault::Suspended | ragwort::host::Fault::Busy => Fault::NotPending,
    }
}

/// How a load and the run of its forms ended.
#[derive(Debug)]
pub enum Outcome {
    /// Every form ran. `last` is the first value of the last one.
    Ran { module: Root, last: Root, warnings: Root },
    /// A form raised a value that nothing caught.
    Raised(Raised),
    /// The source did not compile.
    Failed(Root),
}

/// An instance of the runtime. Each method uses a `Host` of its own.
pub struct TestRuntime(Runtime<Wasmtime>);

impl TestRuntime {
    /// Starts a runtime with a heap of `bytes` bytes.
    pub fn new(bytes: usize) -> Self {
        let (engine, module) = engine();
        let heap = u32::try_from(bytes).expect("a heap that fits the runtime");
        Self(Runtime::start(engine, module, heap, &ragwort::host::HostFunctions::new()).expect("a runtime"))
    }

    /// Makes an empty table, in which `require`s look modules up by name.
    pub fn make_libraries(&mut self) -> Root {
        let mut host = self.0.host().expect("memory");
        let table = host.push_table().expect("room");
        host.root_slot(table).expect("room")
    }

    /// Returns the work that is left of the last load's fuel.
    pub fn work_left(&mut self) -> u64 {
        self.0.host().expect("a host").base().work_left().expect("the work left")
    }

    /// Adds `module` to `libraries` under `name`.
    pub fn add_to_libraries(&mut self, libraries: &Root, name: &str, module: &Root) {
        let mut host = self.0.host().expect("memory");
        let libraries = host.push_root(libraries).expect("room");
        let name = host.push_string(name).expect("room");
        let module = host.push_root(module).expect("room");
        host.table_set(libraries, name, module).expect("room for the module");
    }

    /// Expands a module, and returns its data as text, or why it did not expand.
    pub fn expand_source(&mut self, name: &str, files: &[(&str, &str)], libraries: &Root, implicit: &[&Root], fuel: u64) -> Result<Result<String, LoadProblem>, Fault> {
        let mut host = self.0.host().map_err(fault_of)?;
        host.set_fuel(fuel).map_err(fault_of)?;
        let libraries = host.push_root(libraries).map_err(fault_of)?;
        match host.expand(name, files, libraries, implicit).map_err(fault_of)? {
            Expanded::Data(data) => {
                let data = host.push_root(&data).map_err(fault_of)?;
                Ok(Ok(host.print(data, PrintMode::Write).map_err(fault_of)?))
            }
            Expanded::Failed(error) => {
                let error = host.push_root(&error).map_err(fault_of)?;
                Ok(Err(host.load_problem(error).map_err(fault_of)?))
            }
        }
    }

    /// Loads a module and runs its forms in the main coroutine, with `fuel` units of fuel.
    pub fn load_source(&mut self, name: &str, files: &[(&str, &str)], libraries: &Root, implicit: &[&Root], fuel: u64) -> Result<Outcome, Fault> {
        self.load_source_with(name, files, libraries, implicit, fuel, &CompilerOptions::DEFAULT)
    }

    /// Like [`TestRuntime::load_source`], compiled with `options`.
    pub fn load_source_with(
        &mut self,
        name: &str,
        files: &[(&str, &str)],
        libraries: &Root,
        implicit: &[&Root],
        fuel: u64,
        options: &CompilerOptions,
    ) -> Result<Outcome, Fault> {
        let mut host = self.0.host().map_err(fault_of)?;
        host.set_fuel(fuel).map_err(fault_of)?;
        host.set_compiler_options(options).map_err(fault_of)?;
        let libraries = host.push_root(libraries).map_err(fault_of)?;
        let chunk = match host.load(name, files, libraries, implicit).map_err(fault_of)? {
            Loaded::Compiled(chunk) => chunk,
            Loaded::Failed(error) => return Ok(Outcome::Failed(error)),
        };
        let main = host.main_coroutine().map_err(fault_of)?;
        match host.run_in_coroutine(&main, 0).map_err(fault_of)? {
            RunResult::Returned(values) => {
                let last = if values.is_empty() {
                    host.push_void()
                } else {
                    values.at(0)
                };
                let last = host.root_slot(last.map_err(fault_of)?).map_err(fault_of)?;
                Ok(Outcome::Ran { module: chunk.module, last, warnings: chunk.warnings })
            }
            RunResult::Raised(raised) => Ok(Outcome::Raised(raised)),
            RunResult::Yielded(_) | RunResult::HostYielded(_) => panic!("a form of the main coroutine yielded"),
        }
    }

    /// Returns `value` as text: written if `write` is true, displayed if not.
    pub fn print(&mut self, value: &Root, write: bool) -> String {
        let mode = if write {
            PrintMode::Write
        } else {
            PrintMode::Display
        };
        let mut host = self.0.host().expect("memory");
        let value = host.push_root(value).expect("room");
        host.print(value, mode).expect("the value prints")
    }

    /// Returns the report of the raised value `raised`, as a host shows it.
    pub fn report(&mut self, raised: &Raised) -> String {
        let mut host = self.0.host().expect("memory");
        host.render_raised(raised).expect("the report")
    }

    /// Returns what the error of a load that failed says.
    pub fn problem(&mut self, error: &Root) -> LoadProblem {
        let mut host = self.0.host().expect("memory");
        let error = host.push_root(error).expect("room");
        host.load_problem(error).expect("the problem")
    }

    /// Returns the texts of a list of strings, such as the warnings of a load.
    pub fn strings(&mut self, list: &Root) -> Vec<String> {
        let mut host = self.0.host().expect("memory");
        let list = host.push_root(list).expect("room");
        host.read_strings(list).expect("a list of strings")
    }

    /// Returns the fault of the error object `raised`, by its kind.
    pub fn raised_fault(&mut self, raised: &Raised) -> Fault {
        let mut host = self.0.host().expect("memory");
        let bits = host.read_root(&raised.value).expect("the raised value").word().bits();
        let kind = host.base_mut().call(Export::ErrorKind, &[bits]).expect("gch_error_kind") as i32;
        let index = usize::try_from(kind).unwrap_or_else(|_| panic!("raised a value that is not an error object"));
        FAULTS[index]
    }

    /// Runs a full collection.
    pub fn collect(&mut self) {
        self.0.collect().expect("a collection");
    }
}
