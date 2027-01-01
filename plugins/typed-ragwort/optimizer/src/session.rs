//! A runtime with the modules that were read so far. See [`Session`].
#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::fmt;

use ragwort::host::base::Kind;
use ragwort::host::expanded::{Module as ExpandedModule, TypeDeclaration};
use ragwort::host::modules::{MODULES, SCHEME};
use ragwort::host::{CompilerOptions, Expanded, Fault, Host, HostFunctions, Loaded, Root, RunResult, Runtime, Tier};
use ragwort_typechk::elab::{Confirmed, Definitions};
use ragwort_typechk::term::{GlobalId, Item, TypeExpr};
use ragwort_typechk::{Config, Library, Problem, Problems};
use ragwort_wasm_engine::Engine;
use ragwort_wasm_wasmtime::Wasmtime;

use crate::cache::Cache;
use crate::danger::Dangers;
use crate::known::{Known, KnownType};
use crate::translate::{Reader, Translated, Translator};

/// Why a session cannot go on. A mistake in a module is no such error: see [`Verdict::Wrong`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionError(pub String);

impl fmt::Display for SessionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for SessionError {}

impl From<Fault> for SessionError {
    fn from(fault: Fault) -> Self {
        Self(format!("the runtime failed: {fault}"))
    }
}

/// A message about a place in a file. The line and the column start at 1, and are `None` if the message is about the whole module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located {
    pub place: Option<(usize, usize)>,
    pub message: String,
}

impl fmt::Display for Located {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some((line, column)) = self.place {
            write!(formatter, "{line}:{column}: ")?;
        }
        formatter.write_str(&self.message)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The module has no typed code, and uses that of other modules only as untyped code may.
    Untyped,
    /// The kernel confirmed the types.
    Confirmed,
    /// The checker found no mistake, but the kernel does not know these parts of the code yet. So a mistake of the checker would go unseen.
    Unconfirmed(Vec<Located>),
    Wrong(Vec<Located>),
}

/// What [`Session`] found out about a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub file: String,
    pub verdict: Verdict,
    /// The places with an operation that can break the types of the program. They are no mistakes.
    pub dangers: Vec<Located>,
}

impl Report {
    pub fn is_wrong(&self) -> bool {
        matches!(self.verdict, Verdict::Wrong(_))
    }
}

/// Shows a report as a compiler does, with a line for each problem.
impl fmt::Display for Report {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let file = &self.file;
        self.verdict_line(formatter)?;
        if !self.dangers.is_empty() {
            write!(formatter, "\n{file}: the types do not hold if these places break them:")?;
        }
        for located in &self.dangers {
            write!(formatter, "\n{file}:{located}")?;
        }
        Ok(())
    }
}

impl Report {
    fn verdict_line(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let file = &self.file;
        match &self.verdict {
            Verdict::Untyped => write!(formatter, "{file}: ok, no typed code"),
            Verdict::Confirmed => write!(formatter, "{file}: ok"),
            Verdict::Unconfirmed(missing) => {
                write!(formatter, "{file}: ok, but the kernel could not confirm it")?;
                for located in missing {
                    write!(formatter, "\n{file}:{located}")?;
                }
                Ok(())
            }
            Verdict::Wrong(problems) => {
                for (index, located) in problems.iter().enumerate() {
                    if index > 0 {
                        writeln!(formatter)?;
                    }
                    write!(formatter, "{file}:{located}")?;
                }
                Ok(())
            }
        }
    }
}

/// The runtime, compiled for this machine. That is most of the work of a start, and any number of sessions can use it.
pub struct Compiled {
    engine: Wasmtime,
    module: <Wasmtime as Engine>::Module,
}

impl Compiled {
    /// Compiles `asset`, the bytes of `ragwort_wasm_gc.wasm`.
    pub fn new(asset: &[u8]) -> Result<Self, SessionError> {
        let engine = Wasmtime::new().map_err(|error| SessionError(error.to_string()))?;
        let module = engine.load(asset).map_err(|error| SessionError(error.to_string()))?;
        Ok(Self { engine, module })
    }

    /// The same, but only compiles `asset` if `cache` does not have it.
    pub fn cached(asset: &[u8], cache: &Cache) -> Result<Self, SessionError> {
        let engine = Wasmtime::new().map_err(|error| SessionError(error.to_string()))?;
        let module = cache.load(&engine, asset).map_err(|error| SessionError(error.to_string()))?;
        Ok(Self { engine, module })
    }
}

/// Reads modules in the order in which they require each other.
///
/// The code of the modules runs in the runtime's sandbox, with a limit on its time and memory and without any function of a host.
pub struct Session {
    runtime: Runtime<Wasmtime>,
    /// The table in which `require` finds modules.
    libraries: Root,
    library: Library,
    /// What the definition files say about the libraries.
    definitions: Definitions,
    known: Known,
    /// The modules that were added.
    modules: HashSet<String>,
    /// The table types and enums of those modules, in the order of [`Known::table_type`]. Two types can have the same name, so only the values tell them apart.
    types: Vec<Root>,
}

impl Session {
    /// The memory of the runtime.
    const HEAP: u32 = 256 << 20;
    /// The fuel for each load, expansion or run. An endless loop takes some seconds to use it up.
    const FUEL: u64 = 1 << 30;
    /// The stack of the thread that checks a module: the checker recurses, up to a limit of its own.
    const STACK: usize = 256 << 20;

    /// Starts a runtime and loads the libraries of Scheme.
    pub fn start(compiled: &Compiled) -> Result<Self, SessionError> {
        let mut runtime = Runtime::start(&compiled.engine, &compiled.module, Self::HEAP, &HostFunctions::new()).map_err(|error| SessionError(error.to_string()))?;
        let mut host = runtime.host()?;
        // Little of this code runs, mostly macros. Bytecode of the libraries loads many times faster than machine code.
        host.set_compiler_options(&CompilerOptions { tier: Tier::Bytecode, ..CompilerOptions::DEFAULT })?;
        let table = host.push_table()?;
        let libraries = host.root_slot(table)?;
        let library = Library::load().map_err(|problem| SessionError(format!("the types of the libraries: {problem}")))?;
        let definitions = Definitions::standard().map_err(|problem| SessionError(format!("the definitions of the libraries: {problem}")))?;
        let mut session = Self { runtime, libraries, library, definitions, known: Known::default(), modules: HashSet::new(), types: Vec::new() };
        for &(name, source) in MODULES.iter().chain([&SCHEME]) {
            if let Err(problem) = session.load(name, name, source, &[])? {
                return Err(SessionError(format!("the library `{name}` does not load: {problem}")));
            }
        }
        Ok(session)
    }

    /// Checks the module `name` with the text `source`, and then loads and runs it for the modules that require it. `file` is for messages.
    pub fn add(&mut self, name: &str, file: &str, source: &str) -> Result<Report, SessionError> {
        if Translator::is_library(name) {
            return Err(SessionError(format!("`{name}` is the name of a library")));
        }
        let known = self.known.clone();
        let added = self.add_checked(name, file, source);
        if matches!(&added, Ok(report) if !report.is_wrong()) {
            self.modules.insert(name.to_string());
        } else {
            self.known = known;
        }
        added
    }

    fn add_checked(&mut self, name: &str, file: &str, source: &str) -> Result<Report, SessionError> {
        let (report, types) = self.report(name, file, source)?;
        if report.is_wrong() {
            return Ok(report);
        }
        match self.load(name, file, source, &types)? {
            Ok(()) => Ok(report),
            Err(problem) => Ok(Report { file: file.to_string(), verdict: Verdict::Wrong(vec![problem]), dangers: Vec::new() }),
        }
    }

    /// Checks the module `name` with the text `source`. Its macros run, but its code does not, and no other module can require it.
    pub fn check(&mut self, name: &str, file: &str, source: &str) -> Result<Report, SessionError> {
        let known = self.known.clone();
        let report = self.report(name, file, source);
        self.known = known;
        Ok(report?.0)
    }

    /// Checks a module, and returns the types of tables that it defines too.
    fn report(&mut self, name: &str, file: &str, source: &str) -> Result<(Report, Vec<TypeDeclaration>), SessionError> {
        // Types and variables are known by the names of their modules.
        if self.modules.contains(name) {
            return Err(SessionError(format!("there is another module `{name}`")));
        }
        let file_name = file.to_string();
        let expanded = match self.expand(name, file, source)? {
            Ok(expanded) => expanded,
            Err(problem) => return Ok((Report { file: file_name, verdict: Verdict::Wrong(vec![problem]), dangers: Vec::new() }, Vec::new())),
        };
        let mut verdict = self.judge(&expanded, file, source)?;
        let found = Dangers::find(&expanded, file, &self.definitions);
        let mistakes = Judged::located(found.mistakes, source);
        if let Verdict::Wrong(problems) = &mut verdict {
            problems.extend(mistakes);
        } else if !mistakes.is_empty() {
            verdict = Verdict::Wrong(mistakes);
        }
        let dangers = if matches!(verdict, Verdict::Wrong(_)) {
            Vec::new()
        } else {
            Judged::located(found.places, source)
        };
        Ok((Report { file: file_name, verdict, dangers }, expanded.types))
    }

    fn expand(&mut self, name: &str, file: &str, source: &str) -> Result<Result<ExpandedModule, Located>, SessionError> {
        let mut host = self.runtime.host()?;
        host.set_fuel(Self::FUEL)?;
        let libraries = host.push_root(&self.libraries)?;
        match host.expand(name, &[(file, source)], libraries, &[])? {
            Expanded::Data(data) => match ExpandedModule::read(&mut host, &data, &self.types) {
                Ok(module) => Ok(Ok(module)),
                Err(error) => Err(SessionError(error.to_string())),
            },
            Expanded::Failed(error) => Ok(Err(Self::load_problem(&mut host, &error)?)),
        }
    }

    fn load_problem(host: &mut Host<'_>, error: &Root) -> Result<Located, SessionError> {
        let error = host.push_root(error)?;
        let problem = host.load_problem(error)?;
        let place = problem.place.map(|place| (place.line as usize, place.column as usize));
        Ok(Located { place, message: problem.message })
    }

    /// Loads and runs a module that later ones can require. `types` are the types of tables that it defines.
    fn load(&mut self, name: &str, file: &str, source: &str, types: &[TypeDeclaration]) -> Result<Result<(), Located>, SessionError> {
        let mut host = self.runtime.host()?;
        host.set_fuel(Self::FUEL)?;
        let libraries = host.push_root(&self.libraries)?;
        let chunk = match host.load(name, &[(file, source)], libraries, &[])? {
            Loaded::Compiled(chunk) => chunk,
            Loaded::Failed(error) => return Ok(Err(Self::load_problem(&mut host, &error)?)),
        };
        let main = host.main_coroutine()?;
        match host.run_in_coroutine(&main, 0)? {
            RunResult::Returned(_) => {}
            RunResult::Raised(raised) => {
                let report = host.render_raised(&raised)?;
                return Ok(Err(Located { place: None, message: format!("the module raised an error when it ran: {report}") }));
            }
            RunResult::Yielded(_) | RunResult::HostYielded(_) => return Ok(Err(Located { place: None, message: "the module yielded when it ran".to_string() })),
        }
        // The stack of the run is gone with its host.
        let mut host = self.runtime.host()?;
        // The expansion had types of its own, and these are the ones that other modules see.
        let mut roots = Vec::with_capacity(types.len());
        for declared in types {
            let slot = host.push_variable(&chunk.module, declared.type_slot.0)?;
            match slot {
                Some(slot) if host.base().slot(slot)?.kind() == Kind::TableType => roots.push(host.root_slot(slot)?),
                _ => return Err(SessionError(format!("internal error, please report it: `{}` has no type in the loaded module", declared.name))),
            }
        }
        let libraries = host.push_root(&self.libraries)?;
        let key = host.push_string(name)?;
        let module = host.push_root(&chunk.module)?;
        host.table_set(libraries, key, module)?;
        for (declared, root) in types.iter().zip(roots) {
            self.types.push(root);
            self.known.add_table_type(KnownType {
                module: name.to_string(),
                type_slot: declared.type_slot.0,
                test: declared.test.0,
                test_name: format!("{}?", declared.name),
            });
        }
        Ok(Ok(()))
    }

    // Types

    fn judge(&mut self, expanded: &ExpandedModule, file: &str, source: &str) -> Result<Verdict, SessionError> {
        let (library, definitions, known) = (&self.library, &self.definitions, &mut self.known);
        // The scope ends with the thread, whose stack has room for code that is nested as deeply as the checker allows.
        let judged = std::thread::scope(|scope| {
            let thread = std::thread::Builder::new().stack_size(Self::STACK).spawn_scoped(scope, || Judge { library, definitions, known }.judge(expanded, file));
            thread.map(|thread| thread.join())
        });
        match judged {
            Ok(Ok(judged)) => Ok(judged.verdict(source)),
            Ok(Err(_)) => Err(SessionError("internal error, please report it: the checker panicked".to_string())),
            Err(error) => Err(SessionError(format!("cannot start a thread: {error}"))),
        }
    }
}

/// A [`Verdict`] whose problems have places in bytes.
enum Judged {
    Untyped,
    Confirmed,
    Unconfirmed(Vec<Problem>),
    Wrong(Vec<Problem>),
}

impl Judged {
    fn verdict(self, source: &str) -> Verdict {
        match self {
            Self::Untyped => Verdict::Untyped,
            Self::Confirmed => Verdict::Confirmed,
            Self::Unconfirmed(problems) => Verdict::Unconfirmed(Self::located(problems, source)),
            Self::Wrong(problems) => Verdict::Wrong(Self::located(problems, source)),
        }
    }

    fn located(problems: Vec<Problem>, source: &str) -> Vec<Located> {
        let mut located = Vec::with_capacity(problems.len());
        for problem in problems {
            let mut place = None;
            // No code stands at the very start with no length.
            if problem.span.end > 0
                && let Some(before) = source.get(..problem.span.start)
            {
                let line = before.bytes().filter(|byte| *byte == b'\n').count() + 1;
                let column = before.chars().rev().take_while(|letter| *letter != '\n').count() + 1;
                place = Some((line, column));
            }
            located.push(Located { place, message: problem.message });
        }
        located
    }
}

/// Checks one module.
struct Judge<'s> {
    library: &'s Library,
    definitions: &'s Definitions,
    known: &'s mut Known,
}

impl Judge<'_> {
    fn judge(self, expanded: &ExpandedModule, file: &str) -> Judged {
        // The translation for the older checker adds the structs of the module again.
        let mut before = self.known.clone();
        let translated = match Translator::translate(Reader::Kernel, expanded, file, self.library.builtins(), self.known) {
            Ok(translated) => translated,
            Err(problems) => return Judged::Wrong(problems),
        };
        let judged = match self.library.confirm(&translated.module, self.definitions) {
            Ok(confirmed) => {
                let is_typed = translated.typed || confirmed.items > 0;
                self.keep(expanded, &translated, Some(&confirmed));
                return if is_typed {
                    Judged::Confirmed
                } else {
                    Judged::Untyped
                };
            }
            Err(Problems(problems)) if problems.iter().any(Problem::is_unsupported) => match self.check_old(expanded, file, &mut before) {
                Ok(()) => Judged::Unconfirmed(problems.into_iter().filter(Problem::is_unsupported).collect()),
                Err(problems) => Judged::Wrong(problems),
            },
            Err(Problems(problems)) => Judged::Wrong(problems),
        };
        self.keep(expanded, &translated, None);
        judged
    }

    /// Lets the older checker judge a module. It knows more of the language, and nothing checks its work.
    fn check_old(&self, expanded: &ExpandedModule, file: &str, known: &mut Known) -> Result<(), Vec<Problem>> {
        let translated = Translator::translate(Reader::Old, expanded, file, self.library.builtins(), known)?;
        match self.library.check(&translated.module, Config::default()) {
            Ok(_) => Ok(()),
            Err(Problems(problems)) => Err(problems),
        }
    }

    /// Keeps the types of the module's variables for the modules that import them. Without `confirmed`, only the types that are written are known.
    fn keep(self, expanded: &ExpandedModule, translated: &Translated, confirmed: Option<&Confirmed>) {
        let numbers = (0..).zip(translated.numbers.iter().copied()).collect();
        for item in &translated.module.items {
            let Item::Define { global: GlobalId(slot), ty, .. } = item else { continue };
            let ty: Option<TypeExpr> = match confirmed {
                Some(confirmed) => confirmed.written.get(*slot as usize).cloned().flatten(),
                None => ty.clone(),
            };
            self.known.set_variable(&expanded.name, *slot, ty.and_then(|ty| Known::renumbered(&ty, &numbers)));
        }
    }
}
