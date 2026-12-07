//! Loads and runs files and modules specified on the command line.
//!
//! [`Program`] owns an arena holding the Scheme libraries and the `repl` module. Required modules are
//! loaded lazily from their configured directories and executed immediately so dependents can compile
//! against their exports.
//!
//! # Lazy dependency loading
//!
//! Each module builds in a single arena step and expects its dependencies to have already run. If a
//! build hits an unloaded `require`, it aborts, loads and runs that dependency, and retries the
//! original build. Module thunks execute one arena step at a time between builds so GC keeps up.
//!
//! # Images
//!
//! [`Program::save_image`] snapshots the symbol table, `scheme`, and all loaded modules (including
//! Scheme libraries); [`Program::from_image`] restores that state without re-running them. See
//! [`ragwort_modules_core::image`].
//!
//! # The REPL
//!
//! Each REPL input compiles as its own module exporting all definitions and implicitly requiring
//! `repl` plus all prior inputs:
//!
//! - Definitions are visible to later inputs (later definitions shadow earlier ones).
//! - Unfiltered `(require ...)` modules propagate to later inputs; filtered imports (`only-in`, etc.)
//!   stay local to that input.
//! - Earlier bindings cannot be mutated with `set!` (imported bindings are immutable).
//! - Macros are scoped to the input that defines them.

#[cfg(test)]
#[path = "tests/program.rs"]
mod tests;

use std::hash::{BuildHasher, Hasher, RandomState};
use std::path::{Path, PathBuf};

use ragwort_front::module::{Loaded, Resolver};
use ragwort_modules_core::image::{self, ImageError};
use ragwort_front::{Backend, Callable};
use ragwort_modules_core::{Error, Located, Source, library_of, load_with, scheme};
use ragwort_printer_scheme::{Mode, render, to_string};
use ragwort_reader_scheme::{ErrorKind, Reader};
use ragwort_types::gc::image::{LoadError, SaveError};
use ragwort_types::gc::{Arena, Gc, Mutation, REGION, Root, StepError, Value, ValueRoot};
use ragwort_types::pair::Pairs;
use ragwort_types::string::{Strings, chars, from_str};
use ragwort_types::symbol::{Symbol, Symbols};
use ragwort_types::syntax::{Syntax, SyntaxKind, SyntaxSession};
use ragwort_vm::objects::Module;
use ragwort_vm::report::Report;
use ragwort_vm::{IntrinsicTable, Fault, MIN_SEGMENT, Machine, Outcome};

use crate::args::{ModuleDir, is_source};
use crate::{listing, output};

/// The default memory limit of a program, in bytes: the capacity of the object region.
pub const HEAP: usize = REGION;
/// The maximum length, in bytes, of the text shown for a result or a raised value.
const SHOWN: usize = 1 << 16;
const OUT_OF_MEMORY: &str = "out of memory";
/// The message of a step that failed because live data fills the heap. See [`StepError::OutOfMemoryCollectionFailed`].
const HEAP_FULL: &str = "out of memory: live data fills the heap";

/// A file of a module: its path and its text.
struct SourceFile {
    path: PathBuf,
    text: String,
}

/// Configured module directories and loading state.
struct Modules {
    dirs: Vec<ModuleDir>,
    /// Loaded and executed `(name, module)` pairs.
    loaded: Vec<(String, Root<Module>)>,
    /// Unloaded module name that caused the current build to stop.
    wanted: Option<String>,
    /// Collected error messages, in order.
    errors: Vec<String>,
    /// Collected warnings (also printed to stderr as each module builds).
    warnings: Vec<String>,
    /// Accumulated bytecode listing when [`Program::list`] is enabled.
    listing: Option<String>,
}

/// Compiled module whose top-level `thunks` have not yet executed.
struct Built {
    thunks: Vec<ValueRoot>,
    module: Root<Module>,
}

/// Reason a module build did not complete.
enum Missed {
    /// Stopped at an unloaded `require`: `(module_name, diagnostic_at_require)`.
    Needs(String, String),
    /// Build failed; diagnostics are in `Modules::errors`.
    Failed,
}

/// Module queued for loading; `asked` is the diagnostic at the `require` that requested it, if any.
struct Pending {
    name: String,
    files: Vec<SourceFile>,
    asked: Option<String>,
}


pub struct Program {
    arena: Arena,
    symbols: ValueRoot,
    scheme_module: Root<Module>,
    modules: Modules,
    /// Modules implicitly required by REPL inputs (`repl`, prior inputs, and unfiltered required modules).
    inputs: Vec<Root<Module>>,
    required: Vec<String>,
    /// If `true`, use the quick compiler for all modules (not just REPL inputs).
    quick: bool,
    /// If `true`, [`Program::run_file`] prints each top-level form's value.
    show: bool,
    /// Reusable VM instance shared across thunks once initialized (see [`run`]).
    machine: Option<Machine>,
}

/// Returns the text of `node` if `node` is an identifier or a string literal, and `None` otherwise.
fn name_of<'gc>(mc: &Mutation<'gc>, node: Syntax<'gc>) -> Option<String> {
    let (strings, datum) = (Strings::new(mc), node.datum(mc));
    let name = match node.kind(mc)? {
        SyntaxKind::Identifier => Symbol::of(datum)?.name(mc),
        SyntaxKind::Literal => strings.string(datum)?,
        _ => return None,
    };
    Some(chars(&strings, name).collect())
}

/// Require-spec filter keywords; lists starting with any other head are spec groups.
const FILTERS: [&str; 4] = ["only-in", "except-in", "prefix-in", "rename-in"];

/// Extracts unfiltered module names required by `text` (including inside spec groups), skipping filtered imports.
fn required_by<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, text: &str) -> Vec<String> {
    let mut names = Vec::new();
    let Ok(session) = SyntaxSession::new(mc, text) else { return names };
    let Ok(reader) = Reader::new(mc, symbols, &session) else { return names };
    for node in reader.flatten() {
        if node.kind(mc) != Some(SyntaxKind::List) {
            continue;
        }
        let mut items = Pairs::new(mc).elements(node.datum(mc)).filter_map(Syntax::of);
        if items.next().and_then(|head| name_of(mc, head)).as_deref() != Some("require") {
            continue;
        }
        // The specs still to look at, with the next one last.
        let mut specs: Vec<Syntax<'gc>> = items.collect();
        specs.reverse();
        while let Some(spec) = specs.pop() {
            if let Some(name) = name_of(mc, spec) {
                names.push(name);
                continue;
            }
            if spec.kind(mc) != Some(SyntaxKind::List) {
                continue;
            }
            let members: Vec<Syntax<'gc>> = Pairs::new(mc).elements(spec.datum(mc)).filter_map(Syntax::of).collect();
            let filter = members.first().is_some_and(|&head| head.kind(mc) == Some(SyntaxKind::Identifier) && name_of(mc, head).is_some_and(|word| FILTERS.contains(&word.as_str())));
            if !filter {
                specs.extend(members.into_iter().rev());
            }
        }
    }
    names
}

/// Returns whether a `require` form of `files` names `library` or the `scheme` module anywhere, also inside a filter or a group.
fn requires<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, files: &[SourceFile], library: &str) -> bool {
    for file in files {
        let Ok(session) = SyntaxSession::new(mc, &file.text) else { continue };
        let Ok(reader) = Reader::new(mc, symbols, &session) else { continue };
        for node in reader.flatten() {
            if node.kind(mc) != Some(SyntaxKind::List) {
                continue;
            }
            let mut items = Pairs::new(mc).elements(node.datum(mc)).filter_map(Syntax::of);
            if !items.next().and_then(|head| name_of(mc, head)).is_some_and(|head| head == "require") {
                continue;
            }
            let mut parts: Vec<Syntax<'gc>> = items.collect();
            while let Some(part) = parts.pop() {
                if name_of(mc, part).is_some_and(|name| name == library || name == "scheme") {
                    return true;
                }
                if part.kind(mc) == Some(SyntaxKind::List) {
                    parts.extend(Pairs::new(mc).elements(part.datum(mc)).filter_map(Syntax::of));
                }
            }
        }
    }
    false
}

/// Returns a hint naming the Scheme library providing an unbound identifier, if neither that library nor `scheme` is required.
fn missing_library<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, files: &[SourceFile], failed: &Located) -> Option<String> {
    let (start, end) = failed.error.unbound()?;
    let file = match failed.file {
        Some(index) => files.get(index),
        None => files.first().filter(|_| files.len() == 1),
    }?;
    let name = file.text.get(start as usize..end as usize)?;
    let library = library_of(name)?;
    if requires(mc, symbols, files, library) {
        return None;
    }
    Some(format!("`{name}` is in `{library}`, which is not required"))
}

/// Returns the one-based line and column of byte `offset` in `text`.
fn place(text: &str, offset: u32) -> (usize, usize) {
    let before = &text.as_bytes()[..(offset as usize).min(text.len())];
    let line = before.iter().filter(|&&byte| byte == b'\n').count() + 1;
    let column = before.iter().rev().take_while(|&&byte| byte != b'\n').count() + 1;
    (line, column)
}

/// Formats the error `failed` of the module `name`, whose files are `files`, as `file:line:column: message`.
fn describe(name: &str, files: &[SourceFile], failed: &Located) -> String {
    let (what, start) = match &failed.error {
        Error::Read(error) => (error.kind.to_string(), Some(error.start)),
        Error::Expand(error) => (error.kind.to_string(), Some(error.start)),
        Error::Compile(error) => (error.to_string(), error.start()),
    };
    let file = match failed.file {
        Some(index) => files.get(index),
        None => files.first().filter(|_| files.len() == 1),
    };
    match (file, start) {
        (Some(file), Some(start)) => {
            let (line, column) = place(&file.text, start);
            format!("{}:{line}:{column}: {what}", file.path.display())
        }
        (Some(file), None) => format!("{}: {what}", file.path.display()),
        (None, _) => format!("module {name}: {what}"),
    }
}

fn shown<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> String {
    to_string(mc, value, Mode::Write, SHOWN).unwrap_or_else(|_| "...".to_string())
}

fn fault(fault: Fault) -> String {
    format!("error: {}", Fault::KINDS[fault.kind()])
}

/// The outcome of running a machine.
enum Ran<'gc> {
    More,
    Done(Value<'gc>),
    Failed(String),
}

fn ran<'gc>(mc: &Mutation<'gc>, outcome: Result<Outcome<'gc>, Fault>) -> Ran<'gc> {
    match outcome {
        Ok(Outcome::Paused) => Ran::More,
        Ok(Outcome::Done(value)) => Ran::Done(value),
        Ok(Outcome::Raised(raised)) => Ran::Failed(render(mc, &Report::of(mc, raised), SHOWN)),
        Ok(Outcome::Yielded(_)) => Ran::Failed("error: a yield with nothing to resume it".to_string()),
        Ok(Outcome::Deferred(_)) => Ran::Failed("error: a host call that's never answered".to_string()),
        Err(error) => Ran::Failed(fault(error)),
    }
}

/// Reads the source files in `folder`, in the order of their paths.
fn read_folder(folder: &Path) -> Result<Vec<SourceFile>, String> {
    let mut paths = Vec::new();
    for entry in std::fs::read_dir(folder).map_err(|error| format!("{}: {error}", folder.display()))? {
        let path = entry.map_err(|error| format!("{}: {error}", folder.display()))?.path();
        if path.is_file() && is_source(&path) {
            paths.push(path);
        }
    }
    paths.sort();
    if paths.is_empty() {
        return Err(format!("{}: no .rg files", folder.display()));
    }
    paths.iter().map(|path| read_file(path)).collect()
}

fn read_file(path: &Path) -> Result<SourceFile, String> {
    if !is_source(path) {
        return Err(format!("{}: not a .rg file", path.display()));
    }
    let text = std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    Ok(SourceFile { path: path.to_path_buf(), text })
}

/// Compilation inputs for a single module: name, visible `rg/intr` groups, source files, and compiler backend.
struct Plan<'p> {
    name: &'p str,
    intrinsics: &'static [&'static IntrinsicTable],
    files: &'p [SourceFile],
    backend: &'static dyn Backend,
}

/// Compiles the module described by `plan`. Records errors in `modules.errors`, or returns
/// `Err(Missed::Needs)` if it hits an unloaded `require`.
fn load_module<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, modules: &mut Modules, plan: &Plan<'_>, implicit: &[Gc<'gc, Module>]) -> Result<Loaded<'gc>, Missed> {
    let Plan { name, intrinsics, files, backend } = *plan;
    let mut sessions = Vec::with_capacity(files.len());
    for file in files {
        let Ok(session) = SyntaxSession::named(mc, &file.path.to_string_lossy(), &file.text) else {
            modules.errors.push(OUT_OF_MEMORY.to_string());
            return Err(Missed::Failed);
        };
        sessions.push(session);
    }
    let parts: Vec<&SyntaxSession> = sessions.iter().collect();
    let callable = Callable::new(output::GROUPS, intrinsics);
    let source = Source { name, callable, printer: Some(&ragwort_printer_scheme::PRINTER), files: &parts, implicit };
    modules.wanted = None;
    match load_with(mc, symbols, &source, &mut Finder { modules }, backend) {
        Ok(loaded) => {
            // A module's warnings come before anything that it writes when it runs.
            for warning in &loaded.warnings {
                let text = warning.describe(mc);
                output::flush();
                eprintln!("{text}");
                modules.warnings.push(text);
            }
            if let Some(listing) = &mut modules.listing {
                listing::list(mc, name, &loaded.thunks, listing);
            }
            Ok(loaded)
        }
        Err(failed) => {
            let mut message = describe(name, files, &failed);
            // A procedure of Scheme is unbound in a module that does not require its library. A module with implicit modules, such
            // as a REPL input, has every library already.
            if implicit.is_empty()
                && let Some(note) = missing_library(mc, symbols, files, &failed)
            {
                message = format!("{message}: {note}");
            }
            match modules.wanted.take() {
                Some(module) => Err(Missed::Needs(module, message)),
                None => {
                    modules.errors.push(message);
                    Err(Missed::Failed)
                }
            }
        }
    }
}

/// Roots the thunks and the module of `loaded`, so that they stay alive across arena steps until the module has run. Returns `None` if allocation fails.
fn rooted<'gc>(mc: &Mutation<'gc>, loaded: &Loaded<'gc>) -> Option<Built> {
    let mut thunks = Vec::with_capacity(loaded.thunks.len());
    for &thunk in &loaded.thunks {
        thunks.push(ValueRoot::new(mc, thunk).ok()?);
    }
    Some(Built { thunks, module: Root::new(mc, loaded.module).ok()? })
}

/// A `Resolver` that finds required modules among the loaded modules. If a required module is not loaded but the command line gives it a folder,
/// its name is recorded in `Modules::wanted`. The build is then tried again once that module is loaded.
struct Finder<'m> {
    modules: &'m mut Modules,
}

impl<'gc> Resolver<'gc> for Finder<'_> {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        if let Some((_, module)) = self.modules.loaded.iter().find(|(loaded, _)| loaded == name) {
            return module.get(mc).ok();
        }
        if self.modules.dirs.iter().any(|dir| dir.name == name) {
            self.modules.wanted = Some(name.to_string());
        }
        None
    }
}

/// Initializes the symbol table and Scheme libraries in a fresh arena, registering each library in `modules.loaded`.
///
/// Loads from the prebuilt [`ragwort_prebuilt_scheme`] image when its stamp matches; otherwise
/// compiles from source and returns thunks that must be executed.
fn start<'gc>(mc: &Mutation<'gc>, modules: &mut Modules) -> Result<(ValueRoot, Built), String> {
    let (symbols, libraries) = match ragwort_prebuilt_scheme::load(mc) {
        Ok(loaded) => loaded,
        Err(ImageError::Load(LoadError::Stamp)) => {
            let symbols = Symbols::with_seed(mc, RandomState::new().build_hasher().finish()).map_err(|_| OUT_OF_MEMORY.to_string())?;
            (symbols, scheme(mc, symbols).map_err(|error| format!("the libraries of Scheme: {error:?}"))?)
        }
        Err(error) => return Err(format!("the libraries of Scheme: {error:?}")),
    };
    for &(name, module) in &libraries.modules {
        if modules.dirs.iter().any(|dir| dir.name == name) {
            return Err(format!("module `{name}` is already a library of Scheme"));
        }
        modules.loaded.push((name.to_string(), Root::new(mc, module).map_err(|_| OUT_OF_MEMORY.to_string())?));
    }
    let loaded = Loaded { module: libraries.all(), thunks: libraries.thunks, warnings: Vec::new() };
    let built = rooted(mc, &loaded).ok_or_else(|| OUT_OF_MEMORY.to_string())?;
    Ok((ValueRoot::new(mc, symbols.value(mc)).map_err(|_| OUT_OF_MEMORY.to_string())?, built))
}

/// Restores the symbol table, `scheme` module, and all loaded modules from image `bytes`, failing
/// if any image module collides with a configured CLI module directory.
fn restore<'gc>(mc: &Mutation<'gc>, bytes: &[u8], modules: &mut Modules) -> Result<(ValueRoot, Root<Module>), String> {
    fn damaged() -> String {
        "image does not contain valid module data".to_string()
    }
    let roots = image::load_with(mc, output::GROUPS, bytes, [&ragwort_printer_scheme::PRINTER]).map_err(|error| match error {
        ImageError::Intrinsic(name) => format!("image requires unknown intrinsic operation `{name}`"),
        ImageError::Printer(name) => format!("image requires unknown printer `{name}`"),
        ImageError::Load(LoadError::Stamp) => "image was created by a different build of ragwort".to_string(),
        ImageError::Load(LoadError::OutOfMemory) => OUT_OF_MEMORY.to_string(),
        ImageError::Load(_) => "invalid or corrupted ragwort image".to_string(),
    })?;
    let [symbols, scheme_module, named @ ..] = roots.as_slice() else { return Err(damaged()) };
    let scheme_module = scheme_module.downcast::<Module>(mc).ok_or_else(damaged)?;
    let strings = Strings::new(mc);
    for pair in named.chunks(2) {
        let &[name, module] = pair else { return Err(damaged()) };
        let name: String = chars(&strings, strings.string(name).ok_or_else(damaged)?).collect();
        if modules.dirs.iter().any(|dir| dir.name == name) {
            return Err(format!("module `{name}` is already present in the image"));
        }
        let module = module.downcast::<Module>(mc).ok_or_else(damaged)?;
        modules.loaded.push((name, Root::new(mc, module).map_err(|_| OUT_OF_MEMORY.to_string())?));
    }
    Ok((ValueRoot::new(mc, *symbols).map_err(|_| OUT_OF_MEMORY.to_string())?, Root::new(mc, scheme_module).map_err(|_| OUT_OF_MEMORY.to_string())?))
}

/// Runs `thunk` to completion one arena step at a time, passing non-void formatted results to `out`.
///
/// Reuses `machine` across thunks when possible to avoid allocating a fresh stack per thunk during startup.
fn run(arena: &mut Arena, machine: &mut Option<Machine>, thunk: &ValueRoot, mut out: Option<&mut dyn FnMut(&str)>) -> Result<(), String> {
    let earlier = machine.take();
    let mut running = arena.mutate(|mc| {
        let thunk = thunk.get(mc).map_err(|_| "value belongs to another arena".to_string())?;
        // A machine that did not finish cannot be restarted. It is dropped, and a new one takes its place.
        if let Some(mut earlier) = earlier
            && earlier.restart(mc, thunk, &[]).is_ok()
        {
            return Ok(earlier);
        }
        Machine::start(mc, output::GROUPS, MIN_SEGMENT, thunk, &[]).map_err(fault)
    })?;
    loop {
        let step = arena.step(|mc| match ran(mc, running.run(mc)) {
            Ran::More => None,
            Ran::Done(value) => {
                let text = if value != Value::VOID {
                    Some(shown(mc, value))
                } else {
                    None
                };
                Some(Ok(text))
            }
            Ran::Failed(message) => Some(Err(message)),
        });
        match step {
            Err(StepError::OutOfMemory) => return Err(format!("error: {OUT_OF_MEMORY}")),
            Err(StepError::OutOfMemoryCollectionFailed) => return Err(format!("error: {HEAP_FULL}")),
            Ok(None) => {}
            Ok(Some(Err(message))) => return Err(message),
            Ok(Some(Ok(text))) => {
                if let (Some(out), Some(text)) = (&mut out, text) {
                    out(&text);
                }
                *machine = Some(running);
                return Ok(());
            }
        }
    }
}

/// Installs the Scheme printer as the arena default for code without a dedicated printer (e.g., Scheme libraries).
fn with_printer<T>(mc: &Mutation<'_>, started: Result<T, String>) -> Result<T, String> {
    let started = started?;
    ragwort_vm::printer::set_arena(mc, &ragwort_printer_scheme::PRINTER).map_err(|_| OUT_OF_MEMORY.to_string())?;
    Ok(started)
}

impl Program {
    /// Creates a program with a memory limit of `heap` bytes. Its code can require the modules of `dirs`, and none of them is loaded yet.
    pub fn new(heap: usize, dirs: Vec<ModuleDir>) -> Result<Self, Vec<String>> {
        let mut arena = Arena::new(heap, 0);
        let mut modules = Modules { dirs, loaded: Vec::new(), wanted: None, errors: Vec::new(), warnings: Vec::new(), listing: None };
        let (symbols, built) = arena.mutate(|mc| with_printer(mc, start(mc, &mut modules))).map_err(|message| vec![message])?;
        let mut machine = None;
        for thunk in &built.thunks {
            run(&mut arena, &mut machine, thunk, None).map_err(|message| vec![format!("the libraries of Scheme: {message}")])?;
        }
        let mut program = Self { arena, symbols, scheme_module: built.module, modules, inputs: Vec::new(), required: Vec::new(), quick: false, show: false, machine };
        let files = [SourceFile { path: "repl.rg".into(), text: output::SOURCE.to_string() }];
        let Some(built) = program.build(output::NAME, output::VISIBLE, &files, false) else { return Err(program.take_errors()) };
        program.inputs.push(built.module.clone());
        program.finish(output::NAME, built).map_err(|message| vec![message])?;
        Ok(program)
    }

    /// Enables or disables the quick compiler for subsequently loaded modules (see [`crate::args`]).
    pub fn set_quick(&mut self, quick: bool) {
        self.quick = quick;
    }

    /// Enables or disables printing each top-level form's value in [`Program::run_file`] (see [`crate::args`]).
    pub fn set_show(&mut self, show: bool) {
        self.show = show;
    }

    fn take_errors(&mut self) -> Vec<String> {
        std::mem::take(&mut self.modules.errors)
    }

    /// Attempts to compile `name` from `files`, stopping at the first unloaded `require`.
    /// When `input` is `true` (REPL mode), implicitly requires `scheme` and prior `inputs`.
    fn attempt(&mut self, name: &str, intrinsics: &'static [&'static IntrinsicTable], files: &[SourceFile], input: bool) -> Result<Built, Missed> {
        let Self { arena, symbols, scheme_module, modules, inputs, quick, .. } = self;
        // The REPL's inputs are compiled by the quick compiler, and so is everything else with `--quick`.
        let backend: &'static dyn Backend = if input || *quick {
            &ragwort_quick::Quick
        } else {
            &ragwort_compiler::Compiler
        };
        let implicit: &[Root<Module>] = if input {
            inputs
        } else {
            &[]
        };
        let built = arena.mutate(|mc| {
            let symbols = symbols.get(mc).ok().and_then(Symbols::of);
            let (Some(symbols), Ok(scheme_module)) = (symbols, scheme_module.get(mc)) else { return Ok(None) };
            let mut required = Vec::with_capacity(implicit.len() + 1);
            if input {
                required.push(scheme_module);
            }
            for module in implicit {
                let Ok(module) = module.get(mc) else { return Ok(None) };
                required.push(module);
            }
            let plan = Plan { name, intrinsics, files, backend };
            let loaded = load_module(mc, symbols, modules, &plan, &required)?;
            Ok(rooted(mc, &loaded))
        })?;
        built.ok_or_else(|| {
            modules.errors.push(OUT_OF_MEMORY.to_string());
            Missed::Failed
        })
    }

    /// Builds the module `name` from `files`. Each module that it requires and that is not
    /// loaded yet is loaded first.
    fn build(&mut self, name: &str, intrinsics: &'static [&'static IntrinsicTable], files: &[SourceFile], input: bool) -> Option<Built> {
        loop {
            match self.attempt(name, intrinsics, files, input) {
                Ok(built) => return Some(built),
                Err(Missed::Failed) => return None,
                Err(Missed::Needs(module, asked)) => self.ensure(module, Some(asked))?,
            }
        }
    }

    /// Runs the built module `name` and records it as loaded, so that later code can require it.
    fn finish(&mut self, name: &str, built: Built) -> Result<(), String> {
        for thunk in &built.thunks {
            run(&mut self.arena, &mut self.machine, thunk, None).map_err(|message| format!("module {name}: {message}"))?;
        }
        self.modules.loaded.push((name.to_string(), built.module));
        Ok(())
    }

    /// Loads and runs `name` and any unloaded transitive dependencies. If loading fails, appends
    /// `asked` (the requiring site's diagnostic) to `modules.errors`.
    fn ensure(&mut self, name: String, asked: Option<String>) -> Option<()> {
        let mut pending: Vec<Pending> = Vec::new();
        let mut next = Some((name, asked));
        // The loop yields the `asked` message of the module that could not be loaded, if that module was not added to `pending`.
        let asked = loop {
            if let Some((name, asked)) = next.take() {
                if pending.iter().any(|module| module.name == name) {
                    let through: Vec<&str> = pending.iter().map(|module| &*module.name).collect();
                    self.modules.errors.push(format!("module {name}: circular dependency via {}", through.join(", ")));
                    break asked;
                }
                let folder = self.modules.dirs.iter().find(|dir| dir.name == name).map(|dir| dir.folder.clone());
                match folder.as_deref().map(read_folder) {
                    Some(Ok(files)) => pending.push(Pending { name, files, asked }),
                    Some(Err(message)) => {
                        self.modules.errors.push(message);
                        break asked;
                    }
                    None => {
                        self.modules.errors.push(format!("module {name}: no directory configured"));
                        break asked;
                    }
                }
            }
            let Some(module) = pending.last() else { return Some(()) };
            match self.attempt(&module.name, &[], &module.files, false) {
                Ok(built) => {
                    if let Err(message) = self.finish(&module.name, built) {
                        self.modules.errors.push(message);
                        break None;
                    }
                    pending.pop();
                }
                Err(Missed::Failed) => break None,
                Err(Missed::Needs(module, asked)) => next = Some((module, Some(asked))),
            }
        };
        self.modules.errors.extend(asked);
        self.modules.errors.extend(pending.into_iter().rev().filter_map(|module| module.asked));
        None
    }

    /// Creates a program that starts from the state in the image `bytes`. Its code can also require the modules of
    /// `dirs`.
    pub fn from_image(heap: usize, dirs: Vec<ModuleDir>, bytes: &[u8]) -> Result<Self, Vec<String>> {
        let mut arena = Arena::new(heap, 0);
        let mut modules = Modules { dirs, loaded: Vec::new(), wanted: None, errors: Vec::new(), warnings: Vec::new(), listing: None };
        let (symbols, scheme_module) = arena.mutate(|mc| with_printer(mc, restore(mc, bytes, &mut modules))).map_err(|message| vec![message])?;
        let repl = modules.loaded.iter().find(|(name, _)| name == output::NAME).map(|(_, module)| module.clone());
        let Some(repl) = repl else { return Err(vec![format!("an image without the `{}` module", output::NAME)]) };
        Ok(Self { arena, symbols, scheme_module, modules, inputs: vec![repl], required: Vec::new(), quick: false, show: false, machine: None })
    }

    /// Saves the symbol table, the `scheme` module and every loaded module as an image that
    /// [`Program::from_image`] accepts.
    pub fn save_image(&mut self) -> Result<Vec<u8>, Vec<String>> {
        let Self { arena, symbols, scheme_module, modules, .. } = self;
        arena.collect();
        let saved = arena.mutate(|mc| {
            let strings = Strings::new(mc);
            let mut roots = vec![symbols.get(mc).ok()?, Value::object(mc, scheme_module.get(mc).ok()?)];
            for (name, module) in &modules.loaded {
                roots.push(from_str(&strings, name).ok()?.value());
                roots.push(Value::object(mc, module.get(mc).ok()?));
            }
            Some(image::save_with(mc, output::GROUPS, &roots))
        });
        match saved {
            None => Err(vec![OUT_OF_MEMORY.to_string()]),
            Some(Ok(bytes)) => Ok(bytes),
            Some(Err(SaveError::Host(_) | SaveError::Frozen(_))) => Err(vec!["a module holds a value of the host's, which an image can't hold".to_string()]),
            Some(Err(SaveError::Unnumbered | SaveError::Busy)) => Err(vec!["a module holds a value that an image can't hold".to_string()]),
        }
    }

    /// Starts keeping the bytecode listing of each module that is loaded from now on. [`Program::take_listing`] returns the listing.
    pub fn list(&mut self) {
        self.modules.listing = Some(String::new());
    }

    pub fn take_listing(&mut self) -> String {
        self.modules.listing.take().unwrap_or_default()
    }

    /// Loads every module that the command line names and that is not loaded yet.
    pub fn load_all(&mut self) -> Result<(), Vec<String>> {
        let names: Vec<String> = self.modules.dirs.iter().map(|dir| dir.name.clone()).collect();
        for name in names {
            let loaded = self.modules.loaded.iter().any(|(loaded, _)| *loaded == name);
            if !loaded && self.ensure(name, None).is_none() {
                return Err(self.take_errors());
            }
        }
        Ok(())
    }

    /// Loads the file at `path` as a module named after the file's stem, and runs it if `running` is true.
    pub fn run_file(&mut self, path: &Path, running: bool) -> Result<(), Vec<String>> {
        let file = read_file(path).map_err(|message| vec![message])?;
        let name = path.file_stem().map_or_else(|| "main".to_string(), |stem| stem.to_string_lossy().into_owned());
        let Some(built) = self.build(&name, &[], &[file], false) else { return Err(self.take_errors()) };
        fn shown(text: &str) {
            output::put(&format!("{text}\n"));
        }
        if running {
            for thunk in &built.thunks {
                let out: Option<&mut dyn FnMut(&str)> = if self.show {
                    Some(&mut shown)
                } else {
                    None
                };
                run(&mut self.arena, &mut self.machine, thunk, out).map_err(|message| vec![message])?;
            }
        }
        Ok(())
    }

    /// Returns whether `text` ends inside a list, a string or a block comment, so that more input is expected.
    pub fn unfinished(&mut self, text: &str) -> bool {
        let Self { arena, symbols, .. } = self;
        arena.mutate(|mc| {
            let Some(symbols) = symbols.get(mc).ok().and_then(Symbols::of) else { return false };
            let Ok(session) = SyntaxSession::new(mc, text) else { return false };
            let Ok(reader) = Reader::new(mc, symbols, &session) else { return false };
            for node in reader {
                if let Err(error) = node {
                    return error.kind == ErrorKind::Unclosed;
                }
            }
            false
        })
    }

    /// Runs `text` as the next REPL input. The written form of the value of each form is passed to `out`
    /// as soon as the form has run. A void value is not passed.
    pub fn eval(&mut self, text: &str, out: &mut dyn FnMut(&str)) -> Result<(), Vec<String>> {
        fn file(text: &str) -> SourceFile {
            SourceFile { path: "<input>".into(), text: text.to_string() }
        }
        let name = format!("input-{}", self.inputs.len());
        let files = [file(text), file("(provide (all-defined-out))")];
        let Some(built) = self.build(&name, &[], &files, true) else { return Err(self.take_errors()) };
        let Self { arena, symbols, modules, inputs, required, machine, .. } = self;
        let names = arena.mutate(|mc| symbols.get(mc).ok().and_then(Symbols::of).map_or(Vec::new(), |symbols| required_by(mc, symbols, text)));
        for name in names {
            let found = modules.loaded.iter().find(|(loaded, _)| *loaded == name);
            if let Some((_, module)) = found.filter(|_| !required.contains(&name)) {
                inputs.push(module.clone());
                required.push(name);
            }
        }
        inputs.push(built.module);
        for thunk in &built.thunks {
            run(arena, machine, thunk, Some(&mut *out)).map_err(|message| vec![message])?;
        }
        Ok(())
    }
}
