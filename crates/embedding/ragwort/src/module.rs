//! Modules: how one is described, compiled and run.

use std::borrow::Cow;
use std::rc::{Rc, Weak};

use ragwort_front::Callable;
use ragwort_front::bundle::{Bundle, Requires, Shelf};
use ragwort_front::module::Resolver;
use ragwort_modules_core::{Error as LoadError, Located, Source, library_of, load_located};
use ragwort_static_types::Value;
use ragwort_types::gc::{self, Gc, Handle, Mutation};
use ragwort_types::syntax::SyntaxSession;
use ragwort_vm::objects::Module as ModuleObject;
use ragwort_vm::{Fault, Groups, IntrinsicTable, PrinterDef};

use crate::ragwort::{RawRagwort, SHELF};
use crate::{Error, Ragwort};

/// A source file of a module.
struct File {
    path: Cow<'static, str>,
    text: Cow<'static, str>,
}

/// A module that a new module imports without a `require`.
enum Implicit {
    Prebuilt(String),
    Module(Module),
}

impl Implicit {
    /// Returns the module to import. A prebuilt one is loaded onto `shelf` on first use, if `allowed` lets the module have it.
    fn load<'gc>(&self, mc: &Mutation<'gc>, bundle: &Bundle, shelf: Shelf<'gc>, allowed: Option<&[&str]>) -> Result<Gc<'gc, ModuleObject>, Error> {
        let name = match self {
            Implicit::Module(module) => return module.get(mc),
            Implicit::Prebuilt(name) => name.as_str(),
        };
        if allowed.is_some_and(|allowed| !allowed.contains(&name)) {
            return Err(Error::UnknownModule(name.to_string()));
        }
        match bundle.require(mc, shelf, name) {
            Ok(Some(module)) => Ok(module),
            Ok(None) => Err(Error::UnknownModule(name.to_string())),
            Err(error) => Err(Error::Compile(format!("prebuilt module `{name}` could not be loaded: {error:?}"))),
        }
    }
}

/// A description of a module. [`ModuleBuilder::run`] compiles it and runs its top level.
///
/// ```
/// # use ragwort::ModuleBuilder;
/// let builder = ModuleBuilder::new("bot")
///     .file("bot.rg", "(provide greet) (define (greet) \"hi\")")
///     .implicit_prebuilt("scheme")
///     .allow(["scheme", "scheme/list"]);
/// ```
pub struct ModuleBuilder {
    name: String,
    files: Vec<File>,
    /// Modules in the order they were given. A `require` finds the last one of its name.
    requires: Vec<Module>,
    implicit: Vec<Implicit>,
    /// The prebuilt modules that the module may use. `None` allows every module of the bundle.
    allowed: Option<Vec<String>>,
    intrinsics: &'static [&'static IntrinsicTable],
    printer: Option<&'static PrinterDef>,
}

impl ModuleBuilder {
    /// Starts a module called `name`, with no file.
    pub fn new(name: impl Into<String>) -> Self {
        Self { name: name.into(), files: Vec::new(), requires: Vec::new(), implicit: Vec::new(), allowed: None, intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER) }
    }

    /// Adds a source file. Files are compiled in the order they are added, as one module. `path` names the file in errors.
    pub fn file(mut self, path: impl Into<Cow<'static, str>>, text: impl Into<Cow<'static, str>>) -> Self {
        self.files.push(File { path: path.into(), text: text.into() });
        self
    }

    /// Lets the module require `module` by its name.
    ///
    /// A module given here hides a prebuilt module of the same name, and replaces a module of the same name given before.
    pub fn require(mut self, module: &Module) -> Self {
        self.requires.push(module.clone());
        self
    }

    /// Imports `module` without a `require`. Later imports hide earlier ones, and the module's own definitions hide them all.
    pub fn implicit(mut self, module: &Module) -> Self {
        self.implicit.push(Implicit::Module(module.clone()));
        self
    }

    /// Imports the prebuilt module `name` without a `require`, such as `scheme`. See [`ModuleBuilder::implicit`].
    pub fn implicit_prebuilt(mut self, name: impl Into<String>) -> Self {
        self.implicit.push(Implicit::Prebuilt(name.into()));
        self
    }

    /// Lets the module use only the prebuilt modules named in `names`. By default it may use every module of the bundle.
    pub fn allow<S: Into<String>>(mut self, names: impl IntoIterator<Item = S>) -> Self {
        self.allowed = Some(names.into_iter().map(Into::into).collect());
        self
    }

    /// Sets the extra intrinsic groups that the module's code names with `rg/intr`. The runtime's groups must include them.
    pub fn intrinsics(mut self, tables: &'static [&'static IntrinsicTable]) -> Self {
        self.intrinsics = tables;
        self
    }

    /// Sets the printer of interpolated strings. The default is Scheme's printer. With `None`, every interpolated value must be a string.
    pub fn printer(mut self, printer: Option<&'static PrinterDef>) -> Self {
        self.printer = printer;
        self
    }

    /// Compiles the module in `ragwort` and runs its top level. Returns the module and the value of its last form, or void if it
    /// has none. If either step fails, there is no module.
    pub fn run(self, ragwort: &Ragwort) -> Result<(Module, Value), Error> {
        let raw = ragwort.raw();
        let mut state = raw.state()?;
        let (bundle, groups) = (&*raw.bundle, raw.groups);
        let parts = match state.arena.step(|mc| self.compile(mc, bundle, groups)) {
            Ok(Ok(parts)) => parts,
            Ok(Err(Error::OutOfMemory)) | Err(_) => return Err(state.out_of_memory()),
            Ok(Err(error)) => return Err(error),
        };
        let value = raw.run(&mut state, &parts.thunks)?;
        let module = Compiled { name: self.name, module: parts.module, warnings: parts.warnings, ragwort: Rc::downgrade(raw) };
        Ok((Module(Rc::new(module)), value))
    }

    /// Compiles the module in the arena of `mc`. Its top level does not run yet.
    fn compile<'gc>(&self, mc: &Mutation<'gc>, bundle: &Bundle, groups: Groups) -> Result<Parts, Error> {
        let shelf = Shelf::of(mc, mc.root(SHELF)).ok_or(Error::Fault(Fault::Malformed))?;
        let allowed: Option<Vec<&str>> = self.allowed.as_ref().map(|names| names.iter().map(String::as_str).collect());
        let mut sessions = Vec::with_capacity(self.files.len());
        for file in &self.files {
            sessions.push(SyntaxSession::named(mc, &file.path, file.text.as_bytes())?);
        }
        let files: Vec<&SyntaxSession> = sessions.iter().collect();
        let mut implicit = Vec::with_capacity(self.implicit.len());
        for entry in &self.implicit {
            implicit.push(entry.load(mc, bundle, shelf, allowed.as_deref())?);
        }
        // A module of another runtime is refused even if the source does not require it.
        for module in &self.requires {
            module.get(mc)?;
        }
        let mut finder = Finder { required: &self.requires, bundle: bundle.resolver(shelf, allowed.as_deref()) };
        let source = Source { name: &self.name, callable: Callable::new(groups, self.intrinsics), printer: self.printer, files: &files, implicit: &implicit };
        let loaded = match load_located(mc, shelf.symbols(mc), &source, &mut finder) {
            Ok(loaded) => loaded,
            Err(failed) => {
                let mut message = self.compile_error_message(mc, &sessions, &failed);
                if let Some(error) = finder.bundle.failed() {
                    message.push_str(&format!("\na prebuilt module could not be loaded: {error:?}"));
                }
                return Err(Error::Compile(message));
            }
        };
        let mut warnings = Vec::with_capacity(loaded.warnings.len());
        for warning in &loaded.warnings {
            warnings.push(warning.describe(mc));
        }
        let mut thunks = Vec::with_capacity(loaded.thunks.len());
        for &thunk in &loaded.thunks {
            thunks.push(Handle::new(mc, thunk)?);
        }
        Ok(Parts { module: Handle::new(mc, gc::Value::object(mc, loaded.module))?, thunks, warnings })
    }

    /// Formats a compile error as `file:line:column: problem`. `sessions` holds the files' sources, in the builder's order.
    fn compile_error_message(&self, mc: &Mutation<'_>, sessions: &[SyntaxSession], failed: &Located) -> String {
        let (problem, start) = match &failed.error {
            LoadError::Read(error) => (error.kind.to_string(), Some(error.start)),
            LoadError::Expand(error) => (error.kind.to_string(), Some(error.start)),
            LoadError::Compile(error) => (error.to_string(), error.start()),
        };
        // A module-wide error has no file. With one file, it is that file's.
        let index = match failed.file {
            Some(index) => Some(index),
            None if self.files.len() == 1 => Some(0),
            None => None,
        };
        let file = index.and_then(|index| self.files.get(index));
        let location = match (index, start) {
            (Some(index), Some(start)) => sessions.get(index).and_then(|session| session.source(mc).ok()?.location(mc, start)),
            _ => None,
        };
        let mut message = match (file, location) {
            (Some(file), Some(location)) => format!("{}:{}:{}: {problem}", file.path, location.line, location.column),
            (Some(file), None) => format!("{}: {problem}", file.path),
            (None, _) => format!("module {}: {problem}", self.name),
        };
        if let (Some(file), Some((start, end))) = (file, failed.error.unbound())
            && let Some(name) = file.text.get(start as usize..end as usize)
            && let Some(provider) = library_of(name)
        {
            message.push_str(&format!("\n`{name}` is in `{provider}`"));
        }
        message
    }
}

/// A module of a [`Ragwort`] whose top level has run.
///
/// It is a reference-counted handle. It refers to its runtime weakly: it does not keep the runtime alive.
#[derive(Clone)]
pub struct Module(Rc<Compiled>);

struct Compiled {
    name: String,
    module: Handle,
    warnings: Vec<String>,
    ragwort: Weak<RawRagwort>,
}

impl Module {
    /// Returns the module's name.
    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// Returns the warnings of the compile, as `file:line:column: warning: message`.
    pub fn warnings(&self) -> &[String] {
        &self.0.warnings
    }

    /// Returns the module's runtime, or `None` if it was dropped.
    pub fn ragwort(&self) -> Option<Ragwort> {
        self.0.ragwort.upgrade().map(Ragwort::from_raw)
    }

    fn get<'gc>(&self, mc: &Mutation<'gc>) -> Result<Gc<'gc, ModuleObject>, Error> {
        self.0.module.get(mc)?.downcast::<ModuleObject>(mc).ok_or(Error::Foreign)
    }
}

/// What a compile leaves for the module.
struct Parts {
    module: Handle,
    thunks: Vec<Handle>,
    warnings: Vec<String>,
}

/// Resolves a `require`: first the modules given to the builder, then the bundle.
struct Finder<'a, 'gc> {
    required: &'a [Module],
    bundle: Requires<'a, 'gc>,
}

impl<'gc> Resolver<'gc> for Finder<'_, 'gc> {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, from: gc::Value<'gc>) -> Option<Gc<'gc, ModuleObject>> {
        // The last module of a name replaces the ones given before it. `ModuleBuilder::compile` has checked that every given module is of
        // this runtime.
        for module in self.required.iter().rev() {
            if module.name() == name {
                return module.get(mc).ok();
            }
        }
        self.bundle.resolve(mc, name, from)
    }
}
