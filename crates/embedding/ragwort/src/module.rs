//! Modules: how one is described, compiled and run.

use std::borrow::Cow;
use std::rc::{Rc, Weak};

use ragwort_embedding_modules::library_of;
use ragwort_wasm_host_old::{CompilerOptions, WasmHandle};

use crate::ragwort::{Implicit, RawRagwort};
use crate::{Error, Ragwort, Shown};

/// The end of the runtime's message for an unbound name, the expander's `ExpandErrorKind::Unbound`. A test checks the hint
/// that follows it.
const UNBOUND: &str = "undefined identifier";

/// A description of a module. [`ModuleBuilder::run`] compiles it inside the runtime and runs its top level.
///
/// ```
/// # use ragwort::ModuleBuilder;
/// let builder = ModuleBuilder::new("bot")
///     .file("bot.rg", "(provide greet) (define (greet) \"hi\")")
///     .implicit_prebuilt("scheme");
/// ```
pub struct ModuleBuilder {
    pub(crate) name: String,
    /// Each file's path and text.
    pub(crate) files: Vec<(Cow<'static, str>, Cow<'static, str>)>,
    /// Modules in the order they were given. A `require` finds the last one of its name.
    pub(crate) requires: Vec<Module>,
    pub(crate) implicit: Vec<Implicit>,
    /// `None` takes the bundle's options.
    pub(crate) compiler_options: Option<CompilerOptions>,
}

impl ModuleBuilder {
    /// Starts a module called `name`, with no file.
    pub fn new(name: impl Into<String>) -> Self {
        Self { name: name.into(), files: Vec::new(), requires: Vec::new(), implicit: Vec::new(), compiler_options: None }
    }

    /// Adds a source file. Files are compiled in the order they are added, as one module. `path` names the file in errors.
    pub fn file(mut self, path: impl Into<Cow<'static, str>>, text: impl Into<Cow<'static, str>>) -> Self {
        self.files.push((path.into(), text.into()));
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

    /// Sets the options with which the module compiles, in place of the bundle's
    /// ([`Bundle::with_compiler_options`](crate::Bundle::with_compiler_options)).
    ///
    /// ```
    /// # use ragwort::{Bundle, CompilerOptions, EngineOptions, Limits, ModuleBuilder, Ragwort, SCHEME, Shown, Value};
    /// # let bundle = Bundle::build(&[&SCHEME], EngineOptions::DEFAULT).unwrap();
    /// # let limits = Limits { heap: 32 << 20, fuel: 1_000_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
    /// # let ragwort = Ragwort::new(bundle, limits).unwrap();
    /// let (_, value) = ModuleBuilder::new("big")
    ///     .file("big.rg", "(define (twice x) (* 2 x)) (twice 21)")
    ///     .implicit_prebuilt("scheme")
    ///     .compiler_options(CompilerOptions { own_inline_limit: Some(0), ..CompilerOptions::DEFAULT })
    ///     .run(&ragwort)
    ///     .unwrap();
    /// assert_eq!(value, Shown::Value(Value::Integer(42)));
    /// ```
    pub fn compiler_options(mut self, options: CompilerOptions) -> Self {
        self.compiler_options = Some(options);
        self
    }

    /// Compiles the module in `ragwort` and runs its top level. Returns the module and the value of its last form, or void if it
    /// has none. If either step fails, there is no module.
    pub fn run(self, ragwort: &Ragwort) -> Result<(Module, Shown), Error> {
        ragwort.raw().load(self)
    }

    /// Returns the message of a compile that failed: `message`, and for an unbound name of Scheme, the prebuilt module that
    /// has it. `span` is where the problem is, in the file that the message names.
    pub(crate) fn failure_message(&self, message: String, span: Option<(u32, u32)>) -> String {
        let Some((start, end)) = span else { return message };
        if !message.ends_with(UNBOUND) {
            return message;
        }
        for (path, text) in &self.files {
            let prefix = format!("{path}:");
            if !message.starts_with(&prefix) {
                continue;
            }
            if let Some(name) = text.get(start as usize..end as usize)
                && let Some(provider) = library_of(name)
            {
                return format!("{message}\n`{name}` is in `{provider}`");
            }
        }
        message
    }
}

/// A module of a [`Ragwort`] whose top level has run.
///
/// It is a reference-counted handle. It refers to its runtime weakly: it does not keep the runtime alive.
#[derive(Clone)]
pub struct Module(Rc<Compiled>);

impl std::fmt::Debug for Module {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("Module").field("name", &self.0.name).field("warnings", &self.0.warnings).finish()
    }
}

struct Compiled {
    name: String,
    module: WasmHandle,
    warnings: Vec<String>,
    /// The number of the runtime, which tells its modules from those of others.
    runtime: u64,
    ragwort: Weak<RawRagwort>,
}

impl Module {
    pub(crate) fn new(name: String, module: WasmHandle, warnings: Vec<String>, ragwort: &Rc<RawRagwort>) -> Self {
        Self(Rc::new(Compiled { name, module, warnings, runtime: ragwort.id, ragwort: Rc::downgrade(ragwort) }))
    }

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

    /// Returns the value that the module provides as `name`: an immediate, or the text that `write` gives it.
    ///
    /// It reads the variable as it is now, so it shows a `set!` that ran since the top level. It charges no fuel. Fails with
    /// [`Error::NotProvided`] if the module provides no value of that name, and with [`Error::Dropped`] if its runtime is gone.
    ///
    /// ```
    /// # use ragwort::{Bundle, EngineOptions, Limits, ModuleBuilder, Ragwort, SCHEME, Shown};
    /// # let bundle = Bundle::build(&[&SCHEME], EngineOptions::DEFAULT).unwrap();
    /// # let limits = Limits { heap: 32 << 20, fuel: 1_000_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
    /// # let ragwort = Ragwort::new(bundle, limits).unwrap();
    /// let builder = ModuleBuilder::new("bot").file("bot.rg", "(provide prefix) (define prefix \"!\")");
    /// let (bot, _) = builder.run(&ragwort).unwrap();
    /// assert_eq!(bot.get("prefix").unwrap(), Shown::Written("\"!\"".to_string()));
    /// ```
    pub fn get(&self, name: &str) -> Result<Shown, Error> {
        let ragwort = self.0.ragwort.upgrade().ok_or(Error::Dropped)?;
        match ragwort.module_get(&self.0.module, name)? {
            Some(value) => Ok(value),
            None => Err(Error::NotProvided(name.to_string())),
        }
    }

    pub(crate) fn handle(&self) -> &WasmHandle {
        &self.0.module
    }

    /// Fails with [`Error::Foreign`] unless the module is of the runtime numbered `runtime`.
    pub(crate) fn check_runtime(&self, runtime: u64) -> Result<(), Error> {
        if self.0.runtime != runtime {
            return Err(Error::Foreign);
        }
        Ok(())
    }
}
