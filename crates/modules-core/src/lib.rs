//! Combines ragwort's languages. This crate builds modules whose files can be written in different
//! languages, and it builds the libraries that hold Scheme's procedures.
//!
//! The embedder states the language of each file. The files of a module make up one body:
//!
//! - Code in one file can refer by name to the top-level definitions of the other files.
//! - The exception is a definition that a macro introduces hygienically. Other files cannot refer to it.
//! - A macro of native ragwort is known to the module's files of every language, once the form that defines it is declared. A Scheme macro is known only to the module's Scheme files.
//! - A module can provide a definition from any of its files.

pub mod image;
pub mod libraries;

#[cfg(test)]
#[path = "tests/modules.rs"]
mod tests;

use ragwort_front::{Backend, CompileError, Core};
use ragwort_front::module::{self, Item, Loaded, ModuleBuilder, NoModules, Resolver};
use ragwort_types::gc::Value;
use ragwort_native::{LowerError, Lowerer};
use ragwort_reader_scheme::{ReadError, Reading};
pub use ragwort_scheme::library_of;
use ragwort_scheme::{ExpandError, Expander, Top};
use ragwort_types::gc::{Gc, Mutation, OutOfMemory};
use ragwort_types::symbol::Symbols;
use ragwort_types::syntax::SyntaxSession;
use ragwort_vm::{HostDef, PrinterDef};
use ragwort_vm::objects::Module;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Read(ReadError),
    /// An error in the code of a Scheme file.
    Expand(ExpandError),
    /// An error in the code of a native file.
    Lower(LowerError),
    Compile(CompileError),
}

impl Error {
    /// Returns the byte range of the name, if the error is a name that nothing defines. If the name is a procedure of Scheme,
    /// [`library_of`] gives the library that the module would have to require.
    pub fn unbound(&self) -> Option<(u32, u32)> {
        match self {
            Error::Expand(error) if error.kind == ragwort_scheme::ExpandErrorKind::Unbound => Some((error.start, error.end)),
            Error::Lower(error) if error.kind == ragwort_native::LowerErrorKind::Unbound => Some((error.start, error.end)),
            _ => None,
        }
    }
}

impl From<ReadError> for Error {
    fn from(error: ReadError) -> Self {
        Error::Read(error)
    }
}

impl From<ExpandError> for Error {
    fn from(error: ExpandError) -> Self {
        Error::Expand(error)
    }
}

impl From<LowerError> for Error {
    fn from(error: LowerError) -> Self {
        Error::Lower(error)
    }
}

impl From<CompileError> for Error {
    fn from(error: CompileError) -> Self {
        // The compiler resolves the top-level names of native forms. Its error about a misused name is reported as a lowering error.
        match LowerError::located(error) {
            Some(lower) => Error::Lower(lower),
            None => Error::Compile(error),
        }
    }
}

impl From<OutOfMemory> for Error {
    fn from(error: OutOfMemory) -> Self {
        Error::Expand(error.into())
    }
}

impl From<ragwort_native::Error> for Error {
    fn from(error: ragwort_native::Error) -> Self {
        match error {
            ragwort_native::Error::Read(error) => Error::Read(error),
            ragwort_native::Error::Lower(error) => Error::Lower(error),
            ragwort_native::Error::Compile(error) => Error::Compile(error),
        }
    }
}

impl From<ragwort_scheme::Error> for Error {
    fn from(error: ragwort_scheme::Error) -> Self {
        match error {
            ragwort_scheme::Error::Read(error) => Error::Read(error),
            ragwort_scheme::Error::Expand(error) => Error::Expand(error),
            ragwort_scheme::Error::Compile(error) => Error::Compile(error),
        }
    }
}

/// The modules of Scheme's libraries, built in one arena. See [`scheme`].
pub struct Scheme<'gc> {
    /// The name and the module of each library of [`ragwort_scheme::LIBRARIES`], then of the `scheme` module, which passes them all on.
    pub modules: Vec<(&'static str, Gc<'gc, Module>)>,
    /// The thunks of the libraries' forms. They must run, in order, before code that requires a library is loaded. There are none when the
    /// modules came from an image, because they ran before the image was saved.
    pub thunks: Vec<Value<'gc>>,
}

impl<'gc> Scheme<'gc> {
    /// Returns the `scheme` module. A module that requires it, or that is given it as an implicit module, has every procedure of the language.
    pub fn all(&self) -> Gc<'gc, Module> {
        self.modules.last().expect("the `scheme` module").1
    }
}

/// Finds a module of Scheme's libraries by its name, for the `scheme` module that requires them.
struct Built<'m, 'gc>(&'m [(&'static str, Gc<'gc, Module>)]);

impl<'gc> Resolver<'gc> for Built<'_, 'gc> {
    fn resolve(&mut self, _: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        self.0.iter().find(|(built, _)| *built == name).map(|&(_, module)| module)
    }
}

/// Builds the modules of Scheme's libraries, and the `scheme` module that passes them all on. A program that does not use a set of
/// [`libraries`] builds them this way.
pub fn scheme<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>) -> Result<Scheme<'gc>, Error> {
    let mut built = Scheme { modules: Vec::with_capacity(ragwort_scheme::LIBRARIES.len() + 1), thunks: Vec::new() };
    for (name, source) in ragwort_scheme::LIBRARIES {
        let session = SyntaxSession::named(mc, name, source).map_err(|error| LowerError::from(ragwort_types::Error::from(error)))?;
        let loaded = ragwort_scheme::load(mc, symbols, name, None, &[&session], &[], &mut NoModules)?;
        built.modules.push((name, loaded.module));
        built.thunks.extend(loaded.thunks);
    }
    let (name, source) = ragwort_scheme::SCHEME;
    let session = SyntaxSession::named(mc, name, source).map_err(|error| LowerError::from(ragwort_types::Error::from(error)))?;
    let loaded = ragwort_scheme::load(mc, symbols, name, None, &[&session], &[], &mut Built(&built.modules))?;
    built.modules.push((name, loaded.module));
    built.thunks.extend(loaded.thunks);
    Ok(built)
}

/// The language a file of a module is written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Language {
    Scheme,
    Native,
}

/// A file of a module and its language. Only the embedder decides the language.
#[derive(Clone, Copy)]
pub struct File<'s> {
    pub language: Language,
    pub session: &'s SyntaxSession,
}

/// A module to build.
///
/// - `name`: the module's name.
/// - `hosts`: the host functions that its native files can call.
/// - `printer`: the printer that writes the values in its interpolated strings, such as `ragwort_printer_scheme::PRINTER`. With `None`,
///   every value in one must be a string.
/// - `files`: its files, in order.
/// - `implicit`: the modules that it requires implicitly. They must have run. Without any, the module starts with no procedure. The exports of each
///   module shadow the exports of the modules before it. The module's own definitions and
///   requires shadow all of them.
pub struct Source<'a, 'gc> {
    pub name: &'a str,
    pub hosts: &'static [HostDef],
    pub printer: Option<&'static PrinterDef>,
    pub files: &'a [File<'a>],
    pub implicit: &'a [Gc<'gc, Module>],
}

/// A top-level form of a module, from a file in either language.
enum Form<'gc> {
    Scheme(Top),
    Native(Item<'gc>),
}

/// A top-level form of a module after lowering, ready to compile.
enum Lowered<'gc> {
    Scheme(module::Form<'gc>),
    Native(Item<'gc>),
}

impl<'gc> Lowered<'gc> {
    fn core(&self) -> Option<&Core<'gc>> {
        match self {
            Lowered::Scheme(form) => Some(form.core()),
            Lowered::Native(item) => item.core(),
        }
    }

    /// Compiles the form, which is top-level form number `index`. Returns its thunk, or `None` for a form with no code.
    fn compile(self, mc: &Mutation<'gc>, builder: &mut ModuleBuilder<'gc>, index: u32) -> Result<Option<Value<'gc>>, CompileError> {
        match self {
            Lowered::Scheme(form) => builder.compile(mc, index, form).map(Some),
            Lowered::Native(item) => builder.compile_item(mc, index, item),
        }
    }
}

/// The error of a failed [`load`], and the file that the error is in. `file` is an index into
/// [`Source::files`]. It is `None` for an error that belongs to no single file, such as an error in the module's exports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located {
    pub error: Error,
    pub file: Option<usize>,
}

/// Builds the module that `source` describes and compiles each of its forms. Names are interned in `symbols`.
/// `resolver` finds the modules
/// that the code requires explicitly.
pub fn load<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
) -> Result<Loaded<'gc>, Error> {
    load_located(mc, symbols, source, resolver).map_err(|failed| failed.error)
}

/// Works like [`load`], but the error also says which file it is in.
pub fn load_located<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
) -> Result<Loaded<'gc>, Located> {
    let mut file = None;
    load_from(mc, symbols, source, resolver, &ragwort_compiler::Compiler, &mut file).map_err(|error| Located { error, file })
}

/// Works like [`load_located`], with `backend` in place of the compiler.
pub fn load_with<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
    backend: &'static dyn Backend,
) -> Result<Loaded<'gc>, Located> {
    let mut file = None;
    load_from(mc, symbols, source, resolver, backend, &mut file).map_err(|error| Located { error, file })
}

/// Implements [`load`]. While it works on the code of one file, `at` holds that file's index. Otherwise `at` is `None`.
fn load_from<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
    backend: &'static dyn Backend,
    at: &mut Option<usize>,
) -> Result<Loaded<'gc>, Error> {
    let mut expander = Expander::new(mc, symbols, source.name, source.hosts, source.printer, source.implicit, backend)?;
    let mut lowerer = None;
    let mut forms = Vec::new();
    let mut tops = Vec::new();
    for (file_index, file) in source.files.iter().enumerate() {
        *at = Some(file_index);
        let mut reading = Reading::new(mc, symbols, file.session)?;
        match file.language {
            Language::Scheme => {
                while let Some(node) = reading.read(&mut expander.tree)? {
                    let first = u32::try_from(forms.len()).map_err(|_| OutOfMemory)?;
                    expander.declare(node, first, &mut tops, resolver)?;
                    forms.extend(tops.drain(..).map(|top| (file_index, Form::Scheme(top))));
                }
            }
            Language::Native => {
                let lowerer = match &mut lowerer {
                    Some(lowerer) => lowerer,
                    None => lowerer.insert(Lowerer::new(mc, symbols)?),
                };
                while let Some(node) = reading.read(&mut lowerer.tree)? {
                    let first = u32::try_from(forms.len()).map_err(|_| OutOfMemory)?;
                    let items = lowerer.declare(expander.builder(), resolver, node, first)?;
                    forms.extend(items.into_iter().map(|item| (file_index, Form::Native(item))));
                }
            }
        }
    }
    *at = None;
    expander.provide()?;
    expander.builder().provide_items(mc).map_err(|(error, span)| LowerError::declared(error, span))?;
    expander.builder().start(mc)?;
    // A form is compiled as soon as it is lowered, unless it reads a variable defined as a frozen table. Such a form waits until every form is
    // lowered and every assignment is known, so that its reads can be folded. See `ModuleBuilder::settle`.
    let mut compiled = Vec::with_capacity(forms.len());
    let mut waiting = Vec::new();
    for (i, (file_index, form)) in forms.into_iter().enumerate() {
        *at = Some(file_index);
        let index = u32::try_from(i).map_err(|_| OutOfMemory)?;
        let form = match form {
            Form::Scheme(top) => Lowered::Scheme(expander.lower(top, index)?),
            Form::Native(item) => Lowered::Native(item),
        };
        if form.core().is_some_and(|core| expander.builder().reads_frozen_table(core)) {
            waiting.push((index, file_index, form));
            compiled.push(None);
        } else {
            compiled.push(form.compile(mc, expander.builder(), index)?);
        }
    }
    *at = None;
    expander.builder().settle(waiting.iter().filter_map(|(_, _, form)| form.core()));
    for (index, file_index, form) in waiting {
        *at = Some(file_index);
        compiled[index as usize] = form.compile(mc, expander.builder(), index)?;
    }
    let thunks: Vec<Value<'gc>> = compiled.into_iter().flatten().collect();
    *at = None;
    let sealed = lowerer.as_mut().map(|lowerer| lowerer.seal(expander.builder()));
    let mut warnings = expander.take_warnings();
    if let Some(lowerer) = &mut lowerer {
        warnings.extend(lowerer.take_warnings());
    }
    let module = expander.finish()?;
    if let Some(sealed) = sealed {
        sealed.patch(mc, module);
    }
    Ok(Loaded { module, thunks, warnings })
}
