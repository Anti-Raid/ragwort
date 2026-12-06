//! Builds modules from their Scheme files, and builds the libraries that hold Scheme's procedures.
//!
//! The files of a module make up one body:
//!
//! - Code in one file can refer by name to the top-level definitions of the other files.
//! - The exception is a definition that a macro introduces hygienically. Other files cannot refer to it.
//! - A macro is known to the module's files once the form that defines it is declared.
//! - A module can provide a definition from any of its files.

pub mod image;
pub mod libraries;

#[cfg(test)]
#[path = "tests/modules.rs"]
mod tests;

use ragwort_front::{Backend, Callable, CompileError};
use ragwort_front::module::{Loaded, NoModules, Resolver};
use ragwort_types::gc::Value;
use ragwort_reader_scheme::{ReadError, Reading};
pub use ragwort_scheme::library_of;
use ragwort_scheme::{ExpandError, Expander, Top};
use ragwort_types::gc::{Gc, Mutation, OutOfMemory};
use ragwort_types::symbol::Symbols;
use ragwort_types::syntax::SyntaxSession;
use ragwort_vm::PrinterDef;
use ragwort_vm::objects::Module;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Read(ReadError),
    Expand(ExpandError),
    Compile(CompileError),
}

impl Error {
    /// Returns the byte range of the name, if the error is a name that nothing defines. If the name is a procedure of Scheme,
    /// [`library_of`] gives the library that the module would have to require.
    pub fn unbound(&self) -> Option<(u32, u32)> {
        match self {
            Error::Expand(error) if error.kind == ragwort_scheme::ExpandErrorKind::Unbound => Some((error.start, error.end)),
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

impl From<CompileError> for Error {
    fn from(error: CompileError) -> Self {
        Error::Compile(error)
    }
}

impl From<OutOfMemory> for Error {
    fn from(error: OutOfMemory) -> Self {
        Error::Expand(error.into())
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
        let session = SyntaxSession::named(mc, name, source)?;
        let loaded = ragwort_scheme::load(mc, symbols, name, None, &[&session], &[], &mut NoModules)?;
        built.modules.push((name, loaded.module));
        built.thunks.extend(loaded.thunks);
    }
    let (name, source) = ragwort_scheme::SCHEME;
    let session = SyntaxSession::named(mc, name, source)?;
    let loaded = ragwort_scheme::load(mc, symbols, name, None, &[&session], &[], &mut Built(&built.modules))?;
    built.modules.push((name, loaded.module));
    built.thunks.extend(loaded.thunks);
    Ok(built)
}

/// A module to build.
///
/// - `name`: the module's name.
/// - `callable`: the intrinsic groups that its code names with `rg/intr`, and the groups of the machine that runs it.
/// - `printer`: the printer that writes the values in its interpolated strings, such as `ragwort_printer_scheme::PRINTER`. With `None`,
///   every value in one must be a string.
/// - `files`: its files, in order.
/// - `implicit`: the modules that it requires implicitly. They must have run. Without any, the module starts with no procedure. The exports of each
///   module shadow the exports of the modules before it. The module's own definitions and
///   requires shadow all of them.
pub struct Source<'a, 'gc> {
    pub name: &'a str,
    pub callable: Callable,
    pub printer: Option<&'static PrinterDef>,
    pub files: &'a [&'a SyntaxSession],
    pub implicit: &'a [Gc<'gc, Module>],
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
    let mut expander = Expander::new(mc, symbols, source.name, source.printer, source.implicit, backend, ragwort_vm::Runs::boxed)?;
    expander.builder().set_callable(source.callable);
    let mut forms: Vec<(usize, Top)> = Vec::new();
    let mut tops = Vec::new();
    for (file_index, session) in source.files.iter().enumerate() {
        *at = Some(file_index);
        let mut reading = Reading::new(mc, symbols, session)?;
        while let Some(node) = reading.read(&mut expander.tree)? {
            let first = u32::try_from(forms.len()).map_err(|_| OutOfMemory)?;
            expander.declare(node, first, &mut tops, resolver)?;
            forms.extend(tops.drain(..).map(|top| (file_index, top)));
        }
    }
    *at = None;
    expander.provide()?;
    expander.builder().start(mc)?;
    // A form is compiled as soon as it is lowered, unless it reads a variable defined as a frozen table. Such a form waits until every form is
    // lowered and every assignment is known, so that its reads can be folded. See `ModuleBuilder::settle`.
    let mut compiled = Vec::with_capacity(forms.len());
    let mut waiting = Vec::new();
    for (i, (file_index, top)) in forms.into_iter().enumerate() {
        *at = Some(file_index);
        let index = u32::try_from(i).map_err(|_| OutOfMemory)?;
        let form = expander.lower(top, index)?;
        if expander.builder().reads_frozen_table(form.core()) {
            waiting.push((index, file_index, form));
            compiled.push(None);
        } else {
            compiled.push(Some(expander.builder().compile(mc, index, form)?));
        }
    }
    *at = None;
    expander.builder().settle(waiting.iter().map(|(_, _, form)| form.core()));
    for (index, file_index, form) in waiting {
        *at = Some(file_index);
        compiled[index as usize] = Some(expander.builder().compile(mc, index, form)?);
    }
    let thunks: Vec<Value<'gc>> = compiled.into_iter().flatten().collect();
    *at = None;
    let warnings = expander.take_warnings();
    let module = expander.finish()?;
    Ok(Loaded { module, thunks, warnings })
}
