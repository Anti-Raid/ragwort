//! Builds modules from Scheme source files and constructs the standard Scheme libraries.
//!
//! All files in a module share a single top-level scope:
//! - Any file can reference top-level definitions from other files, except hygienically macro-introduced definitions.
//! - Macros are visible across the module once declared.
//! - Exports may come from any file in the module.

#[cfg(feature = "bytecode")]
pub mod image;
#[cfg(feature = "bytecode")]
pub mod bundle;

// The tests compile with the bytecode compiler and run on the VM.
#[cfg(test)]
#[cfg(feature = "bytecode")]
#[path = "tests/modules.rs"]
mod tests;

use ragwort_common_front::{BackendCompile, Callable, CompileError};
use ragwort_common_front::module::{Loaded, NoModules, Resolver};
use ragwort_common_types::gc::Value;
use ragwort_reader_scheme::{ReadError, Reading};
pub use ragwort_scheme::library_of;
use ragwort_scheme::{ExpandError, Expander, Top};
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_core::PrinterDef;
use ragwort_common_core::objects::Module;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Read(ReadError),
    Expand(ExpandError),
    Compile(CompileError),
}

impl Error {
    /// Returns the byte range of an unbound-identifier error. For standard Scheme procedures,
    /// [`library_of`] gives the library to require.
    pub fn unbound(&self) -> Option<(u32, u32)> {
        match self {
            Error::Expand(error) if error.kind == ragwort_scheme::ExpandErrorKind::Unbound => Some((error.start, error.end)),
            _ => None,
        }
    }

    /// Returns the error of the arena that stopped the read, if one did: it ran out of memory or of work.
    pub fn read_arena(&self) -> Option<ragwort_common_types::Error> {
        match self {
            Error::Read(error) => match error.kind {
                ragwort_reader_scheme::ErrorKind::Arena(arena) => Some(arena),
                _ => None,
            },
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

/// Standard Scheme library modules built in a single arena. See [`scheme`].
pub struct Scheme<'gc> {
    /// `(name, module)` pairs for each library in [`ragwort_scheme::MODULES`], followed by the umbrella `scheme` module.
    pub modules: Vec<(&'static str, Gc<'gc, Module>)>,
    /// Initialization thunks to run in order before loading dependents. Empty when loaded from a saved image.
    pub thunks: Vec<Value<'gc>>,
}

impl<'gc> Scheme<'gc> {
    /// Returns the umbrella `scheme` module, which re-exports all standard Scheme procedures.
    pub fn all(&self) -> Gc<'gc, Module> {
        self.modules.last().expect("the `scheme` module").1
    }
}

/// Resolves already-built Scheme library modules by name for the umbrella `scheme` module.
struct Built<'m, 'gc>(&'m [(&'static str, Gc<'gc, Module>)]);

impl<'gc> Resolver<'gc> for Built<'_, 'gc> {
    fn resolve(&mut self, _: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        self.0.iter().find(|(built, _)| *built == name).map(|&(_, module)| module)
    }
}

/// Builds all standard Scheme library modules and the umbrella `scheme` module with the bytecode compiler, as [`scheme_with`]
/// does. Use this when not loading via a [`bundle`].
#[cfg(feature = "bytecode")]
pub fn scheme<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>) -> Result<Scheme<'gc>, Error> {
    scheme_with(mc, symbols, &ragwort_bytecode_compiler::Compiler::DEFAULT)
}

/// Builds all standard Scheme library modules and the umbrella `scheme` module, compiling them with `backend`.
pub fn scheme_with<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, backend: &dyn BackendCompile) -> Result<Scheme<'gc>, Error> {
    let mut built = Scheme { modules: Vec::with_capacity(ragwort_scheme::MODULES.len() + 1), thunks: Vec::new() };
    for (name, source) in ragwort_scheme::MODULES {
        let session = SyntaxSession::named(mc, name, source)?;
        let loaded = ragwort_scheme::load_with(mc, symbols, name, None, &[&session], &[], &mut NoModules, backend)?;
        built.modules.push((name, loaded.module));
        built.thunks.extend(loaded.thunks);
    }
    let (name, source) = ragwort_scheme::SCHEME;
    let session = SyntaxSession::named(mc, name, source)?;
    let loaded = ragwort_scheme::load_with(mc, symbols, name, None, &[&session], &[], &mut Built(&built.modules), backend)?;
    built.modules.push((name, loaded.module));
    built.thunks.extend(loaded.thunks);
    Ok(built)
}

/// Configuration for building a module.
///
/// - `name`: Module name.
/// - `callable`: Host calls accessible via `rg/intr` and provided by the target VM.
/// - `printer`: Value printer for interpolated strings (e.g. `ragwort_printer_scheme::PRINTER`); `None` requires all interpolated values to be strings.
/// - `files`: Source files in compilation order.
/// - `implicit`: Pre-initialized modules imported implicitly. Later modules shadow earlier ones; the module's own definitions and explicit requires shadow all of them.
pub struct Source<'a, 'gc> {
    pub name: &'a str,
    pub callable: Callable,
    pub printer: Option<&'static PrinterDef>,
    pub files: &'a [&'a SyntaxSession],
    pub implicit: &'a [Gc<'gc, Module>],
}

/// A [`load`] error paired with its index in [`Source::files`], or `None` for module-wide errors (e.g. export errors).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located {
    pub error: Error,
    pub file: Option<usize>,
}

/// Builds and compiles the module described by `source` with the bytecode compiler, interning names in `symbols` and resolving
/// explicit requires via `resolver`.
#[cfg(feature = "bytecode")]
pub fn load<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
) -> Result<Loaded<'gc>, Error> {
    load_located(mc, symbols, source, resolver).map_err(|failed| failed.error)
}

/// Like [`load`], but includes the file index where the error occurred.
#[cfg(feature = "bytecode")]
pub fn load_located<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
) -> Result<Loaded<'gc>, Located> {
    let mut file = None;
    load_from(mc, symbols, source, resolver, &ragwort_bytecode_compiler::Compiler::DEFAULT, &mut file).map_err(|error| Located { error, file })
}

/// Builds and compiles the module described by `source` with `backend`, which also runs the module's code that runs during
/// expansion. A failure includes the index of the file where it occurred.
pub fn load_with<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
    backend: &dyn BackendCompile,
) -> Result<Loaded<'gc>, Located> {
    let mut file = None;
    load_from(mc, symbols, source, resolver, backend, &mut file).map_err(|error| Located { error, file })
}

/// Shared implementation for [`load`]; tracks the active file index in `at` while processing a file.
fn load_from<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
    backend: &dyn BackendCompile,
    at: &mut Option<usize>,
) -> Result<Loaded<'gc>, Error> {
    if let Some(name) = source.callable.clash() {
        return Err(Error::Compile(CompileError::HostName(name)));
    }
    let mut expander = Expander::new(mc, symbols, source.name, source.printer, source.implicit, backend)?;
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
    expander.skip_unnamed_templates();
    expander.builder().start(mc)?;
    // Compile forms immediately unless they read a frozen-table variable; those wait until all assignments are known so reads can be folded (see `ModuleBuilder::settle`).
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
