//! Builds modules from Scheme source files and constructs the standard Scheme libraries.
//!
//! All files in a module share a single top-level scope:
//! - Any file can reference top-level definitions from other files, except hygienically macro-introduced definitions.
//! - Macros are visible across the module once declared.
//! - Exports may come from any file in the module.

pub mod bundle;

// The tests load their sources inside the wasm runtime, on wasmtime, and run them there.
#[cfg(test)]
#[path = "tests/modules.rs"]
mod tests;

use ragwort_common_front::{BackendCompile, Callable};
use ragwort_common_front::module::{NoModules, Resolver};
use ragwort_common_types::gc::Value;
pub use ragwort_scheme::library_of;
use ragwort_scheme::{Error, Source};
use ragwort_common_types::gc::{Gc, Mutation};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_core::objects::Module;

/// Standard Scheme library modules built in a single arena. See [`scheme_with`].
pub struct Scheme<'gc> {
    /// `(name, module)` pairs for each library in [`ragwort_scheme::MODULES`], followed by the umbrella `scheme` module.
    pub modules: Vec<(&'static str, Gc<'gc, Module>)>,
    /// Initialization thunks to run in order before loading dependents.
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

/// Builds all standard Scheme library modules and the umbrella `scheme` module, compiling them with `backend`.
pub fn scheme_with<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, backend: &dyn BackendCompile) -> Result<Scheme<'gc>, Error> {
    let mut built = Scheme { modules: Vec::with_capacity(ragwort_scheme::MODULES.len() + 1), thunks: Vec::new() };
    for (name, source) in ragwort_scheme::MODULES {
        let session = SyntaxSession::named(mc, name, source)?;
        let source = Source { name, callable: Callable::NONE, printer: None, files: &[&session], implicit: &[], inline_own: true };
        let loaded = ragwort_scheme::load_with(mc, symbols, &source, &mut NoModules, backend).map_err(|located| located.error)?;
        built.modules.push((name, loaded.module));
        built.thunks.extend(loaded.thunks);
    }
    let (name, source) = ragwort_scheme::SCHEME;
    let session = SyntaxSession::named(mc, name, source)?;
    let source = Source { name, callable: Callable::NONE, printer: None, files: &[&session], implicit: &[], inline_own: true };
    let loaded = ragwort_scheme::load_with(mc, symbols, &source, &mut Built(&built.modules), backend).map_err(|located| located.error)?;
    built.modules.push((name, loaded.module));
    built.thunks.extend(loaded.thunks);
    Ok(built)
}
