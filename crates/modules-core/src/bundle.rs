//! Prebuilt modules written in Scheme. [`ragwort_common_front::bundle`] builds them into a bundle and shares them between arenas. This module
//! describes their files and compiles them: [`SchemeLoader`] is the [`Load`] that reads them.
//!
//! ```text
//! static QUEUE: PrebuiltModule = PrebuiltModule { name: "std/queue", implicit: &[&SCHEME], files: &[ModuleFile::scheme("queue.rg", QUEUE_SOURCE)], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
//!
//! let bundle = Bundle::build(&SchemeLoader, &[&QUEUE], 64 << 20, &ragwort_bytecode_compiler::Compiler::DEFAULT, Callable::NONE)?;
//! ```
//!
//! # Scheme's prebuilt modules
//!
//! A Scheme module starts with the forms of the language and with no procedure. The procedures are in the prebuilt modules of
//! [`scheme::MODULES`], such as `scheme/number` and `scheme/list`, and [`SCHEME`] passes them all on. They are prebuilt modules like any
//! other in the bundle: each is built once, shared, and loaded into an arena when the arena's code first requires it. So an arena holds
//! only the parts of the language that its code uses.
//!
//! A prebuilt module's own code can use other prebuilt modules without requiring them: it names them in
//! [`PrebuiltModule::implicit`](ragwort_common_front::bundle::PrebuiltModule::implicit). The `QUEUE` above is written against all of Scheme
//! in this way. An embedder gives a program the same convenience with [`Source::implicit`](crate::Source::implicit).

use ragwort_common_front::Callable;
use ragwort_common_front::bundle::{self, Load};
use ragwort_common_front::module::{Loaded, Resolver};
use ragwort_common_types::gc::{Gc, Mutation};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_core::objects::Module;

use crate::{Located, Source, load_located};

#[cfg(test)]
#[path = "tests/bundle.rs"]
mod tests;

/// One source file of a [`PrebuiltModule`]. `path` names the file in error messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModuleFile {
    pub path: &'static str,
    pub text: &'static str,
}

impl ModuleFile {
    pub const fn scheme(path: &'static str, text: &'static str) -> Self {
        Self { path, text }
    }
}

/// A prebuilt module of Scheme files. Its `intrinsics` are the intrinsic groups whose operations its code names with `rg/intr`. Its `printer` is
/// as in [`Source`].
pub type PrebuiltModule = bundle::PrebuiltModule<ModuleFile>;

/// The reason why a build of a bundle with [`SchemeLoader`] failed.
pub type BundleError = bundle::BundleError<Located>;

/// The [`Load`] for prebuilt modules of Scheme files. It builds each one as [`load_located`] builds a module.
pub struct SchemeLoader;

impl Load for SchemeLoader {
    type File = ModuleFile;
    type Error = Located;
    const BUILD: &'static str = crate::image::BUILD;

    fn load<'gc>(
        &self,
        mc: &Mutation<'gc>,
        symbols: Symbols<'gc>,
        prebuilt: &'static PrebuiltModule,
        callable: Callable,
        implicit: &[Gc<'gc, Module>],
        resolver: &mut dyn Resolver<'gc>,
    ) -> Result<Loaded<'gc>, Located> {
        let mut sessions = Vec::with_capacity(prebuilt.files.len());
        for file in prebuilt.files {
            sessions.push(SyntaxSession::named(mc, file.path, file.text).map_err(|error| Located { error: error.into(), file: None })?);
        }
        let files: Vec<&SyntaxSession> = sessions.iter().collect();
        let source = Source { name: prebuilt.name, callable, printer: prebuilt.printer, files: &files, implicit };
        load_located(mc, symbols, &source, resolver)
    }
}

/// The prebuilt modules that hold Scheme's procedures: one for each entry of [`ragwort_scheme::MODULES`], which lists the files of the prelude
/// folder. None requires another. A prebuilt module that is written in Scheme names the ones that its code requires:
///
/// ```text
/// static QUEUE: PrebuiltModule = PrebuiltModule { name: "std/queue", requires: &[scheme::module("scheme/list"), scheme::module("scheme/number")], ... };
/// ```
///
/// They have no printer. None of them uses an interpolated string.
pub mod scheme {
    use super::{PrebuiltModule, ModuleFile};

    /// The number of modules.
    const COUNT: usize = ragwort_scheme::MODULES.len();

    /// The source file of each prebuilt.
    static FILES: [[ModuleFile; 1]; COUNT] = files();

    const fn files() -> [[ModuleFile; 1]; COUNT] {
        let mut files = [[ModuleFile::scheme("", "")]; COUNT];
        let mut index = 0;
        while index < COUNT {
            let (name, source) = ragwort_scheme::MODULES[index];
            files[index] = [ModuleFile::scheme(name, source)];
            index += 1;
        }
        files
    }

    const fn modules() -> [PrebuiltModule; COUNT] {
        let mut modules = [PrebuiltModule { name: "", implicit: &[], files: &[], printer: None, requires: &[] }; COUNT];
        let mut index = 0;
        while index < COUNT {
            modules[index].name = ragwort_scheme::MODULES[index].0;
            modules[index].files = &FILES[index];
            index += 1;
        }
        modules
    }

    const fn references() -> [&'static PrebuiltModule; COUNT] {
        let mut references = [&MODULES[0]; COUNT];
        let mut index = 0;
        while index < COUNT {
            references[index] = &MODULES[index];
            index += 1;
        }
        references
    }

    /// The modules, in the order of [`ragwort_scheme::MODULES`].
    pub static MODULES: [PrebuiltModule; COUNT] = modules();

    /// A reference to each module of [`MODULES`], as a prebuilt module's `requires` holds them.
    pub static ALL: [&PrebuiltModule; COUNT] = references();

    /// Returns the module named `name`, such as `scheme/number`. It is for a `static` that describes a prebuilt module. A name that no
    /// module has stops the build.
    pub const fn module(name: &str) -> &'static PrebuiltModule {
        let mut index = 0;
        while index < COUNT {
            if same(ragwort_scheme::MODULES[index].0, name) {
                return &MODULES[index];
            }
            index += 1;
        }
        panic!("no prebuilt module of Scheme has this name")
    }

    /// Returns whether two names are equal. A constant function cannot compare strings with `==`.
    const fn same(first: &str, second: &str) -> bool {
        let (first, second) = (first.as_bytes(), second.as_bytes());
        if first.len() != second.len() {
            return false;
        }
        let mut index = 0;
        while index < first.len() {
            if first[index] != second[index] {
                return false;
            }
            index += 1;
        }
        true
    }
}

/// The prebuilt module `scheme`, which passes on every module of [`scheme::MODULES`]. Code that requires it has every procedure of the language. An arena
/// that loads it loads them all.
pub static SCHEME: PrebuiltModule = PrebuiltModule {
    name: ragwort_scheme::SCHEME.0,
    implicit: &[],
    files: &[ModuleFile::scheme(ragwort_scheme::SCHEME.0, ragwort_scheme::SCHEME.1)],
    printer: None,
    requires: &scheme::ALL,
};
