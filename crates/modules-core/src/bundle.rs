//! Prebuilt modules written in Scheme. This module describes their files. A runtime loads them from source.
//!
//! ```text
//! static QUEUE: PrebuiltModule = PrebuiltModule { name: "std/queue", implicit: &[&SCHEME], files: &[ModuleFile::scheme("queue.rg", QUEUE_SOURCE)], printer: None, requires: &[] };
//! ```
//!
//! # Scheme's prebuilt modules
//!
//! A Scheme module starts with the forms of the language and with no procedure. The procedures are in the prebuilt modules of
//! [`scheme::MODULES`], such as `scheme/number` and `scheme/list`, and [`SCHEME`] passes them all on. They are prebuilt modules like any
//! other.
//!
//! A prebuilt module's own code can use other prebuilt modules without requiring them: it names them in
//! [`PrebuiltModule::implicit`](ragwort_common_front::bundle::PrebuiltModule::implicit). The `QUEUE` above is written against all of Scheme
//! in this way. An embedder gives a program the same convenience with [`Source::implicit`](crate::Source::implicit).

use ragwort_common_front::bundle;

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

/// A prebuilt module of Scheme files. Its `printer` is
/// as in [`Source`](crate::Source).
pub type PrebuiltModule = bundle::PrebuiltModule<ModuleFile>;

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

/// The prebuilt module `scheme`, which passes on every module of [`scheme::MODULES`]. Code that requires it has every procedure of the language.
pub static SCHEME: PrebuiltModule = PrebuiltModule {
    name: ragwort_scheme::SCHEME.0,
    implicit: &[],
    files: &[ModuleFile::scheme(ragwort_scheme::SCHEME.0, ragwort_scheme::SCHEME.1)],
    printer: None,
    requires: &scheme::ALL,
};
