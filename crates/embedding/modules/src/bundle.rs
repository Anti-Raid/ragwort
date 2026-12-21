//! Prebuilt modules written in Scheme. This module describes their files. A runtime loads them from source.
//!
//! ```text
//! static QUEUE: PrebuiltModule = PrebuiltModule { name: "std/queue", implicit: &[&SCHEME], files: &[ModuleFile::scheme("queue.rg", QUEUE_SOURCE)], requires: &[] };
//! ```
//!
//! # Scheme's prebuilt modules
//!
//! A Scheme module starts with the forms of the language and with no procedure. The procedures are in the prebuilt modules of
//! [`scheme::MODULES`], such as `scheme/number` and `scheme/list`, and [`SCHEME`] passes them all on. They are prebuilt modules like any
//! other.
//!
//! A prebuilt module's own code can use other prebuilt modules without requiring them: it names them in
//! [`PrebuiltModule::implicit`]. The `QUEUE` above is written against all of Scheme
//! in this way. An embedder gives a program the same convenience with `Source::implicit`.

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

/// A module declared ahead of time.
///
/// - `name`: Module name used in `require` (e.g. `std/queue`).
/// - `implicit`: Prebuilt modules imported without a `require`, in order (later exports shadow earlier ones); loaded first.
/// - `files`: Source files in compilation order, sharing one top-level body.
/// - `requires`: Prebuilt modules that this module's code requires; loaded first.
#[derive(Clone, Copy, Debug)]
pub struct PrebuiltModule {
    pub name: &'static str,
    pub implicit: &'static [&'static PrebuiltModule],
    pub files: &'static [ModuleFile],
    pub requires: &'static [&'static PrebuiltModule],
}

/// The prebuilt modules that hold Scheme's procedures: one for each entry of [`crate::MODULES`], which lists the files of the prelude
/// folder. None requires another. A prebuilt module that is written in Scheme names the ones that its code requires:
///
/// ```text
/// static QUEUE: PrebuiltModule = PrebuiltModule { name: "std/queue", requires: &[scheme::module("scheme/list"), scheme::module("scheme/number")], ... };
/// ```
///
pub mod scheme {
    use super::{PrebuiltModule, ModuleFile};

    /// The number of modules.
    const COUNT: usize = crate::MODULES.len();

    /// The source file of each prebuilt.
    static FILES: [[ModuleFile; 1]; COUNT] = files();

    const fn files() -> [[ModuleFile; 1]; COUNT] {
        let mut files = [[ModuleFile::scheme("", "")]; COUNT];
        let mut index = 0;
        while index < COUNT {
            let (name, source) = crate::MODULES[index];
            files[index] = [ModuleFile::scheme(name, source)];
            index += 1;
        }
        files
    }

    const fn modules() -> [PrebuiltModule; COUNT] {
        let mut modules = [PrebuiltModule { name: "", implicit: &[], files: &[], requires: &[] }; COUNT];
        let mut index = 0;
        while index < COUNT {
            modules[index].name = crate::MODULES[index].0;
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

    /// The modules, in the order of [`crate::MODULES`].
    pub static MODULES: [PrebuiltModule; COUNT] = modules();

    /// A reference to each module of [`MODULES`], as a prebuilt module's `requires` holds them.
    pub static ALL: [&PrebuiltModule; COUNT] = references();

    /// Returns the module named `name`, such as `scheme/number`. It is for a `static` that describes a prebuilt module. A name that no
    /// module has stops the build.
    pub const fn module(name: &str) -> &'static PrebuiltModule {
        let mut index = 0;
        while index < COUNT {
            if same(crate::MODULES[index].0, name) {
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
    name: crate::SCHEME.0,
    implicit: &[],
    files: &[ModuleFile::scheme(crate::SCHEME.0, crate::SCHEME.1)],
    requires: &scheme::ALL,
};
