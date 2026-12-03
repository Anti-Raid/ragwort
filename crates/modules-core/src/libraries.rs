//! The libraries of the program, in files of every language. [`ragwort_front::libraries`] builds them and shares them between
//! arenas. This module describes their files and compiles them: [`Languages`] is the [`Load`] that reads both languages.
//!
//! ```text
//! static QUEUE: Library = Library { name: "std/queue", implicit: &[&SCHEME], files: &[LibraryFile::scheme("queue.rg", QUEUE_SOURCE)], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[], internals: false };
//!
//! let libraries = Libraries::build(&Languages, &[&QUEUE], 64 << 20)?;
//! ```
//!
//! # The libraries of Scheme
//!
//! A Scheme module starts with the forms of the language and with no procedure. The procedures are in the libraries of
//! [`scheme::LIBRARIES`], such as `scheme/number` and `scheme/list`, and [`SCHEME`] passes them all on. They are libraries like any
//! other in the set: each is built once, shared, and loaded into an arena when the arena's code first requires it. So an arena holds
//! only the parts of the language that its code uses.
//!
//! A library's own code can use libraries without requiring them: it names them in [`Library::implicit`](ragwort_front::libraries::Library::implicit).
//! The `QUEUE` above is written against all of Scheme in this way. An embedder gives a program the same convenience with
//! [`Source::implicit`](crate::Source::implicit).

use ragwort_front::libraries::{self, Load};
use ragwort_front::module::{Loaded, Resolver};
use ragwort_types::gc::{Gc, Mutation};
use ragwort_types::symbol::Symbols;
use ragwort_types::syntax::SyntaxSession;
use ragwort_vm::objects::Module;

use crate::{File, Language, Located, Source, load_located};

#[cfg(test)]
#[path = "tests/libraries.rs"]
mod tests;

/// One source file of a [`Library`]. `path` names the file in error messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LibraryFile {
    pub language: Language,
    pub path: &'static str,
    pub text: &'static str,
}

impl LibraryFile {
    pub const fn scheme(path: &'static str, text: &'static str) -> Self {
        Self { language: Language::Scheme, path, text }
    }

    pub const fn native(path: &'static str, text: &'static str) -> Self {
        Self { language: Language::Native, path, text }
    }
}

/// A library whose files are in either language. Its `hosts` are the host functions that its native files can call. Its `printer` and
/// `internals` are as in [`Source`].
pub type Library = libraries::Library<LibraryFile>;

/// The reason why a build of libraries with [`Languages`] failed.
pub type BuildError = libraries::BuildError<Located>;

/// The [`Load`] for libraries whose files are in either language. It builds each library as [`load_located`] builds a module.
pub struct Languages;

impl Load for Languages {
    type File = LibraryFile;
    type Error = Located;
    const BUILD: &'static str = crate::image::BUILD;

    fn load<'gc>(
        &self,
        mc: &Mutation<'gc>,
        symbols: Symbols<'gc>,
        library: &'static Library,
        implicit: &[Gc<'gc, Module>],
        resolver: &mut dyn Resolver<'gc>,
    ) -> Result<Loaded<'gc>, Located> {
        let mut sessions = Vec::with_capacity(library.files.len());
        for file in library.files {
            sessions.push(SyntaxSession::named(mc, file.path, file.text).map_err(|error| Located { error: error.into(), file: None })?);
        }
        let mut files = Vec::with_capacity(sessions.len());
        for (file, session) in library.files.iter().zip(&sessions) {
            files.push(File { language: file.language, session });
        }
        let source = Source { name: library.name, hosts: library.hosts, printer: library.printer, files: &files, implicit, internals: library.internals };
        load_located(mc, symbols, &source, resolver)
    }
}

/// The libraries that hold Scheme's procedures: one for each entry of [`ragwort_scheme::LIBRARIES`], which lists the files of the prelude folder. No
/// library requires another. A library that is written in Scheme names the ones that its code requires:
///
/// ```text
/// static QUEUE: Library = Library { name: "std/queue", requires: &[scheme::library("scheme/list"), scheme::library("scheme/number")], ... };
/// ```
///
/// The libraries have no printer. None of them uses an interpolated string.
pub mod scheme {
    use super::{Library, LibraryFile};

    /// The number of libraries.
    const COUNT: usize = ragwort_scheme::LIBRARIES.len();

    /// The source file of each library.
    static FILES: [[LibraryFile; 1]; COUNT] = files();

    const fn files() -> [[LibraryFile; 1]; COUNT] {
        let mut files = [[LibraryFile::native("", "")]; COUNT];
        let mut index = 0;
        while index < COUNT {
            let (name, source) = ragwort_scheme::LIBRARIES[index];
            files[index] = [LibraryFile::native(name, source)];
            index += 1;
        }
        files
    }

    const fn libraries() -> [Library; COUNT] {
        let mut libraries = [Library { name: "", implicit: &[], files: &[], hosts: &[], printer: None, requires: &[], internals: false }; COUNT];
        let mut index = 0;
        while index < COUNT {
            libraries[index].name = ragwort_scheme::LIBRARIES[index].0;
            libraries[index].files = &FILES[index];
            index += 1;
        }
        libraries
    }

    const fn references() -> [&'static Library; COUNT] {
        let mut references = [&LIBRARIES[0]; COUNT];
        let mut index = 0;
        while index < COUNT {
            references[index] = &LIBRARIES[index];
            index += 1;
        }
        references
    }

    /// The libraries, in the order of [`ragwort_scheme::LIBRARIES`].
    pub static LIBRARIES: [Library; COUNT] = libraries();

    /// A reference to each library of [`LIBRARIES`], as a library's `requires` holds them.
    pub static ALL: [&Library; COUNT] = references();

    /// Returns the library named `name`, such as `scheme/number`. It is for a `static` that describes a library. A name that no library has
    /// stops the build.
    pub const fn library(name: &str) -> &'static Library {
        let mut index = 0;
        while index < COUNT {
            if same(ragwort_scheme::LIBRARIES[index].0, name) {
                return &LIBRARIES[index];
            }
            index += 1;
        }
        panic!("no library of Scheme has this name")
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

/// The library `scheme`, which passes on every library of [`scheme::LIBRARIES`]. Code that requires it has every procedure of the language. An arena
/// that loads it loads them all.
pub static SCHEME: Library = Library {
    name: ragwort_scheme::SCHEME.0,
    implicit: &[],
    files: &[LibraryFile::native(ragwort_scheme::SCHEME.0, ragwort_scheme::SCHEME.1)],
    hosts: &[],
    printer: None,
    requires: &scheme::ALL,
    internals: false,
};
