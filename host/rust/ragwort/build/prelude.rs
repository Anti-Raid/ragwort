//! Finds the libraries of the Scheme language in the `prelude` folder of `ragwort-scheme`, and generates the code that lists them.
//!
//! # The folder
//!
//! Each `.rg` file of the folder is one library, written in Scheme. The library's name is `scheme/` followed by the file's
//! name: `number.rg` is the library `scheme/number`. A file with another extension is ignored.
//!
//! To add a library, add a file. No other code names the libraries one by one. Cargo runs this script again when the folder changes.
//!
//! # What the script generates
//!
//! The script writes the file `prelude.rs` to the build's output folder, and `src/host/modules.rs` includes it. For a folder that holds
//! `list.rg` and `number.rg`, the file reads:
//!
//! ```text
//! pub const MODULES: [(&str, &str); 2] = [
//!     ("scheme/list", include_str!("/path/to/prelude/list.rg")),
//!     ("scheme/number", include_str!("/path/to/prelude/number.rg")),
//! ];
//!
//! pub const SCHEME: (&str, &str) = ("scheme", "(require scheme/list scheme/number)\n(provide (all-from-out scheme/list scheme/number))\n");
//!
//! pub const PROVIDED: [(&str, &str); 3] = [
//!     ("+", "scheme/number"),
//!     ("car", "scheme/list"),
//!     ("cdr", "scheme/list"),
//! ];
//! ```
//!
//! - `MODULES` is the name and the source of each library, ordered by name. `include_str!` reads the source when the crate is compiled.
//! - `SCHEME` is the name and the source of the `scheme` module. It requires every library and passes on all that they provide, except
//!   for those in [`SEPARATE`].
//! - `PROVIDED` is each name that a library provides, with the library's name. It is ordered by name, so a name can be found with a
//!   binary search. The crate uses it to say which library an unbound name is in.
//!
//! # What a library provides
//!
//! The script does not parse a library. It takes a line that starts with `(define name` as a definition that the library provides.
//! That is right for a library that follows two rules:
//!
//! - It provides every variable that it defines, with `(provide (all-var-defined-out))`. That leaves out a helper whose name starts
//!   with `%`. A library can also leave out helpers in one line, with `(provide (except-out (all-var-defined-out) helper ...))`.
//! - Each of its definitions starts at the beginning of a line.
//! - A `provide` form with a `rename-out` has nothing else in it and stands on one line.
//!
//! A test of the `ragwort-scheme` crate checks `PROVIDED` against what the built libraries export.

use std::fmt::Write;
use std::path::PathBuf;

/// The libraries that `scheme` leaves out. A module cannot define a name that it requires, and these libraries provide names that programs
/// often define themselves, such as `handle`.
const SEPARATE: [&str; 2] = ["scheme/effect", "scheme/typed"];

pub fn write() {
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("cargo says where the crate is"));
    // The libraries are the language's, so they stay with the language's crate. The runtime does not link them: the host
    // hands their sources to it.
    let folder = manifest.join("../../../runtime/scheme/base/prelude");
    // A change to the folder, such as a new file, runs the script again.
    println!("cargo:rerun-if-changed={}", folder.display());
    let mut files: Vec<PathBuf> = Vec::new();
    for entry in std::fs::read_dir(&folder).expect("the prelude folder") {
        let path = entry.expect("an entry of the prelude folder").path();
        if path.extension().is_some_and(|extension| extension == "rg") {
            files.push(path);
        }
    }
    // The order in which a folder lists its files differs between systems. Sorting gives every build the same order.
    files.sort();
    // The names of the libraries that `scheme` covers, in order.
    let mut names = Vec::with_capacity(files.len());
    // Each name that a library defines, with the library's name.
    let mut provided: Vec<(String, String)> = Vec::new();
    // The text of `prelude.rs`.
    let mut generated = String::new();
    writeln!(generated, "/// The libraries of the Scheme language: the name of each, and its source in Scheme. They hold the procedures of the language, and they are").expect("a line");
    writeln!(generated, "/// the files of the crate's `prelude` folder. No library requires another, so they can be built in any order.").expect("a line");
    writeln!(generated, "pub const MODULES: [(&str, &str); {}] = [", files.len()).expect("a line");
    for file in &files {
        let stem = file.file_stem().expect("a file name").to_str().expect("a file name in UTF-8");
        let name = format!("scheme/{stem}");
        // The path is absolute, because `include_str!` would read a relative path from the output folder.
        writeln!(generated, "    ({name:?}, include_str!({:?})),", file.to_str().expect("a path in UTF-8")).expect("a line");
        let text = std::fs::read_to_string(file).expect("a library's source");
        // The helpers that the library leaves out of its exports, and every name that a `provide` form names.
        let mut helpers: Vec<&str> = Vec::new();
        let mut named: Vec<&str> = Vec::new();
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("(provide (except-out (all-var-defined-out) ") {
                helpers.extend(rest.trim_end_matches(')').split_whitespace());
            }
            if let Some(rest) = line.strip_prefix("(provide ") {
                named.extend(rest.split_whitespace().map(|word| word.trim_matches(|c| c == '(' || c == ')')));
            }
        }
        // `(provide (rename-out (%let let) ...))`: the library provides each second name.
        for line in text.lines() {
            let Some(pairs) = line.strip_prefix("(provide (rename-out ") else { continue };
            for pair in pairs.split('(').skip(1) {
                if let Some(outer) = pair.split_whitespace().nth(1) {
                    provided.push((outer.trim_end_matches(')').to_string(), name.clone()));
                }
            }
        }
        for line in text.lines() {
            // The name ends at the first space. The rest of the line is the start of the definition's value. A macro that a library
            // defines is a name of the library too, when a `provide` form names it: `all-var-defined-out` covers variables only.
            let variable = line.strip_prefix("(define ");
            let rest = match variable {
                Some(rest) => Some(rest),
                None => line.strip_prefix("(define-syntax "),
            };
            if let Some(defined) = rest.and_then(|rest| rest.split_whitespace().next())
                && !defined.starts_with('%')
                && !helpers.contains(&defined)
                && (variable.is_some() || named.contains(&defined))
            {
                provided.push((defined.to_string(), name.clone()));
            }
        }
        if !SEPARATE.contains(&name.as_str()) {
            names.push(name);
        }
    }
    writeln!(generated, "];").expect("a line");
    // The `scheme` module names each of its libraries twice: once to require it, and once to pass on what it provides.
    let all = names.join(" ");
    let source = format!("; scheme: the libraries of the Scheme language, except for {}. A module that requires it gets the bindings of them all.\n\n(require {all})\n(provide (all-from-out {all}))\n", SEPARATE.join(" and "));
    writeln!(generated).expect("a line");
    writeln!(generated, "/// The module that passes on the libraries of [`MODULES`], except for `{}`: its name, and its source in Scheme.", SEPARATE.join("` and `")).expect("a line");
    writeln!(generated, "pub const SCHEME: (&str, &str) = (\"scheme\", {source:?});").expect("a line");
    // Sorted by name, then by library, for the binary search of `library_of`.
    provided.sort();
    writeln!(generated).expect("a line");
    writeln!(generated, "/// Each name that a library of [`MODULES`] provides, with the library's name, ordered by name. See [`library_of`].").expect("a line");
    writeln!(generated, "pub const PROVIDED: [(&str, &str); {}] = [", provided.len()).expect("a line");
    for (defined, library) in &provided {
        writeln!(generated, "    ({defined:?}, {library:?}),").expect("a line");
    }
    writeln!(generated, "];").expect("a line");
    let out = PathBuf::from(std::env::var("OUT_DIR").expect("cargo says where the output goes"));
    std::fs::write(out.join("prelude.rs"), generated).expect("the generated list of libraries");
}
