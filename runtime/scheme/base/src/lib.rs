//! Ragwort's base language: Scheme in the style of R7RS and Racket. This crate expands it to the
//! compiler's core forms and compiles it.
//!
//! The expander handles `quote`, `if`, `lambda`, `case-lambda`, `define`, `set!`, `begin`, `let`, `letrec` and
//! `letrec*` directly. Named `let`, `let*`, `and`, `or`, `when`, `unless`, `cond`, `case`, `do`,
//! `quasiquote`, `guard`, `match`, `with-continuation-mark`, `let/cc`, `let/ec`, `rg/block`,
//! `rg/loop`, `rg/break`, `rg/continue`, `rg/guard`, `rg/switch`, `rg/danger`, `rg/unsafe`, `cond-expand`, `syntax-rules`, `define-syntax-rule` and `with-syntax` are built-in macros written in Rust. They expand hygienically with sets of scopes,
//! in the same way as the macros that a program defines.
//!
//! `case-lambda` makes a procedure with several clauses, as in R7RS: `(case-lambda [(a) ...] [(a b . more) ...])`. A call runs the first
//! clause that takes its number of arguments. A clause takes plain parameters and a rest parameter, and no default. A call
//! that no clause takes is an arity error that lists the numbers the procedure takes.
//!
//! `define-table-type` defines a type of tables with fixed keys: `(define-table-type point (x y))` defines the constructor `point`, the predicate `point?` and the
//! type `point-type`. `match` destructures such a table. `struct` is a short name for the form. `(enum Shape (Circle radius) Empty)` defines a type with
//! variants, and `match` checks that its clauses cover them. The `table_types` module's documentation describes the forms in full.
//!
//!
//! `#^(key datum) x` writes a property on `x`, which says something about code without changing it. `#^"text" x` writes a `doc` property. `syntax-property` gives macros the properties on any syntax. `(provide (properties-out (key ...) spec ...))` keeps the properties with these keys for the macros of other modules. See the documentation of the module `properties`.
//!
//! `(rg/unsafe fast safe)` is `fast`, in which `rg/intr` may name unsafe intrinsics. Those trust their arguments, so a wrong use can damage the memory of the runtime. Anywhere else they
//! are an error. A host can choose to run `safe` in its place, see [`Source::no_unsafe`]. So `safe` cannot be left out. If there is no safe way, it can raise an error. Both are checked for
//! mistakes, but only one is compiled. Inside of `safe`, neither `rg/unsafe` nor an unsafe intrinsic can occur.
//!
//! `(rg/danger expr)` is `expr`. It says to the type checker that `expr` may break the types of typed code, but not the runtime's memory.
//!
//! `case` compares its key with the data of each clause by `equal?`, as Racket does. So a string matches a datum with the same
//! characters, however the string was made.
//!
//! `(rg/switch index [body ...] ... [else body ...])` runs the clause at position `index`, or the `else` clause if `index` is not
//! the position of a clause. Compiled code always jumps to the clause by a table.
//! So does `case` with three or more keys, when the compiler finds the keys. Fixnum keys that fill at least half of a range pick
//! the clause by position. Other keys are fixnums, characters, symbols, keywords and strings. One instruction compares the key
//! with up to eight of them, and looks it up in a table when there are more:
//!
//! ```text
//! (rg/switch index
//!   ['nop]       ; 0
//!   ['push]      ; 1
//!   ['pop]       ; 2
//!   [else 'bad])
//! ```
//!
//! `cond-expand` picks code by feature when a module is expanded, as in R7RS. The `cond_expand` module's documentation describes it.
//!
//! A program defines macros with `define-syntax`, `let-syntax` and `letrec-syntax`, as in R6RS.
//! A transformer is a procedure that takes the syntax object of a macro use and returns syntax.
//! `syntax-case` destructures a syntax object and `syntax` builds one. `quasisyntax` is a `syntax` template with expressions in
//! it: `` #`(list #,x #,@xs) ``. `quote-syntax` returns its
//! argument as a syntax object, unchanged. The expander runs each transformer in the runtime
//! during expansion. Its
//! transformer can refer to the names that the module requires. It cannot refer to the module's
//! own variables, because they are not defined yet when the transformer runs.
//!
//! `(define-for-syntax name value)` defines a variable for transformers, at the top level. `(begin-for-syntax form ...)` runs
//! forms during expansion, and a `define` among them is such a definition. Run-time code cannot use these variables. A module is
//! loaded once for code of every phase, so `(require (for-syntax spec))` requires as `(require spec)` does. But run-time code
//! cannot use a name that the module requires only that way. The files of a module share its compile-time variables. A module
//! provides one by name, or with `(provide (for-syntax name ...))`, and `all-defined-out` includes them.
//!
//! A module can provide a macro that it defines at the top level, and another Scheme module can require it. The names in the macro's
//! output refer to the bindings of the module that defines the macro, whether or not that module provides them.
//!
//! [`load_with`] loads code as a module. The files of a module form one body. All top-level
//! definitions are bound before any expression is expanded, so definitions can refer to each
//! other in any order and across files. An [`Expander`] expands a module's Scheme files into a
//! [`ModuleBuilder`](ragwort_compiler::front::module::ModuleBuilder). Other front ends can add to the
//! same builder, so a module can have files in more than one
//! language. A name that is not a local variable, a definition or an import is an error. `(require spec ...)` and `(provide spec ...)` are allowed only at the top level.
//!
//! # Libraries
//!
//! A Scheme module starts with the forms above and with no procedure. Procedures such as `car` and `+` are exports of libraries, which
//! a module requires. `modules::MODULES` of `ragwort` lists them. Each is a file of this crate's `prelude` folder, written in Scheme. The build script of that crate finds
//! the files, so a new file there is a new library:
//!
//! - `scheme/core`: `eq?`, `eqv?`, `equal?`, `not`, booleans, `void`, `values`, `apply`, symbols, keywords, boxes, and what a program can ask about procedures and external references
//! - `scheme/number`: arithmetic, comparison, bitwise operations, `number->string` and `string->number`
//! - `scheme/list`: pairs and lists
//! - `scheme/string`: strings, characters and string cursors
//! - `scheme/vector`, `scheme/bytevector`
//! - `scheme/table`: tables, and `let/tbl`, which binds names to values of a table, such as the options a procedure takes
//! - `scheme/error`: `raise`, `error`, `call-with-exception-handler` and the parts of an error object
//! - `scheme/cont`: `call/cc` and continuation marks, which coroutines inherit for a key of `make-inherited-mark-key`
//! - `scheme/dynamic-wind`, `scheme/coro` (coroutines), `scheme/syntax` (syntax objects)
//! - `scheme/parameter`: `make-parameter` and `parameterize`. A coroutine keeps the parameters in effect where it was made
//! - `scheme/datatype`: `define-datatype` and `cases`, as in "Essentials of Programming Languages". They are `syntax-case` macros
//!   over `enum` and `match`
//! - `scheme/weak`: weak references (`make-weak`, `weak?`, `weak/upgrade`) and ephemeron tables (`make-ephemeron-table` and the
//!   `ephemeron-table-` procedures), which do not keep what they refer to alive
//! - `scheme/debug`: `debug/info` and `debug/traceback`, which read the running code level by level as Luau's `debug` library does
//! - `scheme/effect`: `make-effect`, `perform` and `handle`: effects, whose handler can go on with the code that performed them
//! - `scheme/typed`: the syntax of typed code as macros, such as `define:` and `struct:`, which write types as properties; its own `lambda` and `let` forms, which take types; `int?`, `float?`
//! - `scheme`: all of the above except `scheme/effect` and `scheme/typed`, which provide names that programs often define themselves. See `modules::SCHEME` of `ragwort`.
//!
//! The forms need no library. `guard` and `with-continuation-mark`, for example, work in a module that requires nothing. An embedder can make a module
//! require libraries implicitly. A module can define a name that an implicitly required library also exports. The module's definition then shadows it.

mod cond_expand;
mod core_data;
mod derived;
mod expand;
mod expander;
mod formals;
mod load;
mod matching;
mod properties;
mod table_types;
mod transformer;

// The tests load their sources inside the wasm runtime and run them there.
#[cfg(test)]
#[path = "tests/base.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/runtime.rs"]
mod runtime;

// The tests of modules made from several files, requires, host calls and intrinsics, loaded inside the wasm runtime.
#[cfg(test)]
#[path = "tests/module_tests/modules.rs"]
mod module_tests;

use ragwort_compiler::front::CompileError;
use ragwort_reader_scheme::ReadError;
use ragwort_common_types::gc::OutOfMemory;

pub use crate::expander::{ExpandError, ExpandErrorKind};
pub(crate) use crate::expander::{scope, tree};


pub use crate::expand::{Expander, Top};
pub use crate::load::{Located, Source, expand_with, load_with};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Read(ReadError),
    Expand(ExpandError),
    Compile(CompileError),
}

impl Error {
    /// Returns the byte range of an unbound-identifier error. For standard Scheme procedures,
    /// `modules::library_of` of `ragwort` gives the library to require.
    #[cfg(test)]
    pub fn unbound(&self) -> Option<(u32, u32)> {
        match self {
            Error::Expand(error) if error.kind == ExpandErrorKind::Unbound => Some((error.start, error.end)),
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

impl From<OutOfMemory> for Error {
    fn from(error: OutOfMemory) -> Self {
        Error::Expand(error.into())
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
