//! Ragwort's base language: Scheme in the style of R7RS and Racket. This crate expands it to the
//! compiler's core forms and compiles it.
//!
//! The expander handles `quote`, `if`, `lambda`, `case-lambda`, `define`, `set!`, `begin`, `let`, `letrec` and
//! `letrec*` directly. Named `let`, `let*`, `and`, `or`, `when`, `unless`, `cond`, `case`, `do`,
//! `quasiquote`, `guard`, `match`, `struct-copy`, `with-continuation-mark`, `let/cc`, `let/ec`, `let/1cc`, `rg/block`,
//! `rg/loop`, `rg/break`, `rg/continue`, `rg/guard`, `rg/switch`, `syntax-rules` and `with-syntax` are built-in macros written in Rust. They expand hygienically with sets of scopes,
//! in the same way as the macros that a program defines.
//!
//! `case-lambda` makes a procedure with several clauses, as in R7RS: `(case-lambda [(a) ...] [(a b . more) ...])`. A call runs the first
//! clause that takes its number of arguments. A clause takes plain parameters and a rest parameter, and no default or keyword. A call
//! that no clause takes is an arity error that lists the numbers the procedure takes.
//!
//! `struct` defines a struct type, as Racket's `struct` does: `(struct point (x y))` defines the
//! constructor `point`, the predicate `point?` and the accessors `point-x` and `point-y`. A
//! struct is printed with its fields. Two instances of one type are `equal?` when their fields
//! are `equal?`, unless the type is declared `#:identity-eq?`. A struct type can have subtypes.
//! `match` destructures a struct, and `struct-copy` copies one with some fields changed. The
//! `structs` module's documentation describes the form in full.
//!
//! `enum` defines a sum type, as Rust's `enum` does: `(enum Option None (Some value))`. A value of
//! the type is one of its variants, `Option:None` or `(Option:Some 1)`. A `match` over the variants
//! must handle each of them. The `structs` module's documentation describes it too.
//!
//! `case` compares its key with the data of each clause by `equal?`, as Racket does. So a string matches a datum with the same
//! characters, however the string was made.
//!
//! `(rg/switch index [body ...] ... [else body ...])` runs the clause at position `index`, or the `else` clause if `index` is not
//! the position of a clause. The VM always jumps to the clause by a table. `match` over three or more variants of an enum does too.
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
//! A program defines macros with `define-syntax`, `let-syntax` and `letrec-syntax`, as in R6RS.
//! A transformer is a procedure that takes the syntax object of a macro use and returns syntax.
//! `syntax-case` destructures a syntax object and `syntax` builds one. `quasisyntax` is a `syntax` template with expressions in
//! it: `` #`(list #,x #,@xs) ``. `quote-syntax` returns its
//! argument as a syntax object, unchanged. The expander runs each transformer in a VM machine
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
//! [`load`] loads code as a module. The files of a module form one body. All top-level
//! definitions are bound before any expression is expanded, so definitions can refer to each
//! other in any order and across files. An [`Expander`] expands a module's Scheme files into a
//! [`ModuleBuilder`](ragwort_common_front::module::ModuleBuilder). Other front ends can add to the
//! same builder, so a module can have files in more than one
//! language. A name that is not a local variable, a definition or an import is an error. `(require spec ...)` and `(provide spec ...)` are allowed only at the top level.
//!
//! # Libraries
//!
//! A Scheme module starts with the forms above and with no procedure. Procedures such as `car` and `+` are exports of libraries, which
//! a module requires. [`MODULES`] lists them. Each is a file of the crate's `prelude` folder, written in Scheme. The build script finds
//! the files, so a new file there is a new library:
//!
//! - `scheme/core`: `eq?`, `eqv?`, `equal?`, `not`, booleans, `void`, `values`, `apply`, symbols, keywords, boxes, and what a program can ask about procedures, structs and external references
//! - `scheme/number`: arithmetic, comparison, bitwise operations, `number->string` and `string->number`
//! - `scheme/fixnum`: `fixnum?` and the `fx` operations, which take and return fixnums only (`fx+`, `fx<`, `fxand`, ...)
//! - `scheme/list`: pairs and lists
//! - `scheme/string`: strings, characters and string cursors
//! - `scheme/vector`, `scheme/bytevector`
//! - `scheme/table`: tables, and `let/tbl`, which binds names to values of a table, such as the options a procedure takes
//! - `scheme/error`: `raise`, `error`, `call-with-exception-handler` and the parts of an error object
//! - `scheme/cont`: `call/cc` and continuation marks
//! - `scheme/dynamic-wind`, `scheme/coro` (coroutines), `scheme/syntax` (syntax objects)
//! - `scheme/weak`: weak references (`make-weak`, `weak?`, `weak/upgrade`) and ephemeron tables (`make-ephemeron-table` and the
//!   `ephemeron-table-` procedures), which do not keep what they refer to alive
//! - `scheme/debug`: `debug/info` and `debug/traceback`, which read the running code level by level as Luau's `debug` library does
//! - `scheme/datatype`: `define-datatype` and `cases`, as in "Essentials of Programming Languages". They are `syntax-case` macros
//!   over `enum` and `match`, and the library's source shows how such a macro is written
//! - `scheme`: all of the above. See [`SCHEME`].
//!
//! The forms need no library. `guard` and `with-continuation-mark`, for example, work in a module that requires nothing. An embedder can make a module
//! require libraries implicitly. A module can define a name that an implicitly required library also exports. The module's definition then shadows it.

mod derived;
mod expand;
mod formals;
mod matching;
mod structs;
mod transformer;

// The tests compile with the bytecode compiler and run on the VM.
#[cfg(test)]
#[cfg(feature = "bytecode")]
#[path = "tests/base.rs"]
mod tests;

use ragwort_common_front::{BackendCompile, CompileError};
use ragwort_common_front::module::{Loaded, Resolver};
use ragwort_reader_scheme::{ReadError, Reading};
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_core::PrinterDef;
use ragwort_common_core::objects::Module;

pub use ragwort_common_expander::{ExpandError, ExpandErrorKind};
pub(crate) use ragwort_common_expander::{scope, tree};

pub use crate::expand::{Expander, Top};

// `MODULES`, `SCHEME` and `PROVIDED`, which the build script writes from the files of the `prelude` folder.
include!(concat!(env!("OUT_DIR"), "/prelude.rs"));

/// Returns the name of the library that provides the procedure `name`, such as `scheme/list` for `car`. A report of an unbound name can
/// then say which library to require.
pub fn library_of(name: &str) -> Option<&'static str> {
    PROVIDED.binary_search_by(|&(provided, _)| provided.cmp(name)).ok().map(|index| PROVIDED[index].1)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Read(ReadError),
    Expand(ExpandError),
    Compile(CompileError),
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

/// Builds the module named `name` from the Scheme source in `files`, and expands and compiles each
/// of its forms with the bytecode compiler, as [`load_with`] does.
#[cfg(feature = "bytecode")]
pub fn load<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    name: &str,
    printer: Option<&'static PrinterDef>,
    files: &[&SyntaxSession],
    implicit: &[Gc<'gc, Module>],
    resolver: &mut dyn Resolver<'gc>,
) -> Result<Loaded<'gc>, Error> {
    load_with(mc, symbols, name, printer, files, implicit, resolver, &ragwort_bytecode_compiler::Compiler::DEFAULT)
}

/// Builds the module named `name` from the Scheme source in `files`, and expands and compiles each
/// of its forms with `backend`, which also runs the code of the module that runs during expansion. The files form one body.
/// Names are interned in `symbols`. The module implicitly requires each module of `implicit` in order, which must have run. An
/// export of a later module shadows the same name from an earlier one. `resolver` finds the modules that `require` forms name.
/// `printer` writes the values in the module's interpolated strings.
#[allow(clippy::too_many_arguments)]
pub fn load_with<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    name: &str,
    printer: Option<&'static PrinterDef>,
    files: &[&SyntaxSession],
    implicit: &[Gc<'gc, Module>],
    resolver: &mut dyn Resolver<'gc>,
    backend: &dyn BackendCompile,
) -> Result<Loaded<'gc>, Error> {
    let mut expander = Expander::new(mc, symbols, name, printer, implicit, backend)?;
    let mut tops = Vec::new();
    let mut declared = Vec::new();
    for session in files {
        let mut reading = Reading::new(mc, symbols, session)?;
        while let Some(node) = reading.read(&mut expander.tree)? {
            let first = u32::try_from(tops.len()).map_err(|_| OutOfMemory)?;
            expander.declare(node, first, &mut declared, resolver)?;
            tops.append(&mut declared);
        }
    }
    expander.provide()?;
    expander.skip_unnamed_templates();
    expander.builder().start(mc)?;
    // A form that reads a variable defined as a frozen table waits until every form is lowered, so that its reads can be folded. See
    // `ModuleBuilder::settle`.
    let mut compiled = Vec::with_capacity(tops.len());
    let mut waiting = Vec::new();
    for (i, top) in tops.into_iter().enumerate() {
        let index = u32::try_from(i).map_err(|_| OutOfMemory)?;
        let form = expander.lower(top, index)?;
        if expander.builder().reads_frozen_table(form.core()) {
            waiting.push((index, form));
            compiled.push(None);
        } else {
            compiled.push(Some(expander.builder().compile(mc, index, form)?));
        }
    }
    expander.builder().settle(waiting.iter().map(|(_, form)| form.core()));
    for (index, form) in waiting {
        compiled[index as usize] = Some(expander.builder().compile(mc, index, form)?);
    }
    let thunks: Vec<Value<'gc>> = compiled.into_iter().flatten().collect();
    let warnings = expander.take_warnings();
    let module = expander.finish()?;
    Ok(Loaded { module, thunks, warnings })
}
