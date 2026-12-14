//! Static types for the high-level embedding API. The root of the crate re-exports them, with `Error` as [`HandleError`](crate::HandleError).
//!
//! A value of the arena carries the lifetime of a step, so it cannot be kept after the step ends. The types of this module have no lifetime.
//! They can be stored in Rust data, kept between steps and passed around freely.
//!
//! # The types
//!
//! - [`Value`] is any value. A value that is not an object is held as plain Rust data, such as [`Value::Integer`]. An object is held as a handle of its kind.
//! - A handle, such as [`RagwortString`] or [`Table`], keeps one object alive. It is a [`Handle`](ragwort_common_types::gc::Handle) that is known to hold a value of one kind.
//! - [`Weak`] is a handle that does not keep its object alive.
//!
//! [`RagwortString::text`] reads the text of a string handle, borrowing it where the arena can lend it. See [`TextBuffer`].
//!
//! This module holds data only. It runs no code of a program. Its types are made and read inside a step, with the arena's `Mutation`.
//!
//! # Example
//!
//! ```
//! use ragwort::{FromValue, Limits, ModuleBuilder, Ragwort, SCHEME};
//!
//! let bundle = Ragwort::build_bundle(&[&SCHEME], 64 << 20).unwrap();
//! let limits = Limits { heap: 16 << 20, fuel: 10_000_000, cleanup_fuel: 100_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
//! let ragwort = Ragwort::new(bundle, limits).unwrap();
//! // Made by one run, and kept after it.
//! let main = ModuleBuilder::new("main").file("main.rg", "(require scheme) (string-append \"kept \" \"between runs\")");
//! let (_, kept) = main.run(&ragwort).unwrap();
//! assert_eq!(kept.type_name(), "string");
//! // Another run, after which the arena can be collected.
//! ModuleBuilder::new("other").file("other.rg", "(require scheme) (make-vector 1000 0)").run(&ragwort).unwrap();
//! // Read after it.
//! assert_eq!(String::from_value(kept, &ragwort).unwrap(), "kept between runs");
//! ```
//!
//! # Equality
//!
//! Two handles are equal if they hold the same object. This is the comparison of `eq?`. Two strings with the same text are not always the same object.
//!
//! [`Value::eqv`] and [`Value::equal`] compare two values as `eqv?` and `equal?` do, inside a step.
//!
//! # Handles and cycles
//!
//! A handle keeps its object alive whatever else happens in the arena. Rust data that an arena object owns should hold a [`Weak`] instead.
//! See [`WeakHandle`](ragwort_common_types::gc::WeakHandle) for the reason.

mod handle;
mod text;
mod value;

#[cfg(test)]
#[path = "tests/values.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/text.rs"]
mod text_tests;

pub use handle::{
    BoxRef, Bytevector, Coroutine, EphemeronTable, ErrorObject, External, Keyword, Number, Other, Pair, Procedure, PromptTag, RagwortString, StringBuffer, StringBuilder, StringCursor,
    Struct, StructType, Symbol, Syntax, Table, Vector, Weak, WeakRef,
};
pub use text::{Pieces, SHORT_TEXT, TextBuffer};
pub use value::{Error, Value};
