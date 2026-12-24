//! The data of Ragwort's virtual machine that every back end uses: objects, faults, arity and machine operations.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

pub mod arity;
pub mod builder;
pub mod intrinsics;
pub mod equal;
pub mod failure;
pub mod fault;
pub mod fuel;
pub mod host;
pub mod kind;
pub mod operands;
pub mod layout;
pub mod report;
pub mod module;
pub mod objects;
pub mod printer;
pub mod runner;
pub mod structs;
pub mod syntax;
pub mod syntax_case;

// The code of `#[derive(BuiltinStruct)]` names this crate, also in the tests of this crate.
extern crate self as ragwort_common_core;

/// For the code of the derives.
#[doc(hidden)]
pub use ragwort_common_types::gc;
/// Declares a builtin struct with the fields of a Rust struct. See [`structs::Declaration`].
pub use ragwort_common_derive::BuiltinStruct;
pub use intrinsics::{Operands, Traits};
pub use arity::ExpectedArity;
pub use fault::{Argument, Described, Expected, Fault};
pub use fuel::Fuel;
pub use module::{HostArgs, HostContext};
pub use printer::PrinterDef;
pub use runner::{MIN_SEGMENT, Outcome, Runner, SEGMENT};
