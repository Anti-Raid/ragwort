//! The data of Ragwort's virtual machine: instructions, objects, frames, intrinsic groups and images. The machine that runs them is
//! in `ragwort-vm`.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

pub mod builder;
pub mod intrinsics;
pub mod equal;
pub mod failure;
pub mod frame;
pub mod image;
pub mod core_intrinsic;
pub mod keyword;
pub mod kind;
pub mod layout;
pub mod report;
pub mod intrinsic_index;
pub mod module;
pub mod objects;
pub mod op;
pub mod positions;
pub mod printer;
pub mod request;
pub mod runner;
pub mod simplify;
pub mod structs;
pub mod syntax;
pub mod syntax_case;

// The code of `#[derive(Group)]` and `#[derive(BuiltinStruct)]` names this crate, also in the tests of this crate.
extern crate self as ragwort_vm_core;

/// For [`Group`](derive@Group).
#[doc(hidden)]
pub use ragwort_types::gc;
/// Implements [`Group`] for an enum of operations. See the trait.
pub use ragwort_internal_derive::Group;
/// Declares a builtin struct with the fields of a Rust struct. See [`structs::Declaration`].
pub use ragwort_internal_derive::BuiltinStruct;
pub use intrinsics::{OpFns, IntrinsicFn, IntrinsicOp, ReplyFn, ValueFns, IntrinsicRef, IntrinsicTable, Intrinsics, Group, Groups, Operands, Traits};
pub use frame::ExpectedArity;
pub use core_intrinsic::CoreIntrinsic;
pub use module::{HostArgs, HostContext, Reply};
pub use objects::Procedures;
pub use op::{Argument, Capture, Clause, Clauses, Compare, Context, Control, Described, Expected, Fault, Fuel, GuardRange, Loaded, Op, Procedure};
pub use printer::PrinterDef;
pub use request::Request;
pub use runner::{MIN_SEGMENT, MakeRunner, Outcome, Runner, SEGMENT};
