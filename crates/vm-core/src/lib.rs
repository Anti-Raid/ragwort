//! The data of Ragwort's virtual machine: instructions, objects, frames, machine operations and images. The machine that runs them is
//! in `ragwort-vm`.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

pub mod builder;
pub mod intrinsics;
pub mod equal;
pub mod failure;
pub mod frame;
pub mod image;
pub mod keyword;
pub mod kind;
pub mod machine_op;
pub mod operands;
pub mod layout;
pub mod report;
pub mod module;
pub mod objects;
pub mod op;
pub mod positions;
pub mod printer;
pub mod request;
pub mod runner;
pub mod structs;
pub mod syntax;
pub mod syntax_case;

// The code of `#[derive(BuiltinStruct)]` names this crate, also in the tests of this crate.
extern crate self as ragwort_vm_core;

/// For the code of the derives.
#[doc(hidden)]
pub use ragwort_types::gc;
/// Declares a builtin struct with the fields of a Rust struct. See [`structs::Declaration`].
pub use ragwort_internal_derive::BuiltinStruct;
pub use intrinsics::{Operands, Traits};
pub use frame::ExpectedArity;
pub use machine_op::MachineOp;
pub use module::{HostArgs, HostContext, Reply};
pub use objects::Procedures;
pub use op::{Argument, Capture, Clause, Clauses, Compare, Context, Control, Described, Expected, Fault, Fuel, GuardRange, Loaded, Op, Procedure};
pub use printer::PrinterDef;
pub use request::Request;
pub use runner::{MIN_SEGMENT, MakeRunner, Outcome, Runner, SEGMENT};
