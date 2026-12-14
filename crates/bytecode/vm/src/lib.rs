//! Ragwort's virtual machine: executes register-based bytecode using segmented stacks allocated in the garbage-collected arena.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

#![cfg_attr(feature = "become", feature(explicit_tail_calls))]
#![cfg_attr(feature = "become", allow(incomplete_features))]

mod cancel;
mod debug;
pub mod keyword;
mod machine;
mod outer;
mod passed;
pub mod host;
mod requests;
mod run;
mod step;
mod switch;
mod wind;

/// For the code of the derives of a group or struct that is declared with `crate = ragwort_bytecode_vm`.
#[doc(hidden)]
pub use ragwort_common_core::gc;
pub use ragwort_common_core::{intrinsics, module, printer, structs, syntax_case};
use ragwort_common_core::equal;

/// The objects of the bytecode back end and the objects that every back end uses.
pub mod objects {
    pub use ragwort_bytecode_core::objects::*;
    pub use ragwort_common_core::objects::*;
}

/// The kinds of values. [`kind_of`](kind::kind_of) returns the kind of a value of this machine.
pub mod kind {
    pub use ragwort_bytecode_core::kind::*;
    pub use ragwort_common_core::kind::*;
}

/// The frames of the bytecode back end and the arity of procedures.
pub mod frame {
    pub use ragwort_bytecode_core::frame::*;
    pub use ragwort_common_core::arity::*;
}

/// The image metadata of the bytecode back end's objects and of the objects that every back end uses.
pub mod image {
    pub use ragwort_bytecode_core::image::*;
    pub use ragwort_common_core::image::*;
}
/// The units of work that one unit of fuel pays for. See [`Mutation::spend_work`](ragwort_common_types::gc::Mutation::spend_work).
pub use ragwort_common_core::equal::PER_FUEL;
pub use ragwort_common_core::equal::Equality;

pub use ragwort_common_core::{BuiltinStruct, MachineOp, Operands, Traits};
pub use ragwort_bytecode_intrinsics::{Def, Intrinsic, IntrinsicIndex, Needs, Test, ValueFns, simplify};
pub use ragwort_common_core::{Argument, Described, Expected, Fault, Fuel};
pub use ragwort_bytecode_core::{Capture, Clause, Clauses, Compare, Context, Control, GuardRange, Loaded, Op, Procedure};
pub use ragwort_common_core::{ExpectedArity, HostArgs, HostContext, PrinterDef, Reply, Request};
pub use ragwort_bytecode_state::report;
use ragwort_bytecode_state::{coroutine, prompts, segments};
pub use segments::CHUNK;
pub use ragwort_bytecode_intrinsics::Run;
pub use ragwort_bytecode_core::Procedures;
pub use cancel::CancelToken;
pub use machine::{Machine, MachineRunner, SLICE, Session};
pub use host::{HostLib, VmCx};
pub use ragwort_common_core::{MIN_SEGMENT, Outcome, Runner, SEGMENT};
