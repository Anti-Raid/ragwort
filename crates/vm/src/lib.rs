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
mod replies;
mod requests;
mod run;
mod step;
mod switch;
mod wind;

/// For the code of the derives of a group or struct that is declared with `crate = ragwort_vm`.
#[doc(hidden)]
pub use ragwort_vm_core::gc;
pub use ragwort_vm_core::{intrinsics, frame, image, kind, module, objects, printer, simplify, structs, syntax_case};
use ragwort_vm_core::{equal, op};
/// The units of work that one unit of fuel pays for. See [`Mutation::spend_work`](ragwort_types::gc::Mutation::spend_work).
pub use ragwort_vm_core::equal::PER_FUEL;
pub use ragwort_vm_core::equal::Equality;

pub use ragwort_vm_core::{BuiltinStruct, OpFns, IntrinsicFn, IntrinsicOp, ReplyFn, ValueFns, IntrinsicRef, IntrinsicTable, Intrinsics, Group, Groups, Operands, Traits};
pub use ragwort_vm_core::{Argument, Capture, Clause, Clauses, Compare, Context, Control, Described, Expected, Fault, Fuel, GuardRange, Loaded, Op, Procedure};
pub use ragwort_vm_core::{ExpectedArity, HostArgs, HostContext, CoreIntrinsic, PrinterDef, Reply, Request};
pub use ragwort_vm_state::report;
use ragwort_vm_state::{coroutine, prompts, segments};
pub use segments::CHUNK;
pub use ragwort_intrinsics::Run;
pub use ragwort_vm_core::Procedures;
pub use cancel::CancelToken;
pub use machine::{Machine, MachineRunner, PendingCall, SLICE};
pub use ragwort_intrinsics::{STANDARD, Standard};
pub use ragwort_vm_core::{MIN_SEGMENT, MakeRunner, Outcome, Runner, SEGMENT};
