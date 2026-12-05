//! Ragwort's virtual machine: executes register-based bytecode using segmented stacks allocated in the garbage-collected arena.

mod coroutine;
mod debug;
mod equal;
pub mod image;
pub mod frame;
mod intrinsic;
pub mod keyword;
mod machine;
pub mod module;
pub mod objects;
mod op;
mod passed;
pub mod printer;
mod prompts;
pub mod report;
pub mod structs;
mod request;
mod run;
mod segments;
mod syntax;
pub mod syntax_case;
mod wind;

pub use frame::ExpectedArity;
pub use segments::CHUNK;
pub use intrinsic::{Intrinsic, is_procedure};
pub use machine::{MIN_SEGMENT, Machine, Outcome, SEGMENT};
pub use module::{Deferred, HostArgs, HostContext, HostDef, HostFn, Purity, Reply};
pub use op::{Capture, Clause, Clauses, Compare, Context, Control, Fault, Fuel, GuardRange, Op};
pub use printer::PrinterDef;
pub use request::Request;
