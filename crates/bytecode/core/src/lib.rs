//! The data of the bytecode back end: instructions, frames, position tables and the objects that only the bytecode machine
//! makes. What every back end uses is in `ragwort-common-core`. The machine that runs the code is in `ragwort-bytecode-vm`.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

pub mod frame;
pub mod image;
pub mod keyword;
pub mod kind;
pub mod layout;
pub mod objects;
pub mod op;
pub mod positions;

pub use objects::Procedures;
pub use op::{Capture, Clause, Clauses, Compare, Context, Control, GuardRange, Loaded, Op, Procedure};
