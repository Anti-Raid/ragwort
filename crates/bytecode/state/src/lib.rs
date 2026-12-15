//! The state of Ragwort's machine that the run loop and the intrinsics share: stack segments, prompts, marks, the state of
//! coroutines, and reports of errors.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

pub mod coroutine;
pub mod ops;
pub mod prompts;
pub mod report;
pub mod segments;
pub mod wind;

pub use ops::BytecodeOps;

use ragwort_common_core::{Fault, failure};
use ragwort_bytecode_core::{frame, objects, positions};
use ragwort_bytecode_core::{Capture, GuardRange, Op};
