//! Intermediate representations (IRs) for the micropass compiler pipeline.
//!
//! Each pass either optimizes an IR within the same grammar (e.g. `cp0: L2 -> L2`) or lowers
//! the language by eliminating specific syntactic forms. Each IR is represented as a flat arena
//! table of nodes referencing children by numeric IDs (generated via the `language!` macro in each
//! IR module) rather than as a heap-allocated tree of boxed structures:
//! - [`L0`](ragwort_front::ir::l0): the front crate's lowered form of a top-level form. Module-level variable references
//!   (`Place::Slot`) are slot access primitives, and all variables are lexical [`Var`] identifiers.
//! - `L1`: the compiler's own copy of `L0`, which the passes after it read.
//! - `L2`: Eliminates `Letrec` via Waddell–Sarkar–Dybvig fixing into sequential `Let` bindings
//!   of values, `Fix` groups (mutually recursive unassigned lambdas), sequences, and assignments.
//! - `L3`: Performs assignment conversion, wrapping mutable variables accessed across closure or
//!   continuation boundaries into explicit heap boxes (`MakeBox`, `Unbox`, `SetBox`) after contification.
//!   Remaining assigned variables are mutated in place within frame registers via `Set`. Introduces
//!   `Join` and `Jump` forms from contification.
//! - `L4`: Performs closure conversion, partitioning variable references into [`VarRef::Local`]
//!   and [`VarRef::Upvalue`], with every closure annotated with an [`UpvalSource`] capture table.
//! - `L5`: Represents each function as a control flow graph of basic blocks in SSA form with block
//!   parameters at merge points; see the `l5` module.

pub(crate) mod l1;
pub(crate) mod l2;
pub(crate) mod l3;
pub(crate) mod l4;

pub(crate) use ragwort_front::ir::{Inlined, Origins, Site, Supply};

use crate::Var;

/// The origin of a closure's upvalue within its immediately enclosing function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UpvalSource {
    /// Sourced from a local variable in the enclosing function's frame.
    Local(Var),
    /// Sourced from upvalue slot `index` in the enclosing function's capture table.
    Upvalue(u32),
    /// Sourced from the enclosing function's own closure object (`frame::CLOSURE`, located in register 0).
    SelfClosure,
}

/// A resolved variable reference within a closure-converted expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarRef {
    Local(Var),
    Upvalue(u32),
    /// References the currently executing closure object (`frame::CLOSURE`, located in register 0).
    SelfClosure,
}
