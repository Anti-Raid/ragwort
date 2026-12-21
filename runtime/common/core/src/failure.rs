//! Fault and operation metadata attached to a [`Condition`](crate::objects::Condition).

use ragwort_common_types::Wire;

use crate::{Fault, MachineOp};

/// A built-in operation that can raise a fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Operation {
    /// The intrinsic of this number. Its name and arity come from the back end, through
    /// [`CodeInfo`](crate::report::CodeInfo).
    Intrinsic(u16),
    Machine(MachineOp),
    /// The host call of this number in the runtime's host libraries. The first irritant is its name, a symbol, because only
    /// the runtime knows its host calls.
    Host(u16),
    /// Proxy operation whose fault is blamed on its first argument (a procedure, symbol, or
    /// `(symbol . ...)` pair); remaining irritants are the forwarded arguments.
    /// See [`Traits::FOR_FIRST`](crate::Traits::FOR_FIRST).
    First,
}

/// Fault kind and optional blaming operation stored in a [`Condition`](crate::objects::Condition).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Failure {
    pub fault: Fault,
    pub operation: Option<Operation>,
}
