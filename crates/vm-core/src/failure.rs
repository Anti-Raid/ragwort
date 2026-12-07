//! Fault and operation metadata attached to a [`Condition`](crate::objects::Condition).

use ragwort_types::Wire;

use crate::intrinsics::IntrinsicRef;
use crate::frame::ExpectedArity;
use crate::{Fault, CoreIntrinsic};

/// A built-in operation that can raise a fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Operation {
    Core(CoreIntrinsic),
    Intrinsic(IntrinsicRef),
    /// Proxy operation whose fault is blamed on its first argument (a procedure, symbol, or
    /// `(symbol . ...)` pair); remaining irritants are the forwarded arguments.
    /// See [`Traits::FOR_FIRST`](crate::Traits::FOR_FIRST).
    First,
}

impl Operation {
    /// Returns the Scheme name of this operation (e.g. `car`), or `None` for [`Operation::First`].
    #[inline]
    pub fn name(self) -> Option<&'static str> {
        match self {
            Operation::Core(intrinsic) => Some(intrinsic.name()),
            Operation::Intrinsic(intrinsic) => Some(intrinsic.name()),
            Operation::First => None,
        }
    }

    /// Returns the expected argument arity of this operation, if fixed or bounded.
    pub fn expected_arity(self) -> Option<ExpectedArity> {
        match self {
            Operation::Core(intrinsic) => intrinsic.expected_arity(),
            Operation::Intrinsic(intrinsic) => Some(intrinsic.def().expected_arity()),
            Operation::First => None,
        }
    }
}

/// Fault kind and optional blaming operation stored in a [`Condition`](crate::objects::Condition).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Failure {
    pub fault: Fault,
    pub operation: Option<Operation>,
}
