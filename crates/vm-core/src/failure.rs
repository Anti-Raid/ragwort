//! What a condition records about the fault that raised it.

use ragwort_types::Wire;

use crate::intrinsics::IntrinsicRef;
use crate::frame::ExpectedArity;
use crate::{Fault, CoreIntrinsic};

/// A built-in operation that can raise a fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Operation {
    Core(CoreIntrinsic),
    Intrinsic(IntrinsicRef),
    /// An operation ran for what its first argument names, and that is what failed. The first of the values of the condition is
    /// that argument: a procedure, a symbol, or a pair whose first element is a symbol. The other values are the arguments that it
    /// was given. See
    /// [`Traits::FOR_FIRST`](crate::Traits::FOR_FIRST).
    First,
}

impl Operation {
    /// Returns the name programs call the operation by, such as `car`. [`Operation::First`] has none of its own: the first value
    /// of the condition names it.
    #[inline]
    pub fn name(self) -> Option<&'static str> {
        match self {
            Operation::Core(intrinsic) => Some(intrinsic.name()),
            Operation::Intrinsic(intrinsic) => Some(intrinsic.name()),
            Operation::First => None,
        }
    }

    /// Returns the expected argument arity of this operation, if it has a fixed or bounded arity.
    pub fn expected_arity(self) -> Option<ExpectedArity> {
        match self {
            Operation::Core(intrinsic) => intrinsic.expected_arity(),
            Operation::Intrinsic(intrinsic) => Some(intrinsic.def().expected_arity()),
            Operation::First => None,
        }
    }
}

/// The payload of a [`Condition`](crate::objects::Condition): the kind of fault, and the operation that raised it when the VM could identify one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Failure {
    pub fault: Fault,
    pub operation: Option<Operation>,
}
