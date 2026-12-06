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
}

impl Operation {
    /// Returns the name programs call the operation by, such as `car`.
    #[inline]
    pub fn name(self) -> &'static str {
        match self {
            Operation::Core(intrinsic) => intrinsic.name(),
            Operation::Intrinsic(intrinsic) => intrinsic.name(),
        }
    }

    /// Returns the expected argument arity of this operation, if it has a fixed or bounded arity.
    pub fn expected_arity(self) -> Option<ExpectedArity> {
        match self {
            Operation::Core(intrinsic) => intrinsic.expected_arity(),
            Operation::Intrinsic(intrinsic) => Some(intrinsic.def().expected_arity()),
        }
    }
}

/// The payload of a [`Condition`](crate::objects::Condition): the kind of fault, and the operation that raised it when the VM could identify one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Failure {
    pub fault: Fault,
    pub operation: Option<Operation>,
}
