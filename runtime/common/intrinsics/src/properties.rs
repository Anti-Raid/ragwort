//! Shortcuts to the facts of an intrinsic's [`Def`], for the compiler.

use ragwort_common_core::ExpectedArity;
use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::Traits;

use crate::{Intrinsic, Needs, Rule};

impl Intrinsic {
    /// Returns the number of arguments of an intrinsic that takes exactly that many, and `None` otherwise.
    #[inline]
    pub fn arity(self) -> Option<u8> {
        self.def().exact_arity()
    }

    /// Returns the numbers of arguments the intrinsic takes.
    pub fn expected_arity(self) -> ExpectedArity {
        self.def().expected_arity()
    }

    /// Returns the flags of the intrinsic.
    pub fn traits(self) -> Traits {
        self.def().traits
    }

    /// Returns the kind of the values that the intrinsic makes, if it makes a new object.
    pub fn makes(self) -> Option<Kind> {
        self.def().makes
    }

    /// Returns the kinds of the values that a call returns. See [`Def::returns`](crate::Def::returns).
    pub fn returns(self) -> Kinds {
        self.def().returns()
    }

    /// Returns the kinds that the arguments of a call have once it returns.
    pub fn needs(self) -> Needs {
        self.def().needs
    }

    /// Returns the rule of the intrinsic. See [`crate::simplify`].
    pub fn rule(self) -> Option<Rule> {
        self.def().rule
    }

    /// See [`Def::is_compiler_only`](crate::Def::is_compiler_only).
    pub fn is_compiler_only(self) -> bool {
        self.def().is_compiler_only()
    }

    /// See [`Def::is_unsafe`](crate::Def::is_unsafe).
    pub fn is_unsafe(self) -> bool {
        self.def().is_unsafe()
    }

    /// See [`Def::is_commutative_binary`](crate::Def::is_commutative_binary).
    pub fn is_commutative_binary(self) -> bool {
        self.def().is_commutative_binary()
    }
}
