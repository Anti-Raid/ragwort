//! Kind facts that the declarations of the operations share. See [`Def::test`](crate::Def::test).

use crate::{Intrinsic, Test};
use ragwort_common_core::kind::{Kind, Kinds};

/// The kinds of the results of a test.
pub(crate) const BOOLEAN: Kinds = Kinds::of(Kind::Boolean);

/// Returns what the type predicate of the values of `kind` accepts.
pub(crate) const fn kind(kind: Kind) -> Test {
    Test { sure: Kinds::of(kind), maybe: Kinds::NONE, within: None }
}

/// Returns what a type predicate accepts that some values of `kind` pass. Every value that passes it passes `within`.
pub(crate) const fn inside(kind: Kind, within: Intrinsic) -> Test {
    Test { sure: Kinds::NONE, maybe: Kinds::of(kind), within: Some(within) }
}

/// Returns what `list?` accepts: the empty list passes, and a pair may.
pub(crate) const fn list() -> Test {
    Test { sure: Kinds::of(Kind::Null), maybe: Kinds::of(Kind::Pair), within: None }
}
