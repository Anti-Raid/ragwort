//! What the compiler learns from type predicates. See [`Intrinsic::test`].

use ragwort_common_types::gc::Value;
use ragwort_common_core::Traits;
use ragwort_common_core::kind::{Kind, Kinds};

use crate::{Intrinsic, Test};

impl Intrinsic {
    /// Returns what the intrinsic accepts, if it is a type predicate with a [`Test`].
    #[inline]
    pub fn test(self) -> Option<Test> {
        self.def().test
    }

    /// Returns whether the intrinsic is a type predicate: it tests one value of any kind and never faults. See
    /// [`Traits::PREDICATE`].
    pub fn is_type_predicate(self) -> bool {
        self.def().traits.contains(Traits::PREDICATE)
    }

    /// Returns the exact kinds that the type predicate accepts, or `None` if it inspects more than the kind of a value, as
    /// `list?` and `integer?` do.
    pub fn tested_by(self) -> Option<Kinds> {
        match self.test() {
            Some(test) if test.maybe.is_empty() => Some(test.sure),
            _ => None,
        }
    }

    /// Returns the type predicate that accepts exactly the values of `kinds`, if there is one.
    pub fn predicate_for(kinds: Kinds) -> Option<Intrinsic> {
        Intrinsic::ALL.into_iter().find(|predicate| predicate.tested_by() == Some(kinds))
    }

    /// Returns the type predicate that accepts only `value`, if there is one. `#f` has none: `not` also accepts `#nil` and
    /// `#none`.
    pub fn predicate_of(value: Value<'_>) -> Option<Intrinsic> {
        // Only immediate values have a `sole_value`, so backend object kinds cannot match here.
        let kind = Kind::of_in(value, &[]);
        if kind.sole_value() != Some(value) {
            return None;
        }
        Intrinsic::predicate_for(Kinds::of(kind))
    }

    /// Returns the one value that the type predicate accepts, as `'()` for `null?`, if it accepts one value.
    pub fn sole_value<'gc>(self) -> Option<Value<'gc>> {
        let test = self.test()?;
        if !test.maybe.is_empty() {
            return None;
        }
        test.sure.single()?.sole_value()
    }

    /// Returns whether every value that the type predicate accepts is accepted by `other`, as `null?` implies `list?` and
    /// `integer?` implies `number?`. The kinds of the [`Test`]s say so, or a chain of [`Test::within`].
    pub fn implies(self, other: Intrinsic) -> bool {
        let (Some(test), Some(wide)) = (self.test(), other.test()) else { return false };
        if !test.kinds().is_empty() && test.kinds().without(wide.sure).is_empty() {
            return true;
        }
        let mut at = test.within;
        let mut steps = 0;
        while let Some(next) = at
            && steps < Intrinsic::COUNT
        {
            if next == other {
                return true;
            }
            at = next.test().and_then(|next| next.within);
            steps += 1;
        }
        false
    }

    /// Returns whether no value passes both type predicates.
    pub fn is_disjoint(self, other: Intrinsic) -> bool {
        let (Some(test), Some(wide)) = (self.test(), other.test()) else { return false };
        self != other && test.kinds().and(wide.kinds()).is_empty()
    }
}
