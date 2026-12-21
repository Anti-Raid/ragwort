//! The traits of an operation that the compiler may rely on. See [`Traits`]. The intrinsics themselves are in
//! `ragwort-common-intrinsics`, and the machine operations are [`MachineOp`](crate::MachineOp).

pub use crate::operands::{Operands, Rest};
use ragwort_common_shared::HostFlags;

bitflags::bitflags! {
    /// What the compiler may assume about the calls of an operation.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Traits: u16 {
        /// A call with constant arguments can run at compile time.
        const FOLD = 1;
        /// A call whose result is unused can be dropped. It can also move, unless it is [`Traits::DYNAMIC`].
        ///
        /// So the operation must not refuse its arguments. The error of a dropped call is lost, and a call that moved fails
        /// outside the `guard` that it was written in. Running out of memory is the one failure it may have.
        ///
        /// A call of a [stable](Traits::is_stable) operation that is also `DISCARD` can move out of a loop, even from a branch
        /// that never runs. So such an operation must be cheap: no large allocation, and no work that grows with its arguments.
        const DISCARD = 1 << 1;
        /// Calls have no effect that another such call could see, so they can run in any order. A call may still fault.
        const REORDER = 1 << 2;
        /// The operation is a test of one value's kind, and never faults.
        const PREDICATE = 1 << 3;
        /// The result is never a false value.
        const TRUTHY = 1 << 4;
        /// The operation reads or changes the state of the running task.
        const DYNAMIC = 1 << 6;
        /// A call with two arguments gives the same result with them swapped.
        const COMMUTE = 1 << 7;
        /// A 1- or 2-operand instruction runs the operation on a fast path for simple operands. Only a
        /// few intrinsics have one.
        const DIRECT = 1 << 8;
        /// The result of a [`Traits::FOLD`] operation can depend on state that a program changes, such as an element of a vector.
        const CHANGES = 1 << 9;
        /// The result is a new object made from the arguments. The compiler shows a variable bound to such a call to rules as
        /// `Known::Made` (see `simplify` in `ragwort-common-intrinsics`). The operation must also be [`Traits::DISCARD`].
        const CONSTRUCTS = 1 << 10;
        /// Blame faults on the first argument (procedure, symbol, or `(symbol . ...)` pair) and strip it from irritants.
        /// Allowed on reply ops too; ignored by the compiler. See [`Operation::First`](crate::failure::Operation::First).
        const FOR_FIRST = 1 << 12;
        /// Only code that the compiler or a front end generates calls the operation. No source can name it, so it can trust its
        /// arguments. Allowed on reply ops too.
        const COMPILER_ONLY = 1 << 13;
    }
}

impl Traits {
    /// Returns the [`Traits`] that the compiler uses for a call. A host call can see the running task, so without
    /// [`HostFlags::REORDER`] it stays in place.
    pub const fn of_host(flags: HostFlags) -> Traits {
        let mut traits = Traits::DYNAMIC;
        if flags.contains(HostFlags::DISCARD) {
            traits = traits.union(Traits::DISCARD);
        }
        if flags.contains(HostFlags::REORDER) {
            traits = traits.union(Traits::REORDER);
        }
        if flags.contains(HostFlags::FOR_FIRST) {
            traits = traits.union(Traits::FOR_FIRST);
        }
        traits
    }

    /// Returns whether calls can run in another order: they have no effect, or one that no other such call sees. A call may
    /// still fault, and then only which fault comes first changes.
    pub const fn is_reorderable(self) -> bool {
        (self.contains(Traits::DISCARD) && !self.contains(Traits::DYNAMIC)) || self.contains(Traits::REORDER)
    }

    /// Returns whether a second call with the same arguments gives the same result: it folds, and reads nothing a program changes.
    pub const fn is_stable(self) -> bool {
        self.contains(Traits::FOLD) && !self.contains(Traits::CHANGES)
    }
}
