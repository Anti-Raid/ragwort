//! Operations that read or change the state of the running task, or that need the back end's view of its code. See
//! [`MachineOp`].

use ragwort_common_types::{Wire, named};

use crate::arity::ExpectedArity;
use crate::Traits;

named! {
    /// An operation that each back end runs itself, in its inner loop: it reads or changes the running task, or it reads
    /// what only the back end knows about its code. It runs within one step and calls no procedure, as an intrinsic does.
    ///
    /// The compiler knows only the name, arity and [`Traits`] of each. It has no rules for them and never folds them.
    #[repr(u8)]
    #[data(Declared)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Wire)]
    pub enum MachineOp {
        /// `(mark-value key default)`: retrieves the value of the closest continuation mark associated
        /// with `key` in the running task's continuation, or returns `default` if no such mark exists.
        MarkValue = ("mark-value", takes(2, DISCARD | DYNAMIC)),
        /// `(frame-mark key default)`: retrieves the value of the closest continuation mark for `key`
        /// within the current delimited prompt frame, or returns `default` if none is found prior to the
        /// prompt.
        FrameMark = ("frame-mark", takes(2, DISCARD | DYNAMIC)),
        /// `(frame-marks key default tag)`: returns a list containing the nearest continuation mark for
        /// `key` in each delimited prompt segment (innermost segment first), substituting `default` for
        /// segments lacking a mark, delimited by prompt `tag` (or traversing the entire continuation if
        /// `tag` is `#f`).
        FrameMarks = ("frame-marks", takes(3, DYNAMIC)),
        /// `(co/running)`: returns the currently executing coroutine object, or in a standalone task,
        /// returns the task itself.
        Running = ("co/running", takes(0, DISCARD | TRUTHY | DYNAMIC)),
        /// `(set-winders! winders)`: replaces the active dynamic winders of the current task with
        /// `winders` (which must be `'()` or a list of winder objects).
        SetWinders = ("set-winders!", takes(1, DYNAMIC)),
        /// `(winders)`: returns the list of active dynamic winders for the current task delimited by
        /// the nearest continuation prompt, ordered innermost first.
        Winders = ("winders", takes(0, DISCARD | DYNAMIC)),
        /// `(make-coroutine f)`: constructs a new suspended coroutine initialized to invoke procedure
        /// `f` upon its first resumption via `co/resume`.
        MakeCoroutine = ("make-coroutine", takes(1, TRUTHY)),
        /// `(coroutine-state co)`: returns an integer encoding the execution state of coroutine `co`
        /// (0: pending, 1: running, 2: dead, 3: failed, 4: closing).
        CoroutineState = ("coroutine-state", takes(1, TRUTHY)),
        /// `(error-object-irritants c)`: returns the list of irritant objects associated with condition `c`.
        ErrorObjectIrritants = ("error-object-irritants", takes(1, TRUTHY)),
        /// `(error-object-traceback c)`: returns the calls in progress when condition `c` was first raised, innermost first, as a list of `(name file line)` entries. `name` is the procedure's symbol or `#f`. `file` and `line` give the position of the call or operation that was in progress in the procedure, or of the procedure's definition if its code records no positions. They are `#f` when unknown.
        ErrorObjectTraceback = ("error-object-traceback", takes(1, 0)),
        /// `(error-object-who c)`: returns the name of the built-in operation or host function that raised condition `c` as a symbol, or `#f` if no such operation raised `c`.
        ErrorObjectWho = ("error-object-who", takes(1, 0)),
    }
}

/// What the declaration of a machine operation says: the number of arguments it takes and its traits.
#[derive(Clone, Copy)]
struct Declared {
    arity: u8,
    is: Traits,
}

/// Declares an operation that takes `arity` arguments, with the traits `is`.
const fn takes(arity: u8, is: u16) -> Declared {
    Declared { arity, is: Traits::from_bits_retain(is) }
}

const DISCARD: u16 = Traits::DISCARD.bits();
const TRUTHY: u16 = Traits::TRUTHY.bits();
const DYNAMIC: u16 = Traits::DYNAMIC.bits();

impl MachineOp {
    /// Returns the number of arguments the operation takes. Every machine operation takes a fixed number.
    #[inline]
    pub const fn arity(self) -> u8 {
        self.data().arity
    }

    /// Returns the numbers of arguments the operation takes, for a report.
    pub const fn expected_arity(self) -> ExpectedArity {
        ExpectedArity::Exactly(self.arity() as u32)
    }

    /// Returns the traits of the operation.
    #[inline]
    pub const fn traits(self) -> Traits {
        self.data().is
    }
}
