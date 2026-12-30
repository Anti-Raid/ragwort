//! Operations that read or change the state of the running task, or that need the back end's view of its code. See
//! [`MachineOp`].

use ragwort_common_core::{ExpectedArity, Traits};
use ragwort_common_types::Named;

/// An operation that each back end runs itself, in its inner loop: it reads or changes the running task, or it reads
/// what only the back end knows about its code. It runs within one step and calls no procedure, as an intrinsic does.
///
/// The compiler knows only the name, arity and [`Traits`] of each. It has no rules for them and never folds them.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Named)]
#[data(Declared)]
pub enum MachineOp {
    /// `(mark-value key default)`: retrieves the value of the closest continuation mark associated
    /// with `key` in the running task's continuation, or returns `default` if no such mark exists.
    #[name("mark-value", takes(2, DISCARD | DYNAMIC))] MarkValue,
    /// `(co/running)`: returns the currently executing coroutine object, or in a standalone task,
    /// returns the task itself.
    #[name("co/running", takes(0, DISCARD | TRUTHY | DYNAMIC))] Running,
    /// `(set-winders! winders)`: replaces the active dynamic winders of the current task with
    /// `winders` (which must be `'()` or a list of winder objects).
    #[name("set-winders!", takes(1, DYNAMIC))] SetWinders,
    /// `(winders)`: returns the list of active dynamic winders for the current task delimited by
    /// the nearest continuation prompt, ordered innermost first.
    #[name("winders", takes(0, DISCARD | DYNAMIC))] Winders,
    /// `(make-winder before after)`: constructs a dynamic winder object for the active back end.
    #[name("make-winder", takes(2, DISCARD | TRUTHY))] MakeWinder,
    /// `(make-coroutine f)`: constructs a new suspended coroutine initialized to invoke procedure
    /// `f` upon its first resumption via `co/resume`.
    #[name("make-coroutine", takes(1, TRUTHY))] MakeCoroutine,
    /// `(make-tagged-coroutine f tags)`: constructs a coroutine as `make-coroutine` does. `co/yield-to` finds it by the values in the
    /// list `tags`. An ordinary `co/yield` inside it passes through to the nearest coroutine without tags.
    #[name("make-tagged-coroutine", takes(2, TRUTHY))] MakeTaggedCoroutine,
    /// `(copy-resumption r)`: returns another resumption for the coroutines that the unused resumption `r` would wake. It wakes copies of
    /// them.
    #[name("copy-resumption", takes(1, TRUTHY))] CopyResumption,
    /// `(own-resumption r)`: returns the resumption that answers in place of `r` in the running branch of a copied body: `r` itself, or a
    /// copy if the other branches share `r`. Raises `continuation-used` if this branch has done that before.
    #[name("own-resumption", takes(1, TRUTHY))] OwnResumption,
    /// `(coroutine-state co)`: returns an integer encoding the execution state of coroutine `co`
    /// (0: pending, 1: running, 2: suspended, 3: dead, 4: failed, 5: closing, 6: waiting).
    #[name("coroutine-state", takes(1, TRUTHY))] CoroutineState,
    /// `(error-object-irritants c)`: returns the list of irritant objects associated with condition `c`.
    #[name("error-object-irritants", takes(1, TRUTHY))] ErrorObjectIrritants,
    /// `(error-object-traceback c)`: returns the calls in progress when condition `c` was first raised, innermost first, as a list of `(name file line)` entries. `name` is the procedure's symbol or `#f`. `file` and `line` give the position of the call or operation that was in progress in the procedure, or of the procedure's definition if its code records no positions. They are `#f` when unknown.
    #[name("error-object-traceback", takes(1, 0))] ErrorObjectTraceback,
    /// `(error-object-who c)`: returns the name of the built-in operation or host function that raised condition `c` as a symbol, or `#f` if no such operation raised `c`.
    #[name("error-object-who", takes(1, 0))] ErrorObjectWho,
    /// `(caught-trace)`: returns the calls that led to the raise that a guard has just caught, or `#f` if the raised value is an
    /// error object, which holds its own. Only the compiler makes it, as the first operation of a guard's handler, for
    /// [`Request::RaiseAgain`](crate::front::Request::RaiseAgain). A guard whose handler has none records no calls.
    #[name("caught-trace", takes(0, DISCARD | DYNAMIC))] CaughtTrace,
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
