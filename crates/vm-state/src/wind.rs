//! The kinds of [`Native`](crate::objects::Native) records on a continuation chain. The machine runs them.

use crate::Fault;

/// Specifies the action to execute when a [`Native`](ragwort_vm_core::objects::Native) continuation frame returns, parameterized by
/// stored values `a` and `b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Executes the first `(thunk . winders)` pair in list `a` with active winders set to `winders`, then
    /// processes the remaining pairs; once exhausted, completes the action specified by record `b`.
    Winds,
    /// Aborts to the nearest prompt matching tag `a`, passing the values in list `b`.
    Abort,
    /// Reinstates escape continuation `a` in place of the current continuation up to the nearest default
    /// prompt, passing values `b`.
    Escape,
    /// Composes continuation `a` on top of the current continuation, passing values `b`.
    ComposeContinuation,
    /// Value `a` was raised without a handler, and all intervening `after` thunks have finished running.
    Uncaught,
    /// Value `b` was raised, and the `after` thunks up to the guard that catches it have run. Cuts the chain at that guard.
    Catch,
    /// The producer of a `receive` request returned. Calls consumer `a` with the values it returned.
    Receive,
    /// The producer of a `collect` request returned. Returns the list of the values it returned.
    Collect,
    /// The `after` winders of the coroutine that `co/close` or `co/reset` is closing have all run. Ends
    /// the coroutine and returns to the task that closed it. The new body for a reset is stored in
    /// the task's `body` field.
    Closed,
    /// The procedure that a reply operation called with [`Reply::CallThen`](ragwort_vm_core::Reply::CallThen) returned. Runs the
    /// reply operation whose index is in `a` with `b` and the values that the procedure returned. `a` also holds the index of the
    /// operation that the program called.
    Reply,
    /// The `after` winders of a task that the machine is abandoning have all run. Ends the task as failed, and goes on to abandon
    /// the task that resumed it. See `ragwort_vm::Machine::unwind`.
    Abandoned,
    /// The procedure that a reply operation called with [`Reply::TryCallThen`](ragwort_vm_core::Reply::TryCallThen) returned,
    /// or raised past this record. `a` is a pair of the three indexes of operations and the winders of the call, and `b` is the
    /// state. See `Chains::catcher_in`.
    TryReply,
}

impl Kind {
    const ALL: [Kind; 12] = [
        Kind::Winds,
        Kind::Abort,
        Kind::Escape,
        Kind::ComposeContinuation,
        Kind::Uncaught,
        Kind::Catch,
        Kind::Receive,
        Kind::Collect,
        Kind::Closed,
        Kind::Reply,
        Kind::Abandoned,
        Kind::TryReply,
    ];

    #[inline]
    pub fn of(index: u32) -> Result<Kind, Fault> {
        Kind::ALL.get(index as usize).copied().ok_or(Fault::Malformed)
    }
}
