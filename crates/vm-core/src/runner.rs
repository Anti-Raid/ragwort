//! What runs code at compile time sees of a machine: the [`Runner`] trait, the [`Outcome`] of a run, and the sizes of stack
//! segments. The machine itself is in `ragwort-vm`, which gives a [`MakeRunner`].

use ragwort_types::gc::{Mutation, Value, WINDOW};

use crate::{Deferred, Fault, Groups};

/// The maximum number of stack slots copied from a multi-shot continuation record at one time. The
/// topmost frame is always copied in full, while deep continuations are copied back incrementally in
/// chunks as frames return.
pub const CHUNK: usize = 1024;

/// The minimum stack segment capacity required by a machine: allocates enough space for a
/// continuation chunk (`CHUNK`) and two frame windows (`2 * WINDOW`).
pub const MIN_SEGMENT: usize = CHUNK + 2 * WINDOW;
/// The default stack segment capacity (16,384 slots), used when no custom segment size is
/// specified.
pub const SEGMENT: usize = 1 << 14;

/// The outcome of executing a VM task run.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome<'gc> {
    /// The task completed successfully and produced this return value. If it returned several values, this is the first. If it returned none, this is void.
    Done(Value<'gc>),
    /// The run stopped because a collection step is due. A later run continues the task. A run that
    /// stops with no fuel left fails with [`Fault::OutOfFuel`] instead.
    Paused,
    /// An unhandled exception or condition raised by the task, returned after executing all intervening
    /// `dynamic-wind` `after` thunks. For VM faults, this contains a `Condition` object.
    Raised(Value<'gc>),
    /// The root task yielded directly via `co/yield` (rather than an inner resumed coroutine). This is
    /// the list of the values it yielded. Can be resumed by calling `ragwort_vm::Machine::resume`.
    ///
    /// A coroutine that the host entered with `ragwort_vm::Machine::resume_coroutine` also ends its run this way when it yields. The
    /// machine is finished then, and the host resumes the coroutine with the same call.
    Yielded(Value<'gc>),
    /// A host function returned [`Reply::Defer`](crate::Reply::Defer), suspending execution. Resumed by
    /// calling `ragwort_vm::Machine::reply` with the result or `ragwort_vm::Machine::raise` to raise an exception at the
    /// call site.
    Deferred(Deferred),
}

/// Runs code on a machine that it keeps for the next call. The front end, the expander and the builds of libraries run code through
/// one. `ragwort_vm::Runs::boxed` makes one.
pub trait Runner {
    /// Returns the groups of the machine.
    fn groups(&self) -> Groups;

    /// Prepares a call of `procedure` with `args`. A machine that finished its last call is reused for it.
    fn start<'gc>(&mut self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault>;

    /// Runs the call, as `ragwort_vm::Machine::run` does. Fails with [`Fault::NotPending`] if no call was started.
    fn run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Outcome<'gc>, Fault>;
}

/// Makes a [`Runner`] for code that calls the groups `groups`. Its machines have stack segments of at least `segment` slots and
/// start with `fuel` units of fuel. `ragwort_vm::Runs::boxed` is one.
pub type MakeRunner = fn(groups: Groups, segment: usize, fuel: u64) -> Box<dyn Runner>;
