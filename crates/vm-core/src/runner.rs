//! What runs code at compile time sees of a machine: the [`Runner`] trait, the [`Outcome`] of a run, and the sizes of stack
//! segments. The machine itself is in `ragwort-vm`, which gives a [`MakeRunner`].

use ragwort_types::gc::{Mutation, Value, WINDOW};

use crate::{Fault, Groups};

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
    /// A coroutine that the host entered with `ragwort_vm::Machine::resume_coroutine` yielded. This is the list of the values it
    /// yielded. The machine is finished then, and the host resumes the coroutine with the same call.
    ///
    /// A host function that replies with [`Reply::HostYield`](crate::Reply::HostYield) ends the run this way too, from any coroutine.
    Yielded(Value<'gc>),
    /// A host function replied with [`Reply::HostCall`](crate::Reply::HostCall). The machine waits for
    /// `ragwort_vm::Machine::answer`, and every other way to run it fails with [`Fault::NotPending`].
    HostCall,
}

/// Runs code on a machine that it keeps for the next call. The front end, the expander and the builds of libraries run code through
/// one. `ragwort_vm::MachineRunner::boxed` makes one.
pub trait Runner {
    /// Returns the groups of the machine.
    fn groups(&self) -> Groups;

    /// Prepares a call of `procedure` with `args`. A machine that finished its last call is reused for it.
    fn start<'gc>(&mut self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault>;

    /// Runs the call, as `ragwort_vm::Machine::run` does. Fails with [`Fault::NotPending`] if no call was started.
    fn run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Outcome<'gc>, Fault>;

    /// Returns the fuel that the machine has left.
    fn fuel(&self) -> u64;

    /// Sets the fuel that the machine has left.
    fn set_fuel(&mut self, fuel: u64);
}

/// Makes a [`Runner`] for code that calls the groups `groups`. Its machines have stack segments of at least `segment` slots and
/// start with `fuel` units of fuel. `ragwort_vm::MachineRunner::boxed` is one.
pub type MakeRunner = fn(groups: Groups, segment: usize, fuel: u64) -> Box<dyn Runner>;
