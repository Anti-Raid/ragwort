//! The outer VM execution loop and [`Machine`] entry points.
//!
//! [`Machine`] owns a root task, segmented stack, fuel budget, and intrinsic dispatch table, driving
//! the inner bytecode loop ([`run`](crate::run)) and handling stack overflows, requests, host calls,
//! exceptions, and coroutine switches through [`Outer`](crate::outer::Outer).

use ragwort_types::gc::{Gc, Mutation, Root, Segment, Stack, Value, WINDOW};
use ragwort_types::pair::Pairs;

use crate::objects::{Task, TaskFields};
use crate::run::{self, Regs};
use crate::outer::{Blame, Calls, Outer, Setup};
use ragwort_vm_core::runner::{MIN_SEGMENT, Outcome, Runner};
use crate::cancel::CancelToken;
use crate::intrinsics::{Groups, OpFns};
use crate::{Fault, Fuel, HostArgs, Reply, coroutine};
use crate::coroutine::{Coroutine, Idle};

#[cfg(test)]
#[path = "tests/machine.rs"]
mod tests;

/// Tracks the state from which the next execution run should resume if the previous run did not
/// pause normally.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Waiting {
    No,
    /// A task that waits for the host in place has the host's answer. See [`Outer::wait`].
    Yield,
    /// The host requested that an exception be raised at the point where the task suspended.
    Raise,
    /// Host requested entering a coroutine (stored in the root task's accumulator). See [`Entry`].
    Enter(Entry),
    /// Host requested unwinding abandoned tasks after fuel exhaustion or cancellation. See [`Machine::unwind`].
    Unwind,
    /// The host answered a host call. See [`Machine::answer`].
    Answer,
}

/// How the last run of a machine ended, and so what the host may do next.
#[derive(Clone, Copy)]
enum Ended {
    /// The machine can go on with [`Machine::run`]: it has not run yet, or its last run paused. A fault or yield that leaves the
    /// first task alive also ends here.
    Open,
    /// A host call waits for [`Machine::answer`]. See [`Machine::pending_call`].
    HostCall(Called),
    /// Nothing is left to run. `reusable` is `true` if the next host entry can reuse the root task: after a coroutine that the host
    /// entered returned.
    Finished { reusable: bool },
    /// A coroutine that the host entered yielded to it. Nothing is left to run, and the next host entry reuses the root task.
    ///
    /// `host` is `true` for a host function's yield. See [`Machine::host_yielded`]. `in_place` is `true` while the stack is still
    /// on the segment of the task that made the call. See [`Machine::settle_waiting`].
    Yielded { host: bool, in_place: bool },
    /// The run stopped with this fault, [`Fault::OutOfFuel`] or [`Fault::Cancelled`]. Its tasks are left for [`Machine::unwind`].
    Stuck(Fault),
}

impl Ended {
    /// Returns whether nothing is left to run, so the host may start or enter another run.
    fn is_finished(self) -> bool {
        !matches!(self, Ended::Open | Ended::HostCall(_))
    }

    /// Returns whether the next host entry can reuse the root task.
    fn is_reusable(self) -> bool {
        matches!(self, Ended::Finished { reusable: true } | Ended::Yielded { .. })
    }
}

/// What the outer loop reports about how a run ended, besides its [`Outcome`]. [`Machine::run_slice`] turns it into an [`Ended`].
///
/// The outer loop could return these in its result instead. An enum that carries [`Called`] there cost 1% on a round trip through
/// a coroutine that the host entered, and one without it still cost 0.5%.
#[derive(Clone, Copy)]
struct Ending {
    /// The host call that ended the run. See [`Outer::called`].
    called: Option<Called>,
    /// Whether a host function's yield ended the run. See [`Outer::waited`].
    waited: bool,
}

/// A host call that waits for the host's answer. See [`Machine::pending_call`].
#[derive(Clone, Copy)]
pub(crate) struct Called {
    /// The operation that replied [`Reply::HostCall`].
    pub(crate) index: u16,
    /// The operation that the program called, which faults name. It differs from `index` after a [`Reply::CallThen`].
    pub(crate) called: u16,
    /// The frame whose registers from `base` hold the `len` arguments.
    pub(crate) fp: usize,
    pub(crate) base: u8,
    pub(crate) len: u8,
    /// Whether the call was in tail position. See [`Outer::keep`].
    pub(crate) tail: bool,
    /// Whether the frames of the caller are on the chain already. Otherwise the run ended as a pause does, in the caller's frame,
    /// and the answer keeps them first.
    pub(crate) kept: bool,
}

/// A host call that waits for the host's answer: the operation and its arguments. See [`Machine::pending_call`].
pub struct PendingCall<'s, 'gc> {
    /// The index of the operation in the machine's groups. See [`crate::IntrinsicRef::index`].
    pub index: u16,
    /// The arguments, read from the registers of the call.
    pub args: HostArgs<'s, 'gc>,
}

/// Host coroutine entry mode; arguments are passed via the root task's `values` field.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Entry {
    /// Resume the coroutine with the value list.
    Resume,
    /// Raise the value (stored directly in `values`) at the coroutine's yield point.
    Raise,
    /// Close the coroutine.
    Close,
    /// End the coroutine, and the coroutines that wait below it, without letting them wait. See [`Machine::kill_coroutine`].
    Kill,
}

/// The default length of a slice, in units of fuel. See [`Machine::set_slice`].
pub const SLICE: u64 = 16_384;

/// The most idle-list entries that one run examines for coroutines to compact. See [`Idle::sweep`].
const SWEEP: usize = 32;

/// An execution machine for running Scheme tasks on a segmented stack. Holds no GC lifetime
/// parameters, allowing it to exist outside the garbage-collected arena.
///
/// The code it runs can call the operations of its intrinsic groups. See [`crate::intrinsics`](mod@crate::intrinsics).
pub struct Machine {
    stack: Stack,
    task: Root<Task>,
    fp: usize,
    pc: usize,
    segment: usize,
    fuel: u64,
    /// How the last run ended.
    ended: Ended,
    waiting: Waiting,
    /// The count of major collections at which this machine last saw the idle list swept to its end. See [`Idle::sweep`].
    swept: u64,
    /// `true` if the previous run returned [`Outcome::Paused`] before resuming a waiting task due
    /// to a pending GC step; ensures the next run resumes even if a step is still due.
    held: bool,
    /// `true` when running a host-entered coroutine (the root task has no frames). See [`Machine::resume_coroutine`].
    hosted: bool,
    /// Max fuel spent per `run` call. See [`Machine::set_slice`].
    slice: u64,
    /// Optional cancellation token. See [`Machine::set_cancel_token`].
    cancel: Option<CancelToken>,
    /// Fault being reported once [`Machine::unwind`] finishes closing tasks.
    abandoning: Option<Fault>,
    /// Whether ending tasks from the host charges fuel for walking their winders. See [`Machine::set_charge_cleanup`].
    charge_cleanup: bool,
    groups: Groups,
    /// Intrinsic dispatch table indexed by [`crate::IntrinsicRef::index`].
    intrinsics: Box<[OpFns]>,
}

impl Machine {
    /// Creates a machine with the standard groups. See [`Machine::start`].
    pub fn new<'gc>(mc: &Mutation<'gc>, segment: usize, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<Self, Fault> {
        Self::start(mc, ragwort_intrinsics::STANDARD, segment, procedure, args)
    }

    /// Creates a new machine initialized to call `procedure` with `args`, allocating stack segments of
    /// at least `MIN_SEGMENT` slots (or `segment` if larger). The code it runs can call the operations of `groups`.
    ///
    /// `procedure` runs in the machine's first task, which never yields. A `co/yield` in that task, or a host function's yield in
    /// any coroutine of the run, raises [`Fault::NoCoroutine`]. Code that yields to the host runs in a coroutine that the host
    /// enters with [`Machine::resume_coroutine`]; [`Machine::make_coroutine`] makes one.
    pub fn start<'gc>(mc: &Mutation<'gc>, groups: Groups, segment: usize, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<Self, Fault> {
        let segment = segment.max(MIN_SEGMENT);
        let mut stack = mc.stack(Segment::new(mc, segment)?)?;
        let task = Coroutine::root(mc)?;
        let mut regs = Regs { fp: 0, pc: 0, acc: Value::VOID, values: Value::NULL, code: None };
        let intrinsics = groups.calls();
        let calls = Calls { fuel: &mut Fuel { run: 0, rest: 0 }, intrinsics: &intrinsics };
        Outer::new(mc, &mut stack, task, task, &mut regs, Setup { size: segment, groups, hosted: false, abandoning: None, charge_cleanup: false }, calls).begin(procedure, args)?;
        let mut machine = Machine { stack, task: Root::new(mc, task)?, fp: 0, pc: 0, segment, fuel: u64::MAX, ended: Ended::Open, waiting: Waiting::No, swept: u64::MAX, held: false, hosted: false, slice: SLICE, cancel: None, abandoning: None, charge_cleanup: false, groups, intrinsics };
        machine.save(mc, task, &regs);
        Ok(machine)
    }

    /// Creates an idle, finished machine ready for [`Machine::resume_coroutine`] or [`Machine::restart`].
    /// See [`Machine::start`] for `groups` and `segment`.
    pub fn empty<'gc>(mc: &Mutation<'gc>, groups: Groups, segment: usize) -> Result<Self, Fault> {
        let segment = segment.max(MIN_SEGMENT);
        let stack = mc.stack(Segment::new(mc, segment)?)?;
        let task = Coroutine::root(mc)?;
        Coroutine(task).set_state(mc, coroutine::DEAD);
        let intrinsics = groups.calls();
        Ok(Machine { stack, task: Root::new(mc, task)?, fp: 0, pc: 0, segment, fuel: u64::MAX, ended: Ended::Finished { reusable: false }, waiting: Waiting::No, swept: u64::MAX, held: false, hosted: false, slice: SLICE, cancel: None, abandoning: None, charge_cleanup: false, groups, intrinsics })
    }

    /// Restarts a completed machine with a new procedure call and arguments, reusing the existing stack
    /// above any retained continuation frames to avoid reallocating stack segments across sequential
    /// runs. Preserves remaining fuel. Returns `Err(Fault::NotPending)` if the previous task has not
    /// finished.
    pub fn restart<'gc>(&mut self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault> {
        if !self.ended.is_finished() {
            return Err(Fault::NotPending);
        }
        self.settle_waiting(mc)?;
        let task = Coroutine::root(mc)?;
        let mut regs = Regs { fp: 0, pc: 0, acc: Value::VOID, values: Value::NULL, code: None };
        let setup = self.setup();
        let calls = Calls { fuel: &mut Fuel { run: 0, rest: 0 }, intrinsics: &self.intrinsics };
        Outer::new(mc, &mut self.stack, task, task, &mut regs, setup, calls).begin(procedure, args)?;
        (self.task, self.ended, self.waiting, self.held) = (Root::new(mc, task)?, Ended::Open, Waiting::No, false);
        self.hosted = false;
        self.save(mc, task, &regs);
        Ok(())
    }

    /// Resumes suspended coroutine `co` with `args` from the host (like `co/resume`).
    ///
    /// Requires a finished machine (e.g. from [`Machine::empty`] or a completed run) and a suspended
    /// coroutine; otherwise returns [`Fault::NotPending`]. Runs using the machine's fuel until `co`
    /// hands control back to the host:
    /// - [`Outcome::Yielded`]: list of values yielded to the host (via `co/yield`, [`Reply::Yield`](crate::Reply::Yield) or
    ///   [`Reply::HostYield`](crate::Reply::HostYield)); coroutine suspends and machine finishes.
    /// - [`Outcome::Done`]: first returned value (all values via [`Machine::returned`]).
    /// - [`Outcome::Raised`]: uncaught raised value.
    /// - [`Outcome::Paused`]: continue via [`Machine::run`].
    ///
    /// Nested coroutines resumed by `co` yield to their resumer, not the host. If a GC step is due,
    /// returns [`Outcome::Paused`] immediately and enters `co` on the next [`Machine::run`].
    ///
    /// A host function's [`Reply::HostYield`](crate::Reply::HostYield) goes to the host from any nested coroutine. `co` and the
    /// coroutines down to the one that made the call then wait as a chain (see [`Coroutine::waits`]). Only the host
    /// enters the chain again, and only at `co`: the values of this call are the values of the host function's call. The machine
    /// runs other coroutines in between.
    pub fn resume_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, args: &[Value<'gc>]) -> Result<Outcome<'gc>, Fault> {
        if args.contains(&Value::VALUES) {
            return Err(Fault::WrongType);
        }
        if let Some(inner) = self.waiting_in_place(mc, co) {
            let (acc, values) = match *args {
                [value] => (value, Value::NULL),
                _ => (Value::VALUES, Pairs::new(mc).list(args)?),
            };
            inner.set_acc(mc, acc);
            inner.set_values(mc, values);
            return self.go_on_in_place(mc, Waiting::Yield);
        }
        self.settle_waiting(mc)?;
        self.pending(mc, co, Entry::Resume)?;
        let list = Pairs::new(mc).list(args)?;
        self.enter(mc, co, list, Entry::Resume)
    }

    /// Raises `raised` at `co`'s yield point from the host (like `co/resume-error`).
    /// See [`Machine::resume_coroutine`] for preconditions and outcomes.
    pub fn raise_in_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, raised: Value<'gc>) -> Result<Outcome<'gc>, Fault> {
        if let Some(inner) = self.waiting_in_place(mc, co) {
            inner.set_acc(mc, raised);
            return self.go_on_in_place(mc, Waiting::Raise);
        }
        self.settle_waiting(mc)?;
        self.pending(mc, co, Entry::Raise)?;
        self.enter(mc, co, raised, Entry::Raise)
    }

    /// Closes coroutine `co` from the host (like `co/close`), running its `dynamic-wind` exit thunks
    /// and marking it dead. Returns [`Outcome::Done`] with void, or [`Outcome::Raised`] if an exit
    /// raises. See [`Machine::resume_coroutine`] for preconditions.
    ///
    /// An exit can call a host function that replies with [`Reply::HostYield`](crate::Reply::HostYield). The call then returns
    /// [`Outcome::Yielded`], and `co` waits in the middle of its close: [`Machine::resume_coroutine`] goes on with the exit, and
    /// another close ends `co` without the rest of that exit.
    ///
    /// For a chain that waits for the host, `co` is its first coroutine. All of them end, innermost first, and a value that an
    /// exit raises is dropped.
    pub fn close_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>) -> Result<Outcome<'gc>, Fault> {
        self.settle_waiting(mc)?;
        self.pending(mc, co, Entry::Close)?;
        self.enter(mc, co, Value::NULL, Entry::Close)
    }

    /// Ends coroutine `co` from the host, and every coroutine that waits for the host below it, innermost first. This is the hard
    /// stop for a coroutine whose close went on waiting. See [`Machine::close_coroutine`].
    ///
    /// The `dynamic-wind` exits of the coroutines still run, with `fuel` as their budget. They cannot wait for the host: a call
    /// that replies with [`Reply::HostYield`](crate::Reply::HostYield) fails in them with [`Fault::NotPending`]. No guard sees
    /// the stop, a value that an exit raises is dropped, and the coroutines end as failed.
    ///
    /// Returns [`Outcome::Raised`] with a condition for [`Fault::Cancelled`] when every coroutine has ended, and
    /// [`Outcome::Done`] with void for a coroutine that had ended before. If `fuel` runs out, the call fails with
    /// [`Fault::OutOfFuel`], and [`Machine::unwind`] goes on with the exits that have not started.
    /// See [`Machine::resume_coroutine`] for preconditions.
    pub fn kill_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, fuel: u64) -> Result<Outcome<'gc>, Fault> {
        self.settle_waiting(mc)?;
        self.pending(mc, co, Entry::Kill)?;
        self.fuel = fuel;
        self.abandoning = Some(Fault::Cancelled);
        self.enter(mc, co, Value::NULL, Entry::Kill)
    }

    /// Returns whether the last run ended because a host function replied with [`Reply::HostYield`](crate::Reply::HostYield).
    ///
    /// Such a run ends with [`Outcome::Yielded`], as a run does whose coroutine yielded by itself with `co/yield`. This tells the
    /// two apart: only a host function's yield waits for the host's answer.
    pub fn host_yielded(&self) -> bool {
        matches!(self.ended, Ended::Yielded { host: true, .. })
    }

    /// Returns the host call that the last run ended with, while it waits for [`Machine::answer`]. See [`Outcome::HostCall`].
    ///
    /// The arguments stay in the stack segment of the task that made the call, which roots them. So a later step reads the same
    /// values, also after a collection.
    pub fn pending_call<'s, 'gc: 's>(&'s self, mc: &Mutation<'gc>) -> Option<PendingCall<'s, 'gc>> {
        let Ended::HostCall(call) = self.ended else { return None };
        let frame = self.stack.frame(mc, call.fp)?;
        Some(PendingCall { index: call.index, args: HostArgs::registers(frame, call.base, call.len) })
    }

    /// Answers the host call that the last run ended with, and goes on as [`Machine::run`] does.
    ///
    /// `reply` acts as the operation's reply would in the loop: a value returns from the call, and the other replies call, raise or
    /// yield from there. Faults name the operation that the program called. The answer costs one unit of fuel.
    ///
    /// Fails with [`Fault::NotPending`] if no call waits. [`Reply::HostCall`] fails with [`Fault::WrongType`], and the call goes
    /// on waiting.
    pub fn answer<'gc>(&mut self, mc: &Mutation<'gc>, reply: Reply<'gc>) -> Result<Outcome<'gc>, Fault> {
        let Ended::HostCall(call) = self.ended else { return Err(Fault::NotPending) };
        if let Reply::HostCall = reply {
            return Err(Fault::WrongType);
        }
        (self.ended, self.waiting, self.held) = (Ended::Open, Waiting::Answer, false);
        self.run_slice(mc, Some((call, reply)))
    }

    /// Takes `units` of fuel for work that the host did, as [`HostContext::charge`](crate::HostContext::charge) does in the loop.
    /// A host call between steps pays for itself this way.
    ///
    /// If less fuel is left, takes all of it and fails with [`Fault::OutOfFuel`]. An answer, which costs one unit, then fails
    /// with that fault too, and [`Machine::unwind`] cleans up.
    pub fn charge_fuel(&mut self, units: u64) -> Result<(), Fault> {
        let Some(left) = self.fuel.checked_sub(units) else {
            self.fuel = 0;
            return Err(Fault::OutOfFuel);
        };
        self.fuel = left;
        Ok(())
    }

    /// Returns the task that made the call that waits, if the chain of `co` waits for the host in place: `co` is the coroutine
    /// that the host entered last, and the stack has not left since. See [`Machine::settle_waiting`].
    fn waiting_in_place<'gc>(&self, mc: &Mutation<'gc>, co: Value<'gc>) -> Option<Gc<'gc, Task>> {
        let Ended::Yielded { in_place: true, .. } = self.ended else { return None };
        let root = self.task.get(mc).expect("a machine runs in its own arena");
        if root.resumed(mc) != co {
            return None;
        }
        Some(Coroutine(root).current(mc))
    }

    /// Goes on with the task that waits in place. Its accumulator holds what the host answered with: the values of the call for
    /// [`Waiting::Yield`], and the value to raise at the call for [`Waiting::Raise`].
    fn go_on_in_place<'gc>(&mut self, mc: &Mutation<'gc>, answered: Waiting) -> Result<Outcome<'gc>, Fault> {
        (self.ended, self.waiting, self.held) = (Ended::Open, answered, false);
        self.run(mc)
    }

    /// Finishes the switch that a host function's yield put off.
    ///
    /// After such a yield in a coroutine that the host entered, the stack stays on the segment of the task that made the call,
    /// and the tasks stay linked to the root task. A resume or a raise for the same coroutine then goes on in place. Every other use of the machine comes here first: the chain is marked as
    /// waiting, it leaves the stack as a coroutine that yields does, and its tasks join the idle list.
    ///
    /// While a coroutine waits in place, its frames are roots of the collector, and no other machine can enter it.
    fn settle_waiting<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<(), Fault> {
        let Ended::Yielded { host, in_place: true } = self.ended else { return Ok(()) };
        self.ended = Ended::Yielded { host, in_place: false };
        let root = self.task.get(mc).expect("a machine runs in its own arena");
        let Some(head) = Coroutine::task_of(mc, root.resumed(mc)) else { return Ok(()) };
        let (from, _) = Coroutine(head).innermost(mc);
        Coroutine(from).leave(mc, &self.stack)?;
        Coroutine(head).mark_waiting(mc, root);
        let segment = root.segment(mc).ok_or(Fault::Malformed)?;
        if !self.stack.resume(mc, segment, root.base(mc) as usize) {
            return Err(Fault::Malformed);
        }
        // Every task of the chain joins the idle list, outermost first. So the tasks that have waited longest are compacted, as
        // suspended coroutines are, and a task that waits below others costs no more than one that waits alone.
        let mut next = Some(head);
        while let Some(task) = next {
            if let Some(evicted) = Coroutine(task).keep_idle(mc)?
                && let Some(segment) = Coroutine(evicted).compact(mc)?
            {
                Coroutine(root).give(mc, segment);
            }
            next = Coroutine::task_of(mc, task.resumed(mc));
        }
        // The root task has no frames.
        self.stack.set_top(self.stack.base());
        Ok(())
    }

    /// Checks that the host can enter `co` now. See [`Machine::resume_coroutine`].
    fn pending<'gc>(&self, mc: &Mutation<'gc>, co: Value<'gc>, entry: Entry) -> Result<(), Fault> {
        if !self.ended.is_finished() {
            return Err(Fault::NotPending);
        }
        let task = Coroutine::task_of(mc, co).ok_or(Fault::WrongType)?;
        let state = Coroutine(task).state(mc);
        // Of a chain that waits for the host, only the first task is entered.
        let allowed = if Coroutine(task).waits(mc) {
            Coroutine(task).waits_for_host(mc)
        } else if matches!(entry, Entry::Close | Entry::Kill) {
            state != coroutine::RUNNING && state != coroutine::CLOSING
        } else {
            state == coroutine::PENDING
        };
        if !allowed {
            return Err(Fault::NotPending);
        }
        Ok(())
    }

    /// Starts a run that enters `co` from a root task with no frames. `with` is what the entry needs: see [`Entry`].
    fn enter<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, with: Value<'gc>, entry: Entry) -> Result<Outcome<'gc>, Fault> {
        let last = self.task.get(mc).expect("a machine runs in its own arena");
        let root = if self.ended.is_reusable() {
            last
        } else {
            let root = Coroutine::root(mc)?;
            self.task = Root::new(mc, root)?;
            root
        };
        Coroutine(root).set_state(mc, coroutine::RUNNING);
        // The root task keeps the coroutine and the values where the collector sees them. The entry may wait for a collection step.
        root.set_acc(mc, co);
        root.set_values(mc, with);
        (self.fp, self.pc) = (0, 0);
        (self.ended, self.waiting, self.held) = (Ended::Open, Waiting::Enter(entry), false);
        self.hosted = true;
        self.run(mc)
    }

    /// Unwinds tasks left active after [`Fault::OutOfFuel`] or [`Fault::Cancelled`], granting `fuel`
    /// for cleanup. Must be called before [`Machine::restart`] or [`Machine::resume_coroutine`];
    /// returns [`Fault::NotPending`] if the last run did not end in a resumable unwind state.
    ///
    /// Unwinds the active task chain innermost-first: skips guards and normal code, runs each task's
    /// `dynamic-wind` `after` thunks (continuing past raises in individual thunks), and marks each
    /// coroutine failed. Completes with [`Outcome::Raised`] carrying the original fault condition
    /// (unless an exit thunk escapes via continuation). Continue [`Outcome::Paused`] with
    /// [`Machine::run`], or call `unwind` again if `fuel` runs out mid-cleanup.
    pub fn unwind<'gc>(&mut self, mc: &Mutation<'gc>, fuel: u64) -> Result<Outcome<'gc>, Fault> {
        let Ended::Stuck(fault) = self.ended else { return Err(Fault::NotPending) };
        self.fuel = fuel;
        (self.ended, self.waiting, self.held, self.abandoning) = (Ended::Open, Waiting::Unwind, false, Some(fault));
        self.run(mc)
    }

    /// Returns the list of all the values that the last run returned. Call it after [`Outcome::Done`], which holds only the first.
    pub fn returned<'gc>(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Fault> {
        let task = self.task.get(mc).expect("a machine runs in its own arena");
        if task.acc(mc) == Value::VALUES {
            return Ok(task.values(mc));
        }
        Ok(Pairs::new(mc).cons(task.acc(mc), Value::NULL)?.value(mc))
    }

    fn setup(&self) -> Setup {
        Setup { size: self.segment, groups: self.groups, hosted: self.hosted, abandoning: self.abandoning, charge_cleanup: self.charge_cleanup }
    }

    /// Sets the most suspended coroutines of the arena that keep their stack segment, or no limit for `None` (the default).
    ///
    /// A coroutine that keeps its segment resumes without copying, at about 1 KB of memory. With no limit, a coroutine keeps it
    /// until it has gone two major collections without running. With a limit, a coroutine past it is compacted at once. The limit
    /// holds for every machine of the arena.
    pub fn set_idle_coroutines(mc: &Mutation<'_>, limit: Option<usize>) -> Result<(), Fault> {
        Idle(mc).set_limit(limit)
    }

    /// Compacts every suspended coroutine of the arena that keeps its stack segment, however recently it ran. Call it to shrink
    /// memory now, for example before [`Arena::collect`](ragwort_types::gc::Arena::collect). The machine does this on its own at
    /// the start of each run for coroutines that went two major collections without running, a few at a time.
    pub fn compact_idle<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<(), Fault> {
        let root = self.task.get(mc).expect("a machine runs in its own arena");
        Idle(mc).compact_all(Coroutine(root).current(mc))?;
        Ok(())
    }

    /// Sets the total execution fuel available to the task. Each call, jump, and intrinsic execution
    /// unit consumes one unit of fuel; exhausting fuel terminates the task with [`Fault::OutOfFuel`].
    pub fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
    }

    pub fn fuel(&self) -> u64 {
        self.fuel
    }

    /// Sets the maximum fuel spent per [`Machine::run`] call before yielding [`Outcome::Paused`] (default [`SLICE`]).
    /// Bounds per-call latency so the host can interleave other machines or cancel execution.
    pub fn set_slice(&mut self, units: u64) {
        self.slice = units.max(1);
    }

    /// Attaches a cancellation token. Any run started while cancelled fails immediately with
    /// [`Fault::Cancelled`] (skipping `dynamic-wind` exits until [`Machine::unwind`] is called)
    /// until [`CancelToken::reset`].
    pub fn set_cancel_token(&mut self, token: CancelToken) {
        self.cancel = Some(token);
    }

    /// Sets whether ending tasks from the host charges fuel for walking their winders (default `false`).
    ///
    /// This covers [`Machine::unwind`], [`Machine::close_coroutine`] and [`Machine::kill_coroutine`]. The walk costs one unit for
    /// each task and each of its winders. The `after` thunks are charged either way.
    pub fn set_charge_cleanup(&mut self, charge: bool) {
        self.charge_cleanup = charge;
    }

    /// Marks the machine cancelled while preserving active tasks for [`Machine::unwind`].
    fn cancelled<'gc>(&mut self, mc: &Mutation<'gc>) -> Fault {
        (self.ended, self.waiting, self.held) = (Ended::Stuck(Fault::Cancelled), Waiting::No, false);
        Coroutine(self.task.get(mc).expect("a machine runs in its own arena")).set_state(mc, coroutine::FAILED);
        Fault::Cancelled
    }

    /// Executes until completion, yield, fuel exhaustion, or a due GC step ([`Mutation::step_due`]).
    /// Charges 1 fuel per 1,024 bytes of recent collector work ([`Mutation::take_collector_work`]).
    /// Returns [`Fault::Finished`] if already completed.
    ///
    /// If paused on a yield while a GC step is due, `run`, [`Machine::resume_coroutine`]
    /// and [`Machine::raise_in_coroutine`] return [`Outcome::Paused`] once (retaining any
    /// supplied value) so the host can step the collector; the following call always resumes.
    ///
    /// Fails with [`Fault::NotPending`] while a host call waits for [`Machine::answer`].
    pub fn run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Outcome<'gc>, Fault> {
        if let Ended::HostCall(_) = self.ended {
            return Err(Fault::NotPending);
        }
        self.run_slice(mc, None)
    }

    /// Runs one fuel slice as [`Machine::run`] describes. `answer` is the host call that [`Machine::answer`] answers, with its reply.
    fn run_slice<'gc>(&mut self, mc: &Mutation<'gc>, answer: Option<(Called, Reply<'gc>)>) -> Result<Outcome<'gc>, Fault> {
        if self.ended.is_finished() {
            return Err(Fault::Finished);
        }
        // The cleanup of a machine that was cancelled runs although the flag is still set.
        if self.abandoning.is_none() && self.cancel.as_ref().is_some_and(CancelToken::is_cancelled) {
            return Err(self.cancelled(mc));
        }
        // An answer is applied at once. It is not held in the machine, which has no place for its values.
        if self.waiting != Waiting::No && self.waiting != Waiting::Answer {
            let held = std::mem::replace(&mut self.held, false);
            if !held && mc.step_due() {
                self.held = true;
                return Ok(Outcome::Paused);
            }
        }
        let mut ending = Ending { called: None, waited: false };
        let mut task = Coroutine(self.task.get(mc).expect("a machine runs in its own arena")).current(mc);
        let mut regs = Regs { fp: self.fp, pc: self.pc, acc: task.acc(mc), values: task.values(mc), code: None };
        // The run ends when it has spent a slice. The inner loop pauses when `run` is spent.
        let slice = self.slice.min(self.fuel);
        let mut fuel = Fuel { run: slice, rest: self.fuel - slice };
        // The collections since the last run did work for the task. It pays for that work as it pays for copying text.
        let collected = mc.take_collector_work(crate::equal::PER_FUEL as usize) as u64;
        // An answer costs one unit, as a call does. So a run with no fuel left takes no answer.
        let mut owed = collected.saturating_add(u64::from(answer.is_some()));
        // Coroutines that went two major collections without running give back their stack segments. Each run compacts a few, so
        // many sleeping coroutines do not stall one run. The task pays for the sweep as for collector work.
        let mut swept = Ok(());
        let majors = mc.majors();
        if majors != self.swept {
            match Idle(mc).sweep(task, SWEEP) {
                Ok(sweep) => {
                    if sweep.done {
                        self.swept = majors;
                    }
                    owed = owed.saturating_add(sweep.work as u64);
                }
                Err(fault) => swept = Err(fault),
            }
        }
        let spent = match swept {
            Ok(()) => fuel.spend(owed),
            Err(fault) => Err(fault),
        };
        let outcome = match spent {
            Err(Fault::OutOfFuel) => {
                fuel = Fuel { run: 0, rest: 0 };
                Err(Fault::OutOfFuel)
            }
            Err(fault) => Err(fault),
            Ok(()) => {
                // String and number operations count their work against this allowance, so one of them stops when the fuel
                // cannot pay for it. The run pays below: one unit of fuel for `PER_FUEL` units of work, as for copied text.
                let outer = mc.begin_work(fuel.left().saturating_mul(crate::equal::PER_FUEL));
                let outcome = self.drive(mc, &mut task, &mut regs, &mut fuel, answer, &mut ending);
                let worked = mc.end_work(outer).div_ceil(crate::equal::PER_FUEL);
                if fuel.spend(worked).is_err() {
                    fuel = Fuel { run: 0, rest: 0 };
                }
                match outcome {
                    Ok(Outcome::Paused) if fuel.left() == 0 => Err(Fault::OutOfFuel),
                    outcome => outcome,
                }
            }
        };
        self.fuel = fuel.left();
        // An allocation drew on the arena's reserve, so a full collection runs at the end of this step. Every idle coroutine is
        // compacted first, so that collection frees their stack segments, which sit on pages of their own. The task pays for the
        // walk. A compaction that runs out of memory has already failed the step, and the host sees that error.
        if mc.collection_due()
            && let Ok(work) = Idle(mc).compact_all(task)
        {
            self.fuel = self.fuel.saturating_sub(work as u64);
        }
        let root = self.task.get(mc).expect("a machine runs in its own arena");
        let task_ended = matches!(outcome, Ok(Outcome::Done(_) | Outcome::Raised(_)) | Err(Fault::OutOfFuel));
        self.ended = match &outcome {
            Ok(Outcome::Paused) => Ended::Open,
            Ok(Outcome::HostCall) => match ending.called {
                Some(call) => Ended::HostCall(call),
                None => Ended::Open,
            },
            Ok(Outcome::Done(_)) => Ended::Finished { reusable: self.hosted },
            Ok(Outcome::Raised(_)) => Ended::Finished { reusable: false },
            // A coroutine that the host entered has yielded to it. The root task has nothing to run, so the machine is finished.
            // After a host function's yield the stack is still on the segment of the task that made the call. See `Machine::settle_waiting`.
            Ok(Outcome::Yielded(_)) if self.hosted => Ended::Yielded { host: ending.waited, in_place: task != root },
            Ok(Outcome::Yielded(_)) => Ended::Open,
            Err(Fault::OutOfFuel) => Ended::Stuck(Fault::OutOfFuel),
            // A fault of a run that the host entered leaves tasks that never end. The machine starts the next one from a new root task.
            Err(_) if self.hosted => Ended::Finished { reusable: false },
            Err(_) => Ended::Open,
        };
        if self.ended.is_finished() {
            self.abandoning = None;
        }
        self.waiting = Waiting::No;
        if task_ended {
            let state = if matches!(outcome, Ok(Outcome::Done(_))) {
                coroutine::DEAD
            } else {
                coroutine::FAILED
            };
            Coroutine(root).set_state(mc, state);
        }
        self.save(mc, task, &regs);
        // The arguments of a host call that waits stay live: the window of their frame stays on the stack.
        if let Ended::HostCall(call) = self.ended {
            let end = (call.fp + WINDOW).min(self.stack.segment(mc).len(mc));
            self.stack.set_top(self.stack.top().max(end));
        }
        // The root task of a coroutine that the host entered has no frames. Nothing on its stack is live once the coroutine handed control back.
        if matches!(self.ended, Ended::Finished { reusable: true } | Ended::Yielded { in_place: false, .. }) {
            self.stack.set_top(self.stack.base());
        }
        outcome
    }

    /// Saves the registers at the end of a run. `fp` and `pc` are stored in the machine. The
    /// accumulator and its list of values are stored in `task`, where the collector traces them
    /// between steps. The top of the stack is set to the end of the current frame's window, so the
    /// frame's registers stay live.
    fn save<'gc>(&mut self, mc: &Mutation<'gc>, task: Gc<'gc, Task>, regs: &Regs<'gc>) {
        (self.fp, self.pc) = (regs.fp, regs.pc);
        task.set_acc(mc, regs.acc);
        // The list is meaningful only when the accumulator holds the marker. A stale list is dropped here, so it does not stay alive past this run.
        let values = if regs.acc == Value::VALUES {
            regs.values
        } else {
            Value::NULL
        };
        task.set_values(mc, values);
        let len = self.stack.segment(mc).len(mc);
        self.stack.set_top((regs.fp + WINDOW).min(len));
    }

    /// Drives the outer VM loop, dispatching inner loop execution and handling exit conditions (stack
    /// adjustments, requests, host calls, and coroutine context switches) until the task pauses or
    /// terminates.
    fn drive<'gc>(&mut self, mc: &Mutation<'gc>, task: &mut Gc<'gc, Task>, regs: &mut Regs<'gc>, fuel: &mut Fuel, answer: Option<(Called, Reply<'gc>)>, ending: &mut Ending) -> Result<Outcome<'gc>, Fault> {
        let root = self.task.get(mc).expect("a machine runs in its own arena");
        let setup = self.setup();
        let waiting = std::mem::replace(&mut self.waiting, Waiting::No);
        if waiting != Waiting::No {
            let mut outer = Outer::new(mc, &mut self.stack, root, *task, regs, setup, Calls { fuel, intrinsics: &self.intrinsics });
            let step = match waiting {
                // The value is raised on top of the task's frames, so a task that parked for its yield saves them first.
                Waiting::Raise => outer.settle().and_then(|()| outer.raise(outer.regs.acc)),
                Waiting::Enter(entry) => outer.enter_for_host(entry),
                Waiting::Unwind => outer.abandon(),
                Waiting::Answer => match answer {
                    Some((call, reply)) => outer.answer(call, reply),
                    None => Err(Fault::Malformed),
                },
                _ => outer.resume(),
            };
            // A fault here is raised in the task, as a fault of an exit is. A record on the task's chain can fail when the answer returns to it.
            let step = outer.raised(step, Blame::Nothing);
            *ending = Ending { called: outer.called, waited: outer.waited };
            *task = outer.task();
            if let Some(outcome) = step? {
                return Ok(outcome);
            }
            // A host that answers each call in the same step must still let the collector work. The answer is applied, so the run can pause.
            if waiting == Waiting::Answer && mc.step_due() {
                return Ok(Outcome::Paused);
            }
        }
        let recent = run::Recent::new();
        loop {
            let exit = run::Run::exec(mc, run::Borrowed { stack: &self.stack, intrinsics: &self.intrinsics }, task, regs, fuel, &recent);
            let mut outer = Outer::new(mc, &mut self.stack, root, *task, regs, setup, Calls { fuel, intrinsics: &self.intrinsics });
            let step = outer.exit(exit);
            *ending = Ending { called: outer.called, waited: outer.waited };
            *task = outer.task();
            if let Some(outcome) = step? {
                return Ok(outcome);
            }
            if mc.step_due() {
                return Ok(Outcome::Paused);
            }
        }
    }

    /// Makes a coroutine that calls `body` when it is first resumed, as `make-coroutine` does. The host runs it with
    /// [`Machine::resume_coroutine`].
    ///
    /// Fails with [`Fault::WrongType`] if `body` is not a procedure.
    pub fn make_coroutine<'gc>(mc: &Mutation<'gc>, body: Value<'gc>) -> Result<Value<'gc>, Fault> {
        if !crate::Procedures(mc).is_procedure(body) {
            return Err(Fault::WrongType);
        }
        Ok(Value::object(mc, Coroutine::pending(mc, body)?))
    }
}

/// [`Runner`] implementation that reuses a single [`Machine`] across calls.
pub struct MachineRunner {
    machine: Option<Machine>,
    groups: Groups,
    segment: usize,
    /// Initial fuel granted when lazily creating the machine.
    fuel: u64,
}

impl MachineRunner {
    /// Creates a runner for `groups` with minimum segment size `segment` and initial `fuel`.
    pub fn new(groups: Groups, segment: usize, fuel: u64) -> Self {
        MachineRunner { machine: None, groups, segment, fuel }
    }

    /// Like [`MachineRunner::new`], boxed as a `dyn Runner`.
    pub fn boxed(groups: Groups, segment: usize, fuel: u64) -> Box<dyn Runner> {
        Box::new(MachineRunner::new(groups, segment, fuel))
    }
}

impl Runner for MachineRunner {
    fn groups(&self) -> Groups {
        self.groups
    }

    fn start<'gc>(&mut self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault> {
        let machine = match self.machine.take() {
            Some(mut machine) => {
                machine.restart(mc, procedure, args)?;
                machine
            }
            None => {
                let mut machine = Machine::start(mc, self.groups, self.segment, procedure, args)?;
                machine.set_fuel(self.fuel);
                machine
            }
        };
        self.machine = Some(machine);
        Ok(())
    }

    fn run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Outcome<'gc>, Fault> {
        self.machine.as_mut().ok_or(Fault::NotPending)?.run(mc)
    }

    fn fuel(&self) -> u64 {
        self.machine.as_ref().map_or(self.fuel, Machine::fuel)
    }

    fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
        if let Some(machine) = &mut self.machine {
            machine.set_fuel(fuel);
        }
    }
}
