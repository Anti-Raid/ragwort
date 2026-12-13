//! The outer VM execution loop and [`Machine`] entry points.
//!
//! [`Machine`] owns a root task, segmented stack, fuel budget, and intrinsic dispatch table, driving
//! the inner bytecode loop ([`run`](crate::run)) and handling stack overflows, requests, host calls,
//! exceptions, and coroutine switches through [`Outer`].

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Gc, Mutation, Root, Segment, Slots, Stack, Value, WINDOW};
use ragwort_types::pair::{Pair, Pairs};

use crate::requests::Execute;
use crate::passed::{Passed, Taken};
use crate::frame::{ARGS, CLOSURE, Link, Linkage, MAX_ARGS};
use crate::objects::{Bytecode, BytecodeFields, Closure, ClosureFields, Condition, ConditionFields, Continuation, KeywordProcedure, Native, NativeFields, Task, TaskFields};
use crate::run::{self, Bind, Exit, HostThen, Refused, Regs};
use crate::segments::{Chains, Resume, Segments};
use ragwort_vm_core::runner::{MIN_SEGMENT, Outcome, Runner};
use crate::report::{self, Failure, Origin, Reports};
use crate::cancel::CancelToken;
use crate::intrinsics::{Groups, OpFns};
use crate::{Fault, Fuel, GuardRange, HostArgs, Reply, Request, coroutine};
use crate::keyword::KeywordCalls;
use crate::coroutine::Coroutine;
use crate::prompts::Delimited;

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
enum Entry {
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
    finished: bool,
    waiting: Waiting,
    /// Max suspended coroutines retaining their stack segments. See [`Machine::set_idle_coroutines`].
    idle: usize,
    /// `true` if the previous run returned [`Outcome::Paused`] before resuming a waiting task due
    /// to a pending GC step; ensures the next run resumes even if a step is still due.
    held: bool,
    /// `true` when running a host-entered coroutine (the root task has no frames). See [`Machine::resume_coroutine`].
    hosted: bool,
    /// `true` if the root task can be reused for the next host coroutine entry (after yield or normal return).
    reusable: bool,
    /// `true` after a host function's yield in a coroutine that the host entered, while the stack is still on the segment of the
    /// task that made the call. See [`Machine::settle_waiting`].
    in_place: bool,
    /// `true` if the last run ended with a host function's yield. See [`Machine::host_yielded`].
    host_yielded: bool,
    /// Max fuel spent per `run` call. See [`Machine::set_slice`].
    slice: u64,
    /// Optional cancellation token. See [`Machine::set_cancel_token`].
    cancel: Option<CancelToken>,
    /// Fault that stopped the last run if tasks remain eligible for [`Machine::unwind`].
    stuck: Option<Fault>,
    /// Fault being reported once [`Machine::unwind`] finishes closing tasks.
    abandoning: Option<Fault>,
    /// Whether ending tasks from the host charges fuel for walking their winders. See [`Machine::set_charge_cleanup`].
    charge_cleanup: bool,
    /// The host call that waits for [`Machine::answer`].
    pending: Option<Called>,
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
        Outer::new(mc, &mut stack, task, task, &mut regs, Setup { size: segment, idle: coroutine::IDLE, groups, hosted: false, abandoning: None, charge_cleanup: false }, calls).begin(procedure, args)?;
        let mut machine = Machine { stack, task: Root::new(mc, task)?, fp: 0, pc: 0, segment, fuel: u64::MAX, finished: false, waiting: Waiting::No, idle: coroutine::IDLE, held: false, hosted: false, reusable: false, in_place: false, host_yielded: false, slice: SLICE, cancel: None, stuck: None, abandoning: None, charge_cleanup: false, pending: None, groups, intrinsics };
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
        Ok(Machine { stack, task: Root::new(mc, task)?, fp: 0, pc: 0, segment, fuel: u64::MAX, finished: true, waiting: Waiting::No, idle: coroutine::IDLE, held: false, hosted: false, reusable: false, in_place: false, host_yielded: false, slice: SLICE, cancel: None, stuck: None, abandoning: None, charge_cleanup: false, pending: None, groups, intrinsics })
    }

    /// Restarts a completed machine with a new procedure call and arguments, reusing the existing stack
    /// above any retained continuation frames to avoid reallocating stack segments across sequential
    /// runs. Preserves remaining fuel. Returns `Err(Fault::NotPending)` if the previous task has not
    /// finished.
    pub fn restart<'gc>(&mut self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault> {
        if !self.finished {
            return Err(Fault::NotPending);
        }
        self.settle_waiting(mc)?;
        let task = Coroutine::root(mc)?;
        let last = self.task.get(mc).expect("a machine runs in its own arena");
        task.set_idle(mc, last.idle(mc));
        let mut regs = Regs { fp: 0, pc: 0, acc: Value::VOID, values: Value::NULL, code: None };
        let setup = self.setup();
        let calls = Calls { fuel: &mut Fuel { run: 0, rest: 0 }, intrinsics: &self.intrinsics };
        Outer::new(mc, &mut self.stack, task, task, &mut regs, setup, calls).begin(procedure, args)?;
        (self.task, self.finished, self.waiting, self.held) = (Root::new(mc, task)?, false, Waiting::No, false);
        (self.hosted, self.reusable, self.stuck) = (false, false, None);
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
        self.host_yielded
    }

    /// Returns the host call that the last run ended with, while it waits for [`Machine::answer`]. See [`Outcome::HostCall`].
    ///
    /// The arguments stay in the stack segment of the task that made the call, which roots them. So a later step reads the same
    /// values, also after a collection.
    pub fn pending_call<'s, 'gc: 's>(&'s self, mc: &Mutation<'gc>) -> Option<PendingCall<'s, 'gc>> {
        let call = self.pending?;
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
        let Some(call) = self.pending else { return Err(Fault::NotPending) };
        if let Reply::HostCall = reply {
            return Err(Fault::WrongType);
        }
        (self.pending, self.waiting, self.held) = (None, Waiting::Answer, false);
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
        if !self.in_place {
            return None;
        }
        let root = self.task.get(mc).expect("a machine runs in its own arena");
        if root.resumed(mc) != co {
            return None;
        }
        Some(Coroutine(root).current(mc))
    }

    /// Goes on with the task that waits in place. Its accumulator holds what the host answered with: the values of the call for
    /// [`Waiting::Yield`], and the value to raise at the call for [`Waiting::Raise`].
    fn go_on_in_place<'gc>(&mut self, mc: &Mutation<'gc>, answered: Waiting) -> Result<Outcome<'gc>, Fault> {
        (self.finished, self.waiting, self.held, self.in_place) = (false, answered, false, false);
        (self.reusable, self.stuck) = (false, None);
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
        if !std::mem::take(&mut self.in_place) {
            return Ok(());
        }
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
            if let Some(evicted) = Coroutine(root).keep_idle(mc, task, self.idle)?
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
        if !self.finished {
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
        let root = if self.reusable {
            last
        } else {
            let root = Coroutine::root(mc)?;
            root.set_idle(mc, last.idle(mc));
            self.task = Root::new(mc, root)?;
            root
        };
        Coroutine(root).set_state(mc, coroutine::RUNNING);
        // The root task keeps the coroutine and the values where the collector sees them. The entry may wait for a collection step.
        root.set_acc(mc, co);
        root.set_values(mc, with);
        (self.fp, self.pc) = (0, 0);
        (self.finished, self.waiting, self.held) = (false, Waiting::Enter(entry), false);
        (self.hosted, self.reusable, self.stuck) = (true, false, None);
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
        let Some(fault) = self.stuck.take() else { return Err(Fault::NotPending) };
        self.fuel = fuel;
        (self.finished, self.waiting, self.held, self.abandoning) = (false, Waiting::Unwind, false, Some(fault));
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
        Setup { size: self.segment, idle: self.idle, groups: self.groups, hosted: self.hosted, abandoning: self.abandoning, charge_cleanup: self.charge_cleanup }
    }

    /// Sets the maximum number of suspended coroutines that retain their stack segment (default 4).
    ///
    /// Retained coroutines resume without copying (at ~1 KB extra memory each); overflow coroutines
    /// are compacted immediately, oldest first. The idle list grows lazily up to `count`.
    pub fn set_idle_coroutines<'gc>(&mut self, mc: &Mutation<'gc>, count: usize) -> Result<(), Fault> {
        self.idle = count;
        Coroutine(self.task.get(mc).expect("a machine runs in its own arena")).resize_idle(mc, count)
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
        (self.finished, self.waiting, self.held, self.pending) = (true, Waiting::No, false, None);
        (self.reusable, self.stuck) = (false, Some(Fault::Cancelled));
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
        if self.pending.is_some() {
            return Err(Fault::NotPending);
        }
        self.run_slice(mc, None)
    }

    /// Runs one fuel slice as [`Machine::run`] describes. `answer` is the host call that [`Machine::answer`] answers, with its reply.
    fn run_slice<'gc>(&mut self, mc: &Mutation<'gc>, answer: Option<(Called, Reply<'gc>)>) -> Result<Outcome<'gc>, Fault> {
        if self.finished {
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
        self.host_yielded = false;
        let mut task = Coroutine(self.task.get(mc).expect("a machine runs in its own arena")).current(mc);
        let mut regs = Regs { fp: self.fp, pc: self.pc, acc: task.acc(mc), values: task.values(mc), code: None };
        // The run ends when it has spent a slice. The inner loop pauses when `run` is spent.
        let slice = self.slice.min(self.fuel);
        let mut fuel = Fuel { run: slice, rest: self.fuel - slice };
        // The collections since the last run did work for the task. It pays for that work as it pays for copying text.
        let collected = mc.take_collector_work(crate::equal::PER_FUEL as usize) as u64;
        // An answer costs one unit, as a call does. So a run with no fuel left takes no answer.
        let owed = collected.saturating_add(u64::from(answer.is_some()));
        let outcome = match fuel.spend(owed) {
            Err(fault) => {
                fuel = Fuel { run: 0, rest: 0 };
                Err(fault)
            }
            Ok(()) => {
                // String and number operations count their work against this allowance, so one of them stops when the fuel
                // cannot pay for it. The run pays below: one unit of fuel for `PER_FUEL` units of work, as for copied text.
                let outer = mc.begin_work(fuel.left().saturating_mul(crate::equal::PER_FUEL));
                let outcome = self.drive(mc, &mut task, &mut regs, &mut fuel, answer);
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
        let ended = matches!(outcome, Ok(Outcome::Done(_) | Outcome::Raised(_)) | Err(Fault::OutOfFuel));
        // A coroutine that the host entered has yielded to it. The root task has nothing to run, so the machine is finished.
        let handed_back = self.hosted && matches!(outcome, Ok(Outcome::Yielded(_)));
        // A fault of a run that the host entered leaves tasks that never end. The machine starts the next one from a new root task.
        self.finished = ended || handed_back || (self.hosted && outcome.is_err());
        self.reusable = self.hosted && matches!(outcome, Ok(Outcome::Yielded(_) | Outcome::Done(_)));
        self.stuck = match outcome {
            Err(Fault::OutOfFuel) => Some(Fault::OutOfFuel),
            _ => None,
        };
        if self.finished {
            self.abandoning = None;
        }
        self.waiting = Waiting::No;
        if ended {
            let state = if matches!(outcome, Ok(Outcome::Done(_))) {
                coroutine::DEAD
            } else {
                coroutine::FAILED
            };
            Coroutine(self.task.get(mc).expect("a machine runs in its own arena")).set_state(mc, state);
        }
        // After a host function's yield the stack is still on the segment of the task that made the call. See `Machine::settle_waiting`.
        self.in_place = handed_back && task != self.task.get(mc).expect("a machine runs in its own arena");
        self.save(mc, task, &regs);
        // The arguments of a host call that waits stay live: the window of their frame stays on the stack.
        if let Some(call) = self.pending {
            let end = (call.fp + WINDOW).min(self.stack.segment(mc).len(mc));
            self.stack.set_top(self.stack.top().max(end));
        }
        // The root task of a coroutine that the host entered has no frames. Nothing on its stack is live once the coroutine handed control back.
        if self.reusable && !self.in_place {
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
    fn drive<'gc>(&mut self, mc: &Mutation<'gc>, task: &mut Gc<'gc, Task>, regs: &mut Regs<'gc>, fuel: &mut Fuel, answer: Option<(Called, Reply<'gc>)>) -> Result<Outcome<'gc>, Fault> {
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
            self.host_yielded = outer.waited;
            self.pending = outer.called;
            *task = outer.task();
            if let Some(outcome) = step? {
                return Ok(outcome);
            }
            // A host that answers each call in the same step must still let the collector work. The answer is applied, so the run can pause.
            if waiting == Waiting::Answer && mc.step_due() {
                return Ok(Outcome::Paused);
            }
        }
        let recent = run::Recent::new(root, self.idle);
        loop {
            let exit = run::Run::exec(mc, run::Borrowed { stack: &self.stack, intrinsics: &self.intrinsics }, task, regs, fuel, &recent);
            let mut outer = Outer::new(mc, &mut self.stack, root, *task, regs, setup, Calls { fuel, intrinsics: &self.intrinsics });
            let step = outer.exit(exit);
            self.host_yielded = outer.waited;
            self.pending = outer.called;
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

/// The source the outer loop blames for a fault. It determines the operation and irritants that the raised condition reports.
enum Blame<'gc> {
    /// The fault did not come from an identifiable operation.
    Nothing,
    /// The instruction the inner loop was executing when it exited: the one before the saved program counter.
    Instruction,
    /// The value that a call instruction tried to call.
    Callee(Value<'gc>),
}

/// The result of an outer loop step: returns `Ok(Some(outcome))` when execution finishes or pauses,
/// `Ok(None)` to continue running, or `Err(fault)` on error.
pub(crate) type Step<'gc> = Result<Option<Outcome<'gc>>, Fault>;

/// What follows an action of the outer loop: the result of the step, or another action.
pub(crate) enum Next<'gc> {
    Step(Option<Outcome<'gc>>),
    Then(Then<'gc>),
}

/// The next execution action to perform in the outer loop after a request has processed its
/// continuation modifications.
pub(crate) enum Then<'gc> {
    /// Calls the specified procedure with arguments, returning to the current continuation.
    Call(Value<'gc>, Passed<'gc>),
    /// Returns the given value to the current continuation.
    Return(Value<'gc>),
    /// Returns the values in the given proper list to the current continuation.
    ReturnValues(Value<'gc>),
    /// Resumes the specified coroutine by raising the given value inside it.
    ResumeError(Value<'gc>, Value<'gc>),
    /// Closes the specified coroutine. Then, unless the second value is `#f`, makes it pending again with that procedure as its body.
    Close(Value<'gc>, Value<'gc>),
    /// Raises an exception value.
    Raise(Value<'gc>),
    /// Yields the values in the given proper list from the running coroutine to its resumer. The continuation is on the chain.
    Yield(Value<'gc>),
    /// Hands the values in the given proper list to the host, for a host function. The continuation is on the chain. See [`Outer::wait`].
    HostYield(Value<'gc>),
    /// Ends the run for a host call. The continuation is on the chain. See [`Machine::answer`].
    HostCall(Called),
    /// The `after` winders of an abandoned task have run. See [`Outer::abandoned`].
    Abandoned,
    /// An uncaught exception value, indicating whether all `dynamic-wind` `after` thunks have already
    /// run.
    Uncaught(Value<'gc>, bool),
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

/// Machine configuration copied into [`Outer`].
#[derive(Clone, Copy)]
struct Setup {
    /// Size of newly allocated stack segments.
    size: usize,
    /// Max idle coroutines retaining segments. See [`Machine::set_idle_coroutines`].
    idle: usize,
    groups: Groups,
    /// `true` when running a host-entered coroutine. See [`Machine::resume_coroutine`].
    hosted: bool,
    /// Fault being reported by [`Machine::unwind`].
    abandoning: Option<Fault>,
    /// See [`Machine::set_charge_cleanup`].
    charge_cleanup: bool,
}

/// Fuel and intrinsic dispatch table needed by reply operations (see [`Outer::go_on`]).
struct Calls<'a> {
    fuel: &'a mut Fuel,
    intrinsics: &'a [OpFns],
}

/// State for the outer execution loop between inner loop invocations, providing access to the stack,
/// current task, and VM registers.
pub(crate) struct Outer<'a, 'gc> {
    pub(crate) segments: Segments<'a, 'gc>,
    pub(crate) regs: &'a mut Regs<'gc>,
    /// The root task created by the machine.
    pub(crate) root: Gc<'gc, Task>,
    /// The number of suspended coroutines that keep their stack segment. See [`Machine::set_idle_coroutines`].
    pub(crate) idle: usize,
    /// The call that argument binding refused while the current exit was handled, if any. The arity fault that follows reports it.
    refused: Option<Refused<'gc>>,
    /// The operation that failed after a procedure that it called had returned, if any: its index, and the values that the procedure
    /// returned. The fault that follows reports them. See [`Outer::go_on`].
    pub(crate) replying: Option<(u16, Value<'gc>)>,
    /// Whether the current exit saved the frames for a call or request in tail position. A procedure that the exit starts at the
    /// bottom of the stack then has `tail` set in its link. See [`Link`].
    pub(crate) tailed: bool,
    /// The intrinsic groups of the machine.
    pub(crate) groups: Groups,
    /// Whether the root task has no frames, because the host entered a coroutine. A yield to the root task then goes to the host.
    pub(crate) hosted: bool,
    /// Whether a host function's yield ended the run. See [`Machine::host_yielded`].
    pub(crate) waited: bool,
    /// The host call that ended the run. See [`Machine::pending_call`].
    pub(crate) called: Option<Called>,
    /// The fault that stopped the machine, while [`Machine::unwind`] ends its tasks.
    pub(crate) abandoning: Option<Fault>,
    /// Whether [`Outer::abandon`] charges fuel for its walk. See [`Machine::set_charge_cleanup`].
    pub(crate) charge_cleanup: bool,
    /// The fuel of the run.
    pub(crate) fuel: &'a mut Fuel,
    /// The functions of the operations of the machine's intrinsic groups, by index.
    pub(crate) intrinsics: &'a [OpFns],
}

impl<'a, 'gc> Outer<'a, 'gc> {
    fn new(mc: &'a Mutation<'gc>, stack: &'a mut Stack, root: Gc<'gc, Task>, task: Gc<'gc, Task>, regs: &'a mut Regs<'gc>, setup: Setup, calls: Calls<'a>) -> Self {
        let Setup { size, idle, groups, hosted, abandoning, charge_cleanup } = setup;
        let Calls { fuel, intrinsics } = calls;
        Outer { segments: Segments { mc, stack, task, size }, regs, root, idle, refused: None, replying: None, tailed: false, groups, hosted, waited: false, called: None, abandoning, charge_cleanup, fuel, intrinsics }
    }

    /// Enters the coroutine that the host asked for, from the root task. The accumulator holds the coroutine, and the list of values
    /// holds what `entry` needs. A fault is raised in the task that runs when it happens, as a fault of an exit is.
    fn enter_for_host(&mut self, entry: Entry) -> Step<'gc> {
        let mc = self.mc();
        let (co, with) = (self.regs.acc, self.regs.values);
        (self.regs.acc, self.regs.values) = (Value::VOID, Value::NULL);
        let waiting = Coroutine::task_of(mc, co).filter(|&task| Coroutine(task).waits(mc));
        let step = match (waiting, entry) {
            (Some(head), _) => self.enter_waiting(head, with, entry),
            (None, Entry::Resume) => self.resume_coroutine(co, Passed::list(with)),
            (None, Entry::Raise) => self.resume_error(co, with).and_then(|then| self.trampoline(then)),
            (None, Entry::Close) => self.close_coroutine(co, Value::FALSE).and_then(|then| self.trampoline(then)),
            (None, Entry::Kill) => self.kill(co),
        };
        self.raised(step, Blame::Nothing)
    }

    /// Enters the chain of tasks that waits for the host at `head`. The task that made the call that waits runs next: a resume gives
    /// the call its values, and a raise is raised at the call.
    ///
    /// A close ends the tasks innermost first, as [`Outer::abandon`] does: the rest of their `dynamic-wind` exits run, and a value
    /// that one raises is dropped. One task that waits by itself in its own code is closed as a suspended coroutine is.
    fn enter_waiting(&mut self, head: Gc<'gc, Task>, with: Value<'gc>, entry: Entry) -> Step<'gc> {
        let mc = self.mc();
        if entry == Entry::Close && head.resumed(mc) == Value::FALSE && Coroutine(head).state(mc) == coroutine::RUNNING {
            Coroutine(head).suspend_waiting(mc);
            let then = self.close_coroutine(Value::object(mc, head), Value::FALSE)?;
            return self.trampoline(then);
        }
        self.rejoin(head)?;
        match entry {
            Entry::Resume => {
                let values = Passed::list(with).take(mc)?;
                self.returned(values)
            }
            Entry::Raise => {
                // The value is raised on top of the task's frames, so they are saved first.
                self.settle()?;
                self.trampoline(Then::Raise(with))
            }
            Entry::Close | Entry::Kill => self.abandon(),
        }
    }

    /// Ends the suspended coroutine `co` for [`Machine::kill_coroutine`]: it becomes the running task, and it is abandoned.
    fn kill(&mut self, co: Value<'gc>) -> Step<'gc> {
        let mc = self.mc();
        let task = Coroutine::task_of(mc, co).ok_or(Fault::WrongType)?;
        match Coroutine(task).state(mc) {
            coroutine::PENDING => {}
            // The coroutine had ended before. Nothing is stopped.
            coroutine::DEAD | coroutine::FAILED => {
                self.regs.acc = Value::VOID;
                return Ok(Some(Outcome::Done(Value::VOID)));
            }
            _ => return Err(Fault::NotPending),
        }
        // A coroutine that has not started has no exits. Its body is dropped.
        self.switch_to(task, coroutine::RUNNING)?;
        self.abandon()
    }

    pub(crate) fn mc(&self) -> &'a Mutation<'gc> {
        self.segments.mc
    }

    pub(crate) fn task(&self) -> Gc<'gc, Task> {
        self.segments.task
    }

    /// Processes the exit condition that paused the inner loop. Non-fatal faults are raised as
    /// `Condition` objects, including faults that occur while invoking exception handlers.
    fn exit(&mut self, exit: Exit<'gc>) -> Step<'gc> {
        let mut blame = Blame::Nothing;
        self.refused = None;
        self.replying = None;
        self.tailed = false;
        let step = match exit {
            Exit::Paused => return Ok(Some(Outcome::Paused)),
            Exit::Fault(fault) => {
                blame = Blame::Instruction;
                Err(fault)
            }
            Exit::Refused(refused) => {
                self.refused = Some(refused);
                blame = Blame::Instruction;
                Err(Fault::Arity)
            }
            Exit::Overflow { callee, argc, rest } => self.overflow(callee, argc, rest).map(|()| None),
            Exit::Underflow => self.resume(),
            Exit::Call { base, argc, rest, tail } => {
                if let Ok(callee) = self.registers(base, 1) {
                    blame = Blame::Callee(callee.get(0));
                }
                self.call(base, argc, rest, tail)
            }
            Exit::Request { base, args, request, spread, tail } => self.request(base, args, request, spread, tail),
            Exit::Host { base, tail, then } => match then {
                // A call that waits for the host parks its task, so its frames stay on the stack until the host resumes it. A raise needs them on the chain.
                HostThen::HostYield(values) => {
                    // A wait in a run of the machine's first task fails at the call.
                    blame = Blame::Instruction;
                    self.park(base, tail).and_then(|()| self.wait(values))
                }
                HostThen::Raise(raised) => self.keep(base, tail).and_then(|()| self.raise(raised)),
                HostThen::Call { index, then, catch } => self.call_then(base, tail, index, then, catch),
                // The frames stay live, as in a pause, so the arguments stay in the registers of the call.
                HostThen::HostCall { index, args } => {
                    blame = Blame::Instruction;
                    self.host_call(Called { index, called: index, fp: self.regs.fp, base, len: args, tail, kept: false })
                }
            },
        };
        self.raised(step, blame)
    }

    /// Raises each fault of `step` that is not fatal as a condition in the running task, also a fault of raising one. `blame` is the
    /// source of the first fault.
    ///
    /// It is inlined, because every exit from the instruction loop passes through it and a step is too large to pass in registers:
    /// as a call it cost a host's resume of a coroutine 76 instructions.
    #[inline(always)]
    fn raised(&mut self, mut step: Step<'gc>, mut blame: Blame<'gc>) -> Step<'gc> {
        while let Err(fault) = step
            && !fault.is_fatal()
        {
            step = self.fault(fault, std::mem::replace(&mut blame, Blame::Nothing));
        }
        step
    }

    /// Identifies the operation that raised `fault` and the values it was given, according to `blame`.
    ///
    /// `refused` is the call that argument binding refused, if any. An arity fault then came from that call, whatever started the call: a call instruction, an `apply`, or a request that calls a procedure. The irritants are the procedure and the number of arguments.
    fn origin(&self, fault: Fault, blame: Blame<'gc>, refused: Option<Refused<'gc>>) -> Result<Origin<'gc>, Fault> {
        let mc = self.mc();
        if let Some(refused) = refused.filter(|_| fault == Fault::Arity) {
            let given = i64::try_from(refused.given).ok().and_then(Value::fixnum).unwrap_or(Value::VOID);
            let pairs = Pairs::new(mc);
            let irritants = pairs.cons(refused.callee, pairs.cons(given, Value::NULL)?.value(mc))?.value(mc);
            return Ok(Origin { operation: None, irritants });
        }
        match blame {
            Blame::Instruction => {
                let (Some(code), Ok(frame)) = (self.regs.code, self.segments.frame(self.regs.fp)) else { return Ok(Origin { operation: None, irritants: Value::NULL }) };
                // `received` is the number of values the accumulator held when the instruction failed. It held one value, or the marker and a list of values.
                let received = if self.regs.acc == Value::VALUES {
                    Pairs::new(mc).list_len(self.regs.values)
                } else {
                    Some(1)
                };
                let received = received.and_then(|received| i64::try_from(received).ok()).and_then(Value::fixnum).unwrap_or(Value::VOID);
                Reports(mc).origin(frame, code, self.regs.pc, received, fault, self.groups)
            }
            Blame::Callee(callee) => Ok(Origin { operation: None, irritants: Pairs::new(mc).cons(callee, Value::NULL)?.value(mc) }),
            Blame::Nothing => Ok(Origin { operation: None, irritants: Value::NULL }),
        }
    }

    /// Creates and raises a `Condition` object for `fault`, replacing the frame where the fault
    /// occurred. `blame` selects the operation and irritants that the condition reports.
    fn fault(&mut self, fault: Fault, blame: Blame<'gc>) -> Step<'gc> {
        let mc = self.mc();
        let replying = self.replying.take();
        // An operation that failed after its procedure returned is not at an instruction of the running frame.
        let instruction = matches!(blame, Blame::Instruction) && replying.is_none();
        let first = if instruction {
            self.regs.code.map(|code| (code, self.regs.pc))
        } else {
            None
        };
        let refused = self.refused.take();
        let origin = match replying {
            Some((index, irritants)) => Origin { operation: self.groups.at(index).map(report::Operation::Intrinsic), irritants },
            None => self.origin(fault, blame, refused)?,
        };
        let failure = Failure { fault, operation: origin.operation };
        let (message, irritants) = if fault == Fault::NotBuilt {
            Reports(mc).not_built(origin.operation, origin.irritants)?
        } else {
            (Value::VOID, origin.irritants)
        };
        let raised = Value::object(mc, Condition::new(mc, mc.frozen(failure)?, message, irritants, Value::FALSE)?);
        // A request can park its task and then fail. The condition is raised on top of the task's frames, so they are saved first.
        self.settle()?;
        let task = self.task();
        // A fault at an instruction that a guard of the frame's own code covers goes on at the guard's handler, in the same frame.
        // Nothing unwinds.
        if instruction
            && !Coroutine(task).is_parked(mc)
            && let Some(range) = self.guarded_here()?
        {
            if range.traced {
                self.record(raised, first)?;
            }
            self.regs.acc = raised;
            self.regs.pc = range.handler as usize;
            return Ok(None);
        }
        if Coroutine(task).is_parked(mc) {
            // The task stays parked. The call trace reads the parked frames through the task's `segment` and `base` fields, as it does for a suspended task.
            task.set_segment(mc, Some(self.segments.stack.segment(mc)));
            task.set_base(mc, u32::try_from(self.segments.stack.base()).map_err(|_| Fault::Malformed)?);
        } else if instruction && self.covered_here()? {
            // A guard of the frame's own code covers the instruction, but the fault does not go on at its handler here: exits of
            // `dynamic-wind` run first. So the whole frame is saved, and the raise finds the guard in it.
            self.segments.reify(self.regs.fp + WINDOW, Link::to(self.regs.pc, WINDOW as u8))?;
        } else if self.regs.fp > self.segments.stack.base()
            && let Ok(frame) = self.segments.frame(self.regs.fp)
            && let Ok(link) = Linkage(mc).link_of(frame)
        {
            let _ = self.segments.reify(self.regs.fp, link);
        }
        let then = self.raising(raised, first)?;
        self.trampoline(then)
    }

    /// Returns the guard of the running frame's code that covers the instruction before `pc`, if the frame is still on the stack. The
    /// `dynamic-wind` state must be the one the guard saved. It is, unless the frame itself changed it.
    /// Returns whether a guard of the running frame's own code covers the instruction at the saved program counter, whatever
    /// the `dynamic-wind` state is. See [`Outer::guarded_here`].
    fn covered_here(&self) -> Result<bool, Fault> {
        let mc = self.mc();
        if self.regs.fp < self.segments.stack.base() {
            return Ok(false);
        }
        let Ok(frame) = self.segments.frame(self.regs.fp) else { return Ok(false) };
        if frame.get(CLOSURE).downcast::<Closure>(mc).is_none() {
            return Ok(false);
        }
        Ok(Chains(mc).covering(frame.get(CLOSURE), self.regs.pc)?.is_some())
    }

    fn guarded_here(&self) -> Result<Option<GuardRange>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        if self.regs.fp < self.segments.stack.base() {
            return Ok(None);
        }
        let Ok(frame) = self.segments.frame(self.regs.fp) else { return Ok(None) };
        if frame.get(CLOSURE).downcast::<Closure>(mc).is_none() {
            return Ok(None);
        }
        let Some(range) = Chains(mc).covering(frame.get(CLOSURE), self.regs.pc)? else { return Ok(None) };
        if let Some(place) = range.winders
            && Chains(mc).saved(place, frame.get(Chains::register(place)?))? != task.winders(mc)
        {
            return Ok(None);
        }
        Ok(Some(range))
    }

    /// Records the call trace in `obj` if it is a condition that has not been raised before. `first` is the function that raised a fault, as [`report::Reports::capture`] takes it.
    pub(crate) fn record(&mut self, obj: Value<'gc>, first: Option<(Gc<'gc, Bytecode>, usize)>) -> Result<(), Fault> {
        let mc = self.mc();
        let Some(condition) = obj.downcast::<Condition>(mc).filter(|condition| condition.trace(mc) == Value::FALSE) else { return Ok(()) };
        condition.set_trace(mc, Reports(mc).capture(self.task(), first)?);
        Ok(())
    }

    /// Raises `obj`.
    fn raise(&mut self, obj: Value<'gc>) -> Step<'gc> {
        let then = self.raising(obj, None)?;
        self.trampoline(then)
    }

    /// Handles an uncaught exception: runs any remaining `dynamic-wind` `after` thunks (unless already
    /// unwound), then fails the coroutine and propagates the exception to its resumer, or terminates the
    /// root task with [`Outcome::Raised`].
    fn uncaught(&mut self, obj: Value<'gc>, unwound: bool) -> Result<Next<'gc>, Fault> {
        let mc = self.mc();
        let task = self.task();
        if !unwound {
            return self.unwind_all(obj).map(Next::Then);
        }
        // An `after` thunk of an abandoned task raised, and the rest of its winders have run. The value is dropped.
        if Coroutine(task).is_abandoned(mc) {
            return Ok(Next::Then(Then::Abandoned));
        }
        let Some(to) = Coroutine::task_of(mc, task.resumer(mc)) else { return Ok(Next::Step(Some(Outcome::Raised(obj)))) };
        // A coroutine that fails while a reset is closing it is still reset. The value is still raised in the task that requested the reset.
        let renew = if Coroutine(task).state(mc) == coroutine::CLOSING {
            task.body(mc)
        } else {
            Value::FALSE
        };
        self.finish_task(task, coroutine::FAILED, to)?;
        if renew != Value::FALSE {
            Coroutine(task).reset(mc, renew);
        }
        // The value is raised on top of the resumer's frames, so they are saved first.
        self.settle()?;
        Ok(Next::Then(Then::Raise(obj)))
    }

    /// Executes `request` using arguments starting at register `base` (spreading the final argument as a
    /// list if `spread` is set), while preserving registers beyond the retained continuation.
    fn request(&mut self, base: u8, args: u8, request: Request, spread: bool, tail: bool) -> Step<'gc> {
        let mc = self.mc();
        let (count, rest) = match self.operands(base, args, request, spread) {
            Ok(operands) => operands,
            // The frame is saved before the fault is raised, so that a guard around the request in it catches the fault.
            Err(fault) => {
                self.keep(base, tail)?;
                return Err(fault);
            }
        };
        let args = Passed::slots(self.registers(base, count)?, rest);
        // A switch to another coroutine, or a yield to the host, returns to this frame. So the frame is parked and not saved. The switch is made directly here, because it is the only work a coroutine does between two runs of the inner loop.
        if matches!(request, Request::Resume | Request::Yield) {
            self.park(base, tail)?;
            if request == Request::Yield {
                let next = self.yield_coroutine(args)?;
                return self.finish_next(next);
            }
            return self.resume_coroutine(args.get(mc, 0)?, args.skip(mc, 1)?);
        } else if request != Request::Abort {
            // An abort saves the caller's frames itself, and only when it has to.
            self.keep(base, tail)?;
        }
        let then = request.run(self, args, base, tail, spread)?;
        self.trampoline(then)
    }

    /// Lays out the `args` operands of `request` in registers from `base`, and returns the number of operands in registers and the list
    /// of the rest. If `spread` is set, the last register holds a list of the operands that follow the operands in registers.
    fn operands(&mut self, base: u8, args: u8, request: Request, spread: bool) -> Result<(u8, Value<'gc>), Fault> {
        let mc = self.mc();
        if !spread {
            return Ok((args, Value::NULL));
        }
        let mut count = args - 1;
        let mut rest = self.registers(base, args)?.get(usize::from(count));
        let listed = Pairs::new(mc).list_len(rest).ok_or(Fault::WrongType)?;
        if !usize::try_from(listed).is_ok_and(|listed| request.takes(usize::from(count) + listed)) {
            return Err(Fault::Arity);
        }
        // The request reads its own operands from registers. Any of those operands that are in the list are moved into registers.
        let frame = self.segments.frame(self.regs.fp)?;
        while usize::from(count) < request.fixed() {
            let cell = Pair::of(rest).ok_or(Fault::Malformed)?;
            if usize::from(base) + usize::from(count) >= WINDOW {
                return Err(Fault::Malformed);
            }
            frame.set(base + count, cell.head(mc));
            (count, rest) = (count + 1, cell.tail(mc));
        }
        Ok((count, rest))
    }

    /// Invokes a non-closure procedure located in register `base`, passing `argc` following registers
    /// and elements of `rest` as arguments.
    fn call(&mut self, base: u8, argc: u8, rest: Value<'gc>, tail: bool) -> Step<'gc> {
        let slots = self.registers(base, argc + 1)?;
        let args = Passed::slots(slots.slice(1..slots.len()).ok_or(Fault::Malformed)?, rest);
        self.keep(base, tail)?;
        self.trampoline(Then::Call(slots.get(0), args))
    }

    /// Returns a slice of `count` registers starting at offset `base` within the current frame window.
    pub(crate) fn registers(&self, base: u8, count: u8) -> Result<Slots<'gc>, Fault> {
        let (mc, at) = (self.mc(), self.regs.fp + usize::from(base));
        if usize::from(base) + usize::from(count) > WINDOW {
            return Err(Fault::Malformed);
        }
        self.segments.stack.segment(mc).slots(mc).slice(at..at + usize::from(count)).ok_or(Fault::Malformed)
    }

    /// Returns `taken` to the current continuation.
    pub(crate) fn returned(&mut self, taken: Taken<'gc>) -> Step<'gc> {
        match taken {
            Taken::One(value) => self.regs.acc = value,
            Taken::List(list) => self.regs.set_values(self.mc(), list),
        }
        self.resume()
    }

    /// Carries out `then` and every action that follows from it.
    ///
    /// It loops and never calls itself. A script decides how many actions follow one another: an uncaught raise ends every
    /// nested coroutine in turn, so a recursion would overflow the host's stack.
    pub(crate) fn trampoline(&mut self, mut then: Then<'gc>) -> Step<'gc> {
        loop {
            then = match self.step_then(then)? {
                Next::Step(step) => return Ok(step),
                Next::Then(next) => next,
            };
        }
    }

    /// Finishes the step with `next`.
    pub(crate) fn finish_next(&mut self, next: Next<'gc>) -> Step<'gc> {
        match next {
            Next::Step(step) => Ok(step),
            Next::Then(then) => self.trampoline(then),
        }
    }

    /// Carries out `then` alone. No procedure it calls may call [`Outer::trampoline`]: see there.
    fn step_then(&mut self, then: Then<'gc>) -> Result<Next<'gc>, Fault> {
        match then {
            Then::Call(procedure, args) => self.apply(procedure, args),
            Then::Return(value) => {
                self.regs.acc = value;
                self.returning()
            }
            Then::ReturnValues(list) => {
                self.regs.set_values(self.mc(), list);
                self.returning()
            }
            Then::ResumeError(co, raised) => self.resume_error(co, raised).map(Next::Then),
            Then::Close(co, renew) => self.close_coroutine(co, renew).map(Next::Then),
            Then::Raise(obj) => self.raising(obj, None).map(Next::Then),
            Then::Uncaught(obj, unwound) => self.uncaught(obj, unwound),
            Then::Yield(values) => {
                // As for a reply of the inner loop: the machine's first task does not yield this way.
                if Coroutine::task_of(self.mc(), self.task().resumer(self.mc())).is_none() {
                    return Err(Fault::NoCoroutine);
                }
                self.yield_coroutine(Passed::list(values))
            }
            Then::HostYield(values) => self.wait(values).map(Next::Step),
            Then::HostCall(call) => self.host_call(call).map(Next::Step),
            Then::Abandoned => self.abandoned(),
        }
    }

    /// Ends the run for the host call `call`. See [`Machine::answer`].
    ///
    /// Unlike a wait, it is allowed while [`Machine::unwind`] ends tasks. The host answers before anything else runs, so the cleanup
    /// goes on where it stopped, as after a pause.
    fn host_call(&mut self, call: Called) -> Step<'gc> {
        self.called = Some(call);
        Ok(Some(Outcome::HostCall))
    }

    /// Applies `procedure` to `args`. For a closure, establishes a new bottom frame; for a continuation,
    /// unwinds and rewinds intervening winders before resuming with the provided arguments.
    fn apply(&mut self, procedure: Value<'gc>, args: Passed<'gc>) -> Result<Next<'gc>, Fault> {
        if let Some(continuation) = procedure.downcast::<Continuation>(self.mc()) {
            return self.go_to(continuation, args).map(Next::Then);
        }
        if let Some(callee) = procedure.downcast::<KeywordProcedure>(self.mc()) {
            return KeywordCalls(self.mc()).positional(callee, args).map(Next::Then);
        }
        self.start(procedure, args)?;
        Ok(Next::Step(None))
    }

    /// Slices and saves active stack frames below the current call or request into the continuation
    /// chain. For tail calls, the continuation is the caller; for non-tail calls, it is the succeeding
    /// instruction.
    pub(crate) fn keep(&mut self, base: u8, tail: bool) -> Result<(), Fault> {
        let (mc, fp) = (self.mc(), self.regs.fp);
        let frame = self.segments.frame(fp)?;
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        let at = Linkage(mc).link_slot_of(closure)?;
        let (end, link) = if tail {
            (fp, Link::of(frame.get(at)).ok_or(Fault::Malformed)?)
        } else if base > at {
            (fp + usize::from(base), Link::to(self.regs.pc, base))
        } else {
            return Err(Fault::Malformed);
        };
        self.tailed = tail;
        self.segments.reify(end, link)
    }

    /// Parks the running task at the request in register `base` instead of reifying frames via [`Outer::keep`].
    ///
    /// Records the resume frame and `pc` so [`Outer::resume`] continues in place; non-resume paths
    /// call [`Outer::settle`] or [`Coroutine::unpark`] to reify lazily. Tail requests park the caller
    /// frame (falling back to [`Outer::keep`] when [`Coroutine::place`] returns `None`). If more than
    /// [`coroutine::PARKED`] slots lie below the parked frame, they are reified once so GC scans stay
    /// bounded.
    fn park(&mut self, base: u8, tail: bool) -> Result<(), Fault> {
        let (mc, task) = (self.mc(), self.task());
        let caller = if tail {
            Some(Linkage(mc).link_of(self.segments.frame(self.regs.fp)?)?)
        } else {
            None
        };
        let Some((fp, parked)) = Coroutine::place(self.regs.fp, self.regs.pc, base, caller) else { return self.keep(base, tail) };
        if fp - self.segments.stack.base() > coroutine::PARKED {
            let link = Linkage(mc).link_of(self.segments.frame(fp)?)?;
            self.segments.reify(fp, link)?;
            Linkage(mc).set_link(self.segments.frame(fp)?, Link::BOTTOM)?;
        }
        if !Coroutine(task).park(mc, fp, parked) {
            return self.keep(base, tail);
        }
        Ok(())
    }

    /// Reifies the running task's parked frames onto its continuation chain (like [`Outer::keep`]).
    ///
    /// Must be called before pushing a new bottom frame or inspecting the chain (e.g., on raise,
    /// unwind, or fault). No-op for unparked tasks.
    pub(crate) fn settle(&mut self) -> Result<(), Fault> {
        let (mc, task) = (self.mc(), self.task());
        let base = task.park_base(mc);
        if base == 0 {
            return Ok(());
        }
        task.set_park_base(mc, 0);
        let (fp, pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
        // As in `keep`: the request's registers must lie past the frame's link.
        let closure = self.segments.frame(fp)?.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        if base <= u32::from(Linkage(mc).link_slot_of(closure)?) {
            return Err(Fault::Malformed);
        }
        self.segments.reify(fp + base as usize, Link::to(pc, base as u8))
    }

    /// Transfers an overflowing call frame and its caller's linkage onto a new stack segment.
    fn overflow(&mut self, callee: usize, argc: u8, rest: Value<'gc>) -> Result<(), Fault> {
        let base = callee - self.regs.fp;
        let link = Link::to(self.regs.pc, u8::try_from(base).map_err(|_| Fault::Malformed)?);
        let fp = self.segments.overflow(self.regs.fp, callee + 1 + usize::from(argc), base + WINDOW)?;
        self.regs.fp = fp;
        self.enter(fp + base, argc, rest, link)
    }

    /// Returns the accumulator value to the current continuation, popping stack records, prompts, and
    /// native continuation frames. If no continuation frames remain, completes the task (returning to the
    /// resumer for coroutines).
    pub(crate) fn resume(&mut self) -> Step<'gc> {
        let next = self.returning()?;
        self.finish_next(next)
    }

    /// Does the work of [`Outer::resume`] up to the first record on the chain that asks for another action, and returns that
    /// action.
    #[inline]
    fn returning(&mut self) -> Result<Next<'gc>, Fault> {
        let mc = self.mc();
        loop {
            let task = self.task();
            // A parked task resumes in the frame it switched away from. Its frames are above every record on its chain.
            let park = task.park_base(mc);
            if park != 0 {
                task.set_park_base(mc, 0);
                (self.regs.fp, self.regs.pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
                return Ok(Next::Step(None));
            }
            if let Some(native) = task.chain(mc).downcast::<Native>(mc) {
                task.set_chain(mc, native.next(mc));
                task.set_attachments(mc, native.attachments(mc));
                match self.native(native)? {
                    Then::Return(value) => self.regs.acc = value,
                    Then::ReturnValues(list) => self.regs.set_values(mc, list),
                    then => return Ok(Next::Then(then)),
                }
                continue;
            }
            if let Some(Resume { fp, pc }) = self.segments.underflow()? {
                (self.regs.fp, self.regs.pc) = (fp, pc);
                return Ok(Next::Step(None));
            }
            let task = self.task();
            if Delimited(mc).pop(task)? {
                continue;
            }
            let Some(to) = Coroutine::task_of(mc, task.resumer(mc)) else { return Ok(Next::Step(Some(Outcome::Done(self.regs.first(mc))))) };
            self.finish_task(task, coroutine::DEAD, to)?;
        }
    }

    /// Starts a machine's first call: `procedure` with `args`.
    fn begin(&mut self, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault> {
        if args.contains(&Value::VALUES) {
            return Err(Fault::WrongType);
        }
        let passed = if args.len() <= MAX_ARGS {
            self.pass(args)?
        } else {
            Passed::list(Pairs::new(self.mc()).list(args)?)
        };
        self.start(procedure, passed)
    }

    /// Sets up the initial stack frame at the base of the stack and binds `args` to enter closure
    /// `procedure`.
    fn start(&mut self, procedure: Value<'gc>, args: Passed<'gc>) -> Result<(), Fault> {
        let mc = self.mc();
        let held = args.held();
        let argc = u8::try_from(held.map_or(0, Slots::len)).ok().filter(|&count| usize::from(count) <= MAX_ARGS).ok_or(Fault::Malformed)?;
        let fp = if args.placed {
            self.segments.stack.base()
        } else if self.segments.fits(0) {
            let fp = self.segments.stack.base();
            if let Some(slots) = held
                && !self.segments.stack.write(mc, fp + usize::from(ARGS), slots)
            {
                return Err(Fault::Malformed);
            }
            fp
        } else {
            // The slots are cleared when the stack moves to a new segment, so the values are copied out first.
            let saved: Vec<Value<'gc>> = held.map_or(Vec::new(), |slots| (0..slots.len()).map(|i| slots.get(i)).collect());
            let fp = self.segments.bottom(0)?;
            let frame = self.segments.frame(fp)?;
            for (register, value) in (ARGS..).zip(saved) {
                frame.set(register, value);
            }
            fp
        };
        self.segments.frame(fp)?.set(CLOSURE, procedure);
        let link = Link { tail: std::mem::take(&mut self.tailed), ..Link::BOTTOM };
        // The frames above the base are kept already or dropped, as after an abort. If the call fails, the fault must not put
        // them back on the chain, so the frame pointer leaves them first.
        self.regs.fp = fp;
        self.enter(fp, argc, args.rest, link)
    }

    /// Enters a closure in the frame at `fp`, binding `argc` register arguments and subsequent `rest`
    /// list arguments under `link`.
    fn enter(&mut self, fp: usize, argc: u8, rest: Value<'gc>, link: Link) -> Result<(), Fault> {
        let mc = self.mc();
        let frame = self.segments.frame(fp)?;
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::NotProcedure)?;
        // The outer loop independently checks whether a GC step is due, so fuel tracking is omitted here.
        let mut fuel = Fuel { run: 0, rest: 0 };
        let code = closure.code(mc).ok_or(Fault::Malformed)?;
        let bound = match Linkage(mc).clauses_of(code)? {
            None => frame.bind(mc, code.arity(mc), argc, rest, &mut fuel).map(|()| 0),
            Some(clauses) => frame.bind_clause(mc, clauses, argc, rest, &mut fuel),
        };
        let pc = match bound {
            Ok(start) => start as usize,
            Err(fault) => {
                if fault == Fault::Arity {
                    self.refused = Some(Refused::new(mc, frame.get(CLOSURE), argc, rest));
                }
                return Err(fault);
            }
        };
        Linkage(mc).set_link(frame, link)?;
        (self.regs.fp, self.regs.pc) = (fp, pc);
        Ok(())
    }
}
