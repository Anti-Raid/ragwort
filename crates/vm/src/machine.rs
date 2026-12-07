

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Gc, Mutation, Root, Segment, Slots, Stack, Value, WINDOW};
use ragwort_types::pair::{Pair, Pairs};

use crate::requests::Execute;
use crate::passed::{Passed, Taken};
use crate::frame::{self, ARGS, CLOSURE, Link};
use crate::objects::{Bytecode, BytecodeFields, Closure, ClosureFields, Condition, ConditionFields, Continuation, KeywordProcedure, Native, NativeFields, Task, TaskFields};
use crate::run::{self, Exit, HostThen, MAX_ARGS, Refused, Regs, bind};
use crate::segments::{self, Resume, Segments};
use ragwort_vm_core::runner::{MIN_SEGMENT, Outcome, Runner};
use crate::wind::Kind;
use crate::module::Deferred;
use crate::report::{self, Failure, Origin};
use crate::cancel::CancelToken;
use crate::intrinsics::{Groups, OpFns};
use crate::{Fault, Fuel, GuardRange, Request, coroutine, keyword, prompts};

#[cfg(test)]
#[path = "tests/machine.rs"]
mod tests;



/// Tracks the state from which the next execution run should resume if the previous run did not
/// pause normally.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Waiting {
    No,
    /// The task suspended via a yield operation.
    Yield,
    /// The task suspended because a host function deferred completion.
    Host,
    /// The host requested that an exception be raised at the point where the task suspended.
    Raise,
    /// The host asked for a coroutine to be entered. The root task's accumulator holds the coroutine. See [`Entry`].
    Enter(Entry),
    /// The host asked for the tasks of a machine that ran out of fuel to be ended. See [`Machine::unwind`].
    Unwind,
}

/// How the host enters a coroutine. The root task's list of values holds what the entry needs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Entry {
    /// Resumes the coroutine with the values in the list.
    Resume,
    /// Raises the value that is stored in place of the list, at the coroutine's yield.
    Raise,
    /// Closes the coroutine.
    Close,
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
    /// The number of suspended coroutines that keep the stack segment they ran on. See [`Machine::set_idle_coroutines`].
    idle: usize,
    /// Whether the last run returned [`Outcome::Paused`] without resuming the task. That happens when
    /// the machine is waiting for its host and a collection step is due. The next run resumes the
    /// task even if a step is still due.
    held: bool,
    /// Whether the machine runs a coroutine that the host entered. Its root task has no frames then. See [`Machine::resume_coroutine`].
    hosted: bool,
    /// Whether the next coroutine that the host enters can use the root task again. It can after a coroutine yielded to the host or
    /// ended. After anything else, tasks that never ended may still refer to the root task.
    reusable: bool,
    /// The fuel of one run. See [`Machine::set_slice`].
    slice: u64,
    /// The token that cancels the machine, if it has one. See [`Machine::set_cancel_token`].
    cancel: Option<CancelToken>,
    /// The fault that the last run ended with, if [`Machine::unwind`] can still end the tasks that it left running.
    stuck: Option<Fault>,
    /// The fault that stopped the machine, while [`Machine::unwind`] ends its tasks.
    abandoning: Option<Fault>,
    groups: Groups,
    /// The functions of the operations of `groups`, by index. See [`crate::IntrinsicRef::index`].
    intrinsics: Box<[OpFns]>,
}

impl Machine {
    /// Creates a machine with the standard groups. See [`Machine::start`].
    pub fn new<'gc>(mc: &Mutation<'gc>, segment: usize, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<Self, Fault> {
        Self::start(mc, ragwort_intrinsics::STANDARD, segment, procedure, args)
    }

    /// Creates a new machine initialized to call `procedure` with `args`, allocating stack segments of
    /// at least `MIN_SEGMENT` slots (or `segment` if larger). The code it runs can call the operations of `groups`.
    pub fn start<'gc>(mc: &Mutation<'gc>, groups: Groups, segment: usize, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<Self, Fault> {
        let segment = segment.max(MIN_SEGMENT);
        let mut stack = mc.stack(Segment::new(mc, segment)?)?;
        let task = coroutine::root(mc)?;
        let mut regs = Regs { fp: 0, pc: 0, acc: Value::VOID, values: Value::NULL, code: None };
        let intrinsics = groups.calls();
        let calls = Calls { fuel: &mut Fuel { run: 0, rest: 0 }, intrinsics: &intrinsics };
        Outer::new(mc, &mut stack, task, task, &mut regs, Setup { size: segment, idle: coroutine::IDLE, groups, hosted: false, abandoning: None }, calls).begin(procedure, args)?;
        let mut machine = Machine { stack, task: Root::new(mc, task)?, fp: 0, pc: 0, segment, fuel: u64::MAX, finished: false, waiting: Waiting::No, idle: coroutine::IDLE, held: false, hosted: false, reusable: false, slice: SLICE, cancel: None, stuck: None, abandoning: None, groups, intrinsics };
        machine.save(mc, task, &regs);
        Ok(machine)
    }

    /// Creates a machine that runs nothing. It is finished, as a machine is after its procedure has returned. The host gives it work
    /// with [`Machine::resume_coroutine`] or [`Machine::restart`]. See [`Machine::start`] for `groups` and `segment`.
    pub fn empty<'gc>(mc: &Mutation<'gc>, groups: Groups, segment: usize) -> Result<Self, Fault> {
        let segment = segment.max(MIN_SEGMENT);
        let stack = mc.stack(Segment::new(mc, segment)?)?;
        let task = coroutine::root(mc)?;
        coroutine::set_state(mc, task, coroutine::DEAD);
        let intrinsics = groups.calls();
        Ok(Machine { stack, task: Root::new(mc, task)?, fp: 0, pc: 0, segment, fuel: u64::MAX, finished: true, waiting: Waiting::No, idle: coroutine::IDLE, held: false, hosted: false, reusable: false, slice: SLICE, cancel: None, stuck: None, abandoning: None, groups, intrinsics })
    }

    /// Restarts a completed machine with a new procedure call and arguments, reusing the existing stack
    /// above any retained continuation frames to avoid reallocating stack segments across sequential
    /// runs. Preserves remaining fuel. Returns `Err(Fault::NotPending)` if the previous task has not
    /// finished.
    pub fn restart<'gc>(&mut self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault> {
        if !self.finished {
            return Err(Fault::NotPending);
        }
        let task = coroutine::root(mc)?;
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

    /// Resumes the suspended coroutine `co` with the values `args`, as `co/resume` does, from the host. The machine must be finished:
    /// it is new and empty ([`Machine::empty`]), its procedure has ended, or the last coroutine that the host entered has handed
    /// control back. Otherwise the call fails with [`Fault::NotPending`], as it does for a coroutine that is not suspended.
    ///
    /// The coroutine runs until it hands control back to the host:
    /// - [`Outcome::Yielded`] holds the list of the values that it yielded, with `co/yield` or with a host function's
    ///   [`Reply::Yield`](crate::Reply::Yield). It is suspended, and the machine is finished.
    /// - [`Outcome::Done`] holds the first value that it returned. [`Machine::returned`] gives all of them.
    /// - [`Outcome::Raised`] holds a value that it raised and did not catch.
    ///
    /// A coroutine that the coroutine itself resumes runs inside the same call. Its yields go to its resumer, not to the host.
    ///
    /// [`Outcome::Paused`] and [`Outcome::Deferred`] are as for any run: [`Machine::run`] and [`Machine::reply`] go on. A call that is
    /// made while a collection step is due returns [`Outcome::Paused`] without entering the coroutine, and the next
    /// [`Machine::run`] enters it. Fuel is the machine's: set it before the call to limit the coroutine.
    pub fn resume_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, args: &[Value<'gc>]) -> Result<Outcome<'gc>, Fault> {
        if args.contains(&Value::VALUES) {
            return Err(Fault::WrongType);
        }
        self.pending(mc, co, Entry::Resume)?;
        let list = Pairs::new(mc).list(args)?;
        self.enter(mc, co, list, Entry::Resume)
    }

    /// Raises `raised` in the suspended coroutine `co` at the point where it yielded, as `co/resume-error` does, from the host. A
    /// guard in the coroutine can catch the value, and the coroutine then goes on. See [`Machine::resume_coroutine`] for the
    /// machine's state and the outcomes.
    pub fn raise_in_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, raised: Value<'gc>) -> Result<Outcome<'gc>, Fault> {
        self.pending(mc, co, Entry::Raise)?;
        self.enter(mc, co, raised, Entry::Raise)
    }

    /// Closes the coroutine `co`, as `co/close` does, from the host. A suspended coroutine runs its `dynamic-wind` exits and is dead
    /// afterwards. A coroutine that has ended stays as it is. The outcome is [`Outcome::Done`] with void, or [`Outcome::Raised`] with
    /// a value that an exit raised. See [`Machine::resume_coroutine`] for the machine's state.
    pub fn close_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>) -> Result<Outcome<'gc>, Fault> {
        self.pending(mc, co, Entry::Close)?;
        self.enter(mc, co, Value::NULL, Entry::Close)
    }

    /// Checks that the host can enter `co` now. See [`Machine::resume_coroutine`].
    fn pending<'gc>(&self, mc: &Mutation<'gc>, co: Value<'gc>, entry: Entry) -> Result<(), Fault> {
        if !self.finished {
            return Err(Fault::NotPending);
        }
        let state = coroutine::state(mc, coroutine::of(mc, co).ok_or(Fault::WrongType)?);
        let allowed = if entry == Entry::Close {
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
            let root = coroutine::root(mc)?;
            root.set_idle(mc, last.idle(mc));
            self.task = Root::new(mc, root)?;
            root
        };
        coroutine::set_state(mc, root, coroutine::RUNNING);
        // The root task keeps the coroutine and the values where the collector sees them. The entry may wait for a collection step.
        root.set_acc(mc, co);
        root.set_values(mc, with);
        (self.fp, self.pc) = (0, 0);
        (self.finished, self.waiting, self.held) = (false, Waiting::Enter(entry), false);
        (self.hosted, self.reusable, self.stuck) = (true, false, None);
        self.run(mc)
    }

    /// Ends the tasks that a run left running when it failed with [`Fault::OutOfFuel`] or [`Fault::Cancelled`], with `fuel` units
    /// of fuel for their cleanup. Call it before the machine gets other work: [`Machine::restart`] and [`Machine::resume_coroutine`] leave those
    /// tasks as they are for good, and nothing can end them afterwards. Fails with [`Fault::NotPending`] if the last run did not
    /// end that way.
    ///
    /// The tasks are the one that ran when the fuel ended and the ones that wait for it: each resumed the next. Each is ended in
    /// turn, the innermost first:
    /// - No more of its code runs, and none of its guards catches anything.
    /// - Its `dynamic-wind` exits run, innermost first. An exit that raises stops, and the others still run.
    /// - A coroutine is failed afterwards.
    ///
    /// The run ends with [`Outcome::Raised`] and a condition of the fault, when every task has ended. [`Outcome::Paused`] is as for
    /// any run: [`Machine::run`] goes on. A run that fails with [`Fault::OutOfFuel`] again has spent `fuel` before the exits were
    /// done. Another call goes on with the exits that have not started, or the host gives the arena up.
    ///
    /// An exit is code of the program. It can leave the unwinding, for example through a continuation, and then the run ends in
    /// another way. The fuel still limits it.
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
        Setup { size: self.segment, idle: self.idle, groups: self.groups, hosted: self.hosted, abandoning: self.abandoning }
    }

    /// Sets the number of suspended coroutines that keep the stack segment they ran on. The default is 4.
    ///
    /// Resuming such a coroutine copies nothing. Any other suspended coroutine has its frames copied into a segment of their exact size,
    /// and back when it is resumed. So a program whose coroutines take turns runs fastest when they all fit. Each one costs about 1 KB
    /// more memory than a copied one. Coroutines that no longer fit are copied out now, oldest first.
    ///
    /// Any number is allowed. The list of idle coroutines grows as coroutines go idle, so a large number costs nothing until it is used.
    pub fn set_idle_coroutines<'gc>(&mut self, mc: &Mutation<'gc>, count: usize) -> Result<(), Fault> {
        self.idle = count;
        coroutine::resize_idle(mc, self.task.get(mc).expect("a machine runs in its own arena"), count)
    }

    /// Sets the total execution fuel available to the task. Each call, jump, and intrinsic execution
    /// unit consumes one unit of fuel; exhausting fuel terminates the task with [`Fault::OutOfFuel`].
    pub fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
    }

    pub fn fuel(&self) -> u64 {
        self.fuel
    }

    /// Sets the length of a slice: the fuel that one run spends at most. A run that has spent a slice returns
    /// [`Outcome::Paused`], and the next run goes on. The default is [`SLICE`].
    ///
    /// A slice bounds the time that a run takes, so a host can stop a machine or give others a turn between two runs. A long
    /// operation that spends much fuel at once, such as a search in a long text, ends the slice that it runs in.
    pub fn set_slice(&mut self, units: u64) {
        self.slice = units.max(1);
    }

    /// Gives the machine the token that cancels it. A run that starts while the token's flag is set fails with
    /// [`Fault::Cancelled`], and the machine is finished. Nothing more of the program runs, also none of its `dynamic-wind`
    /// exits. [`Machine::unwind`] runs them, as after [`Fault::OutOfFuel`].
    ///
    /// The flag stays set until [`CancelToken::reset`]. Until then, every run of the machine fails the same way, except the runs of
    /// [`Machine::unwind`].
    pub fn set_cancel_token(&mut self, token: CancelToken) {
        self.cancel = Some(token);
    }

    /// Ends the machine for a cancel. It keeps its tasks as the last run left them, for [`Machine::unwind`].
    fn cancelled<'gc>(&mut self, mc: &Mutation<'gc>) -> Fault {
        (self.finished, self.waiting, self.held) = (true, Waiting::No, false);
        (self.reusable, self.stuck) = (false, Some(Fault::Cancelled));
        coroutine::set_state(mc, self.task.get(mc).expect("a machine runs in its own arena"), coroutine::FAILED);
        Fault::Cancelled
    }

    /// Executes the task until it finishes, yields, exhausts its fuel, or pauses because a GC collection
    /// step is due ([`Mutation::step_due`]). The run first pays fuel for the collector work done since the last run of any machine
    /// in the arena ([`Mutation::take_collector_work`]): one unit for each 1,024 bytes of it. If previously paused on a yield or a deferred host call, it
    /// automatically resumes (with an empty value list or void, respectively). Returns
    /// `Err(Fault::Finished)` if called on an already completed machine.
    ///
    /// A machine that is waiting on a yield or a deferred host call does not resume while a
    /// collection step is due. The run returns [`Outcome::Paused`] immediately, and so do
    /// [`Machine::resume`], [`Machine::reply`] and [`Machine::raise`]. The value the host passed is
    /// kept, and the next run delivers it. So a host that answers a machine repeatedly within one
    /// step still lets the collector run, provided it ends the step when it sees [`Outcome::Paused`].
    /// The run after such a pause always resumes the task, so a machine is never paused this way
    /// twice in a row.
    pub fn run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Outcome<'gc>, Fault> {
        if self.finished {
            return Err(Fault::Finished);
        }
        // The cleanup of a machine that was cancelled runs although the flag is still set.
        if self.abandoning.is_none() && self.cancel.as_ref().is_some_and(CancelToken::is_cancelled) {
            return Err(self.cancelled(mc));
        }
        if self.waiting != Waiting::No {
            let held = std::mem::replace(&mut self.held, false);
            if !held && mc.step_due() {
                self.held = true;
                return Ok(Outcome::Paused);
            }
        }
        let mut task = coroutine::current(mc, self.task.get(mc).expect("a machine runs in its own arena"));
        let mut regs = Regs { fp: self.fp, pc: self.pc, acc: task.acc(mc), values: task.values(mc), code: None };
        // The run ends when it has spent a slice. The inner loop pauses when `run` is spent.
        let slice = self.slice.min(self.fuel);
        let mut fuel = Fuel { run: slice, rest: self.fuel - slice };
        // The collections since the last run did work for the task. It pays for that work as it pays for copying text.
        let collected = mc.take_collector_work(crate::equal::PER_FUEL as usize) as u64;
        let outcome = match fuel.spend(collected) {
            Err(fault) => {
                fuel = Fuel { run: 0, rest: 0 };
                Err(fault)
            }
            Ok(()) => match self.drive(mc, &mut task, &mut regs, &mut fuel) {
                Ok(Outcome::Paused) if fuel.left() == 0 => Err(Fault::OutOfFuel),
                outcome => outcome,
            },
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
        self.waiting = match outcome {
            Ok(Outcome::Yielded(_)) if !self.hosted => Waiting::Yield,
            Ok(Outcome::Deferred(_)) => Waiting::Host,
            _ => Waiting::No,
        };
        if ended {
            let state = if matches!(outcome, Ok(Outcome::Done(_))) {
                coroutine::DEAD
            } else {
                coroutine::FAILED
            };
            coroutine::set_state(mc, self.task.get(mc).expect("a machine runs in its own arena"), state);
        }
        self.save(mc, task, &regs);
        // The root task of a coroutine that the host entered has no frames. Nothing on its stack is live once the coroutine handed control back.
        if self.reusable {
            self.stack.set_top(self.stack.base());
        }
        outcome
    }

    /// Resumes a machine that suspended via `co/yield`, passing `args` as the return value of the yield
    /// expression. Returns `Err(Fault::NotPending)` if the machine is not waiting on a yield.
    ///
    /// Returns [`Outcome::Paused`] without resuming if a collection step is due. The values are kept:
    /// call [`Machine::run`] in the next step. See [`Machine::run`].
    pub fn resume<'gc>(&mut self, mc: &Mutation<'gc>, args: &[Value<'gc>]) -> Result<Outcome<'gc>, Fault> {
        if args.contains(&Value::VALUES) {
            return Err(Fault::WrongType);
        }
        let (acc, values) = match *args {
            [value] => (value, Value::NULL),
            _ => (Value::VALUES, Pairs::new(mc).list(args)?),
        };
        self.answer(mc, Waiting::Yield, acc)?;
        coroutine::current(mc, self.task.get(mc).expect("a machine runs in its own arena")).set_values(mc, values);
        self.run(mc)
    }

    /// Resumes a machine that suspended on a deferred host function call, supplying `answer` as the host
    /// function's return value. Returns `Err(Fault::NotPending)` if the machine is not waiting on a
    /// deferred host call.
    ///
    /// Returns [`Outcome::Paused`] without resuming if a collection step is due. The answer is kept:
    /// call [`Machine::run`] in the next step. See [`Machine::run`].
    pub fn reply<'gc>(&mut self, mc: &Mutation<'gc>, answer: Value<'gc>) -> Result<Outcome<'gc>, Fault> {
        if answer == Value::VALUES {
            return Err(Fault::WrongType);
        }
        self.answer(mc, Waiting::Host, answer)?;
        self.run(mc)
    }

    /// Resumes a machine waiting on a deferred host function call by raising `raised` as an exception at
    /// the point of suspension.
    ///
    /// Returns [`Outcome::Paused`] without resuming if a collection step is due. The value is kept:
    /// call [`Machine::run`] in the next step. See [`Machine::run`].
    pub fn raise<'gc>(&mut self, mc: &Mutation<'gc>, raised: Value<'gc>) -> Result<Outcome<'gc>, Fault> {
        // A raise that was postponed for the collector is still pending, and the host may request it again.
        let on = if self.waiting == Waiting::Raise {
            Waiting::Raise
        } else {
            Waiting::Host
        };
        self.answer(mc, on, raised)?;
        self.waiting = Waiting::Raise;
        self.run(mc)
    }

    /// Delivers `value` to the suspended task if it is currently waiting on `on`, preparing it to resume
    /// on the next run.
    fn answer<'gc>(&mut self, mc: &Mutation<'gc>, on: Waiting, value: Value<'gc>) -> Result<(), Fault> {
        if self.waiting != on {
            let fault = if self.finished {
                Fault::Finished
            } else {
                Fault::NotPending
            };
            return Err(fault);
        }
        coroutine::current(mc, self.task.get(mc).expect("a machine runs in its own arena")).set_acc(mc, value);
        Ok(())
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
    fn drive<'gc>(&mut self, mc: &Mutation<'gc>, task: &mut Gc<'gc, Task>, regs: &mut Regs<'gc>, fuel: &mut Fuel) -> Result<Outcome<'gc>, Fault> {
        let root = self.task.get(mc).expect("a machine runs in its own arena");
        let setup = self.setup();
        let waiting = std::mem::replace(&mut self.waiting, Waiting::No);
        if waiting != Waiting::No {
            let mut outer = Outer::new(mc, &mut self.stack, root, *task, regs, setup, Calls { fuel, intrinsics: &self.intrinsics });
            let step = match waiting {
                // The value is raised on top of the task's frames, so a task that parked for a deferred call saves them first.
                Waiting::Raise => outer.settle().and_then(|()| outer.raise(outer.regs.acc)),
                Waiting::Enter(entry) => outer.enter_for_host(entry),
                Waiting::Unwind => outer.abandon(),
                _ => outer.resume(),
            };
            // A fault here is raised in the task, as a fault of an exit is. A record on the task's chain can fail when the answer returns to it.
            let step = outer.raised(step, Blame::Nothing);
            *task = outer.task();
            if let Some(outcome) = step? {
                return Ok(outcome);
            }
        }
        let mut deferred = None;
        let mut recent = run::Recent::new(root, self.idle);
        loop {
            let exit = run::exec(mc, run::Borrowed { stack: &self.stack, intrinsics: &self.intrinsics }, task, regs, fuel, &mut deferred, &mut recent);
            let mut outer = Outer::new(mc, &mut self.stack, root, *task, regs, setup, Calls { fuel, intrinsics: &self.intrinsics });
            let step = outer.exit(exit, &mut deferred);
            *task = outer.task();
            if let Some(outcome) = step? {
                return Ok(outcome);
            }
            if mc.step_due() {
                return Ok(Outcome::Paused);
            }
        }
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

/// The next execution action to perform in the outer loop after a request has processed its
/// continuation modifications.
pub(crate) enum Then<'gc> {
    /// Calls the specified procedure with arguments, returning to the current continuation.
    Call(Value<'gc>, Passed<'gc>),
    /// Returns the given value to the current continuation.
    Return(Value<'gc>),
    /// Returns the values in the given proper list to the current continuation.
    ReturnValues(Value<'gc>),
    /// Returns the current contents of the accumulator to the current continuation.
    Forward,
    /// Resumes the specified coroutine by raising the given value inside it.
    ResumeError(Value<'gc>, Value<'gc>),
    /// Closes the specified coroutine. Then, unless the second value is `#f`, makes it pending again with that procedure as its body.
    Close(Value<'gc>, Value<'gc>),
    /// Raises an exception value.
    Raise(Value<'gc>),
    /// Yields the values in the given proper list from the running coroutine to its resumer. The continuation is on the chain.
    Yield(Value<'gc>),
    /// Leaves the machine until the host answers, as a deferred call does. The continuation is on the chain.
    Defer(Deferred),
    /// The `after` winders of an abandoned task have run. See [`Outer::abandoned`].
    Abandoned,
    /// An uncaught exception value, indicating whether all `dynamic-wind` `after` thunks have already
    /// run.
    Uncaught(Value<'gc>, bool),
}

/// The [`Runner`] of a machine with the groups `groups`. It keeps one machine and reuses it for each call.
pub struct Runs {
    machine: Option<Machine>,
    groups: Groups,
    segment: usize,
    /// The fuel that a new machine starts with.
    fuel: u64,
}

impl Runs {
    /// Returns a runner whose machine runs code that calls `groups`. It has stack segments of at least `segment` slots and starts
    /// with `fuel` units of fuel.
    pub fn new(groups: Groups, segment: usize, fuel: u64) -> Self {
        Runs { machine: None, groups, segment, fuel }
    }

    /// Works like [`Runs::new`], and hides the runner behind [`Runner`].
    pub fn boxed(groups: Groups, segment: usize, fuel: u64) -> Box<dyn Runner> {
        Box::new(Runs::new(groups, segment, fuel))
    }
}

impl Runner for Runs {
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
}

/// What the outer loop needs to know about its machine.
#[derive(Clone, Copy)]
struct Setup {
    /// The size of a new stack segment.
    size: usize,
    /// The number of suspended coroutines that keep their stack segment. See [`Machine::set_idle_coroutines`].
    idle: usize,
    groups: Groups,
    /// Whether the root task has no frames, because the host entered a coroutine. See [`Machine::resume_coroutine`].
    hosted: bool,
    /// The fault that stopped the machine, while [`Machine::unwind`] ends its tasks.
    abandoning: Option<Fault>,
}

/// What the outer loop needs to run a reply operation. See [`Outer::go_on`].
struct Calls<'a> {
    fuel: &'a mut Fuel,
    /// The functions of the operations of the machine's intrinsic groups, by index.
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
    /// The fault that stopped the machine, while [`Machine::unwind`] ends its tasks.
    pub(crate) abandoning: Option<Fault>,
    /// The fuel of the run.
    pub(crate) fuel: &'a mut Fuel,
    /// The functions of the operations of the machine's intrinsic groups, by index.
    pub(crate) intrinsics: &'a [OpFns],
}

impl<'a, 'gc> Outer<'a, 'gc> {
    fn new(mc: &'a Mutation<'gc>, stack: &'a mut Stack, root: Gc<'gc, Task>, task: Gc<'gc, Task>, regs: &'a mut Regs<'gc>, setup: Setup, calls: Calls<'a>) -> Self {
        let Setup { size, idle, groups, hosted, abandoning } = setup;
        let Calls { fuel, intrinsics } = calls;
        Outer { segments: Segments { mc, stack, task, size }, regs, root, idle, refused: None, replying: None, tailed: false, groups, hosted, abandoning, fuel, intrinsics }
    }

    /// Enters the coroutine that the host asked for, from the root task. The accumulator holds the coroutine, and the list of values
    /// holds what `entry` needs. A fault is raised in the task that runs when it happens, as a fault of an exit is.
    fn enter_for_host(&mut self, entry: Entry) -> Step<'gc> {
        let (co, with) = (self.regs.acc, self.regs.values);
        (self.regs.acc, self.regs.values) = (Value::VOID, Value::NULL);
        let step = match entry {
            Entry::Resume => self.resume_coroutine(co, Passed::list(with)),
            Entry::Raise => self.resume_error(co, with),
            Entry::Close => self.close_coroutine(co, Value::FALSE),
        };
        self.raised(step, Blame::Nothing)
    }

    pub(crate) fn mc(&self) -> &'a Mutation<'gc> {
        self.segments.mc
    }

    pub(crate) fn task(&self) -> Gc<'gc, Task> {
        self.segments.task
    }

    /// Processes the exit condition that paused the inner loop. Non-fatal faults are raised as
    /// `Condition` objects, including faults that occur while invoking exception handlers.
    fn exit(&mut self, exit: Exit<'gc>, deferred: &mut Option<Deferred>) -> Step<'gc> {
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
            Exit::Host { base, tail, then } => {
                // Take the deferred value beforehand so it is properly dropped if `keep` or `park` fails.
                let deferred = deferred.take();
                // A deferred call parks its task, so its frames stay on the stack until the host answers. A raise needs them on the chain.
                match then {
                    HostThen::Defer => self.park(base, tail, false).and_then(|()| self.host_then(then, deferred)),
                    HostThen::Raise(_) => self.keep(base, tail).and_then(|()| self.host_then(then, deferred)),
                    HostThen::Call { index, then } => self.call_then(base, tail, index, then),
                }
            }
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
                report::origin(mc, frame, code, self.regs.pc, received, fault, self.groups)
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
        let raised = Value::object(mc, Condition::new(mc, mc.frozen(failure)?, Value::VOID, origin.irritants, Value::FALSE)?);
        // A request can park its task and then fail. The condition is raised on top of the task's frames, so they are saved first.
        self.settle()?;
        let task = self.task();
        // A fault at an instruction that a guard of the frame's own code covers goes on at the guard's handler, in the same frame.
        // Nothing unwinds.
        if instruction
            && !coroutine::is_parked(mc, task)
            && let Some(range) = self.guarded_here()?
        {
            if range.traced {
                self.record(raised, first)?;
            }
            self.regs.acc = raised;
            self.regs.pc = range.handler as usize;
            return Ok(None);
        }
        if coroutine::is_parked(mc, task) {
            // A `co/try-resume` that failed stays parked, and its guard catches the condition. The call trace reads the parked frames through the task's `segment` and `base` fields, as it does for a suspended task.
            task.set_segment(mc, Some(self.segments.stack.segment(mc)));
            task.set_base(mc, u32::try_from(self.segments.stack.base()).map_err(|_| Fault::Malformed)?);
        } else if self.regs.fp > self.segments.stack.base()
            && let Ok(frame) = self.segments.frame(self.regs.fp)
            && let Ok(link) = frame::link_of(mc, frame)
        {
            let _ = self.segments.reify(self.regs.fp, link);
        }
        let then = self.raising(raised, first)?;
        self.then(then)
    }

    /// Returns the guard of the running frame's code that covers the instruction before `pc`, if the frame is still on the stack. The
    /// `dynamic-wind` state must be the one the guard saved. It is, unless the frame itself changed it.
    fn guarded_here(&self) -> Result<Option<GuardRange>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        if self.regs.fp < self.segments.stack.base() {
            return Ok(None);
        }
        let Ok(frame) = self.segments.frame(self.regs.fp) else { return Ok(None) };
        if frame.get(CLOSURE).downcast::<Closure>(mc).is_none() {
            return Ok(None);
        }
        let Some(range) = segments::covering(mc, frame.get(CLOSURE), self.regs.pc)? else { return Ok(None) };
        if let Some(place) = range.winders
            && segments::saved(mc, place, frame.get(segments::register(place)?))? != task.winders(mc)
        {
            return Ok(None);
        }
        Ok(Some(range))
    }

    /// Records the call trace in `obj` if it is a condition that has not been raised before. `first` is the function that raised a fault, as [`report::capture`] takes it.
    pub(crate) fn record(&mut self, obj: Value<'gc>, first: Option<(Gc<'gc, Bytecode>, usize)>) -> Result<(), Fault> {
        let mc = self.mc();
        let Some(condition) = obj.downcast::<Condition>(mc).filter(|condition| condition.trace(mc) == Value::FALSE) else { return Ok(()) };
        condition.set_trace(mc, report::capture(mc, self.task(), first)?);
        Ok(())
    }

    /// Raises `obj`.
    fn raise(&mut self, obj: Value<'gc>) -> Step<'gc> {
        let then = self.raising(obj, None)?;
        self.then(then)
    }

    /// Handles an uncaught exception: runs any remaining `dynamic-wind` `after` thunks (unless already
    /// unwound), then fails the coroutine and propagates the exception to its resumer, or terminates the
    /// root task with [`Outcome::Raised`].
    fn uncaught(&mut self, obj: Value<'gc>, unwound: bool) -> Step<'gc> {
        let mc = self.mc();
        let task = self.task();
        if !unwound {
            let then = self.unwind_all(obj)?;
            return self.then(then);
        }
        // An `after` thunk of an abandoned task raised, and the rest of its winders have run. The value is dropped.
        if coroutine::is_abandoned(mc, task) {
            return self.abandoned();
        }
        let Some(to) = coroutine::of(mc, task.resumer(mc)) else { return Ok(Some(Outcome::Raised(obj))) };
        // A coroutine that fails while a reset is closing it is still reset. The value is still raised in the task that requested the reset.
        let renew = if coroutine::state(mc, task) == coroutine::CLOSING {
            task.body(mc)
        } else {
            Value::FALSE
        };
        self.end(task, coroutine::FAILED, to)?;
        if renew != Value::FALSE {
            coroutine::reset(mc, task, renew);
        }
        // The value is raised on top of the resumer's frames, so they are saved first.
        self.settle()?;
        self.raise(obj)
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
        if matches!(request, Request::Resume | Request::TryResume | Request::Yield) {
            self.park(base, tail, request == Request::TryResume)?;
            if request == Request::Yield {
                return self.yield_coroutine(args);
            }
            if request == Request::TryResume {
                self.try_guard()?;
            }
            return self.resume_coroutine(args.get(mc, 0)?, args.skip(mc, 1)?);
        } else if request != Request::Abort {
            // An abort saves the caller's frames itself, and only when it has to.
            self.keep(base, tail)?;
        }
        let then = request.run(self, args, base, tail, spread)?;
        self.then(then)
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
        self.then(Then::Call(slots.get(0), args))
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

    pub(crate) fn then(&mut self, then: Then<'gc>) -> Step<'gc> {
        match then {
            Then::Call(procedure, args) => self.apply(procedure, args),
            Then::Return(value) => {
                self.regs.acc = value;
                self.resume()
            }
            Then::ReturnValues(list) => {
                self.regs.set_values(self.mc(), list);
                self.resume()
            }
            Then::Forward => self.resume(),
            Then::ResumeError(co, raised) => self.resume_error(co, raised),
            Then::Close(co, renew) => self.close_coroutine(co, renew),
            Then::Raise(obj) => self.raise(obj),
            Then::Uncaught(obj, unwound) => self.uncaught(obj, unwound),
            Then::Yield(values) => {
                // As for a reply of the inner loop: the machine's first task does not yield this way.
                if coroutine::of(self.mc(), self.task().resumer(self.mc())).is_none() {
                    return Err(Fault::NoCoroutine);
                }
                self.yield_coroutine(Passed::list(values))
            }
            Then::Defer(deferred) => {
                self.regs.acc = Value::VOID;
                Ok(Some(Outcome::Deferred(deferred)))
            }
            Then::Abandoned => self.abandoned(),
        }
    }

    /// Applies `procedure` to `args`. For a closure, establishes a new bottom frame; for a continuation,
    /// unwinds and rewinds intervening winders before resuming with the provided arguments.
    fn apply(&mut self, procedure: Value<'gc>, args: Passed<'gc>) -> Step<'gc> {
        if let Some(continuation) = procedure.downcast::<Continuation>(self.mc()) {
            let then = self.go_to(continuation, args)?;
            return self.then(then);
        }
        if let Some(callee) = procedure.downcast::<KeywordProcedure>(self.mc()) {
            let then = keyword::positional(self.mc(), callee, args)?;
            return self.then(then);
        }
        self.start(procedure, args)?;
        Ok(None)
    }

    /// Handles a host function exit action (raising an exception or deferring completion) within the
    /// current continuation.
    fn host_then(&mut self, then: HostThen<'gc>, deferred: Option<Deferred>) -> Step<'gc> {
        match then {
            HostThen::Raise(raised) => self.raise(raised),
            HostThen::Defer => {
                self.regs.acc = Value::VOID;
                Ok(Some(Outcome::Deferred(deferred.ok_or(Fault::Malformed)?)))
            }
            // The exit handles this reply itself. See `Outer::call_then`.
            HostThen::Call { .. } => Err(Fault::Malformed),
        }
    }

    /// Slices and saves active stack frames below the current call or request into the continuation
    /// chain. For tail calls, the continuation is the caller; for non-tail calls, it is the succeeding
    /// instruction.
    pub(crate) fn keep(&mut self, base: u8, tail: bool) -> Result<(), Fault> {
        let (mc, fp) = (self.mc(), self.regs.fp);
        let frame = self.segments.frame(fp)?;
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        let at = frame::link_slot_of(mc, closure)?;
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

    /// Prepares the running task to switch away at the request in register `base`, without saving its
    /// frames to its chain as [`Outer::keep`] does.
    ///
    /// The task records the frame and the instruction where it resumes. When values are returned to
    /// it, [`Outer::resume`] continues there directly. Anything else that happens to the task first
    /// calls [`Outer::settle`] or [`coroutine::unpark`], which save the frames to the chain.
    ///
    /// - A request in tail position (`tail`) parks the frame's caller. Some frames cannot be parked
    ///   that way, and [`Outer::keep`] saves them instead. See [`coroutine::place`].
    /// - `tried` is set for `co/try-resume`, which pushes a guard record after this call. See
    ///   [`coroutine::TRIED`].
    ///
    /// The frames on the stack stay live while the task is suspended, and each switch hands them over
    /// to the collector. So if more than [`coroutine::PARKED`] slots lie below the parked frame, those
    /// slots are saved to the chain here, once, and the parked frame becomes the bottom frame.
    fn park(&mut self, base: u8, tail: bool, tried: bool) -> Result<(), Fault> {
        let (mc, task) = (self.mc(), self.task());
        let caller = if tail {
            Some(frame::link_of(mc, self.segments.frame(self.regs.fp)?)?)
        } else {
            None
        };
        let Some((fp, parked)) = coroutine::place(self.regs.fp, self.regs.pc, base, caller) else { return self.keep(base, tail) };
        if fp - self.segments.stack.base() > coroutine::PARKED {
            let link = frame::link_of(mc, self.segments.frame(fp)?)?;
            self.segments.reify(fp, link)?;
            frame::set_link(mc, self.segments.frame(fp)?, Link::BOTTOM)?;
        }
        if !coroutine::park(mc, task, fp, parked, tried) {
            return self.keep(base, tail);
        }
        Ok(())
    }

    /// Returns whether the record at the head of `task`'s chain is the guard of a `co/try-resume`.
    fn tried_guard(&self, task: Gc<'gc, Task>) -> bool {
        let mc = self.mc();
        task.chain(mc).downcast::<Native>(mc).is_some_and(|native| native.kind(mc) == Kind::Guarded as u32 && native.b(mc) == Value::TRUE)
    }

    /// Saves the parked frames of the running task to its chain, as [`Outer::keep`] would have done
    /// when the task switched away. Does nothing for a task that is not parked.
    ///
    /// Call this while the task may still be parked, before any operation that starts a frame at the
    /// base of the stack or reads the task's chain. Such operations are a raise into the task, its
    /// unwinding, and a fault.
    ///
    /// A task parked by `co/try-resume` stays parked. Its guard record is already on the chain, above
    /// the position where the frames would go. That guard catches every value raised into the task,
    /// so no frame starts on top of the parked frames.
    pub(crate) fn settle(&mut self) -> Result<(), Fault> {
        let (mc, task) = (self.mc(), self.task());
        let base = task.park_base(mc);
        if base == 0 || base & coroutine::TRIED != 0 {
            return Ok(());
        }
        task.set_park_base(mc, 0);
        let (fp, pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
        // As in `keep`: the request's registers must lie past the frame's link.
        let closure = self.segments.frame(fp)?.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        if base <= u32::from(frame::link_slot_of(mc, closure)?) {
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
        let mc = self.mc();
        loop {
            let task = self.task();
            // A parked task resumes in the frame it switched away from. Its frames are above every record on its chain, except the guard record of a `co/try-resume`. That record is handled first.
            let park = task.park_base(mc);
            if park != 0 && (park & coroutine::TRIED == 0 || !self.tried_guard(task)) {
                task.set_park_base(mc, 0);
                (self.regs.fp, self.regs.pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
                return Ok(None);
            }
            if let Some(native) = task.chain(mc).downcast::<Native>(mc) {
                task.set_chain(mc, native.next(mc));
                task.set_attachments(mc, native.attachments(mc));
                match self.native(native)? {
                    Then::Return(value) => self.regs.acc = value,
                    Then::ReturnValues(list) => self.regs.set_values(mc, list),
                    Then::Forward => {}
                    then => return self.then(then),
                }
                continue;
            }
            if let Some(Resume { fp, pc }) = self.segments.underflow()? {
                (self.regs.fp, self.regs.pc) = (fp, pc);
                return Ok(None);
            }
            let task = self.task();
            if prompts::pop(mc, task)? {
                continue;
            }
            let Some(to) = coroutine::of(mc, task.resumer(mc)) else { return Ok(Some(Outcome::Done(self.regs.first(mc)))) };
            self.end(task, coroutine::DEAD, to)?;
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
        let bound = match frame::clauses_of(mc, code)? {
            None => bind(mc, frame, code.arity(mc), argc, rest, &mut fuel).map(|()| 0),
            Some(clauses) => run::bind_clause(mc, frame, clauses, argc, rest, &mut fuel),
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
        frame::set_link(mc, frame, link)?;
        (self.regs.fp, self.regs.pc) = (fp, pc);
        Ok(())
    }
}

/// Constructs a Scheme `Condition` object representing `fault`, with the specified message and
/// irritants.
pub(crate) fn condition<'gc>(mc: &Mutation<'gc>, fault: Fault, message: Value<'gc>, irritants: Value<'gc>) -> Result<Value<'gc>, Fault> {
    Ok(Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault, operation: None })?, message, irritants, Value::FALSE)?))
}
