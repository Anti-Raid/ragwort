//! The outer loop: handles the exits of the inner loop (calls of other procedures, requests, host calls, faults and
//! segment changes) between runs of [`run`](crate::run).

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Gc, Mutation, Slots, Stack, Value, WINDOW};
use ragwort_types::pair::{Pair, Pairs};

use crate::requests::Execute;
use crate::passed::{Passed, Taken};
use crate::frame::{ARGS, CLOSURE, Link, Linkage, MAX_ARGS};
use crate::objects::{Bytecode, BytecodeFields, Closure, ClosureFields, Condition, ConditionFields, Continuation, KeywordProcedure, Native, NativeFields, Task, TaskFields};
use crate::run::{Bind, Exit, HostThen, Refused, Regs};
use crate::segments::{Chains, Resume, Segments};
use ragwort_vm_core::runner::Outcome;
use crate::report::{self, Failure, Origin, Reports};
use crate::intrinsics::{Groups, OpFns};
use crate::{Fault, Fuel, GuardRange, Request, coroutine};
use crate::keyword::KeywordCalls;
use crate::coroutine::Coroutine;
use crate::prompts::Delimited;
use crate::machine::{Called, Entry};

/// The source the outer loop blames for a fault. It determines the operation and irritants that the raised condition reports.
pub(crate) enum Blame<'gc> {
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

/// Machine configuration copied into [`Outer`].
#[derive(Clone, Copy)]
pub(crate) struct Setup {
    /// Size of newly allocated stack segments.
    pub(crate) size: usize,
    /// Max idle coroutines retaining segments. See [`Machine::set_idle_coroutines`].
    pub(crate) idle: usize,
    pub(crate) groups: Groups,
    /// `true` when running a host-entered coroutine. See [`Machine::resume_coroutine`].
    pub(crate) hosted: bool,
    /// Fault being reported by [`Machine::unwind`].
    pub(crate) abandoning: Option<Fault>,
    /// See [`Machine::set_charge_cleanup`].
    pub(crate) charge_cleanup: bool,
}

/// Fuel and intrinsic dispatch table needed by reply operations (see [`Outer::go_on`]).
pub(crate) struct Calls<'a> {
    pub(crate) fuel: &'a mut Fuel,
    pub(crate) intrinsics: &'a [OpFns],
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
    pub(crate) fn new(mc: &'a Mutation<'gc>, stack: &'a mut Stack, root: Gc<'gc, Task>, task: Gc<'gc, Task>, regs: &'a mut Regs<'gc>, setup: Setup, calls: Calls<'a>) -> Self {
        let Setup { size, idle, groups, hosted, abandoning, charge_cleanup } = setup;
        let Calls { fuel, intrinsics } = calls;
        Outer { segments: Segments { mc, stack, task, size }, regs, root, idle, refused: None, replying: None, tailed: false, groups, hosted, waited: false, called: None, abandoning, charge_cleanup, fuel, intrinsics }
    }

    /// Enters the coroutine that the host asked for, from the root task. The accumulator holds the coroutine, and the list of values
    /// holds what `entry` needs. A fault is raised in the task that runs when it happens, as a fault of an exit is.
    pub(crate) fn enter_for_host(&mut self, entry: Entry) -> Step<'gc> {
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
    pub(crate) fn exit(&mut self, exit: Exit<'gc>) -> Step<'gc> {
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
    pub(crate) fn raised(&mut self, mut step: Step<'gc>, mut blame: Blame<'gc>) -> Step<'gc> {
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
    pub(crate) fn raise(&mut self, obj: Value<'gc>) -> Step<'gc> {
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
    pub(crate) fn begin(&mut self, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault> {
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
