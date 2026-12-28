//! The loop of the lite tier, which runs the operations of [`ragwort_compiler::lite::op`].
//!
//! # Frames
//!
//! A call's frame is on the running segment: the procedure, the **link**, then the registers. The link holds the operation to go on with
//! in the caller, how many slots below this frame's registers the caller's are, and whether a tail call replaced the frame that was called
//! with it. It is even, so the collector reads it as a fixnum. The first frame of a run or of a coroutine is called with the link 0.
//!
//! # Collections
//!
//! Nothing collects while the loop is in its mutation. The loop leaves it when a collection is due, or when an operation ran out of
//! memory, and [`run`] collects and enters it again. It also leaves it to call a host function, which calls the runtime's exports.
//! Between two of these visits only [`State`] and the segments hold the run.

use std::cell::Cell;
use std::convert::Infallible;

use ragwort_common_core::equal::{Equality, PER_FUEL};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::{self, BoxFields, Condition, ConditionFields};
use ragwort_common_core::packed::Packed;
use ragwort_common_core::report::Reports;
use ragwort_common_core::{Fault, Fuel};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, OutOfWork, ScratchVec, TypeTag, Value, slot};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::table::{Shape, Table};
use ragwort_common_types::vector::AnyVector;
use ragwort_compiler::front::MachineOp;
use ragwort_compiler::lite::op::{Op, WANT_ALL, WANT_TAIL, takes};
use ragwort_wasm_layout::KINDS;
use ragwort_wasm_layout::lite::{LiteBody, LiteCell, LiteClause};

use super::records::debug::WasmCode;
use switch::HostCall;
use super::{SLOT, Stacks};
use crate::intrinsics::WasmBackend;
use crate::{
    ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, LiteClosure, LiteClosureFields, LiteCode, LiteCodeFields, Runtime,
    WasmWinder, code, with_arena_mut,
};

mod cache;
mod direct;
mod dispatch;
mod error;
mod frame;
mod prims;
mod switch;
pub(crate) mod trace;
pub(crate) use switch::is_coroutine;

/// The calls and loop rounds between two looks at the collector and the allowance of work.
const TICKS: u32 = 256;

/// The word of the exact number 0.
const ZERO: u64 = 0;

/// The most arguments of an intrinsic that are copied onto the Rust stack. More go into a charged scratch vector.
const ON_STACK: usize = 8;

/// How a run ended. A value is `VALUES` if there is not exactly one. The values are then above `sp`, with their number in the window.
#[derive(Clone, Copy)]
pub(crate) enum Finished {
    Returned(u64),
    Raised(u64),
    /// The coroutine that the host resumed yielded.
    Yielded(u64),
    /// A host function yielded to the host, in that coroutine or in one that it resumed.
    HostYielded(u64),
}

/// What a run starts with.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Start {
    /// Calls the procedure with the values on the stack.
    Call,
    /// Resumes the coroutine with the values on the stack.
    Resume,
    /// Resumes the coroutine by raising a value in it.
    ResumeError,
    /// Closes the coroutine, or resets it to a procedure.
    Close,
}

/// What a run does before its next operation. Slot `State::base` is the one after a link. What is needed lies around it as an operation
/// has it in its registers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pending {
    /// Calls a procedure with this many arguments.
    Call(usize),
    /// Resumes a coroutine with this many values.
    Resume(usize),
    ResumeError,
    Close,
    /// Goes on closing the running coroutine: with the one that it waited for, then with its next `after`, then in the program that
    /// closes it.
    Exits,
    /// Ends a coroutine that was closed. All its `after`s have run.
    Closed,
    /// Calls the next finalizer of a coroutine, or goes on as the coroutine ended.
    Finalize,
    /// Goes on with a raise from slot `State::base` and `at`, as [`Raise`] has them. The value is in `Window::value`, and its trace in
    /// `Stacks::raise_trace`.
    Raise { at: Option<usize> },
    /// Goes on after a host function that replied with `status`. `fault` is the last-error word after the call.
    Reply { status: i32, fault: i32 },
}

/// Where a run is while no mutation is open. The slots are numbers, since the segment can be replaced.
#[derive(Clone, Copy, PartialEq, Eq)]
struct State {
    /// The first register of the running frame.
    base: usize,
    /// How far the window is above it.
    shift: usize,
    /// The next operation.
    pc: usize,
    /// The slot after the open values, or 0 if there are none.
    open_end: usize,
    pending: Option<Pending>,
    /// What `Stacks::in_host_call` was before the last call of a host function.
    in_host_call: bool,
}

/// Why the loop left its mutation.
enum Exit {
    Finished(Finished),
    /// The collector has work to do.
    Due,
    /// An operation ran out of memory. It runs again after a collection.
    Full,
    /// A host function is to be called.
    Host(HostCall),
    Fatal(i32),
}

/// Why an operation did not finish.
enum Stop<'gc> {
    /// The operation raises this value.
    Raise(Value<'gc>),
    /// The run goes on with [`Machine::next`].
    Next,
    Exit(Exit),
}

impl From<OutOfMemory> for Stop<'_> {
    fn from(_: OutOfMemory) -> Self {
        Stop::Exit(Exit::Full)
    }
}

impl From<OutOfWork> for Stop<'_> {
    fn from(_: OutOfWork) -> Self {
        Stop::Exit(Exit::Fatal(ERR_OUT_OF_WORK))
    }
}

impl Stop<'_> {
    /// Returns the stop for bytecode that the emitter never writes.
    fn malformed() -> Self {
        Stop::Exit(Exit::Fatal(ERR_INVALID_ARG))
    }

    /// Returns the stop for the runtime status `status`.
    fn status(status: i32) -> Self {
        if status == ERR_OUT_OF_MEMORY {
            Stop::Exit(Exit::Full)
        } else {
            Stop::Exit(Exit::Fatal(status))
        }
    }
}

type Run<'gc, T> = Result<T, Stop<'gc>>;

/// Returns whether `procedure` is a [`LiteClosure`].
pub(crate) fn is_procedure(procedure: u64) -> bool {
    with_arena_mut(false, |rt| rt.arena.mutate(|mc| Value::from_bits(procedure).downcast::<LiteClosure>(mc).is_some()))
}

/// Starts with `lead`, a procedure or a coroutine, and runs until that ends. It gets the values from slot `from` of the running stack on,
/// or `rest` if `start` needs one value of its own. The stack is cut to slot `first`.
pub(crate) fn run(start: Start, first: usize, from: usize, lead: u64, rest: Option<u64>) -> Result<Finished, i32> {
    let (origin, mut state) = with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        let Runtime { arena, stacks, .. } = rt;
        arena.mutate(|mc| stacks.start_lite(mc, start, first, from, Value::from_bits(lead), rest.map(Value::from_bits)))
    })?;
    let mut collected = None;
    loop {
        let exit = with_arena_mut(Exit::Fatal(ERR_NOT_INITIALIZED), |rt| {
            let Runtime { arena, stacks, .. } = rt;
            arena.mutate(|mc| Machine::visit(mc, stacks, origin.home, &mut state))
        });
        let status = match exit {
            Exit::Finished(finished) => {
                origin.leave();
                return Ok(finished);
            }
            Exit::Host(call) => {
                collected = None;
                state.pending = Some(call.make());
                0
            }
            Exit::Due => {
                // The run holds no arguments of an export any more.
                crate::start_call();
                collected = None;
                -crate::maybe_collect().min(0)
            }
            // The operation ran out of memory again right after a collection.
            Exit::Full if collected == Some(state) => ERR_OUT_OF_MEMORY,
            Exit::Full => {
                crate::start_call();
                collected = Some(state);
                match with_arena_mut(Err(ERR_NOT_INITIALIZED), Runtime::collect_for_retry) {
                    Ok(true) => 0,
                    Ok(false) => ERR_OUT_OF_MEMORY,
                    Err(status) => status,
                }
            }
            Exit::Fatal(status) => status,
        };
        if status != 0 {
            origin.leave();
            return Err(status);
        }
    }
}

/// Where a run started.
#[derive(Clone, Copy)]
struct Origin {
    /// The program that was running.
    home: u64,
    /// Its first free slot.
    entry: usize,
    /// The number of its winders.
    winders: u64,
}

impl Origin {
    /// Goes back to where the run started. The coroutines that the run entered and did not leave are dead.
    fn leave(self) {
        with_arena_mut((), |rt| {
            let Runtime { arena, stacks, .. } = rt;
            arena.mutate(|mc| {
                stacks.abandon(mc, self.home);
                stacks.drop_winders(mc, self.winders);
            });
            stacks.set_used(self.entry);
        });
    }
}

impl Stacks {
    /// Puts the first `used` slots of the running segment in use.
    fn set_used(&self, used: usize) {
        self.window.sp.set(self.window.base.get() + used * SLOT);
    }

    /// Returns the number of winders of the running program.
    fn winders(&self, mc: &Mutation<'_>) -> u64 {
        Pairs::new(mc).list_len(Value::from_bits(self.window.winders.get())).unwrap_or(0)
    }

    /// Drops the innermost winders of the running program until `kept` are left. A run that failed for good leaves some behind.
    fn drop_winders(&self, mc: &Mutation<'_>, kept: u64) {
        while self.winders(mc) > kept
            && let Some(innermost) = Pair::of(Value::from_bits(self.window.winders.get()))
        {
            self.window.winders.set(innermost.tail(mc).to_bits());
        }
    }

    /// Puts what a run starts with onto the running segment: see [`run`]. Returns where the run starts, and its state.
    fn start_lite<'gc>(
        &mut self,
        mc: &Mutation<'gc>,
        start: Start,
        first: usize,
        from: usize,
        lead: Value<'gc>,
        rest: Option<Value<'gc>>,
    ) -> Result<(Origin, State), i32> {
        // The first link of a run is 0.
        let leading = [lead.to_bits(), 0];
        let (words, count) = self.make_head(mc, first, from, leading.len())?;
        for (slot, word) in words.iter().skip(first).zip(leading) {
            slot.set(word);
        }
        if let Some(rest) = rest {
            self.put(mc, 1, std::iter::once(rest))?;
        }
        let pending = match start {
            Start::Call => Pending::Call(count),
            Start::Resume => Pending::Resume(count),
            Start::ResumeError => Pending::ResumeError,
            Start::Close => Pending::Close,
        };
        let origin = Origin { home: self.current, entry: first, winders: self.winders(mc) };
        Ok((origin, State { base: first + 2, shift: 0, pc: 0, open_end: 0, pending: Some(pending), in_host_call: false }))
    }
}

/// The running function.
#[derive(Clone, Copy)]
struct Frame<'gc> {
    /// The slot of its first register.
    base: usize,
    /// The slot of the first register of the window.
    window: usize,
    /// The segment from the first register of the window on.
    registers: &'gc [Cell<u64>],
    ops: &'gc [u32],
    body: &'gc LiteBody,
    code: Gc<'gc, LiteCode>,
    closure: Gc<'gc, LiteClosure>,
}

/// Where a run goes on.
enum Next<'gc> {
    Run(Frame<'gc>, usize),
    /// Does this first. The number is `State::base`.
    Pending(usize, Pending),
    Raise(Raise<'gc>),
    Finished(Finished),
}

/// The raise of `raised` in operation `at` of the frame at `base`, or with no `at` in the call whose link is before slot `base`.
struct Raise<'gc> {
    base: usize,
    at: Option<usize>,
    raised: Value<'gc>,
    /// The calls that led to the first raise of a value that is no error object, or `#f` until they are recorded. An error object has its
    /// own.
    trace: Value<'gc>,
}

impl<'gc> Raise<'gc> {
    /// Returns a raise whose calls are not recorded yet.
    fn new(base: usize, at: Option<usize>, raised: Value<'gc>) -> Self {
        Raise { base, at, raised, trace: Value::FALSE }
    }
}

/// Where [`Machine::operations`] stopped.
struct Stopped {
    /// The first register of the running frame.
    base: usize,
    /// How far the window is above it.
    shift: usize,
    /// The operation after the one that stopped.
    pc: usize,
}

/// A function and its body.
type Known<'gc> = (Gc<'gc, LiteCode>, &'gc LiteBody);

/// One visit of the loop to a mutation.
struct Machine<'m, 'gc> {
    mc: &'m Mutation<'gc>,
    stacks: &'m mut Stacks,
    /// The program that the run started in. The run ends there.
    home: u64,
    /// The running segment.
    slots: &'gc [Cell<u64>],
    /// Where to go on after [`Stop::Next`].
    next: Option<Next<'gc>>,
    closures: TypeTag<'gc, LiteClosure>,
    boxes: TypeTag<'gc, objects::Box>,
    /// Functions that ran lately, with their bodies. See [`Machine::body`].
    recent: [Cell<Option<Known<'gc>>>; 8],
    open_end: usize,
    /// The calls and loop rounds until the next look at the collector, that one included.
    ticks: u32,
    /// How many calls and loop rounds the next look pays for.
    round: u32,
}

impl<'m, 'gc> Machine<'m, 'gc> {
    /// Goes on with the run of `state` until it ends or must leave the mutation.
    fn visit(mc: &'m Mutation<'gc>, stacks: &'m mut Stacks, home: u64, state: &mut State) -> Exit {
        let (Some(closures), Some(boxes)) = (mc.type_tag::<LiteClosure>(), mc.type_tag::<objects::Box>()) else {
            return Exit::Fatal(ERR_INVALID_ARG);
        };
        let slots = match stacks.arguments(mc, 0) {
            Ok((slots, _)) => slots,
            Err(status) => return Exit::Fatal(status),
        };
        let mut machine = Machine { mc, stacks, home, slots, next: None, closures, boxes, recent: [const { Cell::new(None) }; 8], open_end: state.open_end, ticks: TICKS, round: TICKS };
        let exit = machine.go(state);
        state.open_end = machine.open_end;
        let ticks = u64::from(machine.round - machine.ticks);
        if mc.spend_work(ticks * PER_FUEL).is_err() && !matches!(exit, Exit::Finished(_)) {
            return Exit::Fatal(ERR_OUT_OF_WORK);
        }
        if matches!(exit, Exit::Host(_)) {
            state.in_host_call = std::mem::replace(&mut machine.stacks.in_host_call, true);
        }
        exit
    }

    /// Runs the loop. On an exit that a run can go on from, `state` is where.
    fn go(&mut self, state: &mut State) -> Exit {
        let mut goes_on = matches!(state.pending, Some(Pending::Raise { .. }));
        let mut next = match state.pending.take() {
            Some(Pending::Reply { status, fault }) => {
                self.stacks.in_host_call = state.in_host_call;
                match self.reply(state, status, fault) {
                    Ok(next) => next,
                    // The host's `sp` stays, since values can be below it.
                    Err(exit) => {
                        state.pending = Some(Pending::Reply { status, fault });
                        return exit;
                    }
                }
            }
            Some(pending) => Next::Pending(state.base, pending),
            None => match self.frame(state.base) {
                Ok(frame) => Next::Run(self.shifted(frame, state.shift), state.pc),
                Err(status) => return Exit::Fatal(status),
            },
        };
        loop {
            next = match next {
                Next::Run(frame, pc) => {
                    let mut stopped = Stopped { base: frame.base, shift: frame.window - frame.base, pc };
                    let Err(stop) = self.operations(frame, pc, &mut stopped);
                    match stop {
                        Stop::Raise(raised) => Next::Raise(Raise::new(stopped.base, Some(stopped.pc - 1), raised)),
                        Stop::Next => match self.next.take() {
                            Some(next) => next,
                            None => return Exit::Fatal(ERR_INVALID_ARG),
                        },
                        Stop::Exit(exit) => {
                            // The operation runs again when the run goes on. It has changed nothing that it needs for that.
                            if matches!(exit, Exit::Full | Exit::Due) {
                                stopped.pc -= 1;
                            }
                            (state.base, state.shift, state.pc) = (stopped.base, stopped.shift, stopped.pc);
                            if let Exit::Host(call) = exit {
                                self.stacks.set_used(call.first + call.count);
                                return exit;
                            }
                            let end = match self.frame(stopped.base) {
                                Ok(frame) => frame.base + frame.body.registers as usize,
                                Err(status) => return Exit::Fatal(status),
                            };
                            self.stacks.set_used(end.max(self.open_end));
                            return exit;
                        }
                    }
                }
                Next::Pending(base, pending) => match self.begin(base, pending) {
                    Ok(next) => next,
                    Err(Stop::Raise(raised)) => Next::Raise(Raise::new(base, None, raised)),
                    Err(Stop::Next) => return Exit::Fatal(ERR_INVALID_ARG),
                    Err(Stop::Exit(exit)) => {
                        (state.base, state.pending) = (base, Some(pending));
                        let count = match pending {
                            Pending::Call(count) | Pending::Resume(count) => count,
                            Pending::Closed => 3,
                            Pending::Finalize | Pending::Exits => 2,
                            _ => 1,
                        };
                        self.stacks.set_used(base + count);
                        return exit;
                    }
                },
                Next::Raise(mut raise) => match self.catch_or_stress(&mut raise, &mut goes_on) {
                    Ok(next) => next,
                    Err(Stop::Exit(exit @ (Exit::Full | Exit::Due))) => {
                        let mut end = raise.base;
                        if raise.at.is_some() {
                            match self.frame(raise.base) {
                                Ok(frame) => end += frame.body.registers as usize,
                                Err(status) => return Exit::Fatal(status),
                            }
                        }
                        self.stacks.window.value.set(raise.raised.to_bits());
                        self.stacks.raise_trace = raise.trace.to_bits();
                        (state.base, state.pending) = (raise.base, Some(Pending::Raise { at: raise.at }));
                        self.stacks.set_used(end);
                        return exit;
                    }
                    Err(Stop::Exit(exit)) => return exit,
                    Err(_) => return Exit::Fatal(ERR_INVALID_ARG),
                },
                Next::Finished(finished) => return Exit::Finished(finished),
            };
        }
    }

    /// Does `pending`, which is no reply.
    fn begin(&mut self, base: usize, pending: Pending) -> Run<'gc, Next<'gc>> {
        match pending {
            Pending::Call(count) => {
                let (frame, pc) = self.enter(base - 2, count)?;
                Ok(Next::Run(frame, pc))
            }
            Pending::Resume(count) => self.resume(base - 2, count),
            Pending::ResumeError => self.resume_error(base - 2),
            Pending::Close => self.close(base - 2),
            Pending::Exits => self.exit(base),
            Pending::Closed => self.closed(base),
            Pending::Finalize => self.finalize(base),
            Pending::Raise { at } => {
                let (raised, trace) = (self.stacks.window.value.get(), self.stacks.raise_trace);
                Ok(Next::Raise(Raise { base, at, raised: Value::from_bits(raised), trace: Value::from_bits(trace) }))
            }
            Pending::Reply { .. } => Err(Stop::malformed()),
        }
    }

    /// Counts a call or a round of a loop. Leaves the mutation before it if the collector has work to do.
    #[inline(always)]
    fn tick(&mut self) -> Run<'gc, ()> {
        self.ticks -= 1;
        if self.ticks == 0 {
            return self.look();
        }
        Ok(())
    }

    /// Has the next call or round of a loop look at the collector.
    fn look_soon(&mut self) {
        self.round -= self.ticks - 1;
        self.ticks = 1;
    }

    #[cold]
    #[inline(never)]
    fn look(&mut self) -> Run<'gc, ()> {
        self.mc.spend_work(u64::from(self.round) * PER_FUEL)?;
        (self.ticks, self.round) = (TICKS, TICKS);
        if self.mc.should_collect() {
            return Err(Stop::Exit(Exit::Due));
        }
        Ok(())
    }

    /// Returns the stop after which the run goes on with `next`.
    fn go_to(&mut self, next: Next<'gc>) -> Stop<'gc> {
        self.next = Some(next);
        Stop::Next
    }

    /// Returns the frame and the operation to go on with if `next` is one, so that the loop can go on without a stop.
    #[inline]
    fn go_on(&mut self, next: Next<'gc>) -> Run<'gc, (Frame<'gc>, usize)> {
        match next {
            Next::Run(frame, pc) => Ok((frame, pc)),
            other => Err(self.go_to(other)),
        }
    }
}

/// Returns the fixnum `number`.
#[inline(always)]
fn small<'gc>(number: i16) -> Value<'gc> {
    Value::from_bits((i64::from(number) << 1) as u64)
}
