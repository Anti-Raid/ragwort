//! The loop of the lite tier, which runs the operations of [`ragwort_compiler::lite::op`].
//!
//! # Frames
//!
//! A frame is a continuation record: the link, the size and the marks of its header, then the closure and the registers. Its resume function is
//! [`Support::Interpret`], so compiled code returns into it as into any other record, and captures, raises and coroutines need to know
//! nothing about it. The size word also has the operation that the function goes on with, see [`FRAME_PC_SHIFT`].
//!
//! The caller of a function writes the link of its record, and the function writes the size word before it calls another one. While a
//! function runs, its record is the one above the top record. Between two calls in the loop, `Window::frame` and `Window::sp` are not up to
//! date. An operation that needs them makes the frame the top record first ([`Machine::top`]).
//!
//! # Leaving the loop
//!
//! Nothing collects while the loop is in its mutation. The loop leaves it for a collection, for a host function, to call a compiled
//! procedure, and to return into a record of compiled code. [`drive`] does the first two and enters the loop again. The others are the
//! result of [`interpret`] and [`call`], and the generated code that called these goes on.

use std::cell::Cell;
use std::convert::Infallible;

use ragwort_common_core::equal::{Equality, PER_FUEL};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::{self, BoxFields, Condition, ConditionFields};
use ragwort_common_core::packed::Packed;
use ragwort_common_core::report::{CodeInfo, Reports};
use ragwort_common_core::{Fault, Fuel};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, OutOfWork, ScratchVec, Slots, TypeTag, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::table::{Shape, Table};
use ragwort_common_types::vector::AnyVector;
use ragwort_compiler::front::MachineOp;
use ragwort_compiler::lite::{Handovers, Held, LiteCompiler};
use ragwort_compiler::lite::op::{HEAD, Op, WANT_ALL, WANT_TAIL, takes};
use ragwort_wasm_layout::lite::{FRAME_GOES_ON, FRAME_PC_SHIFT, FRAME_WANTS_ONE, LiteBody, LiteCell, LiteClause};
use ragwort_wasm_layout::{
    INTERPRET_CALLS, KINDS, PARAMS_MAX, RECORD_HEADER_SLOTS, RECORD_MARKED, RECORD_PARENT_MASK, RECORD_RESUME_SHIFT, RECORD_SLOTS_SHIFT, RECORD_TAIL, RecordKind, Support,
};

use super::records::debug::WasmCode;
use super::{LOW_HALF, SLOT, Stacks};
use crate::intrinsics::WasmBackend;
use crate::support::support;
use crate::{
    ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, LiteCode, LiteCodeFields, OK, RUNTIME, Runtime,
    WasmCaseClosure, WasmCaseClosureFields, WasmClosure, WasmClosureFields, WasmWinder, code, set_last_error, with_arena_mut,
};

mod cache;
mod control;
mod direct;
mod dispatch;
mod error;
mod frame;
mod functions;
mod prims;
mod tier;
pub(crate) use functions::Functions;
use tier::HAND_OVER;
pub(crate) use tier::{COMPILE_AT_LOAD, compile_forms, watch};
pub use tier::{hot_code, install_code};

/// The calls and loop rounds between two looks at the collector and the allowance of work. It is a prime number, so that the looks at a loop
/// do not always find the same one of the functions that it calls.
const TICKS: u32 = 251;

/// The word of the exact number 0.
const ZERO: u64 = 0;

/// The most arguments of an intrinsic that are copied onto the Rust stack. More go into a charged scratch vector.
const ON_STACK: usize = 8;

/// The slot of a record that holds the size word, and the one that holds the marks.
const SIZE: usize = 1;
const MARKS: usize = 2;

/// The copies of [`visit`]: for a return into a frame, for a call, and for the visits after the first one.
const ENTRY_RETURN: u8 = 0;
const ENTRY_CALL: u8 = 1;
const ENTRY_AGAIN: u8 = 2;

/// What the loop does before the first operation of a visit.
#[derive(Clone, Copy)]
enum Go<'a> {
    /// Returns the window's `value` into the top record, which is a frame.
    Return,
    /// Calls `closure`, a closure of a bytecode function, with the first `params` of `args`. With `rest`, the last of them is a list of more
    /// arguments.
    Call { closure: u64, params: usize, rest: bool, args: &'a [u64; PARAMS_MAX as usize] },
    /// Calls the procedure below the top `count` slots with them. Its frame starts [`HEAD`] slots below them, and it returns into the top
    /// record.
    CallAbove { count: usize },
    /// Runs operation `pc` of the top record, a frame whose window is `shift` registers above its first one.
    Again { shift: usize, pc: usize, open_end: usize },
    /// Raises the window's `value` above the top record. With `again`, `Stacks::raise_trace` has the calls that led to its first raise.
    Raise { again: bool },
    /// Goes on after a host function that the top record called and that replied with `status`. `fault` is the last-error word after the call.
    Reply { status: i32, fault: i32 },
}

impl Go<'_> {
    /// Records the values that nothing else holds, so that a collection keeps them.
    fn hold(&self) {
        if let Go::Call { closure, params, args, .. } = self {
            crate::hold_argument(*closure);
            for arg in &args[..*params] {
                crate::hold_argument(*arg);
            }
        }
    }
}

/// Why the loop left its mutation.
enum Exit {
    /// The window's `value` is to be returned into the top record, one of compiled code at this byte offset.
    Return(u32),
    /// The compiled procedure at the window's `value` is to be called. See [`INTERPRET_CALLS`].
    Call,
    /// The collector has work to do.
    Due,
    /// Something ran out of memory. `first` says that it was the first thing that the visit did.
    Full { first: bool },
    /// Host function `number` is to be called with the `count` arguments from slot `first` up.
    Host { number: u16, first: usize, count: usize },
    Fatal(i32),
}

/// Why an operation did not finish. Nearly every operation can return this, so it must stay small for the loop to be fast.
enum Stop<'gc> {
    /// The operation raises this value.
    Raise(Value<'gc>),
    /// The operation raises this value again. `Stacks::raise_trace` has the calls that led to its first raise.
    RaiseAgain(Value<'gc>),
    /// The visit ends. After [`Exit::Due`] and [`Exit::Full`] the run goes on with [`Machine::later`], or with the same operation, which has
    /// changed nothing.
    Exit(Exit),
}

impl From<OutOfMemory> for Stop<'_> {
    fn from(_: OutOfMemory) -> Self {
        Stop::full()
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

    /// Returns the stop for an operation that ran out of memory. [`Machine::leave`] fills in the rest.
    fn full() -> Self {
        Stop::Exit(Exit::Full { first: false })
    }

    /// Returns the stop for the runtime status `status` of an operation that has changed nothing.
    fn status(status: i32) -> Self {
        if status == ERR_OUT_OF_MEMORY {
            Stop::full()
        } else {
            Stop::Exit(Exit::Fatal(status))
        }
    }

    /// Returns the stop for the runtime status `status` of an operation that cannot run again.
    fn fatal(status: i32) -> Self {
        Stop::Exit(Exit::Fatal(status))
    }
}

type Run<'gc, T> = Result<T, Stop<'gc>>;

/// A frame, and the operation to go on with there.
type Next<'gc> = (Frame<'gc>, usize);

/// Returns `value` into the frame at byte offset `record`. The resume function [`Support::Interpret`] calls it. Its results are those of
/// [`INTERPRET_CALLS`].
pub fn interpret(record: u32, value: u64) -> i32 {
    with_arena_mut((), |rt| {
        rt.stacks.window.frame.set(record as usize);
        rt.stacks.window.value.set(value);
    });
    drive::<ENTRY_RETURN>(Go::Return)
}

/// Calls `closure`, a closure of a bytecode function, with the first `params` of the six arguments. With `rest`, the last of them is a
/// list of more arguments. The functions of [`Support::call`] call it. Its results are those of [`INTERPRET_CALLS`].
#[allow(clippy::too_many_arguments)]
pub fn call(closure: u64, params: u32, rest: u32, a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> i32 {
    drive::<ENTRY_CALL>(Go::Call { closure, params: params as usize, rest: rest != 0, args: &[a, b, c, d, e, f] })
}

/// Runs the loop until generated code has to go on. This is inlined into the two entries, so that each has only the code that it needs for
/// a visit which ends with a call or a return.
#[inline(always)]
fn drive<const ENTRY: u8>(mut go: Go<'_>) -> i32 {
    match visit::<ENTRY>(&mut go, false) {
        Exit::Return(record) => record as i32,
        Exit::Call => INTERPRET_CALLS,
        exit => go_on(exit, go),
    }
}

/// Makes one visit to a mutation. See [`Machine::visit`]. Each `ENTRY` has a copy of the code, so that the compiler can fit it to what `go` is
/// there.
#[inline(always)]
fn visit<const ENTRY: u8>(go: &mut Go<'_>, collected: bool) -> Exit {
    RUNTIME.with(
        #[inline(always)]
        |cell| {
            let mut guard = cell.borrow_mut();
            let Some(Runtime { arena, stacks, .. }) = guard.as_mut() else { return Exit::Fatal(ERR_NOT_INITIALIZED) };
            arena.mutate(
                #[inline(always)]
                |mc| Machine::visit(mc, stacks, go, collected),
            )
        },
    )
}

/// Does what the loop left its mutation for with `exit`, and runs it on from `go` until generated code has to go on.
#[inline(never)]
fn go_on(mut exit: Exit, mut go: Go<'_>) -> i32 {
    // Whether the last exit was one for a collection because memory ran out.
    let mut collected = false;
    loop {
        let mut status = OK;
        let again = std::mem::take(&mut collected);
        match exit {
            Exit::Return(record) => return record as i32,
            Exit::Call => return INTERPRET_CALLS,
            Exit::Host { number, first, count } => {
                // No mutation is open here, since the function can call every export of the runtime.
                crate::start_call();
                let status = crate::abi::host_call(i32::from(number), first as i32, count as i32);
                go = Go::Reply { status, fault: crate::last_error() as i32 };
            }
            Exit::Due => {
                // The run holds no arguments of an export any more.
                crate::start_call();
                status = -crate::maybe_collect().min(OK);
            }
            Exit::Full { first: true } if again => status = ERR_OUT_OF_MEMORY,
            Exit::Full { .. } => {
                crate::start_call();
                go.hold();
                collected = true;
                status = match with_arena_mut(Err(ERR_NOT_INITIALIZED), Runtime::collect_for_retry) {
                    Ok(true) => OK,
                    Ok(false) => ERR_OUT_OF_MEMORY,
                    Err(status) => status,
                };
            }
            Exit::Fatal(fatal) => status = fatal,
        }
        if status != OK {
            set_last_error(status);
            return -status;
        }
        exit = visit::<ENTRY_AGAIN>(&mut go, collected);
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

/// One visit of the loop to a mutation.
struct Machine<'m, 'gc> {
    mc: &'m Mutation<'gc>,
    stacks: &'m mut Stacks,
    /// The running segment.
    slots: &'gc [Cell<u64>],
    closures: TypeTag<'gc, WasmClosure>,
    boxes: TypeTag<'gc, objects::Box>,
    /// The link word of a frame whose parent is at offset 0.
    link: u64,
    /// The slot after the open values, or 0 if there are none.
    open_end: usize,
    /// The calls and loop rounds until the next look at the collector, that one included.
    ticks: u32,
    /// How many calls and loop rounds the next look pays for.
    round: u32,
    /// Whether this visit has looked at the collector.
    looked: bool,
    /// Whether the last visit ended for a collection because memory ran out.
    collected: bool,
    /// What the next visit does, if that is not the operation that stopped.
    later: Option<Go<'static>>,
}

impl<'m, 'gc> Machine<'m, 'gc> {
    /// Does `go` and runs the loop until it must leave the mutation. Then `go` is what comes next, unless the exit says so. `collected` says
    /// that the last visit ended for a collection.
    #[inline(always)]
    fn visit(mc: &'m Mutation<'gc>, stacks: &'m mut Stacks, go: &mut Go<'_>, collected: bool) -> Exit {
        let (Some(closures), Some(boxes)) = (mc.type_tag::<WasmClosure>(), mc.type_tag::<objects::Box>()) else {
            return Exit::Fatal(ERR_INVALID_ARG);
        };
        let slots = stacks.words(mc);
        let link = u64::from(support(Support::Interpret)) << RECORD_RESUME_SHIFT;
        let mut machine = Machine { mc, stacks, slots, closures, boxes, link, open_end: 0, ticks: TICKS, round: TICKS, looked: false, collected, later: None };
        // Compiled code that only calls short bytecode functions makes no visit long enough for a look.
        if !collected && !matches!(go, Go::Again { .. }) && (mc.should_collect() || machine.stacks.functions.short >= TICKS) {
            machine.look_soon();
        }
        let exit = machine.go(go);
        let ticks = machine.round - machine.ticks;
        // A look pays for what came before it, so these are the ones since the last look.
        machine.stacks.functions.short += ticks;
        if mc.spend_work(u64::from(ticks) * PER_FUEL).is_err() {
            return Exit::Fatal(ERR_OUT_OF_WORK);
        }
        exit
    }

    #[inline(always)]
    fn go(&mut self, go: &mut Go<'_>) -> Exit {
        let mut next = match self.begin(go) {
            Ok(next) => next,
            Err(stop) => return self.leave(stop, go, None, true),
        };
        let first = (next.0.base, next.1);
        loop {
            let (frame, pc) = next;
            let mut stopped = Stopped { base: frame.base, shift: frame.window - frame.base, pc };
            let Err(stop) = self.operations(frame, pc, &mut stopped);
            let raised = match stop {
                Stop::Exit(exit @ (Exit::Return(_) | Exit::Call)) => return exit,
                Stop::Raise(raised) => self.raise(&stopped, raised, false),
                Stop::RaiseAgain(raised) => self.raise(&stopped, raised, true),
                stop => Err(stop),
            };
            next = match raised {
                Ok(next) => next,
                Err(stop) => {
                    let same = first == (stopped.base, stopped.pc - 1) && self.has_done_one(stopped.base, stopped.pc - 1);
                    return self.leave(stop, go, Some(stopped), same);
                }
            };
        }
    }

    /// Returns whether the visit can have run no operation but `at` of the frame at `base`, which was its first one. Running it twice takes a
    /// call or a round of a loop in between.
    fn has_done_one(&self, base: usize, at: usize) -> bool {
        let ticks = self.round - self.ticks;
        if self.looked || ticks > 1 {
            return false;
        }
        let ticking = self.frame(base).ok().and_then(|frame| Op::unpack(frame.ops[at])).is_some_and(Op::is_counted);
        ticks == 0 || ticking
    }

    /// Returns the exit for `stop`, and sets `go` to what comes after it. `stopped` is where the operation is that did not finish, if there
    /// is one. `first` is that of [`Exit::Full`].
    fn leave(&mut self, stop: Stop<'gc>, go: &mut Go<'_>, stopped: Option<Stopped>, first: bool) -> Exit {
        let exit = match stop {
            Stop::Exit(Exit::Due) => Exit::Due,
            Stop::Exit(Exit::Full { .. }) => Exit::Full { first },
            Stop::Exit(exit) => {
                if let (Exit::Fatal(_), Some(stopped)) = (&exit, &stopped)
                    && let Ok(frame) = self.frame(stopped.base)
                {
                    // The run ends, and what cleans up after it starts at the top record.
                    self.top(stopped.base, stopped.pc, stopped.base + frame.body.registers as usize);
                }
                return exit;
            }
            Stop::Raise(_) | Stop::RaiseAgain(_) => return Exit::Fatal(ERR_INVALID_ARG),
        };
        if let Some(later) = self.later.take() {
            *go = later;
        } else if let Some(stopped) = stopped {
            // The operation runs again. It has changed nothing that it needs for that.
            let pc = stopped.pc - 1;
            let Ok(frame) = self.frame(stopped.base) else { return Exit::Fatal(ERR_INVALID_ARG) };
            self.top(stopped.base, pc, self.open_end.max(stopped.base + frame.body.registers as usize));
            *go = Go::Again { shift: stopped.shift, pc, open_end: self.open_end };
        }
        exit
    }

    /// Does `go`. If that runs out of memory, it can be done again.
    #[inline(always)]
    fn begin(&mut self, go: &mut Go<'_>) -> Run<'gc, Next<'gc>> {
        match *go {
            Go::Return => match self.arrive_one() {
                Some(next) => Ok(next),
                None => self.arrive(),
            },
            Go::Call { closure, params, rest, args } => {
                let closure = Value::from_bits(closure);
                let next = match self.called_exactly(closure, params, rest, args) {
                    Some(next) => next,
                    None => self.called(closure, &args[..params], rest)?,
                };
                let (frame, pc) = next;
                if let Err(stop) = self.tick_in(frame.code) {
                    self.top(frame.base, pc, frame.base + frame.body.registers as usize);
                    self.later = Some(Go::Again { shift: 0, pc, open_end: 0 });
                    return Err(stop);
                }
                Ok(next)
            }
            Go::CallAbove { count } => {
                let used = self.stacks.used().map_err(Stop::fatal)?;
                self.call_above(used - count - HEAD, count)
            }
            Go::Again { shift, pc, open_end } => {
                self.open_end = open_end;
                let frame = self.frame(self.stacks.window.frame.get() / SLOT + HEAD).map_err(Stop::fatal)?;
                Ok((self.shifted(frame, shift), pc))
            }
            Go::Raise { again } => {
                let raised = Value::from_bits(self.stacks.window.value.get());
                self.jump_raise(raised, again)
            }
            Go::Reply { status, fault } => self.reply(status, fault),
        }
    }

    /// Returns `stop`. If memory ran out, the next visit does `go`, unless [`Machine::later`] has something already.
    fn full_then(&mut self, stop: Stop<'gc>, go: Go<'static>) -> Stop<'gc> {
        if matches!(stop, Stop::Exit(Exit::Full { .. })) && self.later.is_none() {
            self.later = Some(go);
        }
        stop
    }

    /// Counts a call or a round of a loop in function `code`. Leaves the mutation before it if the collector has work to do.
    #[inline(always)]
    fn tick_in(&mut self, code: Gc<'gc, LiteCode>) -> Run<'gc, ()> {
        self.ticks -= 1;
        if self.ticks == 0 {
            return self.look_in(code);
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn look_in(&mut self, code: Gc<'gc, LiteCode>) -> Run<'gc, ()> {
        self.mc.spend_work(u64::from(self.round) * PER_FUEL)?;
        (self.ticks, self.round) = (TICKS, TICKS);
        self.looked = true;
        self.stacks.functions.short = 0;
        self.sample(code);
        if self.mc.should_collect() {
            return Err(Stop::Exit(Exit::Due));
        }
        Ok(())
    }

    /// Has the next call or round of a loop look at the collector.
    fn look_soon(&mut self) {
        self.round -= self.ticks - 1;
        self.ticks = 1;
    }
}

/// Returns the fixnum `number`.
#[inline(always)]
fn small<'gc>(number: i16) -> Value<'gc> {
    Value::from_bits((i64::from(number) << 1) as u64)
}
