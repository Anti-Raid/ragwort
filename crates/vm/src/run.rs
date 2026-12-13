//! The bytecode execution inner loop. Executes instructions within a borrowed stack frame,
//! delegating any operation that modifies stack segments or continuations to the outer loop in
//! `machine.rs`.

#[cfg(feature = "become")]
#[path = "dispatch.rs"]
mod dispatch;
mod bind;
mod calls;
mod hints;
mod recent;
mod replies;
mod requests;

use std::cell::{Cell, OnceCell};
use std::convert::Infallible;

use ragwort_types::constant::Constants;
use ragwort_types::gc::{Frame, Gc, Mutation, Running, Slots, Stack, Value, WINDOW};
use ragwort_types::table::{Place, Table};
use ragwort_types::pair::{Pair, Pairs};

use crate::frame::{self, ARGS, CLOSURE, Kept, Link, Linkage, MAX_PARAMS, SAVED_MARKS, Shape};
use crate::op::Fuel;
#[cfg(not(feature = "become"))]
use crate::step::Step;
use crate::step::Helpers;
use crate::module::{HostArgs, HostContext, Reply};
use crate::objects::{Bytecode, BytecodeFields, Closure, ClosureFields, Continuation, ContinuationFields, Frames, HINT_KEY, Hints, HINT_WAYS, KeywordProcedure, KeywordProcedureFields, ModuleFields, Struct, StructFields, Task, TaskFields};
use crate::prompts::{self, Delimited};
use crate::segments::{self, Chains};
use crate::intrinsics::OpFns;
use crate::{Clauses, Context, Control, Fault, Loaded, Op, Procedure, Request, coroutine};
use crate::coroutine::Coroutine;
use crate::structs::Structs;

pub(crate) use bind::Bind;
use recent::LOADED;
pub(crate) use recent::Recent;


/// Virtual machine registers preserved between invocations of the inner execution loop (frame
/// pointer, program counter, and accumulator).
pub(crate) struct Regs<'gc> {
    pub(crate) fp: usize,
    pub(crate) pc: usize,
    pub(crate) acc: Value<'gc>,
    /// The list of values a call returned, when `acc` is [`Value::VALUES`]. It is not meaningful otherwise.
    pub(crate) values: Value<'gc>,
    /// The bytecode the inner loop was executing when it last exited, used to find the instruction that raised a fault.
    pub(crate) code: Option<Gc<'gc, Bytecode>>,
}

impl<'gc> Regs<'gc> {
    /// Stores the values in the proper list `list` in the accumulator. A list of one element is stored as that single value.
    pub(crate) fn set_values(&mut self, mc: &Mutation<'gc>, list: Value<'gc>) {
        match Pair::of(list) {
            Some(cell) if cell.tail(mc) == Value::NULL => self.acc = cell.head(mc),
            _ => (self.acc, self.values) = (Value::VALUES, list),
        }
    }

    /// Returns the values in the accumulator as a list.
    pub(crate) fn list(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Fault> {
        if self.acc == Value::VALUES {
            return Ok(self.values);
        }
        Ok(Pairs::new(mc).cons(self.acc, Value::NULL)?.value(mc))
    }

    /// Returns the first value in the accumulator, or void if it holds none.
    pub(crate) fn first(&self, mc: &Mutation<'gc>) -> Value<'gc> {
        if self.acc != Value::VALUES {
            return self.acc;
        }
        Pair::of(self.values).map_or(Value::VOID, |cell| cell.head(mc))
    }
}

/// The maximum number of leading arguments for which the inner loop lays out a first-class `apply` as a call.
const LEADING: usize = 4;

/// The maximum number of keywords a procedure can accept for the inner loop to lay out a `keyword-apply` to it as a call.
const KEYWORDS: usize = 8;

/// The reason the inner execution loop suspended or exited.
pub(crate) enum Exit<'gc> {
    Paused,
    Fault(Fault),
    /// A closure call whose target frame at `callee` exceeds the remaining capacity of the current stack
    /// segment.
    Overflow { callee: usize, argc: u8, rest: Value<'gc> },
    Underflow,
    /// A call of a closure that does not take the number of arguments it was given.
    Refused(Refused<'gc>),
    /// An invocation of a non-closure procedure located in register `base`, passing `argc` following
    /// registers and elements of `rest` as arguments.
    Call { base: u8, argc: u8, rest: Value<'gc>, tail: bool },
    /// A runtime request operation with `args` register arguments starting at `base` (with the last
    /// argument spread as a list if `spread` is true).
    Request { base: u8, args: u8, request: Request, spread: bool, tail: bool },
    /// A host function call initiated at register `base` that requested an operation requiring outer
    /// loop handling (such as raising or waiting for the host).
    Host { base: u8, tail: bool, then: HostThen<'gc> },
}

/// What the outer loop does for a reply of a host function that the inner loop does not complete.
pub(crate) enum HostThen<'gc> {
    Raise(Value<'gc>),
    /// The operation replied with [`Reply::HostYield`] and this list of values.
    HostYield(Value<'gc>),
    /// The operation at `index` replied with [`Reply::CallThen`], and `then` is the number of the operation to go on with. The
    /// registers of the call hold the procedure, the list of its arguments and the state, in that order.
    ///
    /// `catch` is the number of the operation that catches a raise, for a [`Reply::TryCallThen`].
    Call { index: u16, then: u16, catch: Option<u16> },
    /// The operation at `index` replied with [`Reply::HostCall`]. Its `args` arguments are in the registers from `base`.
    HostCall { index: u16, args: u8 },
}

impl From<Fault> for Exit<'_> {
    fn from(fault: Fault) -> Self {
        Exit::Fault(fault)
    }
}

/// A call that argument binding refused with [`Fault::Arity`]: the procedure, and the number of arguments it was given.
///
/// The binder builds this record itself, because the call cannot be read back from the frame afterwards. The arguments of an `apply` come from a list, and binding overwrites the register that held the list.
#[derive(Clone, Copy)]
pub(crate) struct Refused<'gc> {
    pub(crate) callee: Value<'gc>,
    pub(crate) given: u64,
}

impl<'gc> Refused<'gc> {
    /// Describes a call of `callee` with `argc` arguments in registers, followed by the elements of `rest`.
    pub(crate) fn new(mc: &Mutation<'gc>, callee: Value<'gc>, argc: u8, rest: Value<'gc>) -> Self {
        let listed = match Pairs::new(mc).list_len(rest) {
            Some(listed) => listed,
            // An improper list is refused for the pairs it has, so they are counted one by one.
            None => {
                let (mut listed, mut at) = (0, rest);
                while let Some(pair) = Pair::of(at) {
                    listed += 1;
                    at = pair.tail(mc);
                }
                listed
            }
        };
        Refused { callee, given: u64::from(argc) + listed }
    }
}

/// What the loop borrows from its machine.
#[derive(Clone, Copy)]
pub(crate) struct Borrowed<'s> {
    pub(crate) stack: &'s Stack,
    /// The functions of the operations of the machine's intrinsic groups, by index.
    pub(crate) intrinsics: &'s [OpFns],
}

/// Represents an invocation of the procedure at register `base`, passing `argc` consecutive
/// registers and the `rest` list as arguments.
#[derive(Clone, Copy)]
struct Call<'gc> {
    base: u8,
    argc: u8,
    rest: Value<'gc>,
}

impl<'gc> Call<'gc> {
    fn new(base: u8, argc: u8) -> Self {
        Call { base, argc, rest: Value::NULL }
    }

    /// Validates that a call's procedure slot and arguments fit within the current frame window,
    /// returning `Fault::Malformed` otherwise.
    #[inline(always)]
    fn fits(self) -> Result<(), Fault> {
        if usize::from(self.base) + usize::from(ARGS) + usize::from(self.argc) > WINDOW {
            return Err(Fault::Malformed);
        }
        Ok(())
    }

    /// Returns the exit for a call that argument binding failed with `fault`. `frame` is the frame of the callee, and `self` is the call as it was made.
    #[inline(never)]
    fn bind_failed(self, mc: &Mutation<'gc>, frame: Frame<'_, 'gc>, fault: Fault) -> Exit<'gc> {
        if fault == Fault::Arity {
            Exit::Refused(Refused::new(mc, frame.get(CLOSURE), self.argc, self.rest))
        } else {
            Exit::Fault(fault)
        }
    }
}

/// State of the inner execution loop. Step methods return `Err(Exit)` to break out of the instruction
/// loop via `?`.
pub(crate) struct Run<'s, 'gc> {
    cx: Context<'s, 'gc>,
    stack: &'s Stack,
    /// The frames of `stack`, without its per-access checks.
    frames: Running<'s, 'gc>,
    /// The closures that the loop loaded last.
    recent: &'s Recent<'gc>,
    /// The entry of `recent` that holds the running closure.
    at: usize,
    pc: usize,
    /// The base offset of the active frame on the segment.
    fp: usize,
    /// The maximum frame pointer offset that can fit within the current stack segment.
    limit: usize,
}

/// Carries out the [`Control`] that an instruction returned, in [`Run::go`] (and `Run::control`).
///
/// A macro, so the `match` loop keeps this `match` in its own body. Moved into a method that the loop calls, it made the loop up
/// to 16% slower.
macro_rules! control {
    ($run:ident, $control:expr) => {
        match $control {
            Control::Next => {}
            Control::Pause => return Err(Exit::Paused),
            Control::Return => $run.return_one()?,
            Control::Out(op) => match op {
                Op::Call { base, args } => {
                    $run.charge()?;
                    $run.call(Call::new(base, args), false)?;
                }
                Op::TailCall { base, args } => {
                    $run.charge()?;
                    $run.tail_call(Call::new(base, args))?;
                }
                Op::ReturnValues { src, count } => $run.return_values(src, count)?,
                Op::ReturnReceived => {
                    let (first, count) = Context::placed($run.cx.values).ok_or(Fault::Malformed)?;
                    $run.return_values(first, count)?;
                }
                Op::CallReceived { base } => {
                    $run.charge()?;
                    $run.received(base, false)?;
                }
                Op::TailCallReceived { base } => {
                    $run.charge()?;
                    $run.received(base, true)?;
                }
                Op::CallRequest { base, args, request } => {
                    $run.charge()?;
                    $run.request(base, args, request, false, false)?;
                }
                Op::TailCallRequest { base, args, request } => {
                    $run.charge()?;
                    $run.request(base, args, request, false, true)?;
                }
                Op::ApplyRequest { base, args, request } => {
                    $run.charge()?;
                    $run.request(base, args, request, true, false)?;
                }
                Op::TailApplyRequest { base, args, request } => {
                    $run.charge()?;
                    $run.request(base, args, request, true, true)?;
                }
                Op::CallIntrinsic { base, args, index } => {
                    $run.charge()?;
                    $run.intrinsic(base, args, index, false)?;
                }
                Op::TailCallIntrinsic { base, args, index } => {
                    $run.charge()?;
                    $run.intrinsic(base, args, index, true)?;
                }
                Op::TableRefHinted { dst, table, hint } => $run.table_ref(dst, table, None, hint)?,
                Op::TableRefOrHinted { dst, table, default, hint } => $run.table_ref(dst, table, Some(default), hint)?,
                Op::TableHasHinted { dst, table, hint } => $run.table_has(dst, table, hint)?,
                Op::TableSetHinted { dst, table, value, hint } => $run.table_set(dst, table, value, hint)?,
                Op::DotRefHinted { dst, object, hint, owner } => $run.dot_ref(dst, object, hint, owner)?,
                Op::DotSetHinted { dst, object, value, hint, owner } => $run.dot_set(dst, object, value, hint, owner)?,
                Op::StructMetaRefHinted { dst, object, hint } => $run.meta_ref(dst, object, hint)?,
                _ => return Err(Fault::Malformed.into()),
            },
        }
    };
}

impl<'s, 'gc> Run<'s, 'gc> {
    /// Executes bytecode instructions until stack reconfiguration is required, fuel is exhausted, or a
    /// fault occurs.
    ///
    /// Both this function and [`Run::go`] are marked `#[inline(always)]` into the machine's loop to
    /// avoid spilling register state across instructions and doubling call dispatch overhead.
    ///
    /// A `co/resume` or `co/yield` can switch `task` to another coroutine without leaving. See [`Run::switch_task`].
    #[inline(always)]
    pub(crate) fn exec(mc: &'s Mutation<'gc>, borrowed: Borrowed<'s>, task: &mut Gc<'gc, Task>, regs: &mut Regs<'gc>, fuel: &mut Fuel, recent: &'s Recent<'gc>) -> Exit<'gc> {
        let mut run = match Run::new(mc, borrowed, *task, regs, *fuel, recent) {
            Ok(run) => run,
            Err(fault) => return Exit::Fault(fault),
        };
        // An operation that needs a collection asks for it with a fault, which only this loop handles. See `Run::rerun_collecting`.
        let in_loop = mc.enter_loop();
        // A return from the bottom frame, and a call of an escape continuation, can often be handled without leaving. The loop then
        // goes on with the same state. Testing for them inside the instruction loop made every call and return slower.
        let exit = loop {
            let Err(exit) = run.go();
            let handled = match exit {
                Exit::Underflow => run.underflow(),
                Exit::Call { base, argc: 1, rest: Value::NULL, .. } => run.escape(base, exit),
                Exit::Fault(Fault::NeedsCollection) => run.rerun_collecting(),
                exit => break exit,
            };
            if let Err(exit) = handled {
                break exit;
            }
        };
        drop(in_loop);
        let exit = match exit {
            Exit::Fault(Fault::NeedsCollection) => Exit::Fault(Fault::OutOfMemory),
            exit => exit,
        };
        // Outside the loop, several values are always a list.
        let exit = match run.listed() {
            Ok(()) => exit,
            Err(fault) => Exit::Fault(fault),
        };
        (regs.fp, regs.pc, regs.acc, regs.values, *fuel) = (run.fp, run.pc, run.cx.acc, run.cx.values, run.cx.fuel);
        regs.code = Some(run.cx.loaded.code());
        *task = run.cx.task;
        exit
    }

    /// Collects and runs the instruction before `pc` again. It stopped with [`Fault::NeedsCollection`] before it changed
    /// anything, because it needs room that a collection inside the step could free. The operation runs outside any
    /// `Collecting` scope, so it can hold values in Rust locals.
    ///
    /// The collection traces what the task and the stack hold, as between steps. So the accumulator goes to the task first, and the
    /// stack's top covers the frame's registers. Without that, the trace would miss the registers above the old top and clear them.
    /// After a collection the run pauses: the cache of loaded closures can name objects that the collection freed.
    ///
    /// Only the intrinsic instructions run again. They change nothing before the operation runs. The fault can also come from
    /// other paths, such as a call of an intrinsic procedure, and those count as out of memory.
    #[cold]
    #[inline(never)]
    fn rerun_collecting(&mut self) -> Result<(), Exit<'gc>> {
        let index = self.pc.checked_sub(1).ok_or(Fault::Malformed)?;
        let op = *self.cx.ops.get(index).ok_or(Fault::Malformed)?;
        let rerunnable = matches!(
            op,
            Op::Intrinsic { .. } | Op::TailIntrinsic { .. } | Op::Intrinsic1 { .. } | Op::Intrinsic2 { .. } | Op::Intrinsic3 { .. } | Op::ApplyIntrinsic { .. }
        );
        if !rerunnable {
            return Err(Fault::OutOfMemory.into());
        }
        let mc = self.cx.mc;
        let task = self.cx.task;
        task.set_acc(mc, self.cx.acc);
        let values = if self.cx.acc == Value::VALUES {
            self.cx.values
        } else {
            Value::NULL
        };
        task.set_values(mc, values);
        let len = self.stack.segment(mc).len(mc);
        self.stack.set_top((self.fp + WINDOW).min(len));
        let collected = mc.collect_now();
        let stepped = op.step(&mut self.cx, &mut self.pc);
        // Right after a collection the operation does not ask again. If it still cannot get the room, the arena is out of memory.
        let control = match stepped {
            Err(Fault::NeedsCollection) => Err(Fault::OutOfMemory),
            other => other,
        }?;
        control!(self, control);
        if collected {
            return Err(Exit::Paused);
        }
        Ok(())
    }

    /// Returns whether `closure` takes `argc` arguments followed by the elements of `rest`. Returns `false` if `rest` is not a list.
    ///
    /// Most calls pass exactly the parameters of the closure in registers, which one comparison finds out.
    #[inline(always)]
    fn takes(&self, closure: Gc<'gc, Closure>, argc: u8, rest: Value<'gc>) -> bool {
        let mc = self.cx.mc;
        let exact = rest == Value::NULL && closure.code(mc).is_some_and(|code| code.arity(mc) == i64::from(argc));
        exact || Self::takes_slow(mc, closure, argc, rest)
    }

    #[inline(never)]
    fn takes_slow(mc: &Mutation<'gc>, closure: Gc<'gc, Closure>, argc: u8, rest: Value<'gc>) -> bool {
        let given = Pairs::new(mc).list_len(rest).map(|listed| listed + u64::from(argc));
        closure.code(mc).zip(given).is_some_and(|(code, given)| matches!(Linkage(mc).clause_for(code, given), Ok(Some(_))))
    }

    /// Puts values that the last call left in registers into a list, for the code outside the loop.
    fn listed(&mut self) -> Result<(), Fault> {
        if self.cx.acc != Value::VALUES {
            return Ok(());
        }
        let Some((first, count)) = Context::placed(self.cx.values) else { return Ok(()) };
        if usize::from(first) + usize::from(count) > WINDOW {
            return Err(Fault::Malformed);
        }
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let pairs = Pairs::new(mc);
        let mut list = Value::NULL;
        for register in (first..first + count).rev() {
            list = pairs.cons(frame.get(register), list)?.value(mc);
        }
        self.cx.values = list;
        Ok(())
    }

    fn new(mc: &'s Mutation<'gc>, borrowed: Borrowed<'s>, task: Gc<'gc, Task>, regs: &Regs<'gc>, fuel: Fuel, recent: &'s Recent<'gc>) -> Result<Self, Fault> {
        let Borrowed { stack, intrinsics } = borrowed;
        let frames = stack.running(mc);
        let frame = frames.frame(regs.fp).ok_or(Fault::Malformed)?;
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        let at = recent.find(mc, closure, LOADED)?;
        let loaded = recent.at(at)?;
        Ok(Run {
            cx: Context { mc, task, frame, loaded, ops: loaded.ops(), acc: regs.acc, values: regs.values, fuel, intrinsics },
            stack,
            frames,
            recent,
            at,
            pc: regs.pc,
            fp: regs.fp,
            limit: stack.segment(mc).len(mc).saturating_sub(WINDOW),
        })
    }

    // Kept out of `Machine::drive`: inlined there, the loop's state was spilled to its stack frame, and calls cost 7% more.
    #[inline(never)]
    #[cfg(not(feature = "become"))]
    fn go(&mut self) -> Result<Infallible, Exit<'gc>> {
        loop {
            let op = *self.cx.ops.get(self.pc).ok_or(Fault::Malformed)?;
            self.pc += 1;
            control!(self, op.step(&mut self.cx, &mut self.pc)?);
        }
    }

    /// Runs the instructions from `pc` with one handler per instruction. See [`dispatch`].
    #[cfg(feature = "become")]
    #[inline(never)]
    fn go(&mut self) -> Result<Infallible, Exit<'gc>> {
        dispatch::Table::start(self)
    }

    /// Carries out what an instruction asked for other than going on to the next one.
    #[cfg(feature = "become")]
    #[inline(always)]
    fn control(&mut self, control: Control) -> Result<(), Exit<'gc>> {
        control!(self, control);
        Ok(())
    }

    /// Deducts a unit of fuel for the fetched call or jump instruction. If fuel is exhausted, pauses
    /// before executing the instruction so subsequent runs resume directly from it.
    #[inline(always)]
    fn charge(&mut self) -> Result<(), Exit<'gc>> {
        if self.cx.fuel.run == 0 {
            self.pc -= 1;
            return Err(Exit::Paused);
        }
        self.cx.fuel.run -= 1;
        Ok(())
    }

    /// Allocates a new non-tail frame at `call.base` that returns to this point, restoring active
    /// continuation marks if specified. The new frame starts past the current frame's link to prevent
    /// overwriting preserved caller state.
    #[inline(always)]
    fn call(&mut self, call: Call<'gc>, marks: bool) -> Result<(), Exit<'gc>> {
        call.fits()?;
        if call.base <= self.cx.loaded.link() {
            return Err(Fault::Malformed.into());
        }
        let closure = self.closure(call, false)?;
        let callee = self.fp + usize::from(call.base);
        if callee > self.limit {
            return Err(Exit::Overflow { callee, argc: call.argc, rest: call.rest });
        }
        let frame = self.frames.frame(callee).ok_or(Fault::Malformed)?;
        let link = Link { pc: self.pc, base: call.base, marks, tail: false }.value().ok_or(Fault::Malformed)?;
        self.enter(frame, callee, closure, call, link)
    }

    /// Executes a tail call in place of the current frame, causing the callee to return directly to this
    /// frame's caller.
    #[inline(always)]
    fn tail_call(&mut self, call: Call<'gc>) -> Result<(), Exit<'gc>> {
        call.fits()?;
        let closure = self.closure(call, true)?;
        let frame = self.cx.frame;
        let link = Link::tailed(frame.get(self.cx.loaded.link()));
        (0..=call.argc).for_each(|i| frame.set(CLOSURE + i, frame.get(call.base + i)));
        self.enter(frame, self.fp, closure, call, link)
    }

    /// Resolves the target closure of `call`. A keyword procedure called without keywords resolves
    /// to its plain closure. Any other non-closure target exits to the outer loop for invocation.
    #[inline(always)]
    fn closure(&self, call: Call<'gc>, tail: bool) -> Result<Gc<'gc, Closure>, Exit<'gc>> {
        match self.cx.frame.get(call.base).downcast::<Closure>(self.cx.mc) {
            Some(closure) => Ok(closure),
            None => self.plain(call, tail),
        }
    }

    /// Fast-path invocation of an escape or exit continuation in register `base` with one argument
    /// (via [`prompts::Delimited::try_escape`] / [`prompts::Delimited::try_exit`]). Returns `Err(exit)` unchanged otherwise.
    /// Called by [`exec`] after [`Run::go`] exits.
    #[inline(never)]
    fn escape(&mut self, base: u8, exit: Exit<'gc>) -> Result<(), Exit<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let Some(continuation) = frame.get(base).downcast::<Continuation>(mc) else { return Err(exit) };
        let jumped = if continuation.kind(mc) == prompts::EXIT {
            Delimited(mc).try_exit(self.cx.task, continuation)?
        } else {
            Delimited(mc).try_escape(self.cx.task, continuation)?
        };
        if !jumped {
            return Err(exit);
        }
        // The continuation replaces the frames of the loop. The value returns to it, as from the bottom frame.
        self.cx.acc = frame.get(base + 1);
        self.underflow()
    }

    /// Resolves a positional call to a keyword procedure into its plain closure (overwriting
    /// register `base` so the frame holds the running closure). Exits to the outer loop if the
    /// procedure has required keywords or the arity does not match so error reporting names the
    /// keyword procedure.
    #[inline(never)]
    fn plain(&self, call: Call<'gc>, tail: bool) -> Result<Gc<'gc, Closure>, Exit<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let (base, argc, rest) = (call.base, call.argc, call.rest);
        let exit = Exit::Call { base, argc, rest, tail };
        let Some(keyed) = frame.get(base).downcast::<KeywordProcedure>(mc) else { return Err(exit) };
        let plain = keyed.plain(mc);
        let Some(closure) = plain.downcast::<Closure>(mc) else { return Err(exit) };
        if !self.takes(closure, argc, rest) {
            return Err(exit);
        }
        frame.set(base, plain);
        Ok(closure)
    }

    /// Binds arguments for `closure` in `frame` at `fp`, records its return `link`, and begins executing
    /// its bytecode.
    #[inline(always)]
    fn enter(&mut self, frame: Frame<'s, 'gc>, fp: usize, closure: Gc<'gc, Closure>, call: Call<'gc>, link: Value<'gc>) -> Result<(), Exit<'gc>> {
        let mc = self.cx.mc;
        let at = self.recent.find(mc, closure, self.at)?;
        let loaded = self.recent.at(at)?;
        let (code, arity, clauses) = (loaded.code(), loaded.arity(), loaded.clauses());
        let mut pc = 0;
        if clauses.is_none() {
            if let Err(fault) = frame.bind(mc, arity, call.argc, call.rest, &mut self.cx.fuel) {
                // Because a tail call overwrites the current frame with the callee, write the return link
                // immediately so fault unwinding finds a valid linkage.
                frame.set(frame::Link::slot(arity), link);
                return Err(call.bind_failed(mc, frame, fault));
            }
        } else if arity != i64::from(call.argc) || call.argc > MAX_PARAMS || call.rest != Value::NULL {
            // With every argument in a register, the jump table gives the clause. A clause that takes exactly those arguments needs no
            // binding.
            let clauses = clauses.ok_or(Fault::Malformed)?;
            pc = match clauses.of_count(u64::from(call.argc)) {
                Some(clause) if call.argc <= MAX_PARAMS && call.rest == Value::NULL => {
                    if clause.arity != i64::from(call.argc)
                        && let Err(fault) = frame.bind(mc, clause.arity, call.argc, call.rest, &mut self.cx.fuel)
                    {
                        frame.set(Linkage(mc).link_slot_of_code(code)?, link);
                        return Err(call.bind_failed(mc, frame, fault));
                    }
                    clause.pc as usize
                }
                _ => self.bind_clause(frame, code, clauses, call, link)?,
            };
        }
        self.switch_at(at)?;
        frame.set(self.cx.loaded.link(), link);
        (self.cx.frame, self.fp, self.pc) = (frame, fp, pc);
        Ok(())
    }

    /// Binds the arguments of `call` for `code`, which has a clause table, when no clause takes exactly the arguments in the registers.
    /// Returns the instruction where the clause that takes them starts. A frame that refuses them gets its return `link`, so that the
    /// fault finds the caller.
    #[inline(never)]
    fn bind_clause(&mut self, frame: Frame<'s, 'gc>, code: Gc<'gc, Bytecode>, clauses: &Clauses, call: Call<'gc>, link: Value<'gc>) -> Result<usize, Exit<'gc>> {
        let mc = self.cx.mc;
        match frame.bind_clause(mc, clauses, call.argc, call.rest, &mut self.cx.fuel) {
            Ok(start) => Ok(start as usize),
            Err(fault) => {
                // Because a tail call overwrites the current frame with the callee, write the return link
                // immediately so fault unwinding finds a valid linkage.
                frame.set(Linkage(mc).link_slot_of_code(code)?, link);
                Err(call.bind_failed(mc, frame, fault))
            }
        }
    }

    /// Switches execution context to `closure`.
    #[inline(always)]
    fn switch(&mut self, closure: Gc<'gc, Closure>) -> Result<(), Fault> {
        let at = self.recent.find(self.cx.mc, closure, self.at)?;
        self.switch_at(at)
    }

    /// Switches execution context to the closure in entry `at` of [`Recent`].
    #[inline(always)]
    fn switch_at(&mut self, at: usize) -> Result<(), Fault> {
        let loaded = self.recent.at(at)?;
        (self.cx.loaded, self.cx.ops, self.at) = (loaded, loaded.ops(), at);
        Ok(())
    }

    /// Returns to the caller designated by the frame's link, or exits the inner loop with
    /// `Exit::Underflow` if returning from the bottom frame.
    #[inline(always)]
    fn return_one(&mut self) -> Result<(), Exit<'gc>> {
        let link = Link::of(self.cx.frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?;
        self.return_to_link(link)
    }

    /// Returns the values in the `count` registers from `src`, which are none or several.
    ///
    /// The frame starts at the register of its caller where the caller put the procedure. So the values are moved to the frame's
    /// first registers, and the caller finds them from that register on: where a `CallReceived` needs the arguments of the next
    /// call. The accumulator holds the marker, and [`Context::values`] says where the values are. See [`Context::placed`].
    ///
    /// The values go into a list as before if the caller's frame has no room for them, or if the frame is the bottom one: what
    /// the caller is, and where its frame goes, is then decided outside the loop.
    #[inline(never)]
    fn return_values(&mut self, src: u8, count: u8) -> Result<(), Exit<'gc>> {
        let frame = self.cx.frame;
        let link = Link::of(frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?;
        if link.base == 0 || usize::from(link.base) + usize::from(count) > WINDOW {
            self.cx.set_values(src, count, Value::NULL)?;
            return self.return_to_link(link);
        }
        // The values move down, so each is read before its register is written.
        for index in 0..count {
            frame.set(index, frame.get(src + index));
        }
        (self.cx.acc, self.cx.values) = (Value::VALUES, Context::place(link.base, count));
        self.return_to_link(link)
    }

    /// Returns to the frame that `link` names. The link was read from the frame's link register.
    #[inline(always)]
    fn return_to_link(&mut self, link: Link) -> Result<(), Exit<'gc>> {
        let mc = self.cx.mc;
        let Link { pc, base, marks, .. } = link;
        if base == 0 {
            return Err(Exit::Underflow);
        }
        self.fp = self.fp.checked_sub(usize::from(base)).ok_or(Fault::Malformed)?;
        let frame = self.frames.frame(self.fp).ok_or(Fault::Malformed)?;
        if marks {
            self.cx.task.set_attachments(mc, frame.get(Kept::under(usize::from(base), 0)?.marks as u8));
        }
        let caller = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        self.switch(caller)?;
        (self.cx.frame, self.pc) = (frame, pc);
        // A call is usually followed by a `LoadAcc` of its value. Doing it here saves a dispatch. Several values are left to the
        // instruction, which refuses them.
        if let Some(&Op::LoadAcc { dst }) = self.cx.ops.get(pc)
            && self.cx.acc != Value::VALUES
        {
            frame.set(dst, self.cx.acc);
            self.pc = pc + 1;
        }
        Ok(())
    }

    /// Fast-path bottom-frame return (called by [`exec`] on `Exit::Underflow`): pops an empty
    /// chain's innermost prompt, then reclaims or copies back the head frame record via
    /// [`segments::Chains::reclaim_running`], [`segments::Chains::resume_owned_running`], or [`segments::Chains::copy_back`].
    /// Exits with `Exit::Underflow` if the task is parked, the chain has no frames, or another
    /// segment is required.
    #[inline(never)]
    fn underflow(&mut self) -> Result<(), Exit<'gc>> {
        let (mc, task) = (self.cx.mc, self.cx.task);
        if task.park_base(mc) != 0 {
            return Err(Exit::Underflow);
        }
        if task.chain(mc) == Value::FALSE && !Delimited(mc).pop(task)? {
            return Err(Exit::Underflow);
        }
        let Some(record) = task.chain(mc).downcast::<Frames>(mc) else { return Err(Exit::Underflow) };
        if Chains(mc).in_place(self.stack, record) {
            if let Some(resume) = Chains(mc).reclaim_running(self.stack, task, record)? {
                return self.resume_at(resume.fp, resume.pc);
            }
            let Some((resume, len)) = Chains(mc).resume_owned_running(self.stack, task, record)? else { return Err(Exit::Underflow) };
            self.limit = len.saturating_sub(WINDOW);
            return self.resume_at(resume.fp, resume.pc);
        }
        let segments::Copied::Done(resume) = Chains(mc).copy_back(self.stack, task, record)? else { return Err(Exit::Underflow) };
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        self.resume_at(resume.fp, resume.pc)
    }

    /// Continues in the frame at `fp`, at instruction `pc` of its code.
    fn resume_at(&mut self, fp: usize, pc: usize) -> Result<(), Exit<'gc>> {
        let mc = self.cx.mc;
        let frame = self.frames.frame(fp).ok_or(Fault::Malformed)?;
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        self.switch(closure)?;
        (self.cx.frame, self.fp, self.pc) = (frame, fp, pc);
        Ok(())
    }
}
