//! The bytecode execution inner loop. Executes instructions within a borrowed stack frame,
//! delegating any operation that modifies stack segments or continuations to the outer loop in
//! `machine.rs`.

#[cfg(feature = "become")]
#[path = "dispatch.rs"]
mod dispatch;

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
        // A return from the bottom frame, and a call of an escape continuation, can often be handled without leaving. The loop then
        // goes on with the same state. Testing for them inside the instruction loop made every call and return slower.
        let exit = loop {
            let Err(exit) = run.go();
            let handled = match exit {
                Exit::Underflow => run.underflow(),
                Exit::Call { base, argc: 1, rest: Value::NULL, .. } => run.escape(base, exit),
                exit => break exit,
            };
            if let Err(exit) = handled {
                break exit;
            }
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

    /// Runs the reply operation at `index` using `args` registers starting at `base`, and handles its reply.
    #[inline(never)]
    fn intrinsic(&mut self, base: u8, args: u8, index: u16, tail: bool) -> Result<(), Exit<'gc>> {
        let mc = self.cx.mc;
        let reply = OpFns::reply(self.cx.intrinsics, index, &mut HostContext { mc, fuel: &mut self.cx.fuel, task: Some(self.cx.task) }, HostArgs::registers(self.cx.frame, base, args))?;
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        self.replied(reply, base, args, index, tail)
    }

    /// Leaves the inner loop for the call of a [`Reply::CallThen`] or [`Reply::TryCallThen`]. `held` is the procedure, the list of
    /// its arguments and the state.
    fn call_then(&mut self, held: [Value<'gc>; 3], base: u8, tail: bool, then: HostThen<'gc>) -> Result<(), Exit<'gc>> {
        // The outer loop makes the call. The three values wait for it in the registers of this call, where a call's own
        // values go. A frame's window has room for them past any register.
        if usize::from(base) + 3 > WINDOW {
            return Err(Fault::Malformed.into());
        }
        let frame = self.cx.frame;
        frame.set(base, held[0]);
        frame.set(base + 1, held[1]);
        frame.set(base + 2, held[2]);
        Err(Exit::Host { base, tail, then })
    }

    /// Handles the reply of the reply operation at `index`, called with its `args` arguments at `base`.
    fn replied(&mut self, reply: Reply<'gc>, base: u8, args: u8, index: u16, tail: bool) -> Result<(), Exit<'gc>> {
        match reply {
            // `Value::VALUES` is the multiple-values marker, not a value. If a host returned it, the accumulator would claim a list of values that does not exist.
            Reply::Value(Value::VALUES) => Err(Fault::WrongType.into()),
            Reply::Value(value) => {
                self.cx.acc = value;
                if tail {
                    self.return_one()
                } else {
                    Ok(())
                }
            }
            Reply::Call(procedure, args) => {
                let call = Call { base, argc: 0, rest: args };
                call.fits()?;
                self.cx.frame.set(base, procedure);
                if tail {
                    self.tail_call(call)
                } else {
                    self.call(call, false)
                }
            }
            Reply::Raise(raised) => Err(Exit::Host { base, tail, then: HostThen::Raise(raised) }),
            Reply::HostYield(values) => Err(Exit::Host { base, tail, then: HostThen::HostYield(values) }),
            Reply::HostCall => Err(Exit::Host { base, tail, then: HostThen::HostCall { index, args } }),
            Reply::Yield(values) => self.yield_reply(values, base, tail),
            Reply::CallThen { procedure, args, then, state } => self.call_then([procedure, args, state], base, tail, HostThen::Call { index, then, catch: None }),
            Reply::TryCallThen { procedure, args, then, catch, state } => {
                self.call_then([procedure, args, state], base, tail, HostThen::Call { index, then, catch: Some(catch) })
            }
        }
    }

    /// Yields the values in the list `values` from the running coroutine, for a reply operation whose registers start at `base`. It runs
    /// as `co/yield` does. Zero values or one value switch to the resumer without leaving the loop. Several values are spread from the
    /// list in the outer loop, as for `(apply co/yield values)`.
    fn yield_reply(&mut self, values: Value<'gc>, base: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        if Coroutine::task_of(mc, self.cx.task.resumer(mc)).is_none() {
            return Err(Fault::NoCoroutine.into());
        }
        if values == Value::NULL {
            return self.switch_task(base, 0, Request::Yield, tail);
        }
        if let Some(cell) = Pair::of(values)
            && cell.tail(mc) == Value::NULL
        {
            // As for `Reply::Value`: the marker is not a value.
            if cell.head(mc) == Value::VALUES {
                return Err(Fault::WrongType.into());
            }
            frame.set(base, cell.head(mc));
            return self.switch_task(base, 1, Request::Yield, tail);
        }
        frame.set(base, values);
        Err(Exit::Request { base, args: 1, request: Request::Yield, spread: true, tail })
    }

    /// Handles the requests that the inner loop can complete by itself. Every other request exits to
    /// the outer loop.
    ///
    /// - `apply` and `keyword-apply` are laid out as a direct call.
    /// - A non-tail `with-mark` sets its continuation mark and calls its procedure in a
    ///   frame above the saved marks. The return restores the saved marks.
    /// - A `with-mark` in tail position sets its mark on the current frame, if that frame can hold
    ///   marks.
    /// - A close or reset of a coroutine that has ended completes here.
    /// - `(call/cc f)`, `(call/ec f)` and `(call/1cc f)` with a closure `f` capture the continuation and call `f`. See
    ///   [`Run::capture`].
    /// - `(call-with-prompt tag handler f)` with a closure `f` pushes its prompt and calls `f`. See [`Run::prompt_call`].
    /// - An abort that runs no winder calls the handler of its prompt. See [`Run::abort_call`].
    ///
    /// Kept out of line. Inlined into the instruction loop, it made every plain call measurably slower.
    #[inline(never)]
    fn request(&mut self, base: u8, args: u8, request: Request, spread: bool, tail: bool) -> Result<(), Exit<'gc>> {
        let frame = self.cx.frame;
        let call = match request {
            // An unspread `(apply f x ... list)` call is already laid out as a call frame starting at `base`, with
            // the trailing list ready to spread.
            Request::Apply if !spread => Call { base, argc: args - 2, rest: frame.get(base + args - 1) },
            // The first-class `apply` procedure passes `f` and the list of its other arguments. In `(apply f list)`
            // that list holds only `list`, so the call is `f` with `list` spread. Leading arguments are put in
            // front of it. A last argument that is not a proper list exits to the outer loop.
            Request::Apply if spread && args == 2 => match self.applied(frame.get(base + 1))? {
                Some(rest) => Call { base, argc: 0, rest },
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            Request::KeywordApply if !spread => match self.keyword_call(base, args) {
                Some(call) => call,
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            Request::WithMark if !spread && !tail && args >= 3 => return self.marked_call(base, args, request),
            Request::WithMark if !spread && tail => match self.tail_mark(base, args)? {
                Some(call) => call,
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            Request::CallCc | Request::CallEc | Request::CallOneShot if !spread && args == 1 => return self.capture(base, request, tail),
            Request::CallWithPrompt if !spread && args == 3 => return self.prompt_call(base, tail),
            Request::Abort if !spread && (1..=MAX_PARAMS + 1).contains(&args) => return self.abort_call(base, args, tail),
            Request::Resume | Request::Yield if !spread => return self.switch_task(base, args, request, tail),
            Request::Close | Request::Reset if !spread => match self.ended(base, args, request) {
                Some(value) => {
                    self.cx.acc = value;
                    return if tail {
                        self.return_one()
                    } else {
                        Ok(())
                    };
                }
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            _ => return Err(Exit::Request { base, args, request, spread, tail }),
        };
        if tail {
            self.tail_call(call)
        } else {
            self.call(call, false)
        }
    }

    /// Inner-loop fast path for `(call/cc f)`, `(call/ec f)`, and `(call/1cc f)` when `f` is a
    /// closure and space permits (exiting to the outer loop otherwise). Reifies frames below the
    /// call, captures the continuation (moving to a spare segment for `call/1cc` as in
    /// [`segments::Segments::split`], or pushing a prompt for [`Request::CallEc`]), and invokes `f`
    /// as the new bottom frame.
    ///
    /// Frames below `end` become heap-visible after [`Stack::capture_running`]; the loop must only
    /// write to the new callee frame at or above the new base.
    #[inline(never)]
    fn capture(&mut self, base: u8, request: Request, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, task, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args: 1, request, spread: false, tail };
        let procedure = frame.get(base);
        let Some(closure) = procedure.downcast::<Closure>(mc) else { return Err(exit) };
        let (end, link) = self.bottom_call(base, tail)?;
        if end > self.limit {
            return Err(exit);
        }
        // The spare segment that `call/1cc` moves to, if it needs one.
        let spare = if request == Request::CallOneShot && (end > self.stack.base() || matches!(Chains(mc).head(self.stack, task), segments::Head::Split(_))) {
            let current = self.stack.segment(mc);
            let at = task.spare_base(mc) as usize;
            match task.spare(mc) {
                Some(spare) if spare != current && at + segments::SPLIT <= spare.len(mc) => Some((spare, at)),
                _ => return Err(exit),
            }
        } else {
            None
        };
        Chains(mc).reify_running(self.stack, task, end, link)?;
        let (continuation, at) = match request {
            Request::CallEc => (Delimited(mc).exit(task)?, end),
            Request::CallOneShot => match spare {
                Some((spare, at)) => {
                    let len = Chains(mc).split_running(self.stack, task, spare, at)?;
                    self.limit = len.saturating_sub(WINDOW);
                    (Delimited(mc).capture(task, Delimited::default_tag(), prompts::ESCAPE, true)?, at)
                }
                None => {
                    let (kind, one_shot) = match Chains(mc).head(self.stack, task) {
                        segments::Head::Own => (prompts::ESCAPE, true),
                        _ => (prompts::ONCE, false),
                    };
                    (Delimited(mc).capture(task, Delimited::default_tag(), kind, one_shot)?, end)
                }
            },
            _ => (Delimited(mc).capture(task, Delimited::default_tag(), prompts::ESCAPE, false)?, end),
        };
        let callee = self.frames.frame(at).ok_or(Fault::Malformed)?;
        callee.set(CLOSURE, procedure);
        callee.set(ARGS, continuation);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let bottom = Link { tail, ..Link::BOTTOM }.value().ok_or(Fault::Malformed)?;
        self.enter(callee, at, closure, Call { base, argc: 1, rest: Value::NULL }, bottom)
    }

    /// Returns where the frames below a request at register `base` end, and the link that returns to them. A request in tail
    /// position replaces its frame, so the frames end below it.
    fn bottom_call(&self, base: u8, tail: bool) -> Result<(usize, Link), Exit<'gc>> {
        if tail {
            Ok((self.fp, Link::of(self.cx.frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?))
        } else if base > self.cx.loaded.link() {
            Ok((self.fp + usize::from(base), Link::to(self.pc, base)))
        } else {
            Err(Fault::Malformed.into())
        }
    }

    /// Inner-loop fast path for `(call-with-prompt tag handler f)`: reifies frames (like
    /// [`Run::capture`]), pushes the prompt ([`prompts::Delimited::push`]), and calls closure `f` as the new
    /// bottom frame (whose return pops the prompt in [`Run::underflow`]). Exits to the outer loop if
    /// `f` is not a closure, `tag` is invalid, or the segment lacks space.
    #[inline(never)]
    fn prompt_call(&mut self, base: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, task, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args: 3, request: Request::CallWithPrompt, spread: false, tail };
        let (tag, handler, procedure) = (frame.get(base), frame.get(base + 1), frame.get(base + 2));
        let Some(closure) = procedure.downcast::<Closure>(mc) else { return Err(exit) };
        if Delimited(mc).tag_of(tag).is_err() {
            return Err(exit);
        }
        let (end, link) = self.bottom_call(base, tail)?;
        if end > self.limit {
            return Err(exit);
        }
        Chains(mc).reify_running(self.stack, task, end, link)?;
        Delimited(mc).push(task, tag, handler)?;
        let callee = self.frames.frame(end).ok_or(Fault::Malformed)?;
        callee.set(CLOSURE, procedure);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let bottom = Link { tail, ..Link::BOTTOM }.value().ok_or(Fault::Malformed)?;
        self.enter(callee, end, closure, Call { base, argc: 0, rest: Value::NULL }, bottom)
    }

    /// Inner-loop fast path for `(abort tag value ...)` via [`prompts::Delimited::abortable`]: calls the
    /// prompt's closure handler at the stack base when no winders run. Exits to the outer loop
    /// otherwise.
    #[inline(never)]
    fn abort_call(&mut self, base: u8, args: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, task, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args, request: Request::Abort, spread: false, tail };
        if task.park_base(mc) != 0 {
            return Err(exit);
        }
        let Some(found) = Delimited(mc).abortable(task, frame.get(base))? else { return Err(exit) };
        let (handler, argc) = (found.handler, args - 1);
        // The abort drops this frame and its callers. A fault after it would be raised in a frame that is gone, so a handler
        // that refuses the values is left to the outer loop.
        if !self.takes(handler, argc, Value::NULL) {
            return Err(exit);
        }
        Delimited(mc).abort_to(task, &found);
        let at = self.stack.base();
        let callee = self.frames.frame(at).ok_or(Fault::Malformed)?;
        // The callee's registers are at or below the values. So each value is read before a write can reach it.
        for index in 0..argc {
            callee.set(ARGS + index, frame.get(base + 1 + index));
        }
        callee.set(CLOSURE, Value::object(mc, handler));
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let bottom = Link::BOTTOM.value().ok_or(Fault::Malformed)?;
        self.enter(callee, at, handler, Call { base, argc, rest: Value::NULL }, bottom)
    }

    /// Inner-loop fast path for `co/resume` and `co/yield`: parks the current task in place (see
    /// [`Outer::park`](crate::machine::Outer)) and switches directly to the target's parked frame
    /// when passing 0–1 register values between plainly parked tasks. Exits to the outer loop
    /// otherwise.
    ///
    /// After [`Stack::resume_frame`], the previous task's segment is heap-visible and must not be
    /// written to through unbarriered frame writes.
    #[inline(never)]
    fn switch_task(&mut self, base: u8, args: u8, request: Request, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, from, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args, request, spread: false, tail };
        let resuming = request == Request::Resume;
        let (to, passed) = if resuming && (1..=2).contains(&args) {
            let Some(co) = Coroutine::task_of(mc, frame.get(base)) else { return Err(exit) };
            if Coroutine(co).state(mc) != coroutine::PENDING || co.body(mc) != Value::FALSE || co.segment(mc).is_none() {
                return Err(exit);
            }
            (co, args - 1)
        } else if request == Request::Yield && args <= 1 && Coroutine(from).state(mc) == coroutine::RUNNING {
            let Some(to) = Coroutine::task_of(mc, from.resumer(mc)) else { return Err(exit) };
            (to, args)
        } else {
            return Err(exit);
        };
        let parked = to.park_base(mc);
        if parked == 0 {
            return Err(exit);
        }
        let caller = if tail {
            Some(Link::of(frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?)
        } else {
            None
        };
        let Some((fp, at)) = Coroutine::place(self.fp, self.pc, base, caller) else { return Err(exit) };
        if fp.checked_sub(self.stack.base()).is_none_or(|below| below > coroutine::PARKED) {
            return Err(exit);
        }
        let value = if passed == 1 {
            Some(frame.get(base + args - 1))
        } else {
            None
        };
        if !Coroutine(from).park(mc, fp, at) {
            return Err(exit);
        }
        Coroutine(from).leave(mc, self.stack)?;
        let evicted = if resuming {
            Coroutine(to).mark_resumed(mc, from, coroutine::RUNNING);
            None
        } else {
            Coroutine(from).mark_suspended(mc, to);
            Coroutine(self.recent.root).keep_idle(mc, from, self.recent.idle).map_err(Fault::from)?
        };
        let segment = to.segment(mc).ok_or(Fault::Malformed)?;
        let (fp, pc) = (to.park_fp(mc) as usize, to.park_pc(mc) as usize);
        let (frame, len) = self.stack.resume_frame(mc, segment, to.base(mc) as usize, fp).ok_or(Fault::Malformed)?;
        // The stack is on the other task's segment now. The task and its frame follow at once, so a fault from here on is raised in the
        // task that the stack runs.
        to.set_park_base(mc, 0);
        (self.cx.frame, self.cx.task, self.fp, self.pc) = (frame, to, fp, pc);
        self.limit = len.saturating_sub(WINDOW);
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        self.switch(closure)?;
        match value {
            Some(value) => self.cx.acc = value,
            None => (self.cx.acc, self.cx.values) = (Value::VALUES, Value::NULL),
        }
        // Compacting an evicted coroutine allocates, so it can run out of memory. It comes last, when the other task is fully running.
        if let Some(task) = evicted
            && let Some(segment) = Coroutine(task).compact(mc)?
        {
            Coroutine(to).give(mc, segment);
        }
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(())
    }

    /// Returns the hint slots of the running code and the index of the first slot of hint `hint`. Fails with [`Fault::Malformed`] if the code has no such hint. See [`crate::objects::Hints`].
    fn hints(&self, hint: u16) -> Result<(Slots<'gc>, usize), Fault> {
        self.cx.hint(hint).ok_or(Fault::Malformed)
    }

    /// Records in the hint at `slot` that the running instruction found its key at `found`, the place that the lookup returned. The new place becomes the first place of the hint.
    ///
    /// It replaces a place that is not used yet, or the place remembered for the same shape, which is now out of date. If there is neither, the oldest place is dropped.
    fn cache_place(&self, hints: Slots<'gc>, slot: usize, found: Place<'gc>) {
        let mc = self.cx.mc;
        let shape = found.shape.map_or(Value::FALSE, |shape| shape.value(mc));
        let position = Value::fixnum(found.position as i64).unwrap_or(Value::FALSE);
        self.cache_hint_entry(hints, slot, shape, position);
    }

    /// Makes `shape` and `position` the first place of the hint at `slot`, as [`Run::cache_place`] describes. `position` is a position, or
    /// [`Hints::absent`] for a shape that does not have the key.
    fn cache_hint_entry(&self, hints: Slots<'gc>, slot: usize, shape: Value<'gc>, position: Value<'gc>) {
        let mc = self.cx.mc;
        // Nothing is written if the first place already holds this shape and position.
        if hints.get(slot) == shape && hints.get(slot + 1) == position {
            return;
        }
        let mut replaced = HINT_WAYS - 1;
        for way in 0..HINT_WAYS {
            let place = slot + 2 * way;
            let unused = hints.get(place + 1) == Value::FALSE;
            let same_shape = shape != Value::FALSE && hints.get(place) == shape;
            let same_place = hints.get(place) == shape && hints.get(place + 1) == position;
            if unused || same_shape || same_place {
                replaced = way;
                break;
            }
        }
        // The places before the replaced one move down by one.
        for way in (1..=replaced).rev() {
            let place = slot + 2 * way;
            hints.set(mc, place, hints.get(place - 2));
            hints.set(mc, place + 1, hints.get(place - 1));
        }
        hints.set(mc, slot, shape);
        hints.set(mc, slot + 1, position);
    }

    /// Slow path for [`Op::TableRefHinted`]: validates the table and delegates to [`Run::table_ref_missed`].
    #[inline(never)]
    fn table_ref(&mut self, dst: u8, table: u8, default: Option<u8>, hint: u16) -> Result<(), Fault> {
        let frame = self.cx.frame;
        let table = Table::of(frame.get(table)).ok_or(Fault::WrongType)?;
        let (hints, slot) = self.hints(hint)?;
        let missing = default.map_or(Value::FALSE, |default| frame.get(default));
        self.table_ref_missed(dst, table, hints.get(slot + HINT_KEY), missing, hints, slot)
    }

    /// Probes remaining hint ways, falls back to searching `table` (returning `missing` if absent),
    /// and updates the inline cache.
    fn table_ref_missed(&mut self, dst: u8, table: Table<'gc>, key: Value<'gc>, missing: Value<'gc>, hints: Slots<'gc>, slot: usize) -> Result<(), Fault> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        // A table without a shape is `#f` here, as a place without a shape is.
        let shape = table.shape(mc).map_or(Value::FALSE, |shape| shape.value(mc));
        // The position that the hint remembers for the shape of this table. A new external table of that shape has the key there, though its value has not been read yet. For a table without a shape, it is the position where the key was in the last such table. The search tries it first and compares the key by value, so a long string key that is another object than the constant is found without hashing.
        let mut known = None;
        for way in 0..HINT_WAYS {
            let place = slot + 2 * way;
            // Places are filled from the first on, so the places after an unused one are unused too.
            if hints.get(place + 1) == Value::FALSE {
                break;
            }
            let position = Hints::position(hints.get(place + 1));
            if way > 0
                && let Some(value) = table.get_hinted(mc, key, position, hints.get(place))
            {
                frame.set(dst, value);
                return Ok(());
            }
            if hints.get(place) == shape {
                known = Some(position);
                break;
            }
        }
        self.charge_rebuild(table)?;
        let value = match table.find_from(mc, key, known.unwrap_or(0))? {
            Some((found, value)) => {
                // A place that already has this position for the table's shape is left as it is. Every place of a hint came from a lookup, so a place that is left costs at most a search later.
                if known != Some(found.position) {
                    self.cache_place(hints, slot, found);
                }
                value
            }
            None => missing,
        };
        // The search can allocate. A table rebuilds a stale index, and an external table caches each value it reads from its host.
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        frame.set(dst, value);
        Ok(())
    }

    /// Slow path for [`Op::TableHasHinted`]: probes remaining hint ways, then searches `table` and
    /// caches either the found slot or an [`absent`] negative entry for shapes that lack the key.
    /// External tables use `table.has` directly to avoid fetching the value from the host.
    #[inline(never)]
    fn table_has(&mut self, dst: u8, table: u8, hint: u16) -> Result<(), Fault> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let table = Table::of(frame.get(table)).ok_or(Fault::WrongType)?;
        let (hints, slot) = self.hints(hint)?;
        let key = hints.get(slot + HINT_KEY);
        for way in 1..HINT_WAYS {
            let place = slot + 2 * way;
            // Places are filled from the first on, so the places after an unused one are unused too.
            if hints.get(place + 1) == Value::FALSE {
                break;
            }
            if hints.get(place + 1) == Hints::absent() {
                if table.is_shaped(mc, hints.get(place)) {
                    frame.set(dst, Value::FALSE);
                    return Ok(());
                }
            } else if table.get_hinted(mc, key, Hints::position(hints.get(place + 1)), hints.get(place)).is_some() {
                frame.set(dst, Value::TRUE);
                return Ok(());
            }
        }
        self.charge_rebuild(table)?;
        let has = if table.is_external() {
            table.has(mc, key)?
        } else {
            match table.find(mc, key)? {
                Some((found, _)) => {
                    self.cache_place(hints, slot, found);
                    true
                }
                None => {
                    // A table can lack a key that its shape has: the key was removed from the table. Only a key that the shape itself lacks is
                    // remembered as absent, because that holds for every table of the shape.
                    if let Some(shape) = table.shape(mc)
                        && shape.position(mc, key)?.is_none()
                    {
                        self.cache_hint_entry(hints, slot, shape.value(mc), Hints::absent());
                    }
                    false
                }
            }
        };
        // The search can allocate: a table rebuilds a stale index.
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let result = if has {
            Value::TRUE
        } else {
            Value::FALSE
        };
        frame.set(dst, result);
        Ok(())
    }

    /// Finishes a table write for [`Op::TableSetHinted`], as [`Run::table_ref`] finishes a read.
    #[inline(never)]
    fn table_set(&mut self, dst: u8, table: u8, value: u8, hint: u16) -> Result<(), Fault> {
        let frame = self.cx.frame;
        let (table, value) = (Table::of(frame.get(table)).ok_or(Fault::WrongType)?, frame.get(value));
        let (hints, slot) = self.hints(hint)?;
        self.table_set_missed(table, hints.get(slot + HINT_KEY), value, hints, slot)?;
        frame.set(dst, Value::VOID);
        Ok(())
    }

    /// Does the work of [`Run::table_set`]. The other places of the hint are tried, then the key is set as a field, and the hint is set to where the key is.
    fn table_set_missed(&mut self, table: Table<'gc>, key: Value<'gc>, value: Value<'gc>, hints: Slots<'gc>, slot: usize) -> Result<(), Fault> {
        let mc = self.cx.mc;
        for way in 1..HINT_WAYS {
            let place = slot + 2 * way;
            // Places are filled from the first on, so the places after an unused one are unused too.
            if hints.get(place + 1) == Value::FALSE {
                break;
            }
            if table.set_hinted(mc, key, Hints::position(hints.get(place + 1)), hints.get(place), value) {
                return Ok(());
            }
        }
        self.charge_rebuild(table)?;
        // The key of a hinted write is a constant, so it is a field name even if it is not a symbol. A table with a shape that lacks the key moves to the shape with the key added, and the hint then remembers that shape. An external table returns no position.
        if let Some(found) = table.set_field(mc, key, value)? {
            self.cache_place(hints, slot, found);
        }
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(())
    }

    /// Finishes a dot read for [`Op::DotRefHinted`]. The instruction tried the first place of its hint, and that place did not have the field.
    /// A table is searched as [`Run::table_ref`] searches it, with `#nil` for a key that it does not have. A struct's field is found as
    /// [`Run::dot_field`] finds it.
    #[inline(never)]
    fn dot_ref(&mut self, dst: u8, object: u8, hint: u16, owner: u16) -> Result<(), Fault> {
        let value = self.cx.frame.get(object);
        let (hints, slot) = self.hints(hint)?;
        if let Some(table) = Table::of(value) {
            return self.table_ref_missed(dst, table, hints.get(slot + HINT_KEY), Value::NIL, hints, slot);
        }
        let (instance, field) = self.dot_field(value, hints, slot, owner, false)?;
        self.cx.frame.set(dst, instance.items(self.cx.mc).get(field));
        Ok(())
    }

    /// Finishes [`Op::StructMetaRefHinted`] after a miss in the first way. A later way that has the type moves to the front. Otherwise
    /// the entry is looked up and, if final, takes the front way, and the last way is dropped.
    ///
    /// The entry for an instance is always final: a struct form sets the meta table before it defines the constructors.
    #[inline(never)]
    fn meta_ref(&mut self, dst: u8, object: u8, hint: u16) -> Result<(), Fault> {
        let mc = self.cx.mc;
        let (hints, slot) = self.hints(hint)?;
        let value = self.cx.frame.get(object);
        let instance = value.downcast::<Struct>(mc).is_some();
        let kind = Structs(mc).meta_type(value)?;
        let tag = Value::object(mc, kind);
        let mut from = HINT_WAYS - 1;
        let mut found = None;
        for way in 0..HINT_WAYS {
            if hints.get(slot + 2 * way) == tag {
                (from, found) = (way, Some(hints.get(slot + 2 * way + 1)));
                break;
            }
        }
        let (entry, last) = match found {
            Some(entry) => (entry, true),
            None => Structs(mc).meta_entry(kind, hints.get(slot + HINT_KEY))?,
        };
        if last || instance {
            for way in (0..from).rev() {
                let place = slot + 2 * way;
                hints.set(mc, place + 2, hints.get(place));
                hints.set(mc, place + 3, hints.get(place + 1));
            }
            hints.set(mc, slot, tag);
            hints.set(mc, slot + 1, entry);
        }
        self.cx.frame.set(dst, entry);
        Ok(())
    }

    /// Finishes a dot write for [`Op::DotSetHinted`], as [`Run::dot_ref`] finishes a read.
    #[inline(never)]
    fn dot_set(&mut self, dst: u8, object: u8, value: u8, hint: u16, owner: u16) -> Result<(), Fault> {
        let frame = self.cx.frame;
        let (target, value) = (frame.get(object), frame.get(value));
        let (hints, slot) = self.hints(hint)?;
        if let Some(table) = Table::of(target) {
            self.table_set_missed(table, hints.get(slot + HINT_KEY), value, hints, slot)?;
        } else {
            let (instance, field) = self.dot_field(target, hints, slot, owner, true)?;
            instance.items(self.cx.mc).set(self.cx.mc, field, value);
        }
        frame.set(dst, Value::VOID);
        Ok(())
    }

    /// Resolves the struct field named by the hint at `slot` after a way-0 miss: checks remaining
    /// ways, then looks up by name via [`structs::Structs::field_named`] using the owner token at `owner`
    /// (offset from the end of `hints`), checking mutability when `set` is true, and caches the hit.
    fn dot_field(&self, value: Value<'gc>, hints: Slots<'gc>, slot: usize, owner: u16, set: bool) -> Result<(Gc<'gc, Struct>, usize), Fault> {
        let mc = self.cx.mc;
        let instance = value.downcast::<Struct>(mc).ok_or(Fault::WrongType)?;
        let kind = instance.kind(mc).ok_or(Fault::WrongType)?;
        let shape = Value::object(mc, kind);
        let mut found = None;
        for way in 1..HINT_WAYS {
            let place = slot + 2 * way;
            if hints.get(place) == shape {
                found = Some(Hints::position(hints.get(place + 1)));
                break;
            }
        }
        let field = match found {
            Some(field) => field,
            None => {
                let token = hints.len().checked_sub(1 + usize::from(owner)).map(|at| hints.get(at)).ok_or(Fault::Malformed)?;
                let field = Structs(mc).field_named(kind, hints.get(slot + HINT_KEY), token).ok_or(Fault::NoField)?;
                if set {
                    Structs(mc).dot_assignable(kind, field)?;
                }
                field
            }
        };
        if field >= instance.items(mc).len() {
            return Err(Fault::Malformed);
        }
        self.cache_hint_entry(hints, slot, shape, Value::fixnum(field as i64).ok_or(Fault::OutOfRange)?);
        Ok((instance, field))
    }

    /// Spends the fuel for rebuilding the index of `table`, if the next access will rebuild it. See `Table::is_stale`.
    fn charge_rebuild(&mut self, table: Table<'gc>) -> Result<(), Fault> {
        if table.is_stale(self.cx.mc) {
            self.cx.fuel.spend_work(self.cx.mc, table.len(self.cx.mc) as u64)?;
        }
        Ok(())
    }

    /// Closes or resets the coroutine in register `base` if it has ended. Such a coroutine holds nothing,
    /// so there is nothing to unwind and no task to switch to. Returns the result of the request, which
    /// is void for a close and the coroutine for a reset. Returns `None` if the outer loop has to
    /// handle the request.
    #[inline(never)]
    fn ended(&mut self, base: u8, args: u8, request: Request) -> Option<Value<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let coroutine = frame.get(base);
        let task = Coroutine::task_of(mc, coroutine)?;
        if !matches!(Coroutine(task).state(mc), coroutine::DEAD | coroutine::FAILED) {
            return None;
        }
        if request == Request::Close {
            return if args == 1 {
                Some(Value::VOID)
            } else {
                None
            };
        }
        let thunk = frame.get(base + 1);
        if args != 2 || !ragwort_vm_core::Procedures(mc).is_procedure(thunk) {
            return None;
        }
        Coroutine(task).reset(mc, thunk);
        Some(coroutine)
    }

    /// Calls the procedure in register `base` with the values in the accumulator, which the last call
    /// returned. One value is moved into the first argument register. A list of values becomes the
    /// call's rest list, and argument binding spreads it.
    #[inline(never)]
    fn received(&mut self, base: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let acc = self.cx.acc;
        let call = if acc == Value::VALUES {
            let values = std::mem::replace(&mut self.cx.values, Value::NULL);
            match Context::placed(values) {
                // The last call left its values in registers. They are the arguments, and mostly they are in place already.
                Some((first, count)) => {
                    let call = Call { base, argc: count, rest: Value::NULL };
                    call.fits()?;
                    let frame = self.cx.frame;
                    let args = base + ARGS;
                    if first > args {
                        for index in 0..count {
                            frame.set(args + index, frame.get(first + index));
                        }
                    } else if first < args {
                        for index in (0..count).rev() {
                            frame.set(args + index, frame.get(first + index));
                        }
                    }
                    self.cx.acc = Value::VOID;
                    call
                }
                None => Call { base, argc: 0, rest: values },
            }
        } else {
            let call = Call { base, argc: 1, rest: Value::NULL };
            call.fits()?;
            self.cx.frame.set(base + ARGS, acc);
            call
        };
        if tail {
            self.tail_call(call)
        } else {
            self.call(call, false)
        }
    }

    /// Fast-path `with-mark` in tail position when the current frame already owns a mark boundary
    /// (bottom frame or `link.marks` set). Returns `None` otherwise so the outer loop can reify
    /// caller frames first.
    #[inline(never)]
    fn tail_mark(&mut self, base: u8, args: u8) -> Result<Option<Call<'gc>>, Fault> {
        let (mc, frame, task) = (self.cx.mc, self.cx.frame, self.cx.task);
        let link = Link::of(frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?;
        let under = if link.is_bottom() {
            Chains(mc).restored(task.chain(mc))
        } else if link.marks {
            let caller = self.fp.checked_sub(usize::from(link.base)).and_then(|caller| self.frames.frame(caller)).ok_or(Fault::Malformed)?;
            caller.get(Kept::under(usize::from(link.base), 0)?.marks as u8)
        } else {
            return Ok(None);
        };
        let (key, value, call) = (frame.get(base), frame.get(base + 1), Call { base: base + 2, argc: args - 3, rest: Value::NULL });
        task.set_attachments(mc, Chains(mc).marked(task.attachments(mc), under, key, value)?);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(Some(call))
    }

    /// Fast-path `keyword-apply` lowering to a direct call to the keyword procedure's core closure
    /// (keyword values in canonical order with [`Value::UNSUPPLIED`] for omitted optionals, followed
    /// by positional arguments). Returns `None` without modifying registers if validation fails,
    /// keywords exceed [`KEYWORDS`], or the laid-out call exceeds `WINDOW`.
    #[inline(never)]
    fn keyword_call(&mut self, base: u8, args: u8) -> Option<Call<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let callee = frame.get(base).downcast::<KeywordProcedure>(mc)?;
        let core = callee.core(mc);
        let closure = core.downcast::<Closure>(mc)?;
        let pairs = Pairs::new(mc);
        let (mut given, mut values) = (frame.get(base + 1), frame.get(base + 2));
        let mut passed = [Value::UNSUPPLIED; KEYWORDS];
        let mut count = 0;
        for accepted in pairs.elements(callee.keywords(mc)) {
            if count == KEYWORDS {
                return None;
            }
            match (Pair::of(given), Pair::of(values)) {
                (Some(keyword), Some(value)) if keyword.head(mc) == accepted => {
                    passed[count] = value.head(mc);
                    (given, values) = (keyword.tail(mc), value.tail(mc));
                }
                _ if pairs.elements(callee.required(mc)).any(|required| required == accepted) => return None,
                _ => {}
            }
            count += 1;
        }
        // Keywords that are left over are unknown to the procedure or out of order.
        if given != Value::NULL || values != Value::NULL {
            return None;
        }
        // The positional arguments are in the registers after the three operands, and the last register holds the list of the rest.
        let positional = usize::from(args) - 4;
        let rest = frame.get(base + args - 1);
        if !self.takes(closure, (count + positional) as u8, rest) {
            return None;
        }
        // The core is placed in the register just below its first argument. Up to two keyword values fit in the registers of the `keyword-apply` operands. Each further keyword value shifts the positional arguments up by one register.
        let shift = count.saturating_sub(2);
        let core_at = usize::from(base) + 2 + shift - count;
        if core_at + 1 + count + positional > WINDOW {
            return None;
        }
        let first = usize::from(base) + 3;
        if shift > 0 {
            for i in (0..positional).rev() {
                frame.set((first + shift + i) as u8, frame.get((first + i) as u8));
            }
        }
        frame.set(core_at as u8, core);
        for (i, &value) in passed[..count].iter().enumerate() {
            frame.set((core_at + 1 + i) as u8, value);
        }
        Some(Call { base: core_at as u8, argc: (count + positional) as u8, rest })
    }

    /// Returns the arguments that the first-class `apply` passes on, as one list. `operands` is the list of its arguments after the procedure: some leading arguments, then a proper list. The result is the leading arguments followed by the elements of that list.
    ///
    /// Returns `None` for operands of any other shape, and for more than [`LEADING`] leading arguments. The outer loop then runs the request and reports any error.
    #[inline(never)]
    fn applied(&mut self, operands: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
        let (mc, pairs) = (self.cx.mc, Pairs::new(self.cx.mc));
        let Some(mut cell) = Pair::of(operands) else { return Ok(None) };
        let mut leading = [Value::VOID; LEADING];
        let mut count = 0;
        while let Some(next) = Pair::of(cell.tail(mc)) {
            if count == LEADING {
                return Ok(None);
            }
            leading[count] = cell.head(mc);
            count += 1;
            cell = next;
        }
        let mut rest = cell.head(mc);
        if cell.tail(mc) != Value::NULL || !pairs.is_list(rest) {
            return Ok(None);
        }
        for &value in leading[..count].iter().rev() {
            rest = pairs.cons(value, rest)?.value(mc);
        }
        if count > 0 && mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(Some(rest))
    }

    /// Performs a non-tail marked call for `with-mark`. Sets the active mark, and offsets the new frame by `SAVED_MARKS` past `base`
    /// to save the previous marks below it. Marked `#[inline(never)]` to prevent bloat in the common call path.
    #[inline(never)]
    fn marked_call(&mut self, base: u8, args: u8, request: Request) -> Result<(), Exit<'gc>> {
        let (mc, frame, task) = (self.cx.mc, self.cx.frame, self.cx.task);
        let (procedure, argc) = (frame.get(base + 2), args - 3);
        let call = Call { base: base + SAVED_MARKS, argc, rest: Value::NULL };
        call.fits()?;
        let takes = procedure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).is_some_and(|code| code.arity(mc) == i64::from(argc));
        if !takes || self.fp + usize::from(call.base) > self.limit {
            return Err(Exit::Request { base, args, request, spread: false, tail: false });
        }
        let (pairs, saved) = (Pairs::new(mc), task.attachments(mc));
        let (key, value) = (frame.get(base), frame.get(base + 1));
        let mark = pairs.cons(key, value).map_err(Fault::from)?.value(mc);
        let marks = pairs.cons(mark, saved).map_err(Fault::from)?.value(mc);
        let kept = Kept::under(usize::from(call.base), 0)?;
        frame.set(call.base, procedure);
        frame.set(kept.marks as u8, saved);
        task.set_attachments(mc, marks);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        self.call(call, true)
    }
}

/// The parts of a closure's code in a [`Procedure`].
#[derive(Clone, Copy)]
struct Parts<'gc> {
    code: Gc<'gc, Bytecode>,
    ops: &'gc [Op],
    constants: Constants<'gc>,
    variables: Option<Slots<'gc>>,
    arity: i64,
    link: u8,
    clauses: Option<&'gc Clauses>,
}

/// The number of closures that [`Recent`] keeps loaded, in sets of [`WAYS`] entries.
/// The cache is built at the start of each run, so a larger one costs more than it saves.
const LOADED: usize = 16;
const WAYS: usize = 4;
/// The number of codes whose parts [`Recent`] keeps.
const CODES: usize = 4;

/// Per-run inner-loop cache: the closures loaded last and coroutine idle-list parameters.
/// The closures are in sets of [`WAYS`] entries, chosen by a hash of the closure.
///
/// The context refers to the entry of the running closure. Neither a closure's code nor its upvalue slots change, so an entry stays
/// right for the whole step. An entry is loaded again in place, through its cells, and never while the context refers to it.
pub(crate) struct Recent<'gc> {
    loaded: [OnceCell<Loaded<'gc>>; LOADED],
    /// Counts the closures loaded, to pick the entry that the next one replaces in its set.
    turn: Cell<usize>,
    /// The parts of the codes that were loaded last.
    codes: [Cell<Option<Parts<'gc>>>; CODES],
    /// Root task owning the idle coroutine list (see [`Coroutine::keep_idle`]).
    root: Gc<'gc, Task>,
    /// Max idle coroutines retained.
    idle: usize,
}

impl<'gc> Recent<'gc> {
    pub(crate) fn new(root: Gc<'gc, Task>, idle: usize) -> Self {
        Recent { loaded: [const { OnceCell::new() }; LOADED], turn: Cell::new(0), codes: [const { Cell::new(None) }; CODES], root, idle }
    }

    /// Returns the entry that holds `closure`, loading it first if needed. A load never replaces entry `keep`.
    #[inline(always)]
    fn find(&self, mc: &Mutation<'gc>, closure: Gc<'gc, Closure>, keep: usize) -> Result<usize, Fault> {
        // Fibonacci hashing spreads closures that were allocated one after another.
        let set = (closure.region_index().wrapping_mul(0x9E37_79B9) >> 30) as usize * WAYS;
        let ways = self.loaded.get(set..set + WAYS).unwrap_or_default();
        for (way, entry) in ways.iter().enumerate() {
            if let Some(loaded) = entry.get()
                && loaded.closure() == closure.region_index()
            {
                return Ok(set + way);
            }
        }
        self.fill(mc, closure, set, keep)
    }

    /// Returns entry `at`, which [`Recent::find`] gave.
    #[inline(always)]
    fn at(&self, at: usize) -> Result<&Loaded<'gc>, Fault> {
        self.loaded[at % LOADED].get().ok_or(Fault::Malformed)
    }

    /// Loads `closure` into an entry of the set that starts at `set` other than `keep`, and returns the entry.
    #[inline(never)]
    fn fill(&self, mc: &Mutation<'gc>, closure: Gc<'gc, Closure>, set: usize, keep: usize) -> Result<usize, Fault> {
        let code = closure.code(mc).ok_or(Fault::Malformed)?;
        let Parts { ops, constants, variables, arity, link, clauses, .. } = self.parts(mc, code)?;
        let turn = self.turn.get();
        self.turn.set(turn.wrapping_add(1));
        let mut at = (set + turn % WAYS) % LOADED;
        if at == keep {
            at = (set + (turn + 1) % WAYS) % LOADED;
        }
        let procedure = Procedure { closure: closure.region_index(), code, ops, constants, variables, upvalues: closure.items(mc), arity, link, clauses };
        match self.loaded[at].get() {
            Some(loaded) => loaded.set(procedure),
            None => {
                self.loaded[at].get_or_init(|| Loaded::new(procedure));
            }
        }
        Ok(at)
    }

    /// Returns the parts of `code`. Code that is not among the last [`CODES`] is loaded, and it replaces one of them.
    /// Closures made by one lambda share their code, such as the bodies of many coroutines, so this hits where [`Recent::find`] misses.
    fn parts(&self, mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Result<Parts<'gc>, Fault> {
        for parts in &self.codes {
            if let Some(parts) = parts.get()
                && parts.code == code
            {
                return Ok(parts);
            }
        }
        let ops = code.ops(mc).ok_or(Fault::Malformed)?;
        let constants = Constants::of(code.constants(mc)).ok_or(Fault::Malformed)?;
        let clauses = Linkage(mc).clauses_of(code)?;
        let arity = code.arity(mc);
        let link = match clauses {
            Some(clauses) => clauses.link(),
            None => frame::Link::slot(arity),
        };
        let variables = code.module(mc).map(|module| module.items(mc));
        let parts = Parts { code, ops, constants, variables, arity, link, clauses };
        self.codes[self.turn.get() % CODES].set(Some(parts));
        Ok(parts)
    }
}

/// Binds call arguments to the parameters of the closure in a frame.
pub(crate) trait Bind<'gc> {
    fn bind(self, mc: &Mutation<'gc>, arity: i64, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<(), Fault>;
    fn bind_clause(self, mc: &Mutation<'gc>, clauses: &Clauses, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<u32, Fault>;
    fn bind_slow(self, mc: &Mutation<'gc>, arity: i64, argc: u8, rest: Value<'gc>) -> Result<(), Fault>;
    fn bind_spread(self, mc: &Mutation<'gc>, shape: Shape, argc: u8, rest: Value<'gc>) -> Result<(), Fault>;
}

impl<'gc> Bind<'gc> for Frame<'_, 'gc> {
    /// Binds `argc` register arguments starting at `ARGS` followed by elements of `rest` to match `arity`.
    /// If allocating the rest list triggers a GC step threshold, the run will pause at the next call or
    /// jump.
    #[inline(always)]
    fn bind(self, mc: &Mutation<'gc>, arity: i64, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<(), Fault> {
        if arity == i64::from(argc) && argc <= MAX_PARAMS && rest == Value::NULL {
            return Ok(());
        }
        self.bind_slow(mc, arity, argc, rest)?;
        if mc.step_due() {
            fuel.pause();
        }
        Ok(())
    }

    /// Binds the arguments for the first of `clauses` that takes them, and returns the instruction where that clause starts.
    #[inline(always)]
    fn bind_clause(self, mc: &Mutation<'gc>, clauses: &Clauses, argc: u8, rest: Value<'gc>, fuel: &mut Fuel) -> Result<u32, Fault> {
        let given = if rest == Value::NULL {
            u64::from(argc)
        } else {
            Pairs::new(mc).list_len(rest).ok_or(Fault::WrongType)? + u64::from(argc)
        };
        let clause = clauses.of_count(given).ok_or(Fault::Arity)?;
        self.bind(mc, clause.arity, argc, rest, fuel)?;
        Ok(clause.pc)
    }

    #[inline(never)]
    fn bind_slow(self, mc: &Mutation<'gc>, arity: i64, mut argc: u8, mut rest: Value<'gc>) -> Result<(), Fault> {
        if arity == Shape::NONE {
            return Err(Fault::Arity);
        }
        let shape = Shape::of(arity);
        if shape.slots() > u64::from(MAX_PARAMS) {
            return self.bind_spread(mc, shape, argc, rest);
        }
        let (required, fixed) = shape.counts()?;
        while argc < fixed {
            let item = match Pair::of(rest) {
                Some(pair) => {
                    rest = pair.tail(mc);
                    pair.head(mc)
                }
                None if rest != Value::NULL => return Err(Fault::WrongType),
                None if argc < required => return Err(Fault::Arity),
                None => Value::UNSUPPLIED,
            };
            self.set(ARGS + argc, item);
            argc += 1;
        }
        if !shape.rest {
            return if argc > fixed || Pair::of(rest).is_some() {
                Err(Fault::Arity)
            } else if rest != Value::NULL {
                Err(Fault::WrongType)
            } else {
                Ok(())
            };
        }
        // The remaining arguments become the tail of the rest parameter, so they must form a proper list. A pair stores whether it starts a proper list, so this check does not walk the list.
        let pairs = Pairs::new(mc);
        if !pairs.is_list(rest) {
            return Err(Fault::WrongType);
        }
        for i in (fixed..argc).rev() {
            rest = pairs.cons(self.get(ARGS + i), rest)?.value(mc);
        }
        self.set(ARGS + fixed, rest);
        Ok(())
    }

    /// Binds arguments for procedures with more parameters than `MAX_PARAMS`: places the first
    /// `MAX_PARAMS - 1` arguments into registers and collects remaining arguments into a rest list in
    /// the final register.
    #[inline(never)]
    fn bind_spread(self, mc: &Mutation<'gc>, shape: Shape, mut argc: u8, mut rest: Value<'gc>) -> Result<(), Fault> {
        // Procedures with optional parameters are constrained by the compiler to fit within `MAX_PARAMS`, so
        // optional parameters here indicate malformed bytecode.
        if shape.optional > 0 {
            return Err(Fault::Malformed);
        }
        let (variadic, slots) = (shape.rest, shape.slots());
        let keep = MAX_PARAMS - 1;
        while argc < keep {
            let fault = if rest == Value::NULL {
                Fault::Arity
            } else {
                Fault::WrongType
            };
            let pair = Pair::of(rest).ok_or(fault)?;
            self.set(ARGS + argc, pair.head(mc));
            (rest, argc) = (pair.tail(mc), argc + 1);
        }
        // The count is checked before the list is built, so a refused call leaves the arguments as they were.
        let pairs = Pairs::new(mc);
        let count = pairs.list_len(rest).ok_or(Fault::WrongType)? + u64::from(argc - keep);
        let required = slots - u64::from(variadic) - u64::from(keep);
        if count < required || (!variadic && count > required) {
            return Err(Fault::Arity);
        }
        for i in (keep..argc).rev() {
            rest = pairs.cons(self.get(ARGS + i), rest)?.value(mc);
        }
        self.set(ARGS + keep, rest);
        Ok(())
    }
}
