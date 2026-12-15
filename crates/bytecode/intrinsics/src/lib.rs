//! Runs the intrinsics and the machine operations of the VM. See [`Run`], [`Apply`] and [`RunMachine`]. The code of an
//! intrinsic is in `ragwort-common-intrinsics`. This crate adds the small fast paths of the loop, and the machine operations,
//! which read the running task.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::pair::Pair;

use ragwort_bytecode_core::Context;
use ragwort_bytecode_core::objects::{self, Task, TaskFields};
use ragwort_common_core::Fuel;
use ragwort_common_core::objects::Condition;
use ragwort_common_core::operands::Registers;
use ragwort_common_core::{Fault, MachineOp, Operands};
use ragwort_bytecode_state::coroutine::Coroutine;
use ragwort_bytecode_state::prompts::Delimited;
use ragwort_bytecode_state::report::{Reports, VmCode};
pub use ragwort_bytecode_core::Procedures;
pub use ragwort_bytecode_state::BytecodeOps;

pub use ragwort_common_intrinsics::{Def, Intrinsic, IntrinsicBackend, IntrinsicIndex, Needs, Test, ValueFns, simplify};

/// Bytecode VM backend for [`IntrinsicBackend`].
pub struct VmBackend;

impl IntrinsicBackend for VmBackend {
    #[inline(always)]
    fn kinds() -> &'static [ragwort_common_core::kind::Kind] {
        &ragwort_bytecode_core::kind::BYTECODE_KINDS
    }

    const CONTINUATION_TYPE: Option<u16> =
        Some(ragwort_common_types::layout::ObjectLayout::of::<objects::Continuation>().number);
}

/// Runs an intrinsic outside the loop, as the compiler does to fold a call.
pub trait Run {
    fn run<'gc>(self, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl Run for Intrinsic {
    /// Evaluates the intrinsic directly on slice `args` without an active VM frame, intended for compile-time constant folding.
    /// Callers are responsible for verifying whether the invocation is pure and foldable (e.g. operations creating or
    /// mutating boxes cannot be folded).
    #[inline]
    fn run<'gc>(self, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        self.run_outside::<VmBackend>(mc, args, fuel)
    }
}

/// The ways the loop runs an intrinsic.
pub trait Apply {
    fn exec<'gc>(self, cx: &mut Context<'_, 'gc>, base: u8, args: u8) -> Result<Value<'gc>, Fault>;
    fn exec1<'gc>(self, cx: &mut Context<'_, 'gc>, register: u8) -> Result<Value<'gc>, Fault>;
    fn small1<'gc>(self, mc: &Mutation<'gc>, operand: Value<'gc>) -> Option<Value<'gc>>;
    fn small<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<Value<'gc>>;
    fn small_test<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool>;
    fn test_directly<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool>;
    fn exec2<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8) -> Result<Value<'gc>, Fault>;
    fn exec3<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8, third: u8) -> Result<Value<'gc>, Fault>;
    fn apply<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl Apply for Intrinsic {
    /// Executes the intrinsic within execution context `cx`, reading `args` registers starting
    /// from frame register `base`. The caller must have verified that the registers reside within
    /// the frame and match the required arity. Deducts VM fuel for computationally intensive
    /// operations.
    #[inline(always)]
    fn exec<'gc>(self, cx: &mut Context<'_, 'gc>, base: u8, args: u8) -> Result<Value<'gc>, Fault> {
        let operands = Registers { frame: cx.frame, base, count: args };
        self.apply(cx.mc, operands, &mut cx.fuel)
    }

    /// Executes a unary intrinsic on operand register `register`, assuming the caller has verified
    /// the intrinsic accepts exactly one argument.
    #[inline(always)]
    fn exec1<'gc>(self, cx: &mut Context<'_, 'gc>, register: u8) -> Result<Value<'gc>, Fault> {
        let operands = [cx.frame.get(register)];
        self.apply(cx.mc, operands, &mut cx.fuel)
    }

    /// Returns the result of the intrinsic on one operand, for the instructions that take one
    /// operand. The intrinsics with this direct form are `car`, `cdr`, `null?`, `pair?`, `not` and `fixnum?`.
    ///
    /// Returns `None` if the intrinsic has no direct form, or if `car` or `cdr` gets no pair. The
    /// instruction then runs the intrinsic in the general way, which raises the error.
    #[inline(always)]
    fn small1<'gc>(self, mc: &Mutation<'gc>, operand: Value<'gc>) -> Option<Value<'gc>> {
        if !self.def().is_direct() {
            return None;
        }
        match self {
            Intrinsic::Car => Some(Pair::of(operand)?.head(mc)),
            Intrinsic::Cdr => Some(Pair::of(operand)?.tail(mc)),
            Intrinsic::IsNull => Some(Value::boolean(operand == Value::NULL)),
            Intrinsic::IsPair => Some(Value::boolean(Pair::of(operand).is_some())),
            Intrinsic::Not => Some(Value::boolean(operand.is_false())),
            Intrinsic::IsFixnum => Some(Value::boolean(operand.is_fixnum())),
            _ => None,
        }
    }

    /// Returns the result of the intrinsic on two simple operands, for the instructions that take
    /// two operands. The intrinsics with this direct form have the `DIRECT` flag. They are `+`,
    /// `-` and `*` of two small integers, their `fx` forms, `fxand`, `fxior` and `fxxor`, `string-cursor-after` and `string-builder-length-after` of a character, and the tests of
    /// [`Apply::small_test`].
    ///
    /// Returns `None` if the intrinsic has no direct form, if an operand is not simple enough,
    /// or if the result is not a small integer. The instruction then runs the intrinsic in the
    /// general way, which gives the same result.
    #[inline(always)]
    fn small<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<Value<'gc>> {
        if !self.def().is_direct() {
            return None;
        }
        match self {
            Intrinsic::Add | Intrinsic::FxAdd => left.fixnum_add(right),
            Intrinsic::Sub | Intrinsic::FxSub => left.fixnum_sub(right),
            Intrinsic::Mul | Intrinsic::FxMul => left.fixnum_mul(right),
            Intrinsic::FxAnd => Value::fixnum(left.as_fixnum()? & right.as_fixnum()?),
            Intrinsic::FxIor => Value::fixnum(left.as_fixnum()? | right.as_fixnum()?),
            Intrinsic::FxXor => Value::fixnum(left.as_fixnum()? ^ right.as_fixnum()?),
            Intrinsic::StringCursorAfter => {
                let (at, text) = left.as_cursor()?;
                Value::cursor(at + right.as_char()?.len_utf8(), text)
            }
            Intrinsic::StringBuilderLengthAfter => {
                // A negative length is refused by the general path.
                let length = left.as_fixnum()?;
                if length < 0 {
                    return None;
                }
                Value::fixnum(length + right.as_char()?.len_utf8() as i64)
            }
            _ => self.test_directly(left, right).map(Value::boolean),
        }
    }

    /// Returns the result of a test of two simple operands. The tests with this direct form are:
    ///
    /// - The numeric comparisons of two small integers, and their `fx` forms.
    /// - The comparisons of two characters.
    /// - `string-cursor=?` of two cursors.
    /// - `eq?`, which compares the value words.
    /// - `eqv?`. It holds for equal words, and fails for two different small integers.
    ///
    /// Returns `None` if the intrinsic is none of these, or if the operands need the general test.
    /// See [`Apply::small`].
    #[inline(always)]
    fn small_test<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        if !self.def().is_direct() {
            return None;
        }
        self.test_directly(left, right)
    }

    /// Returns the result of [`Apply::small_test`] for an intrinsic with the `DIRECT` flag.
    #[inline(always)]
    fn test_directly<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        Some(match self {
            Intrinsic::NumEq | Intrinsic::FxEq => left.as_fixnum()? == right.as_fixnum()?,
            Intrinsic::Lt | Intrinsic::FxLt => left.as_fixnum()? < right.as_fixnum()?,
            Intrinsic::Gt | Intrinsic::FxGt => left.as_fixnum()? > right.as_fixnum()?,
            Intrinsic::Le | Intrinsic::FxLe => left.as_fixnum()? <= right.as_fixnum()?,
            Intrinsic::Ge | Intrinsic::FxGe => left.as_fixnum()? >= right.as_fixnum()?,
            Intrinsic::Eq => left == right,
            Intrinsic::Eqv if left == right => true,
            Intrinsic::Eqv => {
                left.as_fixnum()?;
                right.as_fixnum()?;
                false
            }
            Intrinsic::StringCursorEq => left.as_cursor()? == right.as_cursor()?,
            Intrinsic::CharEq => left.as_char()? == right.as_char()?,
            Intrinsic::CharLt => left.as_char()? < right.as_char()?,
            Intrinsic::CharGt => left.as_char()? > right.as_char()?,
            Intrinsic::CharLe => left.as_char()? <= right.as_char()?,
            Intrinsic::CharGe => left.as_char()? >= right.as_char()?,
            _ => return None,
        })
    }

    /// Executes a binary intrinsic on operand registers `first` and `second`, assuming the caller
    /// has verified the intrinsic accepts exactly two arguments.
    #[inline(always)]
    fn exec2<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8) -> Result<Value<'gc>, Fault> {
        let operands = [cx.frame.get(first), cx.frame.get(second)];
        self.apply(cx.mc, operands, &mut cx.fuel)
    }

    /// Executes a ternary intrinsic on operand registers `first`, `second`, and `third`, assuming the
    /// caller has verified the intrinsic accepts exactly three arguments.
    #[inline(always)]
    fn exec3<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8, third: u8) -> Result<Value<'gc>, Fault> {
        let operands = [cx.frame.get(first), cx.frame.get(second), cx.frame.get(third)];
        self.apply(cx.mc, operands, &mut cx.fuel)
    }

    /// Evaluates the intrinsic on `operands`. It calls the entry point of its [`Def`] for the number of operands, so the loop
    /// holds no copy of the code.
    #[inline(always)]
    fn apply<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        self.fns::<VmBackend>().call(mc, fuel, operands)
    }
}

/// The way the loop runs a machine operation.
pub trait RunMachine {
    fn run_machine<'gc>(self, cx: &mut Context<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault>;
}

impl RunMachine for MachineOp {
    /// Runs the operation on `operands`, which the caller has checked are as many as it takes, in the running task of `cx`.
    #[inline(never)]
    fn run_machine<'gc>(self, cx: &mut Context<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = cx.mc;
        let task = cx.task;
        let fuel = &mut cx.fuel;
        Ok(match self {
            MachineOp::MarkValue => Delimited(mc).mark(task, operands.get(0), operands.get(1))?,
            MachineOp::Running => Value::object(mc, task),
            MachineOp::SetWinders => {
                let winders = operands.get(0);
                Machines::check_winders(mc, task, winders, fuel)?;
                task.set_winders(mc, winders);
                Value::VOID
            }
            MachineOp::Winders => task.winders(mc),
            MachineOp::MakeWinder => fuel.made(mc, Value::object(mc, objects::Winder::new(mc, operands.get(0), operands.get(1))?)),
            MachineOp::MakeCoroutine => {
                let body = operands.get(0);
                if !Procedures(mc).is_procedure(body) {
                    return Err(Fault::WrongType);
                }
                fuel.made(mc, Value::object(mc, Coroutine::pending(mc, body)?))
            }
            MachineOp::CoroutineState => {
                let co = Coroutine::task_of(mc, operands.get(0)).ok_or(Fault::WrongType)?;
                Value::fixnum(i64::from(Coroutine(co).status(mc))).expect("states are fixnums")
            }
            MachineOp::ErrorObjectIrritants => Reports(mc, VmCode).irritants(Machines::condition(mc, operands.get(0))?),
            MachineOp::ErrorObjectWho => fuel.made(mc, Reports(mc, VmCode).who(Machines::condition(mc, operands.get(0))?)?),
            MachineOp::ErrorObjectTraceback => fuel.made(mc, Reports(mc, VmCode).traceback(Machines::condition(mc, operands.get(0))?)?),
        })
    }
}

/// Helpers of the machine operations.
struct Machines;

impl Machines {
    /// Returns `value` as a condition, or [`Fault::WrongType`].
    fn condition<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Gc<'gc, Condition>, Fault> {
        value.downcast::<Condition>(mc).ok_or(Fault::WrongType)
    }

    /// Checks that `winders` is a proper list of winders, so that it can replace the winders of `task`. The VM stops the run
    /// with [`Fault::Malformed`] if it finds anything else there.
    ///
    /// The lists that `dynamic-wind` sets need no walk: one more winder on the task's list, or the rest of that list. Any other
    /// list costs one unit of fuel for each pair that is walked.
    fn check_winders<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, winders: Value<'gc>, fuel: &mut Fuel) -> Result<(), Fault> {
        let current = task.winders(mc);
        if winders == Value::NULL || winders == current {
            return Ok(());
        }
        if let Some(cell) = Pair::of(winders)
            && cell.tail(mc) == current
        {
            if cell.head(mc).downcast::<objects::Winder>(mc).is_none() {
                return Err(Fault::WrongType);
            }
            return Ok(());
        }
        // A tail of the task's list was checked when it was set.
        let mut rest = current;
        let mut first = true;
        while let Some(cell) = Pair::of(rest) {
            rest = cell.tail(mc);
            if rest == winders {
                return Ok(());
            }
            if !first {
                fuel.spend(1)?;
            }
            first = false;
        }
        let mut rest = winders;
        while let Some(cell) = Pair::of(rest) {
            fuel.spend(1)?;
            if cell.head(mc).downcast::<objects::Winder>(mc).is_none() {
                return Err(Fault::WrongType);
            }
            rest = cell.tail(mc);
        }
        if rest != Value::NULL {
            return Err(Fault::WrongType);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "tests/fast_paths.rs"]
mod tests;
