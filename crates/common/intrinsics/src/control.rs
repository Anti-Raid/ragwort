//! Intrinsics for the running task's dynamic state, multiple values, procedures,
//! coroutines and error objects.

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_core::HostContext;

use crate::Fuel;
use ragwort_common_core::failure::Failure;
use crate::Fault;
use crate::objects::{Condition, ConditionFields};

use super::Operands;
use crate::{Intrinsic, IntrinsicBackend};

impl ControlArea {
    /// Evaluates a multiple-value, continuation or coroutine intrinsic on
    /// `operands`.
    #[inline(never)]
    pub(super) fn control<'gc, B: IntrinsicBackend>(
        op: Intrinsic,
        mc: &Mutation<'gc>,
        operands: impl Operands<'gc>,
    ) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::Values if operands.count() == 1 => operands.get(0),
            Intrinsic::Values => return Err(Fault::ValueCount),
            // The compiler never emits a call of it.
            Intrinsic::Taken => return Err(Fault::Malformed),
            Intrinsic::IsContinuation => Value::boolean(B::is_continuation(operands.get(0))),
            Intrinsic::IsCoroutine => Value::boolean(B::is_coroutine(operands.get(0))),
            Intrinsic::IsProcedure => Value::boolean(B::is_procedure(operands.get(0))),
            Intrinsic::IsErrorObject => Value::boolean(operands.get(0).downcast::<Condition>(mc).is_some()),
            _ => return Err(Fault::Malformed),
        })
    }
}

/// Runs the operations of the area `control`.
pub(crate) struct ControlArea;

impl ControlArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc, B: IntrinsicBackend>(
        op: Intrinsic,
        cx: &mut HostContext<'_, 'gc>,
        operands: impl Operands<'gc>,
    ) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::ErrorObjectKind | Intrinsic::ErrorObjectMessage | Intrinsic::MakeError => Self::run_condition(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::FailWrongType => Err(Fault::WrongType),
            Intrinsic::FailOutOfRange => Err(Fault::OutOfRange),
            Intrinsic::Values | Intrinsic::Taken | Intrinsic::IsContinuation | Intrinsic::IsCoroutine | Intrinsic::IsProcedure | Intrinsic::IsErrorObject => Self::control::<B>(op, cx.mc, operands),
            _ => Err(Fault::Malformed),
        }
    }

    /// Evaluates an error-object intrinsic on `operands`.
    #[inline(always)]
    fn run_condition<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeError if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::MakeError => {
                let pairs = Pairs::new(mc);
                let mut irritants = Value::NULL;
                for i in (1..operands.count()).rev() {
                    irritants = pairs.cons(operands.get(i), irritants)?.value(mc);
                }
                fuel.made(mc, Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault: Fault::Error, operation: None })?, operands.get(0), irritants, Value::FALSE)?))
            }
            Intrinsic::ErrorObjectMessage => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                match condition.message(mc) {
                    Value::VOID => {
                        let words = condition.failure(mc).ok_or(Fault::Malformed)?.fault.describe().to_string();
                        fuel.made(mc, string::from_str(&Strings::new(mc), &words)?.value())
                    }
                    message => message,
                }
            }
            Intrinsic::ErrorObjectKind => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                let name = Fault::KINDS[condition.failure(mc).ok_or(Fault::Malformed)?.fault.kind()];
                fuel.made(mc, Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc))
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
