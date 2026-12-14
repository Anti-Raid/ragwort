//! Intrinsics for the running task's dynamic state, prompt tags, multiple values, procedures,
//! coroutines and error objects.

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_core::HostContext;

use crate::Fuel;
use ragwort_common_core::failure::Failure;
use crate::Fault;
use crate::objects::{self, Condition, ConditionFields, KeywordProcedureFields, Tag};
use ragwort_bytecode_core::objects::{Continuation, Task, Winder};


use super::{Operands, Procedures};
use crate::Intrinsic;

impl ControlArea {
    /// Evaluates a prompt tag, multiple-value, keyword procedure, continuation or coroutine intrinsic on
    /// `operands`.
    #[inline(never)]
    pub(super) fn control<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::Values if operands.count() == 1 => operands.get(0),
            Intrinsic::Values => return Err(Fault::ValueCount),
            // The compiler never emits a call of it.
            Intrinsic::Taken => return Err(Fault::Malformed),
            Intrinsic::MakeKeywordProcedure => {
                let (plain, core) = (operands.get(0), operands.get(1));
                if plain != Value::FALSE && !Procedures(mc).is_procedure(plain) || !Procedures(mc).is_procedure(core) {
                    return Err(Fault::WrongType);
                }
                fuel.made(mc, Value::object(mc, objects::KeywordProcedure::new(mc, plain, core, operands.get(2), operands.get(3))?))
            }
            Intrinsic::IsContinuation => Value::boolean(operands.get(0).downcast::<Continuation>(mc).is_some()),
            Intrinsic::IsCoroutine => Value::boolean(operands.get(0).downcast::<Task>(mc).is_some()),
            Intrinsic::IsProcedure => Value::boolean(Procedures(mc).is_procedure(operands.get(0))),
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
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::MakePromptTag | Intrinsic::ProcedureKeywords => Self::run_control(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::ErrorObjectKind | Intrinsic::ErrorObjectMessage | Intrinsic::MakeError => Self::run_condition(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::MakeWinder | Intrinsic::DefaultPromptTag => Self::run_root(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::Values | Intrinsic::Taken | Intrinsic::MakeKeywordProcedure | Intrinsic::IsContinuation | Intrinsic::IsCoroutine | Intrinsic::IsProcedure | Intrinsic::IsErrorObject => Self::control(op, cx.mc, operands, &mut *cx.fuel),
            _ => Err(Fault::Malformed),
        }
    }

    /// Evaluates a prompt tag, multiple-value, keyword procedure, continuation or coroutine intrinsic on
    /// `operands`.
    #[inline(always)]
    fn run_control<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakePromptTag => match operands.count() {
                0 => fuel.made(mc, Value::object(mc, Tag::new(mc, Value::VOID)?)),
                1 => fuel.made(mc, Value::object(mc, Tag::new(mc, operands.get(0))?)),
                _ => return Err(Fault::Arity),
            },
            Intrinsic::ProcedureKeywords => {
                let procedure = operands.get(0);
                if !Procedures(mc).is_procedure(procedure) {
                    return Err(Fault::WrongType);
                }
                let (required, keywords) = match procedure.downcast::<objects::KeywordProcedure>(mc) {
                    Some(keyed) => (keyed.required(mc), keyed.keywords(mc)),
                    None => (Value::NULL, Value::NULL),
                };
                fuel.made(mc, Pairs::new(mc).cons(required, keywords)?.value(mc))
            }
            _ => return Err(Fault::Malformed),
        })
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

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeWinder => fuel.made(mc, Value::object(mc, Winder::new(mc, operands.get(0), operands.get(1))?)),
            Intrinsic::DefaultPromptTag => Value::DEFAULT_TAG,
            _ => return Err(Fault::Malformed),
        })
    }
}
