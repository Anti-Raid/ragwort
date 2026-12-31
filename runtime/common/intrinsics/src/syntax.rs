//! Syntax-object intrinsics.

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::syntax::Syntax;
use ragwort_common_core::HostContext;

use crate::Fuel;
use crate::Fault;

use ragwort_common_types::pair::Pairs;
use ragwort_common_core::failure::Failure;

use crate::objects::Condition;

use super::Operands;
use ragwort_common_core::syntax::SyntaxObjects;
use ragwort_common_core::syntax_case::SyntaxCase;
use crate::Intrinsic;

impl SyntaxArea {
    /// Evaluates a syntax-object intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn syntax<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::IsSyntax => Value::boolean(Syntax::of(operands.get(0)).is_some()),
            Intrinsic::IsIdentifier => Value::boolean(SyntaxObjects(mc).is_identifier(operands.get(0))),
            Intrinsic::SyntaxMatch => {
                let matched = SyntaxCase(mc).matched(operands.get(0), operands.get(1), fuel)?;
                fuel.made(mc, matched)
            }
            Intrinsic::SyntaxBuild if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::SyntaxBuild => {
                let values: Vec<_> = operands.from(1).collect();
                let built = SyntaxCase(mc).build(operands.get(0), &values, fuel)?;
                fuel.made(mc, built)
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Evaluates an error-object intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn condition<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeSyntaxError if operands.count() < 2 => return Err(Fault::Arity),
            Intrinsic::MakeSyntaxError => {
                let pairs = Pairs::new(mc);
                let mut irritants = Value::NULL;
                for i in (1..operands.count()).rev() {
                    irritants = pairs.cons(operands.get(i), irritants)?.value(mc);
                }
                fuel.made(mc, Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault: Fault::Syntax, operation: None })?, operands.get(0), irritants, Value::FALSE)?))
            }
            _ => return Err(Fault::Malformed),
        })
    }
}

/// Runs the operations of the area `syntax`.
pub(crate) struct SyntaxArea;

impl SyntaxArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::IsSyntax | Intrinsic::IsIdentifier | Intrinsic::SyntaxMatch | Intrinsic::SyntaxBuild => Self::syntax(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::MakeSyntaxError => Self::condition(op, cx.mc, operands, &mut *cx.fuel),
            _ => Self::run_syntax(op, cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Evaluates a syntax-object intrinsic on `operands`.
    #[inline(always)]
    fn run_syntax<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::SyntaxE => SyntaxObjects(mc).unwrap(operands.get(0))?,
            Intrinsic::SyntaxToDatum => SyntaxObjects(mc).to_datum(operands.get(0), fuel)?,
            Intrinsic::DatumToSyntax => {
                let syntax = SyntaxObjects(mc).to_syntax(operands.get(0), operands.get(1), fuel)?;
                fuel.made(mc, syntax)
            }
            Intrinsic::BoundIdentifierEq => Value::boolean(SyntaxObjects(mc).same_identifier(operands.get(0), operands.get(1), fuel)?),
            Intrinsic::FreeIdentifierEq => Value::boolean(SyntaxObjects(mc).same_binding(operands.get(0), operands.get(1))?),
            Intrinsic::SyntaxProperty => SyntaxObjects(mc).property(operands.get(0), operands.get(1), fuel)?,
            Intrinsic::SyntaxWithProperty => {
                let marked = SyntaxObjects(mc).with_property(operands.get(0), operands.get(1), operands.get(2), fuel)?;
                fuel.made(mc, marked)
            }
            Intrinsic::GenerateTemporaries => {
                let temporaries = SyntaxObjects(mc).temporaries(operands.get(0), operands.get(1), fuel)?;
                fuel.made(mc, temporaries)
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
