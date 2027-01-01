//! The intrinsics that belong to no area: identity and equality, booleans, kinds, boxes, `void` and module slots.

use ragwort_common_types::external::ExternalRef;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_core::equal::Equality;
use ragwort_common_core::kind::Kinds;
use ragwort_common_core::objects::{self, BoxFields, ModuleFields};
use crate::simplify::{Rewrite, Simplify};
use ragwort_common_core::HostContext;

use crate::Fuel;
use crate::{Fault, IntrinsicBackend, equal};

use super::Operands;
use crate::Intrinsic;

/// Runs the operations of the area `base`.
pub(crate) struct BaseArea;

impl BaseArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc, B: IntrinsicBackend>(
        op: Intrinsic,
        cx: &mut HostContext<'_, 'gc>,
        operands: impl Operands<'gc>,
    ) -> Result<Value<'gc>, Fault> {
        Self::run_base::<B>(op, cx.mc, operands, &mut *cx.fuel)
    }

    /// Runs the operations of the group.
    #[inline(always)]
    fn run_base<'gc, B: IntrinsicBackend>(
        op: Intrinsic,
        mc: &Mutation<'gc>,
        operands: impl Operands<'gc>,
        fuel: &mut Fuel,
    ) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::Eq => Value::boolean(operands.get(0) == operands.get(1)),
            Intrinsic::Eqv => Value::boolean(Equality(mc).eqv_charged(operands.get(0), operands.get(1))?),
            Intrinsic::Equal => {
                if let Some(same) = Equality(mc).by_word(operands.get(0), operands.get(1)) {
                    return Ok(Value::boolean(same));
                }
                // `most` is the largest number of comparisons that the remaining fuel pays for. The cost is `compared / PER_FUEL` units, rounded down. So `fuel.left()` units pay for up to `(fuel.left() + 1) * PER_FUEL - 1` comparisons.
                let most = fuel.left().saturating_add(1).saturating_mul(equal::PER_FUEL) - 1;
                let (same, compared) = Equality(mc).equal(operands.get(0), operands.get(1), most)?;
                fuel.spend_work(mc, compared)?;
                // The comparison can allocate: a table rebuilds a stale index.
                fuel.made(mc, Value::boolean(same))
            }
            Intrinsic::IsBox => Value::boolean(operands.get(0).downcast::<objects::Box>(mc).is_some()),
            Intrinsic::Not => Value::boolean(operands.get(0).is_false()),
            Intrinsic::IsNil => Value::boolean(operands.get(0) == Value::NIL),
            Intrinsic::IsNone => Value::boolean(operands.get(0) == Value::NONE),
            Intrinsic::IsVoid => Value::boolean(operands.get(0) == Value::VOID),
            Intrinsic::TypeOf => B::kind_of(operands.get(0)).symbol(mc)?,
            Intrinsic::KindIndex => Value::fixnum(i64::from(B::kind_of(operands.get(0)).number())).ok_or(Fault::OutOfRange)?,
            Intrinsic::IsKindIn => {
                let kinds = operands.get(1).as_fixnum().and_then(Kinds::from_bits).unwrap_or(Kinds::NONE);
                Value::boolean(kinds.has(B::kind_of(operands.get(0))))
            }
            Intrinsic::IsBoolean => Value::boolean(operands.get(0) == Value::TRUE || operands.get(0) == Value::FALSE),
            Intrinsic::IsExternal => Value::boolean(ExternalRef::of(operands.get(0)).is_some()),
            Intrinsic::Void => Value::VOID,
            Intrinsic::DummyUnsafe => operands.get(0),
            Intrinsic::Defined if operands.get(0) == Value::UNDEFINED => return Err(Fault::Unbound),
            Intrinsic::Defined => operands.get(0),
            Intrinsic::MakeBox => fuel.made(mc, Value::object(mc, objects::Box::new(mc, operands.get(0))?)),
            Intrinsic::Unbox => operands.get(0).downcast::<objects::Box>(mc).ok_or(Fault::WrongType)?.value(mc),
            Intrinsic::SetBox => {
                operands.get(0).downcast::<objects::Box>(mc).ok_or(Fault::WrongType)?.set_value(mc, operands.get(1));
                Value::VOID
            }
            Intrinsic::ModuleRef => {
                let items = operands.get(0).downcast::<objects::Module>(mc).ok_or(Fault::WrongType)?.items(mc);
                let slot = operands.get(1).as_fixnum().ok_or(Fault::WrongType)?;
                let value = usize::try_from(slot).ok().filter(|&slot| slot < items.len()).map(|slot| items.get(slot)).ok_or(Fault::OutOfRange)?;
                if value == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                value
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// A comparison with a value that one type predicate accepts alone is that test: `(eq? x '())` is `(null? x)`, which loads no
    /// constant. A comparison with `#f` stays: `not` also accepts `#nil` and `#none`.
    pub(crate) fn rule_same<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if call.len() != 2 {
            return None;
        }
        for (constant, other) in [(1, 0), (0, 1)] {
            if let Some(predicate) = call.constant(constant).and_then(Intrinsic::predicate_of) {
                let mut rewrite = Rewrite::new();
                let tested = rewrite.arg(other);
                rewrite.call(predicate, &[tested]);
                return Some(rewrite);
            }
        }
        None
    }

    /// `(void e ...)` is `#<void>` once its arguments have run.
    pub(crate) fn rule_void<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        Some(Rewrite::to_constant(Value::VOID))
    }

    /// `(unbox (box x))` is `x`.
    pub(crate) fn rule_unbox<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if !call.made_by(0, Intrinsic::MakeBox) {
            return None;
        }
        let mut rewrite = Rewrite::new();
        rewrite.part(0, 0);
        Some(rewrite)
    }
}
