//! The intrinsics that belong to no area: identity and equality, booleans, kinds, boxes, `void` and module slots.

use ragwort_types::external::ExternalRef;
use ragwort_types::gc::{Mutation, Value};
use ragwort_vm_core::equal::Equality;
use ragwort_vm_core::kind::{Kind, Kinds};
use ragwort_vm_core::objects::{self, BoxFields, ModuleFields};
use ragwort_vm_core::simplify::{Rewrite, Simplify};
use ragwort_vm_core::{CoreIntrinsic, HostContext};

use crate::op::Fuel;
use crate::{Fault, equal};

use super::{Operands, facts};

/// The operations of the group `base`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "base", number = 11, calls = BaseGroup::dispatch)]
pub enum BaseGroup {
    /// `(eq? a b)`: returns `#t` if `a` and `b` share identical pointer or immediate value identity,
    /// and `#f` otherwise.
    #[op("eq?", 2, FOLD | DISCARD | COMMUTE | DIRECT, rule = BaseGroup::rule_same, returns = facts::BOOLEAN)] Eq,
    /// `(eqv? a b)`: returns `#t` if `a` and `b` satisfy `eq?` or are numbers with identical numeric
    /// value and exactness, and `#f` otherwise.
    #[op("eqv?", 2, FOLD | DISCARD | COMMUTE | DIRECT, rule = BaseGroup::rule_same, returns = facts::BOOLEAN)] Eqv,
    /// `(equal? a b)`: returns `#t` if `a` and `b` satisfy `eqv?` or are recursively structurally
    /// equivalent (comparing strings, pairs, vectors, boxes, or tables by content). Terminates on cyclic
    /// structures and deducts one VM fuel unit per 1,024 comparisons, raising [`Fault::OutOfFuel`](crate::Fault::OutOfFuel)
    /// if fuel is exhausted.
    #[op("equal?", 2, FOLD | COMMUTE | CHANGES, rule = BaseGroup::rule_same, returns = facts::BOOLEAN)] Equal,
    /// `(box? x)`: returns `#t` if `x` is a box, and `#f` otherwise.
    #[op("box?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Box))] IsBox,
    /// `(not x)`: boolean negation, returning `#t` if `x` is false (`#f`, `#nil` or `#none`), and `#f`
    /// for any other value.
    #[op("not", 1, FOLD | DISCARD | DIRECT, returns = facts::BOOLEAN)] Not,
    /// `(nil? x)`: returns `#t` if `x` is `#nil`, and `#f` otherwise.
    #[op("nil?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Nil))] IsNil,
    /// `(none? x)`: returns `#t` if `x` is `#none`, and `#f` otherwise.
    #[op("none?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::None))] IsNone,
    /// `(void? x)`: returns `#t` if `x` is the void value, and `#f` otherwise.
    #[op("void?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Void))] IsVoid,
    /// `(type-of x)`: returns the type-kind symbol of `x` (e.g. `pair`, `string`). See [`ragwort_vm_core::kind::Kind`].
    #[op("type-of", 1, FOLD | DISCARD | TRUTHY, returns = Kinds::of(Kind::Symbol))] TypeOf,
    /// `(kind-index x)`: returns the numeric kind discriminant of `x` for compiler `switch` dispatch. Discriminants are unstable across versions; user code should use `type-of`.
    #[op("kind-index", 1, FOLD | DISCARD | TRUTHY | COMPILER_ONLY, returns = Kinds::of(Kind::Number))] KindIndex,
    /// `(kind-in? x kinds)`: returns `#t` if `x`'s kind discriminant bit is set in fixnum bitmask `kinds` (compiler-emitted for `type-of` comparisons and type-predicate disjunctions). Non-fixnum `kinds` acts as an empty bitmask and never faults.
    #[op("kind-in?", 2, FOLD | DISCARD | COMPILER_ONLY, returns = facts::BOOLEAN)] IsKindIn,
    /// `(boolean? x)`: returns `#t` if `x` is a boolean (`#t` or `#f`), and `#f` otherwise.
    #[op("boolean?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Boolean))] IsBoolean,
    /// `(external? x)`: returns `#t` if `x` is an external reference, a value of a host type, and `#f` otherwise.
    #[op("external?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::External))] IsExternal,
    /// `(void x ...)`: ignores all arguments and returns the Scheme void value `#<void>`.
    #[op("void", -1, FOLD | DISCARD | TRUTHY, rule = BaseGroup::rule_void)] Void,
    /// `(box x)`: allocates and returns a newly created mutable box initialized with value `x`.
    #[op("box", 1, DISCARD | TRUTHY, makes = Box)] MakeBox,
    /// `(unbox b)`: dereferences box `b`, returning its current stored value.
    #[op("unbox", 1, REORDER, rule = BaseGroup::rule_unbox, needs_first = Kinds::of(Kind::Box))] Unbox,
    /// `(set-box! b x)`: mutates box `b` to store value `x`, returning `#<void>`.
    #[op("set-box!", 2, TRUTHY, needs_first = Kinds::of(Kind::Box))] SetBox,
    /// `(module-ref m k)`: retrieves exported variable `k` from [`objects::Module`](crate::objects::Module) `m`, or raises
    /// [`Fault::Unbound`](crate::Fault::Unbound) if undefined (used when referencing exported mutable bindings across module
    /// boundaries).
    #[op("module-ref", 2)] ModuleRef,
}

impl BaseGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        self.run_base(cx.mc, operands, &mut *cx.fuel)
    }

    /// Runs the operations of the group.
    #[inline(always)]
    fn run_base<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            BaseGroup::Eq => Value::boolean(operands.get(0) == operands.get(1)),
            BaseGroup::Eqv => Value::boolean(Equality(mc).eqv_charged(operands.get(0), operands.get(1))?),
            BaseGroup::Equal => {
                // `most` is the largest number of comparisons that the remaining fuel pays for. The cost is `compared / PER_FUEL` units, rounded down. So `fuel.left()` units pay for up to `(fuel.left() + 1) * PER_FUEL - 1` comparisons.
                let most = fuel.left().saturating_add(1).saturating_mul(equal::PER_FUEL) - 1;
                let (same, compared) = Equality(mc).equal(operands.get(0), operands.get(1), most)?;
                fuel.spend_work(mc, compared)?;
                // The comparison can allocate. An external table or vector caches the values it reads from its host.
                fuel.made(mc, Value::boolean(same))
            }
            BaseGroup::IsBox => Value::boolean(operands.get(0).downcast::<objects::Box>(mc).is_some()),
            BaseGroup::Not => Value::boolean(operands.get(0).is_false()),
            BaseGroup::IsNil => Value::boolean(operands.get(0) == Value::NIL),
            BaseGroup::IsNone => Value::boolean(operands.get(0) == Value::NONE),
            BaseGroup::IsVoid => Value::boolean(operands.get(0) == Value::VOID),
            BaseGroup::TypeOf => Kind::of(operands.get(0)).symbol(mc)?,
            BaseGroup::KindIndex => Value::fixnum(i64::from(Kind::of(operands.get(0)).number())).ok_or(Fault::OutOfRange)?,
            BaseGroup::IsKindIn => {
                let kinds = operands.get(1).as_fixnum().and_then(Kinds::from_bits).unwrap_or(Kinds::NONE);
                Value::boolean(kinds.has(Kind::of(operands.get(0))))
            }
            BaseGroup::IsBoolean => Value::boolean(operands.get(0) == Value::TRUE || operands.get(0) == Value::FALSE),
            BaseGroup::IsExternal => Value::boolean(ExternalRef::of(operands.get(0)).is_some()),
            BaseGroup::Void => Value::VOID,
            BaseGroup::MakeBox => fuel.made(mc, Value::object(mc, objects::Box::new(mc, operands.get(0))?)),
            BaseGroup::Unbox => operands.get(0).downcast::<objects::Box>(mc).ok_or(Fault::WrongType)?.value(mc),
            BaseGroup::SetBox => {
                operands.get(0).downcast::<objects::Box>(mc).ok_or(Fault::WrongType)?.set_value(mc, operands.get(1));
                Value::VOID
            }
            BaseGroup::ModuleRef => {
                let items = operands.get(0).downcast::<objects::Module>(mc).ok_or(Fault::WrongType)?.items(mc);
                let slot = operands.get(1).as_fixnum().ok_or(Fault::WrongType)?;
                let value = usize::try_from(slot).ok().filter(|&slot| slot < items.len()).map(|slot| items.get(slot)).ok_or(Fault::OutOfRange)?;
                if value == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                value
            }
        })
    }

    /// The rule of `eq?`, `eqv?` and `equal?`, which the VM's core intrinsics declare.
    fn rule_same<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        CoreIntrinsic::Eq.rule().and_then(|rule| rule(call))
    }

    /// The rule of `void`, which the VM's core intrinsic declares.
    fn rule_void<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        CoreIntrinsic::Void.rule().and_then(|rule| rule(call))
    }

    /// The rule of `unbox`, which the VM's core intrinsic declares.
    fn rule_unbox<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        CoreIntrinsic::Unbox.rule().and_then(|rule| rule(call))
    }
}
