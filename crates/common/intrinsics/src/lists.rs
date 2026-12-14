//! Pair and list intrinsics.

use ragwort_common_types::gc::{Mutation, ScratchVec, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_core::HostContext;
use crate::simplify::{Rewrite, Simplify};

use crate::Fuel;
use crate::{Fault, equal};


use super::{Operands, Argument};
use ragwort_common_core::equal::Equality;
use crate::Intrinsic;

impl ListsArea {
    /// Implements `(reverse xs)`, constructing and returning a newly allocated proper list
    /// containing the elements of `xs` in reverse order while deducting fuel for list traversal.
    pub(super) fn reverse<'gc>(mc: &Mutation<'gc>, xs: Value<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let pairs = Pairs::new(mc);
        let len = pairs.list_len(xs).ok_or(Fault::WrongType)?;
        if len == 0 {
            return Ok(Value::NULL);
        }
        Fault::check_room(mc, ragwort_common_types::pair::Pairs::room(usize::try_from(len).unwrap_or(usize::MAX)))?;
        fuel.spend_work(mc, len)?;
        let mut acc = Value::NULL;
        for item in pairs.elements(xs) {
            acc = pairs.cons(item, acc)?.value(mc);
        }
        Ok(fuel.made(mc, acc))
    }
}

/// The fewest steps that a list search pays for at a time.
const FIND_BATCH: u64 = 16;

/// The equality that a list search compares with.
#[derive(Clone, Copy)]
pub(super) enum Same {
    Eq,
    Eqv,
    Equal,
}

impl ListsArea {
    /// Implements list searching intrinsics `memq`, `memv`, `member`, `assq`, `assv`, and `assoc`
    /// using the equality semantics appropriate for each variant. With `assoc`, the elements are pairs and their heads are compared.
    pub(super) fn find<'gc>(mc: &Mutation<'gc>, kind: Same, assoc: bool, target: Value<'gc>, mut xs: Value<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let mut steps = 0u64;
        // The steps paid for so far. They are paid for ahead and a batch at a time, so that the loop does not charge at each element.
        let mut paid = 0u64;
        while xs != Value::NULL {
            let pair = Pair::of(xs).ok_or(Fault::WrongType)?;
            let item = pair.head(mc);
            let candidate = if assoc {
                Pair::of(item).ok_or(Fault::WrongType)?.head(mc)
            } else {
                item
            };
            let matched = match kind {
                Same::Eq => {
                    steps += 1;
                    target == candidate
                }
                Same::Eqv => {
                    steps += 1;
                    Equality(mc).eqv_charged(target, candidate)?
                }
                Same::Equal => {
                    // `most` is the largest number of comparisons that the remaining fuel pays for. The search spends one unit for every `PER_FUEL` steps, counted over the whole list. The `steps % PER_FUEL` steps since the last whole unit already count towards the next unit, so they are subtracted.
                    let most = fuel
                        .left()
                        .saturating_add(1)
                        .saturating_mul(equal::PER_FUEL)
                        .saturating_sub(steps % equal::PER_FUEL)
                        .saturating_sub(1);
                    let (same, compared) = Equality(mc).equal(target, candidate, most)?;
                    steps = steps.saturating_add(compared);
                    same
                }
            };
            if steps > paid {
                let batch = (steps - paid).max(FIND_BATCH);
                fuel.spend_work(mc, batch)?;
                paid += batch;
            }
            if matched {
                let found = if assoc {
                    item
                } else {
                    xs
                };
                return Ok(found);
            }
            xs = pair.tail(mc);
        }
        Ok(Value::FALSE)
    }

    /// Implements `(append list ... [obj])`, copying each proper list preceding the final
    /// non-empty argument onto the terminal tail. Because pairs are immutable, trailing empty list
    /// `'()` arguments following a proper list require no copying.
    pub(super) fn append<'gc>(mc: &Mutation<'gc>, args: impl ExactSizeIterator<Item = Value<'gc>>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let pairs = Pairs::new(mc);
        let mut lists = ScratchVec::new(mc);
        let len = args.len();
        for (i, arg) in args.enumerate() {
            if i + 1 < len && !pairs.is_list(arg) {
                return Err(Fault::WrongType);
            }
            lists.push(arg)?;
        }
        let Some(mut last) = len.checked_sub(1) else { return Ok(Value::NULL) };
        while last > 0 && lists[last] == Value::NULL {
            last -= 1;
        }
        let tail = lists[last];
        let total: u64 = (0..last).map(|i| pairs.list_len(lists[i]).unwrap_or(0)).sum();
        if total == 0 {
            return Ok(tail);
        }
        // The items are gathered in a scratch vector first.
        let count = usize::try_from(total).unwrap_or(usize::MAX);
        Fault::check_room(mc, ragwort_common_types::pair::Pairs::room(count).saturating_add(ragwort_common_types::vector::Vectors::room(count)))?;
        fuel.spend_work(mc, total)?;
        let mut items = ScratchVec::new(mc);
        for &list in &lists[..last] {
            for item in pairs.elements(list) {
                items.push(item)?;
            }
        }
        Ok(fuel.made(mc, pairs.list_with_tail(items.iter().copied(), tail)?))
    }

    /// Traverses `count` pair links starting from `xs` and returns the resulting sublist tail, faulting
    /// if `xs` is too short or if `need_pair` is true and the resulting tail is not a pair.
    pub(super) fn list_tail<'gc>(mc: &Mutation<'gc>, mut xs: Value<'gc>, count: usize, need_pair: bool, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        if let Some(len) = Pairs::new(mc).list_len(xs) {
            let max = if need_pair {
                len
            } else {
                len.saturating_add(1)
            };
            if count as u64 >= max {
                return Err(Fault::OutOfRange);
            }
        }
        fuel.spend_work(mc, count as u64)?;
        for _ in 0..count {
            let fault = if xs == Value::NULL {
                Fault::OutOfRange
            } else {
                Fault::WrongType
            };
            let pair = Pair::of(xs).ok_or(fault)?;
            xs = pair.tail(mc);
        }
        if need_pair && Pair::of(xs).is_none() {
            let fault = if xs == Value::NULL {
                Fault::OutOfRange
            } else {
                Fault::WrongType
            };
            return Err(fault);
        }
        Ok(xs)
    }
}

/// Runs the operations of the area `lists`.
pub(crate) struct ListsArea;

impl ListsArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        Self::run_root(op, cx.mc, operands, &mut *cx.fuel)
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::Cons => fuel.made(mc, Pairs::new(mc).cons(operands.get(0), operands.get(1))?.value(mc)),
            Intrinsic::Car => operands.get(0).car(mc)?,
            Intrinsic::Cdr => operands.get(0).cdr(mc)?,
            Intrinsic::IsNull => Value::boolean(operands.get(0) == Value::NULL),
            Intrinsic::IsPair => Value::boolean(Pair::of(operands.get(0)).is_some()),
            Intrinsic::IsList => Value::boolean(Pairs::new(mc).is_list(operands.get(0))),
            Intrinsic::Memq => ListsArea::find(mc, Same::Eq, false, operands.get(0), operands.get(1), fuel)?,
            Intrinsic::Memv => ListsArea::find(mc, Same::Eqv, false, operands.get(0), operands.get(1), fuel)?,
            Intrinsic::Member => ListsArea::find(mc, Same::Equal, false, operands.get(0), operands.get(1), fuel)?,
            Intrinsic::Caar => operands.get(0).car(mc)?.car(mc)?,
            Intrinsic::Cadr => operands.get(0).cdr(mc)?.car(mc)?,
            Intrinsic::Cdar => operands.get(0).car(mc)?.cdr(mc)?,
            Intrinsic::Cddr => operands.get(0).cdr(mc)?.cdr(mc)?,
            Intrinsic::Caaar => operands.get(0).car(mc)?.car(mc)?.car(mc)?,
            Intrinsic::Caadr => operands.get(0).cdr(mc)?.car(mc)?.car(mc)?,
            Intrinsic::Cadar => operands.get(0).car(mc)?.cdr(mc)?.car(mc)?,
            Intrinsic::Caddr => operands.get(0).cdr(mc)?.cdr(mc)?.car(mc)?,
            Intrinsic::Cdaar => operands.get(0).car(mc)?.car(mc)?.cdr(mc)?,
            Intrinsic::Cdadr => operands.get(0).cdr(mc)?.car(mc)?.cdr(mc)?,
            Intrinsic::Cddar => operands.get(0).car(mc)?.cdr(mc)?.cdr(mc)?,
            Intrinsic::Cdddr => operands.get(0).cdr(mc)?.cdr(mc)?.cdr(mc)?,
            Intrinsic::Caaaar => operands.get(0).car(mc)?.car(mc)?.car(mc)?.car(mc)?,
            Intrinsic::Caaadr => operands.get(0).cdr(mc)?.car(mc)?.car(mc)?.car(mc)?,
            Intrinsic::Caadar => operands.get(0).car(mc)?.cdr(mc)?.car(mc)?.car(mc)?,
            Intrinsic::Caaddr => operands.get(0).cdr(mc)?.cdr(mc)?.car(mc)?.car(mc)?,
            Intrinsic::Cadaar => operands.get(0).car(mc)?.car(mc)?.cdr(mc)?.car(mc)?,
            Intrinsic::Cadadr => operands.get(0).cdr(mc)?.car(mc)?.cdr(mc)?.car(mc)?,
            Intrinsic::Caddar => operands.get(0).car(mc)?.cdr(mc)?.cdr(mc)?.car(mc)?,
            Intrinsic::Cadddr => operands.get(0).cdr(mc)?.cdr(mc)?.cdr(mc)?.car(mc)?,
            Intrinsic::Cdaaar => operands.get(0).car(mc)?.car(mc)?.car(mc)?.cdr(mc)?,
            Intrinsic::Cdaadr => operands.get(0).cdr(mc)?.car(mc)?.car(mc)?.cdr(mc)?,
            Intrinsic::Cdadar => operands.get(0).car(mc)?.cdr(mc)?.car(mc)?.cdr(mc)?,
            Intrinsic::Cdaddr => operands.get(0).cdr(mc)?.cdr(mc)?.car(mc)?.cdr(mc)?,
            Intrinsic::Cddaar => operands.get(0).car(mc)?.car(mc)?.cdr(mc)?.cdr(mc)?,
            Intrinsic::Cddadr => operands.get(0).cdr(mc)?.car(mc)?.cdr(mc)?.cdr(mc)?,
            Intrinsic::Cdddar => operands.get(0).car(mc)?.cdr(mc)?.cdr(mc)?.cdr(mc)?,
            Intrinsic::Cddddr => operands.get(0).cdr(mc)?.cdr(mc)?.cdr(mc)?.cdr(mc)?,
            Intrinsic::Length => {
                let len = Pairs::new(mc).list_len(operands.get(0)).ok_or(Fault::WrongType)?;
                i64::try_from(len).ok().and_then(Value::fixnum).ok_or(Fault::OutOfRange)?
            }
            Intrinsic::ListTail => ListsArea::list_tail(mc, operands.get(0), operands.get(1).as_index()?, false, fuel)?,
            Intrinsic::ListRef => {
                let tail = ListsArea::list_tail(mc, operands.get(0), operands.get(1).as_index()?, true, fuel)?;
                Pair::of(tail).ok_or(Fault::WrongType)?.head(mc)
            }
            Intrinsic::Reverse => ListsArea::reverse(mc, operands.get(0), fuel)?,
            Intrinsic::Append => ListsArea::append(mc, operands.from(0), fuel)?,
            Intrinsic::Assq => ListsArea::find(mc, Same::Eq, true, operands.get(0), operands.get(1), fuel)?,
            Intrinsic::Assv => ListsArea::find(mc, Same::Eqv, true, operands.get(0), operands.get(1), fuel)?,
            Intrinsic::Assoc => ListsArea::find(mc, Same::Equal, true, operands.get(0), operands.get(1), fuel)?,
            _ => return Err(Fault::Malformed),
        })
    }

    /// Splits a composite accessor such as `cadr` whose argument is a new pair into calls of `car` and `cdr`: `(cadr x)` is
    /// `(car (cdr x))`. The compiler then takes the parts of the pair.
    pub(crate) fn cxr<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if !call.made_by(0, Intrinsic::Cons) {
            return None;
        }
        let path = call.callee().name().strip_prefix('c')?.strip_suffix('r')?;
        let mut rewrite = Rewrite::new();
        let mut part = rewrite.arg(0);
        for letter in path.bytes().rev() {
            let step = if letter == b'a' {
                Intrinsic::Car
            } else {
                Intrinsic::Cdr
            };
            part = rewrite.call(step, &[part]);
        }
        Some(rewrite)
    }

    /// `(car (cons x y))` is `x`.
    pub(crate) fn rule_car<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if !call.made_by(0, Intrinsic::Cons) {
            return None;
        }
        let mut rewrite = Rewrite::new();
        rewrite.part(0, 0);
        Some(rewrite)
    }

    /// `(cdr (cons x y))` is `y`.
    pub(crate) fn rule_cdr<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        if !call.made_by(0, Intrinsic::Cons) {
            return None;
        }
        let mut rewrite = Rewrite::new();
        rewrite.part(0, 1);
        Some(rewrite)
    }
}
