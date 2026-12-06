//! Pair and list intrinsics.

use ragwort_types::gc::{Mutation, ScratchVec, Value};
use ragwort_types::pair::{Pair, Pairs};
use ragwort_vm_core::HostContext;
use ragwort_vm_core::simplify::{Callee, Known, Rewrite, Simplify};

use crate::op::Fuel;
use crate::{Fault, equal};

use super::{CoreIntrinsic, Operands, index, made};

#[inline(always)]
pub(super) fn car<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
    Ok(Pair::of(value).ok_or(Fault::WrongType)?.head(mc))
}

#[inline(always)]
pub(super) fn cdr<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
    Ok(Pair::of(value).ok_or(Fault::WrongType)?.tail(mc))
}

/// Implements `(reverse xs)`, constructing and returning a newly allocated proper list
/// containing the elements of `xs` in reverse order while deducting fuel for list traversal.
pub(super) fn reverse<'gc>(mc: &Mutation<'gc>, xs: Value<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    let pairs = Pairs::new(mc);
    let len = pairs.list_len(xs).ok_or(Fault::WrongType)?;
    if len == 0 {
        return Ok(Value::NULL);
    }
    fuel.spend(len / equal::PER_FUEL)?;
    let mut acc = Value::NULL;
    for item in pairs.elements(xs) {
        acc = pairs.cons(item, acc)?.value(mc);
    }
    Ok(made(mc, fuel, acc))
}

/// The equality that a list search compares with.
#[derive(Clone, Copy)]
pub(super) enum Same {
    Eq,
    Eqv,
    Equal,
}

/// Implements list searching intrinsics `memq`, `memv`, `member`, `assq`, `assv`, and `assoc`
/// using the equality semantics appropriate for each variant. With `assoc`, the elements are pairs and their heads are compared.
pub(super) fn find<'gc>(mc: &Mutation<'gc>, kind: Same, assoc: bool, target: Value<'gc>, mut xs: Value<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    let mut steps = 0u64;
    while xs != Value::NULL {
        let pair = Pair::of(xs).ok_or(Fault::WrongType)?;
        let item = pair.head(mc);
        let candidate = if assoc {
            Pair::of(item).ok_or(Fault::WrongType)?.head(mc)
        } else {
            item
        };
        let prev = steps / equal::PER_FUEL;
        let matched = match kind {
            Same::Eq => {
                steps += 1;
                target == candidate
            }
            Same::Eqv => {
                steps += 1;
                equal::eqv(mc, target, candidate)
            }
            Same::Equal => {
                // `most` is the largest number of comparisons that the remaining fuel pays for. The search spends one unit for every `PER_FUEL` steps, counted over the whole list. The `steps % PER_FUEL` steps since the last whole unit already count towards the next unit, so they are subtracted.
                let most = fuel
                    .left()
                    .saturating_add(1)
                    .saturating_mul(equal::PER_FUEL)
                    .saturating_sub(steps % equal::PER_FUEL)
                    .saturating_sub(1);
                let (same, compared) = equal::equal(mc, target, candidate, most)?;
                steps = steps.saturating_add(compared);
                same
            }
        };
        fuel.spend(steps / equal::PER_FUEL - prev)?;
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
    fuel.spend(total / equal::PER_FUEL)?;
    let mut items = ScratchVec::new(mc);
    for &list in &lists[..last] {
        for item in pairs.elements(list) {
            items.push(item)?;
        }
    }
    Ok(made(mc, fuel, pairs.list_with_tail(items.iter().copied(), tail)?))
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
    fuel.spend(count as u64 / equal::PER_FUEL)?;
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

ragwort_vm_core::group! {
    /// The operations of the group `lists`.
    pub enum ListsGroup in "lists" calls run {
        Caar = value("caar", 1, FOLD | REORDER) rule cxr,
        Cadr = value("cadr", 1, FOLD | REORDER) rule cxr,
        Cdar = value("cdar", 1, FOLD | REORDER) rule cxr,
        Cddr = value("cddr", 1, FOLD | REORDER) rule cxr,
        Caaar = value("caaar", 1, FOLD) rule cxr,
        Caadr = value("caadr", 1, FOLD) rule cxr,
        Cadar = value("cadar", 1, FOLD) rule cxr,
        Caddr = value("caddr", 1, FOLD) rule cxr,
        Cdaar = value("cdaar", 1, FOLD) rule cxr,
        Cdadr = value("cdadr", 1, FOLD) rule cxr,
        Cddar = value("cddar", 1, FOLD) rule cxr,
        Cdddr = value("cdddr", 1, FOLD) rule cxr,
        Caaaar = value("caaaar", 1, FOLD) rule cxr,
        Caaadr = value("caaadr", 1, FOLD) rule cxr,
        Caadar = value("caadar", 1, FOLD) rule cxr,
        Caaddr = value("caaddr", 1, FOLD) rule cxr,
        Cadaar = value("cadaar", 1, FOLD) rule cxr,
        Cadadr = value("cadadr", 1, FOLD) rule cxr,
        Caddar = value("caddar", 1, FOLD) rule cxr,
        Cadddr = value("cadddr", 1, FOLD) rule cxr,
        Cdaaar = value("cdaaar", 1, FOLD) rule cxr,
        Cdaadr = value("cdaadr", 1, FOLD) rule cxr,
        Cdadar = value("cdadar", 1, FOLD) rule cxr,
        Cdaddr = value("cdaddr", 1, FOLD) rule cxr,
        Cddaar = value("cddaar", 1, FOLD) rule cxr,
        Cddadr = value("cddadr", 1, FOLD) rule cxr,
        Cdddar = value("cdddar", 1, FOLD) rule cxr,
        Cddddr = value("cddddr", 1, FOLD) rule cxr,
        /// `(length xs)`: returns the number of elements in proper list `xs`, evaluated in $O(1)$
        /// constant time.
        Length = value("length", 1, FOLD | TRUTHY),
        /// `(list-tail xs k)`: returns the sublist resulting from omitting the first `k` elements of list `xs`.
        ListTail = value("list-tail", 2, FOLD),
        /// `(list-ref xs k)`: returns the `k`th element (zero-indexed) of list `xs`.
        ListRef = value("list-ref", 2, FOLD),
        /// `(reverse xs)`: returns a newly allocated list containing the elements of proper list `xs` in
        /// reverse order.
        Reverse = value("reverse", 1, TRUTHY),
        /// `(append list ... [obj])`: concatenates proper lists onto a final terminal value `obj` without
        /// copying the final argument.
        Append = value("append", -1),
        /// `(assq x xs)`: returns the first pair in association list `xs` whose `car` is `eq?` to `x`,
        /// or `#f` if not found.
        Assq = value("assq", 2, FOLD),
        /// `(assv x xs)`: returns the first pair in association list `xs` whose `car` is `eqv?` to `x`,
        /// or `#f` if not found.
        Assv = value("assv", 2, FOLD),
        /// `(assoc x xs)`: returns the first pair in association list `xs` whose `car` is `equal?` to `x`,
        /// or `#f` if not found.
        Assoc = value("assoc", 2, FOLD | CHANGES),
    }
}

/// Runs operation `op` of the group.
#[inline(always)]
fn run<'gc>(op: ListsGroup, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    run_root(op, cx.mc, operands, &mut *cx.fuel)
}

/// Runs the operations of the group that have no function of their own.
#[inline(always)]
fn run_root<'gc>(op: ListsGroup, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    Ok(match op {
        ListsGroup::Caar => car(mc, car(mc, operands.get(0))?)?,
        ListsGroup::Cadr => car(mc, cdr(mc, operands.get(0))?)?,
        ListsGroup::Cdar => cdr(mc, car(mc, operands.get(0))?)?,
        ListsGroup::Cddr => cdr(mc, cdr(mc, operands.get(0))?)?,
        ListsGroup::Caaar => car(mc, car(mc, car(mc, operands.get(0))?)?)?,
        ListsGroup::Caadr => car(mc, car(mc, cdr(mc, operands.get(0))?)?)?,
        ListsGroup::Cadar => car(mc, cdr(mc, car(mc, operands.get(0))?)?)?,
        ListsGroup::Caddr => car(mc, cdr(mc, cdr(mc, operands.get(0))?)?)?,
        ListsGroup::Cdaar => cdr(mc, car(mc, car(mc, operands.get(0))?)?)?,
        ListsGroup::Cdadr => cdr(mc, car(mc, cdr(mc, operands.get(0))?)?)?,
        ListsGroup::Cddar => cdr(mc, cdr(mc, car(mc, operands.get(0))?)?)?,
        ListsGroup::Cdddr => cdr(mc, cdr(mc, cdr(mc, operands.get(0))?)?)?,
        ListsGroup::Caaaar => car(mc, car(mc, car(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Caaadr => car(mc, car(mc, car(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Caadar => car(mc, car(mc, cdr(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Caaddr => car(mc, car(mc, cdr(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cadaar => car(mc, cdr(mc, car(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cadadr => car(mc, cdr(mc, car(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Caddar => car(mc, cdr(mc, cdr(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cadddr => car(mc, cdr(mc, cdr(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cdaaar => cdr(mc, car(mc, car(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cdaadr => cdr(mc, car(mc, car(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cdadar => cdr(mc, car(mc, cdr(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cdaddr => cdr(mc, car(mc, cdr(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cddaar => cdr(mc, cdr(mc, car(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cddadr => cdr(mc, cdr(mc, car(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cdddar => cdr(mc, cdr(mc, cdr(mc, car(mc, operands.get(0))?)?)?)?,
        ListsGroup::Cddddr => cdr(mc, cdr(mc, cdr(mc, cdr(mc, operands.get(0))?)?)?)?,
        ListsGroup::Length => {
            let len = Pairs::new(mc).list_len(operands.get(0)).ok_or(Fault::WrongType)?;
            i64::try_from(len).ok().and_then(Value::fixnum).ok_or(Fault::OutOfRange)?
        }
        ListsGroup::ListTail => list_tail(mc, operands.get(0), index(operands.get(1))?, false, fuel)?,
        ListsGroup::ListRef => {
            let tail = list_tail(mc, operands.get(0), index(operands.get(1))?, true, fuel)?;
            Pair::of(tail).ok_or(Fault::WrongType)?.head(mc)
        }
        ListsGroup::Reverse => reverse(mc, operands.get(0), fuel)?,
        ListsGroup::Append => append(mc, operands.from(0), fuel)?,
        ListsGroup::Assq => find(mc, Same::Eq, true, operands.get(0), operands.get(1), fuel)?,
        ListsGroup::Assv => find(mc, Same::Eqv, true, operands.get(0), operands.get(1), fuel)?,
        ListsGroup::Assoc => find(mc, Same::Equal, true, operands.get(0), operands.get(1), fuel)?,
    })
}

/// Splits a composite accessor such as `cadr` whose argument is a new pair into calls of `car` and `cdr`: `(cadr x)` is
/// `(car (cdr x))`. The compiler then takes the parts of the pair.
fn cxr<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    let Known::Made { callee: Callee::Core(CoreIntrinsic::Cons), .. } = call.arg(0) else { return None };
    let path = call.callee().name().strip_prefix('c')?.strip_suffix('r')?;
    let mut rewrite = Rewrite::new();
    let mut part = rewrite.arg(0);
    for letter in path.bytes().rev() {
        let step = if letter == b'a' {
            CoreIntrinsic::Car
        } else {
            CoreIntrinsic::Cdr
        };
        part = rewrite.call(Callee::Core(step), &[part]);
    }
    Some(rewrite)
}
