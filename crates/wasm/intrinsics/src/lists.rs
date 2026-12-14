//! Pair and list intrinsics.

use ragwort_types::gc::{Mutation, ScratchVec, Value};
use ragwort_types::pair::{Pair, Pairs};
use ragwort_vm_core::HostContext;
use ragwort_vm_core::simplify::{Callee, Known, Rewrite, Simplify};

use crate::op::Fuel;
use crate::{Fault, equal};

use ragwort_vm_core::CoreIntrinsic;
use ragwort_vm_core::kind::{Kind, Kinds};

use super::{Operands, Argument, facts};
use ragwort_vm_core::equal::Equality;

impl ListsGroup {
    /// Implements `(reverse xs)`, constructing and returning a newly allocated proper list
    /// containing the elements of `xs` in reverse order while deducting fuel for list traversal.
    pub(super) fn reverse<'gc>(mc: &Mutation<'gc>, xs: Value<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let pairs = Pairs::new(mc);
        let len = pairs.list_len(xs).ok_or(Fault::WrongType)?;
        if len == 0 {
            return Ok(Value::NULL);
        }
        Fault::check_room(mc, ragwort_types::pair::Pairs::room(usize::try_from(len).unwrap_or(usize::MAX)))?;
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

impl ListsGroup {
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
        Fault::check_room(mc, ragwort_types::pair::Pairs::room(count).saturating_add(ragwort_types::vector::Vectors::room(count)))?;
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

/// The operations of the group `lists`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "lists", number = 0, calls = ListsGroup::dispatch)]
pub enum ListsGroup {
    #[op("caar", 1, FOLD | REORDER, rule = ListsGroup::cxr)] Caar,
    #[op("cadr", 1, FOLD | REORDER, rule = ListsGroup::cxr)] Cadr,
    #[op("cdar", 1, FOLD | REORDER, rule = ListsGroup::cxr)] Cdar,
    #[op("cddr", 1, FOLD | REORDER, rule = ListsGroup::cxr)] Cddr,
    #[op("caaar", 1, FOLD, rule = ListsGroup::cxr)] Caaar,
    #[op("caadr", 1, FOLD, rule = ListsGroup::cxr)] Caadr,
    #[op("cadar", 1, FOLD, rule = ListsGroup::cxr)] Cadar,
    #[op("caddr", 1, FOLD, rule = ListsGroup::cxr)] Caddr,
    #[op("cdaar", 1, FOLD, rule = ListsGroup::cxr)] Cdaar,
    #[op("cdadr", 1, FOLD, rule = ListsGroup::cxr)] Cdadr,
    #[op("cddar", 1, FOLD, rule = ListsGroup::cxr)] Cddar,
    #[op("cdddr", 1, FOLD, rule = ListsGroup::cxr)] Cdddr,
    #[op("caaaar", 1, FOLD, rule = ListsGroup::cxr)] Caaaar,
    #[op("caaadr", 1, FOLD, rule = ListsGroup::cxr)] Caaadr,
    #[op("caadar", 1, FOLD, rule = ListsGroup::cxr)] Caadar,
    #[op("caaddr", 1, FOLD, rule = ListsGroup::cxr)] Caaddr,
    #[op("cadaar", 1, FOLD, rule = ListsGroup::cxr)] Cadaar,
    #[op("cadadr", 1, FOLD, rule = ListsGroup::cxr)] Cadadr,
    #[op("caddar", 1, FOLD, rule = ListsGroup::cxr)] Caddar,
    #[op("cadddr", 1, FOLD, rule = ListsGroup::cxr)] Cadddr,
    #[op("cdaaar", 1, FOLD, rule = ListsGroup::cxr)] Cdaaar,
    #[op("cdaadr", 1, FOLD, rule = ListsGroup::cxr)] Cdaadr,
    #[op("cdadar", 1, FOLD, rule = ListsGroup::cxr)] Cdadar,
    #[op("cdaddr", 1, FOLD, rule = ListsGroup::cxr)] Cdaddr,
    #[op("cddaar", 1, FOLD, rule = ListsGroup::cxr)] Cddaar,
    #[op("cddadr", 1, FOLD, rule = ListsGroup::cxr)] Cddadr,
    #[op("cdddar", 1, FOLD, rule = ListsGroup::cxr)] Cdddar,
    #[op("cddddr", 1, FOLD, rule = ListsGroup::cxr)] Cddddr,
    /// `(length xs)`: returns the number of elements in proper list `xs`, evaluated in $O(1)$
    /// constant time.
    #[op("length", 1, FOLD | TRUTHY)] Length,
    /// `(list-tail xs k)`: returns the sublist resulting from omitting the first `k` elements of list `xs`.
    #[op("list-tail", 2, FOLD)] ListTail,
    /// `(list-ref xs k)`: returns the `k`th element (zero-indexed) of list `xs`.
    #[op("list-ref", 2, FOLD)] ListRef,
    /// `(reverse xs)`: returns a newly allocated list containing the elements of proper list `xs` in
    /// reverse order.
    #[op("reverse", 1, TRUTHY)] Reverse,
    /// `(append list ... [obj])`: concatenates proper lists onto a final terminal value `obj` without
    /// copying the final argument.
    #[op("append", -1)] Append,
    /// `(assq x xs)`: returns the first pair in association list `xs` whose `car` is `eq?` to `x`,
    /// or `#f` if not found.
    #[op("assq", 2, FOLD)] Assq,
    /// `(assv x xs)`: returns the first pair in association list `xs` whose `car` is `eqv?` to `x`,
    /// or `#f` if not found.
    #[op("assv", 2, FOLD)] Assv,
    /// `(assoc x xs)`: returns the first pair in association list `xs` whose `car` is `equal?` to `x`,
    /// or `#f` if not found.
    #[op("assoc", 2, FOLD | CHANGES)] Assoc,
    /// `(cons a d)`: allocates and returns a new immutable pair with head `a` (`car`) and tail `d`
    /// (`cdr`).
    #[op("cons", 2, DISCARD | TRUTHY, makes = Pair)] Cons,
    /// `(car lst)`: returns the head (first element) of pair `lst`.
    #[op("car", 1, FOLD | REORDER | DIRECT, rule = ListsGroup::rule_car, needs_first = Kinds::of(Kind::Pair))] Car,
    /// `(cdr lst)`: returns the tail (second element) of pair `lst`.
    #[op("cdr", 1, FOLD | REORDER | DIRECT, rule = ListsGroup::rule_cdr, needs_first = Kinds::of(Kind::Pair))] Cdr,
    /// `(null? x)`: returns `#t` if `x` is the empty list `'()`, and `#f` otherwise.
    #[op("null?", 1, FOLD | DISCARD | PREDICATE | DIRECT, returns = facts::BOOLEAN, test = facts::kind(Kind::Null))] IsNull,
    /// `(pair? x)`: returns `#t` if `x` is a pair, and `#f` otherwise.
    #[op("pair?", 1, FOLD | DISCARD | PREDICATE | DIRECT, returns = facts::BOOLEAN, test = facts::kind(Kind::Pair))] IsPair,
    /// `(list? x)`: returns `#t` if `x` is a proper list (either the empty list `'()` or a chain of
    /// pairs terminating in `'()`), evaluated in $O(1)$ constant time.
    #[op("list?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::list())] IsList,
    /// `(memq x xs)`: returns the first sublist of `xs` whose `car` is `eq?` to `x`, or `#f` if not
    /// found.
    #[op("memq", 2, FOLD)] Memq,
    /// `(memv x xs)`: returns the first sublist of `xs` whose `car` is `eqv?` to `x`, or `#f` if not
    /// found.
    #[op("memv", 2, FOLD)] Memv,
    /// `(member x xs)`: returns the first sublist of `xs` whose `car` is `equal?` to `x`, or `#f` if
    /// not found.
    #[op("member", 2, FOLD | CHANGES)] Member,
}

impl ListsGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        self.run_root(cx.mc, operands, &mut *cx.fuel)
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            ListsGroup::Cons => fuel.made(mc, Pairs::new(mc).cons(operands.get(0), operands.get(1))?.value(mc)),
            ListsGroup::Car => operands.get(0).car(mc)?,
            ListsGroup::Cdr => operands.get(0).cdr(mc)?,
            ListsGroup::IsNull => Value::boolean(operands.get(0) == Value::NULL),
            ListsGroup::IsPair => Value::boolean(Pair::of(operands.get(0)).is_some()),
            ListsGroup::IsList => Value::boolean(Pairs::new(mc).is_list(operands.get(0))),
            ListsGroup::Memq => ListsGroup::find(mc, Same::Eq, false, operands.get(0), operands.get(1), fuel)?,
            ListsGroup::Memv => ListsGroup::find(mc, Same::Eqv, false, operands.get(0), operands.get(1), fuel)?,
            ListsGroup::Member => ListsGroup::find(mc, Same::Equal, false, operands.get(0), operands.get(1), fuel)?,
            ListsGroup::Caar => operands.get(0).car(mc)?.car(mc)?,
            ListsGroup::Cadr => operands.get(0).cdr(mc)?.car(mc)?,
            ListsGroup::Cdar => operands.get(0).car(mc)?.cdr(mc)?,
            ListsGroup::Cddr => operands.get(0).cdr(mc)?.cdr(mc)?,
            ListsGroup::Caaar => operands.get(0).car(mc)?.car(mc)?.car(mc)?,
            ListsGroup::Caadr => operands.get(0).cdr(mc)?.car(mc)?.car(mc)?,
            ListsGroup::Cadar => operands.get(0).car(mc)?.cdr(mc)?.car(mc)?,
            ListsGroup::Caddr => operands.get(0).cdr(mc)?.cdr(mc)?.car(mc)?,
            ListsGroup::Cdaar => operands.get(0).car(mc)?.car(mc)?.cdr(mc)?,
            ListsGroup::Cdadr => operands.get(0).cdr(mc)?.car(mc)?.cdr(mc)?,
            ListsGroup::Cddar => operands.get(0).car(mc)?.cdr(mc)?.cdr(mc)?,
            ListsGroup::Cdddr => operands.get(0).cdr(mc)?.cdr(mc)?.cdr(mc)?,
            ListsGroup::Caaaar => operands.get(0).car(mc)?.car(mc)?.car(mc)?.car(mc)?,
            ListsGroup::Caaadr => operands.get(0).cdr(mc)?.car(mc)?.car(mc)?.car(mc)?,
            ListsGroup::Caadar => operands.get(0).car(mc)?.cdr(mc)?.car(mc)?.car(mc)?,
            ListsGroup::Caaddr => operands.get(0).cdr(mc)?.cdr(mc)?.car(mc)?.car(mc)?,
            ListsGroup::Cadaar => operands.get(0).car(mc)?.car(mc)?.cdr(mc)?.car(mc)?,
            ListsGroup::Cadadr => operands.get(0).cdr(mc)?.car(mc)?.cdr(mc)?.car(mc)?,
            ListsGroup::Caddar => operands.get(0).car(mc)?.cdr(mc)?.cdr(mc)?.car(mc)?,
            ListsGroup::Cadddr => operands.get(0).cdr(mc)?.cdr(mc)?.cdr(mc)?.car(mc)?,
            ListsGroup::Cdaaar => operands.get(0).car(mc)?.car(mc)?.car(mc)?.cdr(mc)?,
            ListsGroup::Cdaadr => operands.get(0).cdr(mc)?.car(mc)?.car(mc)?.cdr(mc)?,
            ListsGroup::Cdadar => operands.get(0).car(mc)?.cdr(mc)?.car(mc)?.cdr(mc)?,
            ListsGroup::Cdaddr => operands.get(0).cdr(mc)?.cdr(mc)?.car(mc)?.cdr(mc)?,
            ListsGroup::Cddaar => operands.get(0).car(mc)?.car(mc)?.cdr(mc)?.cdr(mc)?,
            ListsGroup::Cddadr => operands.get(0).cdr(mc)?.car(mc)?.cdr(mc)?.cdr(mc)?,
            ListsGroup::Cdddar => operands.get(0).car(mc)?.cdr(mc)?.cdr(mc)?.cdr(mc)?,
            ListsGroup::Cddddr => operands.get(0).cdr(mc)?.cdr(mc)?.cdr(mc)?.cdr(mc)?,
            ListsGroup::Length => {
                let len = Pairs::new(mc).list_len(operands.get(0)).ok_or(Fault::WrongType)?;
                i64::try_from(len).ok().and_then(Value::fixnum).ok_or(Fault::OutOfRange)?
            }
            ListsGroup::ListTail => ListsGroup::list_tail(mc, operands.get(0), operands.get(1).as_index()?, false, fuel)?,
            ListsGroup::ListRef => {
                let tail = ListsGroup::list_tail(mc, operands.get(0), operands.get(1).as_index()?, true, fuel)?;
                Pair::of(tail).ok_or(Fault::WrongType)?.head(mc)
            }
            ListsGroup::Reverse => ListsGroup::reverse(mc, operands.get(0), fuel)?,
            ListsGroup::Append => ListsGroup::append(mc, operands.from(0), fuel)?,
            ListsGroup::Assq => ListsGroup::find(mc, Same::Eq, true, operands.get(0), operands.get(1), fuel)?,
            ListsGroup::Assv => ListsGroup::find(mc, Same::Eqv, true, operands.get(0), operands.get(1), fuel)?,
            ListsGroup::Assoc => ListsGroup::find(mc, Same::Equal, true, operands.get(0), operands.get(1), fuel)?,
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

    /// The rule of `car`, which the VM's core intrinsic declares.
    fn rule_car<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        CoreIntrinsic::Car.rule().and_then(|rule| rule(call))
    }

    /// The rule of `cdr`, which the VM's core intrinsic declares.
    fn rule_cdr<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        CoreIntrinsic::Cdr.rule().and_then(|rule| rule(call))
    }
}
