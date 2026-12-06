//! Tests of the rules of intrinsic operations in cp0, and of folding intrinsic calls.

use ragwort_vm::simplify::{Callee, Known, Rewrite, Simplify};
use ragwort_vm::{IntrinsicOp, IntrinsicRef, IntrinsicTable, Group, Groups, HostContext, Operands, Traits};

use super::*;

/// The group whose operations have rules. Each operation's comment says what it does when it runs, then what its rule does.
pub struct Rules;

/// Makes a pair. Its calls can be taken apart.
const PAIR: u16 = 0;
/// Returns the head of a pair. A call on a `pair` call becomes its first argument.
const LEFT: u16 = 1;
/// Returns its first argument. A call becomes that argument.
const FIRST_OF: u16 = 2;
/// Returns its second argument. A call becomes that argument.
const SECOND_OF: u16 = 3;
/// Doubles a fixnum. A call becomes `(+ x x)`.
const TWICE: u16 = 4;
/// Returns `b - a`. A call becomes `(- b a)`.
const SWAP_SUB: u16 = 5;
/// Returns its argument. A call becomes a call of `pong`.
const PING: u16 = 6;
/// Returns its argument. A call becomes a call of `ping`.
const PONG: u16 = 7;
/// Returns 7. A call becomes 7.
const SEVEN: u16 = 8;
/// Returns its argument. The rule keeps the call.
const OPAQUE: u16 = 9;
/// Returns its argument. The rule gives a rewrite that names an argument the call does not have.
const MALFORMED: u16 = 10;
/// Doubles a fixnum. It has no rule, but folds.
const DOUBLE: u16 = 11;

impl Group for Rules {
    const TABLE: &'static IntrinsicTable = &IntrinsicTable {
        name: "rules",
        ops: &[
            IntrinsicOp::value("pair", 2, Traits::DISCARD.union(Traits::CONSTRUCTS)),
            IntrinsicOp::value("left", 1, Traits::DISCARD).with_rule(left),
            IntrinsicOp::value("first-of", 2, Traits::empty()).with_rule(first_of),
            IntrinsicOp::value("second-of", 2, Traits::empty()).with_rule(second_of),
            IntrinsicOp::value("twice", 1, Traits::empty()).with_rule(twice),
            IntrinsicOp::value("swap-sub", 2, Traits::empty()).with_rule(swap_sub),
            IntrinsicOp::value("ping", 1, Traits::empty()).with_rule(ping),
            IntrinsicOp::value("pong", 1, Traits::empty()).with_rule(pong),
            IntrinsicOp::value("seven", 0, Traits::empty()).with_rule(seven),
            IntrinsicOp::value("opaque", 1, Traits::empty()).with_rule(opaque),
            IntrinsicOp::value("malformed", 1, Traits::empty()).with_rule(malformed),
            IntrinsicOp::value("double", 1, Traits::FOLD.union(Traits::DISCARD)),
        ],
    };

    fn call<'gc>(op: u16, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let first = args.get(0);
        match op {
            PAIR => Ok(Pairs::new(cx.mc()).list_with_tail(vec![first], args.get(1))?),
            LEFT => Ok(Pair::of(first).ok_or(Fault::WrongType)?.head(cx.mc())),
            SECOND_OF => Ok(args.get(1)),
            TWICE | DOUBLE => Value::fixnum(first.as_fixnum().ok_or(Fault::WrongType)? * 2).ok_or(Fault::OutOfRange),
            SWAP_SUB => {
                let difference = args.get(1).as_fixnum().ok_or(Fault::WrongType)? - first.as_fixnum().ok_or(Fault::WrongType)?;
                Value::fixnum(difference).ok_or(Fault::OutOfRange)
            }
            SEVEN => Ok(fix(7)),
            _ => Ok(first),
        }
    }
}

fn left<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    let Known::Made { callee, .. } = call.arg(0) else { return None };
    if callee != call.sibling(PAIR)? {
        return None;
    }
    let mut rewrite = Rewrite::new();
    rewrite.part(0, 0);
    Some(rewrite)
}

fn first_of<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    Some(Rewrite::to_arg(0))
}

fn second_of<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    Some(Rewrite::to_arg(1))
}

fn twice<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    let mut rewrite = Rewrite::new();
    let first = rewrite.arg(0);
    let second = rewrite.arg(0);
    rewrite.call(Callee::Core(CoreIntrinsic::Add), &[first, second]);
    Some(rewrite)
}

fn swap_sub<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    let mut rewrite = Rewrite::new();
    let second = rewrite.arg(1);
    let first = rewrite.arg(0);
    rewrite.call(Callee::Core(CoreIntrinsic::Sub), &[second, first]);
    Some(rewrite)
}

/// Returns a rewrite to a call of `op` of the same group with the call's argument.
fn calling<'gc>(call: &Simplify<'_, 'gc>, op: u16) -> Option<Rewrite<'gc>> {
    let mut rewrite = Rewrite::new();
    let arg = rewrite.arg(0);
    rewrite.call(call.sibling(op)?, &[arg]);
    Some(rewrite)
}

fn ping<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    calling(call, PONG)
}

fn pong<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    calling(call, PING)
}

fn seven<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    Some(Rewrite::to_constant(fix(7)))
}

fn opaque<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    None
}

fn malformed<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
    Some(Rewrite::to_arg(3))
}

/// Returns the reference to operation `op` of [`Rules`].
fn rule(op: u16) -> IntrinsicRef {
    let groups = Groups::of::<Calc0>();
    groups.op(groups.number("rules").unwrap(), op).unwrap()
}

fn rules<'gc>(op: u16, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(Prim::Intrinsic(rule(op)), args, None)
}

/// Returns the operations of [`Rules`] that `ops` call.
fn called(ops: &[Op]) -> Vec<u16> {
    let rules_group = rule(0).group();
    let mut called = Vec::new();
    for op in ops {
        if let Op::Intrinsic { group, operation, .. }
        | Op::TailIntrinsic { group, operation, .. }
        | Op::Intrinsic1 { group, operation, .. }
        | Op::Intrinsic2 { group, operation, .. }
        | Op::CallIntrinsic { group, operation, .. }
        | Op::TailCallIntrinsic { group, operation, .. } = *op
            && group == rules_group
        {
            called.push(operation);
        }
    }
    called
}

/// Returns the operations of [`Rules`] that the procedure `(lambda (x y) body)` calls. `x` is variable 0 and `y` is variable 1.
fn called_by(body: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Vec<u16> {
    let mut arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| called(&ops(mc, lambda(&[0, 1], None, body(mc)))))
}

#[test]
fn a_foldable_intrinsic_with_constant_arguments_runs_when_compiled() {
    assert_eq!(number(|_| rules(DOUBLE, vec![q(21)])), Ok(42));
    assert_eq!(called_by(|_| rules(DOUBLE, vec![q(21)])), []);
    assert_eq!(called_by(|_| rules(DOUBLE, vec![var(0)])), [DOUBLE]);
    // A call that would fault is left to fault when it runs.
    assert_eq!(number(|_| rules(DOUBLE, vec![Core::Quote(Value::TRUE)])), Err(Fault::WrongType));
    assert_eq!(called_by(|_| rules(DOUBLE, vec![Core::Quote(Value::TRUE)])), [DOUBLE]);
}

#[test]
fn a_rule_rewrites_a_call_to_a_constant_an_argument_or_a_call() {
    assert_eq!(number(|_| rules(SEVEN, vec![])), Ok(7));
    assert_eq!(called_by(|_| rules(SEVEN, vec![])), []);
    assert_eq!(number(|_| app(lambda(&[0, 1], None, rules(FIRST_OF, vec![var(0), var(1)])), vec![q(1), q(2)])), Ok(1));
    assert_eq!(called_by(|_| rules(FIRST_OF, vec![var(0), var(1)])), []);
    assert_eq!(number(|_| app(lambda(&[0, 1], None, rules(TWICE, vec![var(0)])), vec![q(21), q(0)])), Ok(42));
    assert_eq!(called_by(|_| rules(TWICE, vec![var(0)])), []);
}

#[test]
fn a_rule_that_keeps_the_call_or_gives_a_malformed_rewrite_leaves_it() {
    assert_eq!(called_by(|_| rules(OPAQUE, vec![var(0)])), [OPAQUE]);
    assert_eq!(called_by(|_| rules(MALFORMED, vec![var(0)])), [MALFORMED]);
    assert_eq!(number(|_| rules(MALFORMED, vec![q(5)])), Ok(5));
}

#[test]
fn arguments_a_rewrite_drops_still_run_in_order() {
    // (let ((x 0)) (+ (first-of 5 (begin (set! x 9) 0)) x))
    assert_eq!(number(|_| let_(vec![(0, q(0))], add(rules(FIRST_OF, vec![q(5), seq(1, set(0, q(9)), q(0))]), var(0)))), Ok(14));
    // (let ((x 0)) (+ (second-of (begin (set! x 1) 0) (begin (set! x (+ x 10)) x)) (* x 100)))
    assert_eq!(number(|_| let_(vec![(0, q(0))], add(effects(SECOND_OF, q(0)), prim(CoreIntrinsic::Mul, vec![var(0), q(100)])))), Ok(1111));
    // The rewrite of `(swap-sub a b)` evaluates `b` before `a`. Their effects still happen in the order they are written.
    assert_eq!(number(|_| let_(vec![(0, q(0))], effects(SWAP_SUB, var(0)))), Ok(10));
}

/// Returns `(op (begin (set! x 1) first) (begin (set! x (+ x 10)) x))`, where `x` is variable 0.
fn effects<'gc>(op: u16, first: Core<'gc>) -> Core<'gc> {
    rules(op, vec![seq(1, set(0, q(1)), first), seq(2, set(0, add(var(0), q(10))), var(0))])
}

#[test]
fn an_argument_a_rewrite_uses_twice_runs_once() {
    // (let ((x 0)) (+ (twice (begin (set! x (+ x 1)) x)) (* x 100)))
    assert_eq!(number(|_| let_(vec![(0, q(0))], add(rules(TWICE, vec![seq(1, set(0, add(var(0), q(1))), var(0))]), prim(CoreIntrinsic::Mul, vec![var(0), q(100)])))), Ok(102));
}

#[test]
fn a_rule_takes_apart_a_call_that_makes_an_object() {
    assert_eq!(number(|_| rules(LEFT, vec![rules(PAIR, vec![q(4), q(2)])])), Ok(4));
    assert_eq!(called_by(|_| rules(LEFT, vec![rules(PAIR, vec![var(0), q(2)])])), []);
    // The other argument of the pair still runs.
    assert_eq!(number(|_| let_(vec![(0, q(0))], add(rules(LEFT, vec![rules(PAIR, vec![q(4), seq(1, set(0, q(9)), q(2))])]), var(0)))), Ok(13));
    // A variable bound to the pair is known to hold it.
    assert_eq!(called_by(|_| let_(vec![(2, rules(PAIR, vec![var(0), q(2)]))], rules(LEFT, vec![var(2)]))), []);
    assert_eq!(called_by(|_| let_(vec![(2, rules(PAIR, vec![var(0), q(2)]))], prim(Cons, vec![rules(LEFT, vec![var(2)]), var(2)]))), [PAIR]);
}

#[test]
fn rules_that_undo_each_other_stop() {
    assert_eq!(number(|_| app(lambda(&[0], None, rules(PING, vec![var(0)])), vec![q(3)])), Ok(3));
    assert_eq!(called_by(|_| rules(PING, vec![var(0)])).len(), 1);
}

/// Every call in the compilers' code holds a [`Prim`], so an intrinsic reference must stay small. See [`IntrinsicRef`].
#[test]
fn primitives_and_nodes_stay_small() {
    assert!(size_of::<Prim>() <= 24, "{}", size_of::<Prim>());
    assert!(size_of::<crate::ir::l2::Node<'static, 'static>>() <= 40, "{}", size_of::<crate::ir::l2::Node<'static, 'static>>());
}
