//! Tests of the rules of intrinsic operations in cp0, and of folding intrinsic calls.

use ragwort_vm::simplify::{Callee, Known, Rewrite, Simplify};
use ragwort_vm::structs::{BuiltinStruct, Structs};
use ragwort_vm::{IntrinsicRef, Groups, HostContext, Operands};

use super::*;

/// The group whose operations have rules. Each operation's constant says what it does when it runs, then what its rule does.
#[derive(ragwort_vm::Group)]
#[group(name = "rules", number = 258, calls = run, structs(Point, Size))]
pub enum Rules {
    #[op("pair", 2, DISCARD | CONSTRUCTS)] Pair,
    #[op("left", 1, DISCARD, rule = left)] Left,
    #[op("first-of", 2, rule = first_of)] FirstOf,
    #[op("second-of", 2, rule = second_of)] SecondOf,
    #[op("twice", 1, rule = twice)] Twice,
    #[op("swap-sub", 2, rule = swap_sub)] SwapSub,
    #[op("ping", 1, rule = ping)] Ping,
    #[op("pong", 1, rule = pong)] Pong,
    #[op("seven", 0, rule = seven)] Seven,
    #[op("opaque", 1, rule = opaque)] Opaque,
    #[op("malformed", 1, rule = malformed)] Malformed,
    #[op("double", 1, FOLD | DISCARD)] Double,
    #[op("make-point", 2, DISCARD, builds = Point)] MakePoint,
    #[op("make-size", 1, DISCARD, builds = Size)] MakeSize,
    // Breaks its `builds`: it returns its argument.
    #[op("fake-size", 1, builds = Size)] FakeSize,
}

/// A struct of [`Rules`]. The operations of the group write `y`, and a program cannot.
#[derive(ragwort_vm::BuiltinStruct)]
#[builtin(name = "point")]
pub struct Point<'gc> {
    x: Value<'gc>,
    #[host_written]
    y: Value<'gc>,
    #[mutable]
    z: Value<'gc>,
}

/// A struct of [`Rules`] that a program makes instances of.
#[derive(ragwort_vm::BuiltinStruct)]
#[builtin(name = "size")]
pub struct Size<'gc> {
    w: Value<'gc>,
}

/// Makes a pair. Its calls can be taken apart.
const PAIR: u16 = Rules::Pair.op();
/// Returns the head of a pair. A call on a `pair` call becomes its first argument.
const LEFT: u16 = Rules::Left.op();
/// Returns its first argument. A call becomes that argument.
const FIRST_OF: u16 = Rules::FirstOf.op();
/// Returns its second argument. A call becomes that argument.
const SECOND_OF: u16 = Rules::SecondOf.op();
/// Doubles a fixnum. A call becomes `(+ x x)`.
const TWICE: u16 = Rules::Twice.op();
/// Returns `b - a`. A call becomes `(- b a)`.
const SWAP_SUB: u16 = Rules::SwapSub.op();
/// Returns its argument. A call becomes a call of `pong`.
const PING: u16 = Rules::Ping.op();
/// Returns its argument. A call becomes a call of `ping`.
const PONG: u16 = Rules::Pong.op();
/// Returns 7. A call becomes 7.
const SEVEN: u16 = Rules::Seven.op();
/// Returns its argument. The rule keeps the call.
const OPAQUE: u16 = Rules::Opaque.op();
/// Returns its argument. The rule gives a rewrite that names an argument the call does not have.
const MALFORMED: u16 = Rules::Malformed.op();
/// Doubles a fixnum. It has no rule, but folds.
const DOUBLE: u16 = Rules::Double.op();
/// Makes a point of the builtin struct [`Point`].
const MAKE_POINT: u16 = Rules::MakePoint.op();
/// Makes a size of the builtin struct [`Size`].
const MAKE_SIZE: u16 = Rules::MakeSize.op();
/// Returns its argument, though it says it makes a size.
const FAKE_SIZE: u16 = Rules::FakeSize.op();

fn run<'gc>(op: Rules, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    let first = args.get(0);
    match op {
        Rules::Pair => Ok(Pairs::new(cx.mc()).list_with_tail(vec![first], args.get(1))?),
        Rules::Left => Ok(Pair::of(first).ok_or(Fault::WrongType)?.head(cx.mc())),
        Rules::SecondOf => Ok(args.get(1)),
        Rules::Twice | Rules::Double => Value::fixnum(first.as_fixnum().ok_or(Fault::WrongType)? * 2).ok_or(Fault::OutOfRange),
        Rules::SwapSub => {
            let difference = args.get(1).as_fixnum().ok_or(Fault::WrongType)? - first.as_fixnum().ok_or(Fault::WrongType)?;
            Value::fixnum(difference).ok_or(Fault::OutOfRange)
        }
        Rules::Seven => Ok(fix(7)),
        Rules::MakePoint => Ok(Point { x: first, y: args.get(1), z: fix(0) }.make(cx.mc())?.value(cx.mc())),
        Rules::MakeSize => Ok(Size { w: first }.make(cx.mc())?.value(cx.mc())),
        Rules::FirstOf | Rules::Ping | Rules::Pong | Rules::Opaque | Rules::Malformed | Rules::FakeSize => Ok(first),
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
    let groups = Groups::of::<Calc0>();
    let mut called = Vec::new();
    for op in ops {
        if let Op::Intrinsic { index, .. }
        | Op::TailIntrinsic { index, .. }
        | Op::Intrinsic1 { index, .. }
        | Op::Intrinsic2 { index, .. }
        | Op::Intrinsic3 { index, .. }
        | Op::CallIntrinsic { index, .. }
        | Op::TailCallIntrinsic { index, .. } = *op
            && let Some(intrinsic) = groups.at(index)
            && intrinsic.group() == rules_group
        {
            called.push(intrinsic.op());
        }
    }
    called
}

/// Returns the operations of [`Rules`] that the procedure `(lambda (x y) body)` calls. `x` is variable 0 and `y` is variable 1.
fn called_by(body: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Vec<u16> {
    let arena = Arena::new(1 << 22, 0);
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

/// Returns `(dot-ref read 'name)`, as code outside a module writes it.
fn dot<'gc>(mc: &Mutation<'gc>, read: Core<'gc>, name: &str) -> Core<'gc> {
    prim(CoreIntrinsic::DotRef, vec![read, Core::Quote(symbol(mc, name)), Core::Quote(Value::FALSE)])
}

/// Returns whether `ops` look a field up by name.
fn has_dot(ops: &[Op]) -> bool {
    ops.iter().any(|op| matches!(op, Op::DotRefHinted { .. }))
}

/// Returns `(struct-derived-from? tested 'type)` with the type of `shape`: the test that the bindings of a builtin struct declare.
fn is<'gc>(mc: &Mutation<'gc>, shape: &BuiltinStruct, tested: Core<'gc>) -> Core<'gc> {
    prim(CoreIntrinsic::IsStructDerivedFrom, vec![tested, Core::Quote(Value::object(mc, Structs(mc).builtin(shape).unwrap()))])
}

/// Returns whether `ops` test the type of a struct.
fn has_test(ops: &[Op]) -> bool {
    ops.iter().any(|op| format!("{op:?}").contains("IsStructDerivedFrom"))
}

/// The compiler knows the type of what a `builds` operation returns.
#[test]
fn an_operation_says_which_builtin_struct_it_builds() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        // (lambda (x) (let ((p (make-point x 2))) (cons (point? p) p)))
        let made = ops(mc, lambda(&[0], None, let_(vec![(2, rules(MAKE_POINT, vec![var(0), q(2)]))], prim(Cons, vec![is(mc, Point::DECLARED, var(2)), var(2)]))));
        assert!(!has_test(&made) && called(&made) == [MAKE_POINT]);
        // Nothing is known about a parameter.
        assert!(has_test(&ops(mc, lambda(&[0], None, is(mc, Point::DECLARED, var(0))))));
        // (lambda (x) (let ((p (make-point x 2))) p.y))
        let read = ops(mc, lambda(&[0], None, let_(vec![(2, rules(MAKE_POINT, vec![var(0), q(2)]))], dot(mc, var(2), "y"))));
        assert!(!has_dot(&read) && read.iter().any(|op| matches!(op, Op::StructField { k: 1, .. })));
    });
    assert_eq!(number(|mc| let_(vec![(2, rules(MAKE_POINT, vec![q(1), q(2)]))], when(is(mc, Point::DECLARED, var(2)), q(1), q(2)))), Ok(1));
    assert_eq!(number(|mc| let_(vec![(2, rules(MAKE_POINT, vec![q(1), q(2)]))], when(is(mc, Size::DECLARED, var(2)), q(1), q(2)))), Ok(2));
    assert_eq!(number(|mc| let_(vec![(2, rules(MAKE_POINT, vec![q(1), q(2)]))], dot(mc, var(2), "y"))), Ok(2));
}

/// The type test of a builtin struct is the test of any struct, so the compiler's facts about struct types hold for it.
#[test]
fn a_dot_on_a_known_builtin_struct_reads_the_field_by_position() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        // (lambda (p) (if (point? p) p.y 0))
        let known = ops(mc, lambda(&[0], None, when(is(mc, Point::DECLARED, var(0)), dot(mc, var(0), "y"), q(0))));
        assert!(!has_dot(&known) && known.iter().any(|op| matches!(op, Op::StructField { k: 1, .. })));
        // Nothing is known about `p`.
        assert!(has_dot(&ops(mc, lambda(&[0], None, dot(mc, var(0), "y")))));
        // A size is not sealed, so it can be of a subtype, which could have another field `w`.
        assert!(has_dot(&ops(mc, lambda(&[0], None, when(is(mc, Size::DECLARED, var(0)), dot(mc, var(0), "w"), q(0))))));
    });
    assert_eq!(number(|mc| app(lambda(&[0], None, when(is(mc, Point::DECLARED, var(0)), dot(mc, var(0), "y"), q(0))), vec![rules(MAKE_POINT, vec![q(1), q(2)])])), Ok(2));
    assert_eq!(number(|mc| app(lambda(&[0], None, when(is(mc, Point::DECLARED, var(0)), dot(mc, var(0), "y"), q(0))), vec![q(7)])), Ok(0));
    assert_eq!(number(|mc| app(lambda(&[0], None, dot(mc, var(0), "x")), vec![rules(MAKE_POINT, vec![q(1), q(2)])])), Ok(1));
}

/// A call of an operation that builds a struct is an instance of it, also when no variable holds the result.
#[test]
fn a_call_of_a_building_operation_is_a_known_struct() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let kind = Value::object(mc, Point::kind(mc).unwrap());
        // (lambda (a) (struct-ref (make-point a 2) point 1))
        let read = ops(mc, lambda(&[0], None, prim(CoreIntrinsic::StructRef, vec![rules(MAKE_POINT, vec![var(0), q(2)]), Core::Quote(kind), q(1)])));
        assert!(read.iter().any(|op| matches!(op, Op::StructField { k: 1, .. })) && !read.iter().any(|op| matches!(op, Op::StructRef { .. })), "{read:?}");
        // (lambda (a) (point? (make-point a 2))) and (lambda (a) (make-point a 2).y)
        assert!(!has_test(&ops(mc, lambda(&[0], None, is(mc, Point::DECLARED, rules(MAKE_POINT, vec![var(0), q(2)]))))));
        assert!(!has_dot(&ops(mc, lambda(&[0], None, dot(mc, rules(MAKE_POINT, vec![var(0), q(2)]), "y")))));
        // A size is not sealed, but the call is of a size itself and not of a subtype. So the read by name becomes a read by
        // position, for the call and for a variable bound to it.
        assert!(!has_dot(&ops(mc, lambda(&[0], None, dot(mc, rules(MAKE_SIZE, vec![var(0)]), "w")))));
        assert!(!has_dot(&ops(mc, lambda(&[0], None, let_(vec![(1, rules(MAKE_SIZE, vec![var(0)]))], dot(mc, var(1), "w"))))));
        assert!(!has_test(&ops(mc, lambda(&[0], None, is(mc, Size::DECLARED, rules(MAKE_SIZE, vec![var(0)]))))));
    });
    assert_eq!(number(|mc| dot(mc, rules(MAKE_SIZE, vec![q(4)]), "w")), Ok(4));
    assert_eq!(number(|mc| let_(vec![(1, rules(MAKE_SIZE, vec![q(4)]))], dot(mc, var(1), "w"))), Ok(4));
    // An operation that breaks its `builds` fails, so the compiler never sees a value it is wrong about. One that returns a size
    // it was given keeps it.
    assert_eq!(number(|mc| dot(mc, rules(FAKE_SIZE, vec![rules(MAKE_POINT, vec![q(1), q(2)])]), "x")), Err(Fault::NotBuilt));
    assert_eq!(number(|mc| dot(mc, rules(FAKE_SIZE, vec![q(4)]), "w")), Err(Fault::NotBuilt));
    assert_eq!(number(|mc| dot(mc, rules(FAKE_SIZE, vec![rules(MAKE_SIZE, vec![q(4)])]), "w")), Ok(4));
    assert_eq!(number(|mc| dot(mc, rules(MAKE_POINT, vec![q(1), q(2)]), "y")), Ok(2));
    assert_eq!(number(|mc| when(is(mc, Point::DECLARED, rules(MAKE_POINT, vec![q(1), q(2)])), q(1), q(2))), Ok(1));
    // A point is not a size.
    assert_eq!(number(|mc| when(is(mc, Size::DECLARED, rules(MAKE_POINT, vec![q(1), q(2)])), q(1), q(2))), Ok(2));
}

#[test]
fn a_program_cannot_assign_a_field_that_the_host_writes() {
    // (let ((p (make-point 1 2))) (dot-set! p 'y 5) p.y), with the type of `p` known and unknown.
    assert_eq!(number(|mc| let_(vec![(0, rules(MAKE_POINT, vec![q(1), q(2)]))], seq(1, assign(mc, var(0), "y"), dot(mc, var(0), "y")))), Err(Fault::Immutable));
    assert_eq!(number(|mc| app(lambda(&[0], None, seq(1, assign(mc, var(0), "y"), dot(mc, var(0), "y"))), vec![rules(MAKE_POINT, vec![q(1), q(2)])])), Err(Fault::Immutable));
    // It assigns a field that is only mutable.
    assert_eq!(number(|mc| let_(vec![(0, rules(MAKE_POINT, vec![q(1), q(2)]))], seq(1, assign(mc, var(0), "z"), dot(mc, var(0), "z")))), Ok(5));
}

/// The compiler keeps the fields of a struct that does not escape in registers. A write of a field that only the host writes
/// still faults. No front end makes such code: the struct has no constructor.
#[test]
fn a_struct_in_registers_refuses_the_write_of_a_host_written_field() {
    // (let ((p (make-struct 'point 1 2 3))) (struct-set! p 'point k 5) (struct-ref p 'point k)), for the field `y`, then for `x`.
    assert_eq!(number(|mc| written(mc, 1)), Err(Fault::Immutable));
    assert_eq!(number(|mc| written(mc, 0)), Err(Fault::Immutable));
}

/// Returns code that makes a point, sets its field `field` to 5, and reads the field.
fn written<'gc>(mc: &Mutation<'gc>, field: i64) -> Core<'gc> {
    let kind = Value::object(mc, Point::kind(mc).unwrap());
    let set = prim(CoreIntrinsic::StructSet, vec![var(0), Core::Quote(kind), q(field), q(5)]);
    let read = prim(CoreIntrinsic::StructRef, vec![var(0), Core::Quote(kind), q(field)]);
    let_(vec![(0, prim(CoreIntrinsic::MakeStruct, vec![Core::Quote(kind), q(1), q(2), q(3)]))], seq(1, set, read))
}

/// Returns `(dot-set! read 'name 5)`.
fn assign<'gc>(mc: &Mutation<'gc>, read: Core<'gc>, name: &str) -> Core<'gc> {
    prim(CoreIntrinsic::DotSet, vec![read, Core::Quote(symbol(mc, name)), Core::Quote(Value::FALSE), q(5)])
}

/// Every call in the compilers' code holds a [`Prim`], so an intrinsic reference must stay small. See [`IntrinsicRef`].
#[test]
fn primitives_and_nodes_stay_small() {
    assert!(size_of::<Prim>() <= 24, "{}", size_of::<Prim>());
    assert!(size_of::<crate::ir::l2::Node<'static, 'static>>() <= 40, "{}", size_of::<crate::ir::l2::Node<'static, 'static>>());
}
