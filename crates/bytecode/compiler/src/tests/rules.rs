//! Tests of the size of primitives, and of the builtin structs that intrinsic operations build.

use super::*;

/// Every call in the compilers' code holds a [`Prim`], so it must stay small.
#[test]
fn primitives_stay_small() {
    assert!(size_of::<Prim>() <= 24, "{}", size_of::<Prim>());
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
mod builtin_structs {
    use ragwort_bytecode_vm::structs::{BuiltinStruct, Structs};
    use ragwort_bytecode_vm::{IntrinsicRef, Groups, HostContext, Operands};

    use super::*;

    /// The group whose operations build builtin structs.
    #[derive(ragwort_bytecode_vm::Group)]
    #[group(name = "rules", number = 258, calls = run, structs(Point, Size))]
    pub enum Rules {
        #[op("make-point", 2, DISCARD, builds = Point)] MakePoint,
        #[op("make-size", 1, DISCARD, builds = Size)] MakeSize,
        // Breaks its `builds`: it returns its argument.
        #[op("fake-size", 1, builds = Size)] FakeSize,
    }

    /// A struct of [`Rules`]. The operations of the group write `y`, and a program cannot.
    #[derive(ragwort_bytecode_vm::BuiltinStruct)]
    #[builtin(name = "point")]
    pub struct Point<'gc> {
        x: Value<'gc>,
        #[host_written]
        y: Value<'gc>,
        #[mutable]
        z: Value<'gc>,
    }

    /// A struct of [`Rules`] that a program makes instances of.
    #[derive(ragwort_bytecode_vm::BuiltinStruct)]
    #[builtin(name = "size")]
    pub struct Size<'gc> {
        w: Value<'gc>,
    }

    /// Makes a point of the builtin struct [`Point`].
    const MAKE_POINT: u16 = Rules::MakePoint.op();
    /// Makes a size of the builtin struct [`Size`].
    const MAKE_SIZE: u16 = Rules::MakeSize.op();
    /// Returns its argument, though it says it makes a size.
    const FAKE_SIZE: u16 = Rules::FakeSize.op();

    fn run<'gc>(op: Rules, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let first = args.get(0);
        match op {
            Rules::MakePoint => Ok(Point { x: first, y: args.get(1), z: fix(0) }.make(cx.mc())?.value(cx.mc())),
            Rules::MakeSize => Ok(Size { w: first }.make(cx.mc())?.value(cx.mc())),
            Rules::FakeSize => Ok(first),
        }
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
}
