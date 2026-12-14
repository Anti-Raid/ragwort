use std::sync::atomic::{AtomicU32, Ordering};

use ragwort_common_types::constant::Constants;
use ragwort_common_types::gc::{Arena, Gc, Mutation, Value, WINDOW};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_bytecode_vm::Intrinsic::{Add, Car, Cons, Eq, MakeBox, ModuleRef, Not, SetBox, Unbox};
use ragwort_bytecode_vm::frame::{ARGS, MAX_PARAMS};
use ragwort_bytecode_vm::objects::{Bytecode, BytecodeFields, Closure, ClosureFields, Condition, ConditionFields, GuardTableFields};
use ragwort_bytecode_vm::{Fault, Intrinsic, MIN_SEGMENT, Machine, MachineOp, Op, Outcome, Request};

use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::{Keyword, Symbols};
use ragwort_common_types::syntax::SyntaxSpan;

use super::*;
use ragwort_common_compiler::Var;
use ragwort_bytecode_vm::host::{HostCall, HostCx, HostDef, HostFlags, HostLibrary, Reply, host_call};
use ragwort_common_front::{Arg, CaseLambda, Core, Formal, GlobalError, Lambda, OptionalLambda, Place, structs};
use crate::module::{BuildError, Description, Filter, Form, Import, Imports, Item, Locals, ModuleBuilder, ModuleError, NoModules, Provide, Require, RequireSpec, Unusable};
use ragwort_common_core::structs::{FieldFlags, Structs};
use ragwort_common_core::module::Modules;

fn fix<'gc>(n: i64) -> Value<'gc> {
    Value::fixnum(n).unwrap()
}

fn q<'gc>(n: i64) -> Core<'gc> {
    Core::Quote(fix(n))
}

fn var<'gc>(v: u32) -> Core<'gc> {
    Core::Ref(Place::Local(Var(v)))
}

fn prim<'gc>(i: Intrinsic, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(Prim::Intrinsic(i), args, None)
}

fn add<'gc>(a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    prim(Add, vec![a, b])
}

fn eq<'gc>(a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    prim(Eq, vec![a, b])
}

fn when<'gc>(test: Core<'gc>, then: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
    Core::If(Box::new(test), Box::new(then), Box::new(other))
}

fn let_<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    Core::Let(binds.into_iter().map(|(v, e)| (Var(v), e)).collect(), Box::new(body))
}

fn letrec<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    Core::Letrec(binds.into_iter().map(|(v, e)| (Var(v), e)).collect(), Box::new(body))
}

/// Builds a sequence that binds `a` to unused variable `v`, then evaluates `b`.
fn seq<'gc>(v: u32, a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    let_(vec![(v, a)], b)
}

/// Builds a lambda with an ID distinct from every other test lambda.
fn lambda<'gc>(params: &[u32], rest: Option<u32>, body: Core<'gc>) -> Core<'gc> {
    optional_lambda(params, 0, rest, body)
}

/// Returns a lambda ID distinct from every other test lambda.
fn lambda_id() -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

/// Builds a lambda with `optional` trailing optional parameters.
fn optional_lambda<'gc>(params: &[u32], optional: u32, rest: Option<u32>, body: Core<'gc>) -> Core<'gc> {
    Core::Lambda(clause_with(params, optional, rest, body))
}

/// Builds the lambda of a clause.
fn clause<'gc>(params: &[u32], rest: Option<u32>, body: Core<'gc>) -> Lambda<'gc> {
    clause_with(params, 0, rest, body)
}

fn clause_with<'gc>(params: &[u32], optional: u32, rest: Option<u32>, body: Core<'gc>) -> Lambda<'gc> {
    Lambda { id: lambda_id(), params: params.iter().map(|&v| Var(v)).collect(), optional, rest: rest.map(Var), body: Box::new(body), name: None, at: None }
}

/// Builds a `case-lambda` with `clauses`.
fn case<'gc>(clauses: Vec<Lambda<'gc>>) -> Core<'gc> {
    Core::CaseLambda(CaseLambda { id: lambda_id(), clauses, name: None, at: None })
}

fn app<'gc>(f: Core<'gc>, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::App(Box::new(f), args, None)
}

/// Builds a call of the imported procedure `import`.
fn call<'gc>(import: Import<'gc>, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::App(Box::new(Core::Import(import)), args, None)
}

fn set<'gc>(v: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Set(Place::Local(Var(v)), Box::new(value))
}

/// Compiles and runs the expression from `build`, then passes its result or fault to `check`.
fn eval(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>, check: impl for<'gc> FnOnce(&Mutation<'gc>, Result<Value<'gc>, Fault>)) {
    // Room for the compiler's tables of the largest programs here, which count against the limit.
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let thunk = Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &build(mc)).unwrap();
        let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        let result = loop {
            match machine.run(mc).unwrap() {
                Outcome::Paused => {}
                Outcome::Yielded(_) => panic!("yielded"),
                Outcome::Done(value) => break Ok(value),
                Outcome::Raised(raised) => break Err(raised.downcast::<Condition>(mc).unwrap().failure(mc).unwrap().fault),
            }
        };
        check(mc, result);
    });
}

/// Compiles and runs the expression from `build`, returning its fixnum result.
fn number(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Result<i64, Fault> {
    let mut got = Err(Fault::Malformed);
    eval(build, |_, result| got = result.map(|v| v.as_fixnum().unwrap()));
    got
}

fn items<'gc>(mc: &Mutation<'gc>, mut v: Value<'gc>) -> Vec<i64> {
    let mut out = Vec::new();
    while let Some(pair) = Pair::of(v) {
        out.push(pair.head(mc).as_fixnum().unwrap());
        v = pair.tail(mc);
    }
    assert_eq!(v, Value::NULL);
    out
}

fn error(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> CompileError {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &build(mc)).unwrap_err())
}

#[test]
fn quotes_ifs_and_intrinsics() {
    assert_eq!(number(|_| when(eq(q(1), q(1)), add(q(1), q(2)), q(0))), Ok(3));
    assert_eq!(number(|_| when(Core::Quote(Value::FALSE), q(1), q(2))), Ok(2));
    // A quoted datum is the object itself.
    eval(
        |mc| {
            let list = Pairs::new(mc).list(&[fix(1), fix(2), fix(3)]).unwrap();
            prim(Eq, vec![Core::Quote(list), Core::Quote(list)])
        },
        |_, result| assert_eq!(result, Ok(Value::TRUE)),
    );
    eval(|mc| Core::Quote(Pairs::new(mc).list(&[fix(1), fix(2)]).unwrap()), |mc, result| assert_eq!(items(mc, result.unwrap()), [1, 2]));
}

#[test]
fn lets_and_assignments_of_registers() {
    // (let ((x 1) (y 2)) (set! x (+ x y)) (+ x y))
    assert_eq!(number(|_| let_(vec![(0, q(1)), (1, q(2))], seq(2, set(0, add(var(0), var(1))), add(var(0), var(1))))), Ok(5));
    // (let ((x 1)) (set! x 2)) is void.
    eval(|_| let_(vec![(0, q(1))], set(0, q(2))), |_, result| assert_eq!(result, Ok(Value::VOID)));
    // (let ((f (lambda (x) (+ x 1)))) (+ (f 1) (f 2))): calls in arguments.
    assert_eq!(number(|_| let_(vec![(0, lambda(&[1], None, add(var(1), q(1))))], add(app(var(0), vec![q(1)]), app(var(0), vec![q(2)])))), Ok(5));
}

#[test]
fn closures_share_boxes() {
    // (let ((n 0)) (let ((inc (lambda () (set! n (+ n 1)) n))) (inc) (inc) (inc)))
    fn inc<'gc>() -> Core<'gc> {
        lambda(&[], None, seq(2, set(0, add(var(0), q(1))), var(0)))
    }
    assert_eq!(number(|_| let_(vec![(0, q(0))], let_(vec![(1, inc())], seq(3, app(var(1), vec![]), seq(4, app(var(1), vec![]), app(var(1), vec![])))))), Ok(3));

    // ((lambda (x) (let ((get (lambda () x))) (set! x 41) (+ (get) 1))) 0): box the captured parameter
    // on entry so the closure observes later assignments.
    fn get<'gc>() -> Core<'gc> {
        lambda(&[0], None, let_(vec![(1, lambda(&[], None, var(0)))], seq(2, set(0, q(41)), add(app(var(1), vec![]), q(1)))))
    }
    assert_eq!(number(|_| app(get(), vec![q(0)])), Ok(42));

    // ((((lambda (x) (lambda () (lambda () x))) 7))): the innermost lambda captures `x` from an upvalue of the lambda around it.
    fn nested<'gc>() -> Core<'gc> {
        lambda(&[0], None, lambda(&[], None, lambda(&[], None, var(0))))
    }
    assert_eq!(number(|_| app(app(app(nested(), vec![q(7)]), vec![]), vec![])), Ok(7));
}

#[test]
fn letrec_and_tail_calls() {
    // (letrec ((even? (lambda (n) (if (eq? n 0) #t (odd? (+ n -1)))))
    //          (odd? (lambda (n) (if (eq? n 0) #f (even? (+ n -1))))))
    //   (even? 100001))
    eval(
        |_| {
            let even = lambda(&[2], None, when(eq(var(2), q(0)), Core::Quote(Value::TRUE), app(var(1), vec![add(var(2), q(-1))])));
            let odd = lambda(&[3], None, when(eq(var(3), q(0)), Core::Quote(Value::FALSE), app(var(0), vec![add(var(3), q(-1))])));
            letrec(vec![(0, even), (1, odd)], app(var(0), vec![q(100_001)]))
        },
        |_, result| assert_eq!(result, Ok(Value::FALSE)),
    );

    // (letrec ((loop (lambda (n acc) (if (eq? n 0) acc (loop (+ n -1) (+ acc 2)))))) (loop 1000000 0))
    assert_eq!(
        number(|_| {
            let looping = lambda(&[1, 2], None, when(eq(var(1), q(0)), var(2), app(var(0), vec![add(var(1), q(-1)), add(var(2), q(2))])));
            letrec(vec![(0, looping)], app(var(0), vec![q(1_000_000), q(0)]))
        }),
        Ok(2_000_000)
    );

    // (letrec ((sum (lambda (n) (if (eq? n 0) 0 (+ n (sum (+ n -1))))))) (sum 10000)), deep enough
    // to cross segments.
    assert_eq!(
        number(|_| {
            let sum = lambda(&[1], None, when(eq(var(1), q(0)), q(0), add(var(1), app(var(0), vec![add(var(1), q(-1))]))));
            letrec(vec![(0, sum)], app(var(0), vec![q(10_000)]))
        }),
        Ok(50_005_000)
    );
}

/// Builds `(lambda (a) (+ (+ a x) (+ (+ a a) (+ x x))))` with `x` as variable 0.
fn big<'gc>(a: u32) -> Core<'gc> {
    lambda(&[a], None, big_sum(a))
}

/// Returns `(+ (+ a x) (+ (+ a a) (+ x x)))`, which is `3a + 3x`, with `x` as variable 0.
fn big_sum<'gc>(a: u32) -> Core<'gc> {
    add(add(var(a), var(0)), add(add(var(a), var(a)), add(var(0), var(0))))
}

/// Builds a lambda of `a` whose body is [`huge_sum`]. Its calls are too big to integrate.
fn huge<'gc>(a: u32) -> Core<'gc> {
    lambda(&[a], None, huge_sum(a))
}

/// Adds eight copies of [`big_sum`], which is `24a + 24x`.
fn huge_sum<'gc>(a: u32) -> Core<'gc> {
    let quarter = add(add(big_sum(a), big_sum(a)), add(big_sum(a), big_sum(a)));
    add(quarter, add(add(big_sum(a), big_sum(a)), add(big_sum(a), big_sum(a))))
}

#[test]
fn lambdas_only_called_in_tail_position_are_jumps() {
    // Run `(f 0)`, `(f 1)`, and `(f 2)` for the generated recursive `f`, encode their results in base
    // 1000, and count generated closures.
    fn check(name: &str, body: impl for<'gc> Fn(&Mutation<'gc>) -> Core<'gc>, expect: i64, closures: usize) {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| {
            fn call<'gc>(argument: i64) -> Core<'gc> {
                app(var(9), vec![q(argument)])
            }
            let all = add(prim(Intrinsic::Mul, vec![call(0), q(1_000_000)]), add(prim(Intrinsic::Mul, vec![call(1), q(1000)]), call(2)));
            // `f` assigns itself, so its calls are not integrated and its joins stay in its own code.
            let thunk = Compiler::DEFAULT.compile_core(mc, None, &letrec(vec![(9, lambda(&[0], None, body(mc)))], seq(11, set(9, var(9)), all))).unwrap();
            let ops = all_ops(mc, thunk);
            let made = ops.iter().filter(|op| matches!(op, Op::NewClosure { .. })).count();
            assert_eq!(made, closures, "{name}: {ops:?}");
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
            let Outcome::Done(value) = machine.run(mc).unwrap() else { panic!("{name}") };
            assert_eq!(value.as_fixnum(), Some(expect), "{name}");
        });
    }
    // `(let ((k big)) (if (eq? x 0) (k 1) (if (eq? x 1) (k 2) other)))`; `(k a)` is `3a + 3x`.
    fn branches<'gc>(k: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
        let_(vec![(1, k)], when(eq(var(0), q(0)), app(var(1), vec![q(1)]), when(eq(var(0), q(1)), app(var(1), vec![q(2)]), other)))
    }
    check("tail", |_| branches(big(2), q(5)), 3_009_005, 0);
    // The calls are in tail position relative to the `let`, not the enclosing function.
    check("in an argument", |_| add(q(100), branches(big(2), q(5))), 103_109_105, 0);
    // `(let loop ((n x)) (let ((k (lambda (m) (if (eq? m 0) 7 (loop (+ m -1)))))) (if (eq? n 0)
    // (k 0) (k n))))`: the loop's body jumps to a join, and the join jumps back to the loop.
    check(
        "with a loop",
        |_| {
            let k = lambda(&[3], None, when(eq(var(3), q(0)), q(7), app(var(4), vec![add(var(3), q(-1))])));
            let body = let_(vec![(5, k)], when(eq(var(6), q(0)), app(var(5), vec![q(0)]), app(var(5), vec![var(6)])));
            letrec(vec![(4, lambda(&[6], None, body))], app(var(4), vec![var(0)]))
        },
        7_007_007,
        0,
    );
    // `(let ((k big)) (+ 100 (if ...)))`: calls share the `if`'s tail context, so place the join at the
    // `if`, not at the `let`.
    check("under an argument", |_| let_(vec![(1, big(2))], add(q(100), when(eq(var(0), q(0)), app(var(1), vec![q(1)]), when(eq(var(0), q(1)), app(var(1), vec![q(2)]), q(5))))), 103_109_105, 0);
    // `(let loop ((n 3) (acc 0)) (if (eq? n 0) acc (loop (+ n -1) (+ acc (let ((k big)) (if ...))))))`.
    check(
        "in a loop's argument",
        |_| {
            let k = let_(vec![(1, big(2))], when(eq(var(0), q(0)), app(var(1), vec![q(1)]), when(eq(var(0), q(1)), app(var(1), vec![q(2)]), q(5))));
            let body = when(eq(var(3), q(0)), var(4), app(var(6), vec![add(var(3), q(-1)), add(var(4), k)]));
            letrec(vec![(6, lambda(&[3, 4], None, body))], app(var(6), vec![q(3), q(0)]))
        },
        9_027_015,
        0,
    );
    // Calls in separate arguments have different return destinations.
    check("in two arguments", |_| let_(vec![(1, huge(2))], add(app(var(1), vec![q(1)]), app(var(1), vec![q(2)]))), 72_120_168, 1);
    // `(let ((k big)) (let ((g (lambda (z) (if (eq? z c) (k 1) (k 2)))) (h 0)) (set! h g) (+ (h 0)
    // (* 10 (h 1)))))`: `k` can be placed as a join inside `g`. `g` then captures the variables that `k` uses, instead of `k` itself.
    fn inside<'gc>(k: Core<'gc>, c: Core<'gc>) -> Core<'gc> {
        let g = lambda(&[4], None, when(eq(var(4), c), app(var(1), vec![q(1)]), app(var(1), vec![q(2)])));
        let calls = add(app(var(6), vec![q(0)]), prim(Intrinsic::Mul, vec![app(var(6), vec![q(1)]), q(10)]));
        let_(vec![(1, k)], let_(vec![(3, g), (6, q(0))], seq(10, set(6, var(3)), calls)))
    }
    check("in the lambda that calls it", |_| inside(big(2), q(0)), 63_096_129, 1);
    // `g` already captures `x`, so moving the join does not add that capture.
    check("in a lambda capturing what it does", |_| inside(big(2), var(0)), 63_069_132, 1);
    // With `(let ((w (+ x 1))) ...)` and `k` also using `w`, moving `k` would replace one capture with
    // two. Keep the closure.
    check(
        "not in a lambda that'd capture more",
        |_| {
            // `k` is too big to integrate: `24a + 24x + w`.
            let k = lambda(&[2], None, add(huge_sum(2), var(5)));
            let_(vec![(5, add(var(0), q(1)))], inside(k, q(0)))
        },
        515_791_065,
        2,
    );
    // Keep a closure when the lambda escapes or lacks a common tail context.
    // `(let ((y 0)) (set! y k) (y 2))`.
    check("escaping", |_| branches(big(2), let_(vec![(3, q(0))], seq(10, set(3, var(1)), app(var(3), vec![q(2)])))), 3_009_012, 1);
    // `k` is too big to integrate: `24a + 24x`.
    check("not in tail position", |_| branches(huge(2), add(q(1), app(var(1), vec![q(2)]))), 24_072_097, 1);
}

#[test]
fn letrec_groups_only_called_in_tail_position_are_jumps() {
    // Runs the generated program through pauses and checks its closure-allocation and call counts.
    fn check(name: &str, build: impl for<'gc> Fn(&Mutation<'gc>) -> Core<'gc>, expect: i64, closures: usize, calls: bool) {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| {
            let thunk = Compiler::DEFAULT.compile_core(mc, None, &build(mc)).unwrap();
            let ops = all_ops(mc, thunk);
            assert_eq!(ops.iter().filter(|op| matches!(op, Op::NewClosure { .. })).count(), closures, "{name}: {ops:?}");
            assert_eq!(ops.iter().any(|op| matches!(op, Op::Call { .. } | Op::TailCall { .. })), calls, "{name}: {ops:?}");
            assert!(!ops.contains(&Op::Jump { offset: 0 }), "{name}: {ops:?}");
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
            let value = loop {
                match machine.run(mc).unwrap() {
                    Outcome::Paused => {}
                    Outcome::Done(value) => break value,
                    _ => panic!("{name}"),
                }
            };
            assert_eq!(value.as_fixnum(), Some(expect), "{name}");
        });
    }
    // `(lambda (n) (if (eq? n 0) done (next (+ n -1))))`, with `n` variable `v`.
    fn state<'gc>(v: u32, done: i64, next: u32) -> Core<'gc> {
        lambda(&[v], None, when(eq(var(v), q(0)), q(done), app(var(next), vec![add(var(v), q(-1))])))
    }
    check("even and odd", |_| letrec(vec![(0, state(2, 1, 1)), (1, state(3, 0, 0))], app(var(0), vec![q(1_000_001)])), 0, 0, false);
    // Run a three-state cycle, a -> b -> c -> a, for one million steps starting at a; the final state
    // is b.
    check("three states", |_| letrec(vec![(0, state(3, 1, 1)), (1, state(4, 2, 2)), (2, state(5, 3, 0))], app(var(0), vec![q(1_000_000)])), 2, 0, false);
    // `(+ 100 (letrec ((lp (lambda (n acc) (if (eq? n 0) (+ acc x) ...)))) (if (eq? x 1) (lp 10 0)
    // (lp 3 0))))`. The loop is started from two call sites. The test runs it with `x` = 1 and with `x` = 0.
    // The loop captures `x`. Unless it becomes a join, each run allocates a closure for it.
    check(
        "a loop started twice",
        |_| {
            let lp = lambda(&[2, 3], None, when(eq(var(2), q(0)), add(var(3), var(0)), app(var(1), vec![add(var(2), q(-1)), add(var(3), var(2))])));
            let started = letrec(vec![(1, lp)], when(eq(var(0), q(1)), app(var(1), vec![q(10), q(0)]), app(var(1), vec![q(3), q(0)])));
            let f = lambda(&[0], None, add(q(100), started));
            // `f` assigns itself, so its calls are not integrated.
            let calls = add(prim(Intrinsic::Mul, vec![app(var(9), vec![q(1)]), q(1000)]), app(var(9), vec![q(0)]));
            letrec(vec![(9, f)], seq(11, set(9, var(9)), calls))
        },
        156_106,
        0,
        true,
    );
    // `(let loop ((x 0)) (if (eq? x 10) x (let ((w (lambda (y) (let ((u (lambda (z) (loop (+ z
    // 1))))) (if (eq? y 3) (u (+ y 1)) (u y)))))) (if (eq? x 5) (w (+ x 1)) (w x)))))`: the loop is
    // called from `u`. `u` becomes a join inside `w`, and `w` becomes a join inside the loop.
    check(
        "a loop called from a join in a join",
        |_| {
            // `(+ (+ z z) (+ z 1) (* (+ z z) -1))` computes `(+ z 1)`, but is too big to inline.
            let next = add(add(add(var(6), var(6)), add(var(6), q(1))), prim(Intrinsic::Mul, vec![add(var(6), var(6)), q(-1)]));
            let u = lambda(&[6], None, app(var(1), vec![next]));
            let w = lambda(&[4], None, let_(vec![(5, u)], when(eq(var(4), q(3)), app(var(5), vec![add(var(4), q(1))]), app(var(5), vec![var(4)]))));
            let body = when(eq(var(2), q(10)), var(2), let_(vec![(3, w)], when(eq(var(2), q(5)), app(var(3), vec![add(var(2), q(1))]), app(var(3), vec![var(2)]))));
            letrec(vec![(1, lambda(&[2], None, body))], app(var(1), vec![q(0)]))
        },
        10,
        0,
        false,
    );
    // If any function in a recursive group escapes, retain the group's closures.
    check(
        "escaping",
        |_| letrec(vec![(0, state(2, 1, 1)), (1, state(3, 0, 0))], when(eq(var(1), var(0)), q(5), app(var(0), vec![q(10)]))),
        1,
        1,
        true,
    );
    // Nontail recursion remains a call.
    check(
        "not in tail position",
        |_| letrec(vec![(0, lambda(&[1], None, when(eq(var(1), q(0)), q(0), add(var(1), app(var(0), vec![add(var(1), q(-1))])))))], app(var(0), vec![q(100)])),
        5050,
        0,
        true,
    );
}

#[test]
fn rest_parameters() {
    // ((lambda (a . rest) (cons a rest)) 1 2 3)
    eval(|_| app(lambda(&[0], Some(1), prim(Cons, vec![var(0), var(1)])), vec![q(1), q(2), q(3)]), |mc, result| assert_eq!(items(mc, result.unwrap()), [1, 2, 3]));
    // (((lambda (a . rest) (lambda () rest)) 1 2 3)): a captured rest list.
    eval(|_| app(app(lambda(&[0], Some(1), lambda(&[], None, var(1))), vec![q(1), q(2), q(3)]), vec![]), |mc, result| assert_eq!(items(mc, result.unwrap()), [2, 3]));
}

#[test]
fn optional_parameters_are_unsupplied_when_left_out() {
    // (lambda (a [b] . rest) (if (eq? b #<unsupplied>) (+ a 100) (+ a b))). The lambda is called on `args`
    // in two ways: directly, where cp0 sees the lambda, and through `apply`, where the VM binds the parameters.
    fn f<'gc>(rest: bool) -> Core<'gc> {
        let missing = eq(var(1), Core::Quote(Value::UNSUPPLIED));
        let rest_var = if rest {
            Some(2)
        } else {
            None
        };
        optional_lambda(&[0, 1], 1, rest_var, when(missing, add(var(0), q(100)), add(var(0), var(1))))
    }
    for rest in [false, true] {
        let with_three = if rest {
            Ok(3)
        } else {
            Err(Fault::Arity)
        };
        for (args, expect) in [(vec![1], Ok(101)), (vec![1, 2], Ok(3)), (vec![], Err(Fault::Arity)), (vec![1, 2, 3], with_three)] {
            let direct = number(|_| app(f(rest), args.iter().map(|&n| q(n)).collect()));
            let applied = number(|_| {
                let args = std::iter::once(f(rest)).chain(args.iter().map(|&n| q(n))).chain([Core::Quote(Value::NULL)]).collect();
                Core::Intrinsic(Prim::Request(Request::Apply), args, None)
            });
            assert_eq!((direct, applied), (expect, expect), "{args:?}, rest {rest}");
        }
    }
    // Optional parameters must fit in the frame's parameter registers.
    let params: Vec<u32> = (0..=u32::from(MAX_PARAMS)).collect();
    assert_eq!(error(|_| optional_lambda(&params, 1, None, q(0))), CompileError::TooManyRegisters);
}

/// Interns the keyword `#:name`.
fn keyword<'gc>(mc: &Mutation<'gc>, name: &str) -> Keyword<'gc> {
    let symbols = Symbols::of_arena(mc).unwrap();
    symbols.keyword(mc, symbols.intern_str(&Strings::new(mc), name).unwrap()).unwrap()
}

/// Builds `(lambda (v0 [v1 (+ v0 10)] #:b v2 #:a [v3 (+ v1 100)]) (cons v0 (cons v1 (cons v2 (cons v3 '())))))`.
fn keyword_lambda<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
    static NEXT: AtomicU32 = AtomicU32::new(1 << 20);
    fn formal<'gc>(mc: &Mutation<'gc>, var: u32, keyword: Option<&str>, default: Option<Core<'gc>>) -> Formal<'gc> {
        Formal { var: Var(var), keyword: keyword.map(|name| self::keyword(mc, name)), default }
    }
    let params = vec![formal(mc, 0, None, None), formal(mc, 1, None, Some(add(var(0), q(10)))), formal(mc, 2, Some("b"), None), formal(mc, 3, Some("a"), Some(add(var(1), q(100))))];
    let body = [3, 2, 1, 0].into_iter().fold(Core::Quote(Value::NULL), |rest, v| prim(Cons, vec![var(v), rest]));
    Core::OptionalLambda(OptionalLambda { id: NEXT.fetch_add(1, Ordering::Relaxed), params, rest: None, body: Box::new(body), name: None, at: None })
}

/// Builds a call of `f` whose arguments are fixnums, each passed by the keyword it is paired with, if any.
fn keyword_app<'gc>(mc: &Mutation<'gc>, f: Core<'gc>, args: &[(Option<&str>, i64)]) -> Core<'gc> {
    let args = args.iter().map(|&(name, n)| Arg { keyword: name.map(|name| keyword(mc, name)), value: q(n) }).collect();
    Core::KeywordApp(Box::new(f), args, None)
}

#[test]
fn optional_lambdas_evaluate_defaults_in_order() {
    // (lambda (a [b (+ a 1)] [c (+ a b)]) (cons a (cons b (cons c '())))): a default sees the parameters before it.
    fn f<'gc>() -> Core<'gc> {
        static NEXT: AtomicU32 = AtomicU32::new(1 << 21);
        fn formal<'gc>(var: u32, default: Option<Core<'gc>>) -> Formal<'gc> {
            Formal { var: Var(var), keyword: None, default }
        }
        let params = vec![formal(0, None), formal(1, Some(add(var(0), q(1)))), formal(2, Some(add(var(0), var(1))))];
        let body = [2, 1, 0].into_iter().fold(Core::Quote(Value::NULL), |rest, v| prim(Cons, vec![var(v), rest]));
        Core::OptionalLambda(OptionalLambda { id: NEXT.fetch_add(1, Ordering::Relaxed), params, rest: None, body: Box::new(body), name: None, at: None })
    }
    for (args, expect) in [(vec![1], Ok(vec![1, 2, 3])), (vec![1, 5], Ok(vec![1, 5, 6])), (vec![1, 5, 9], Ok(vec![1, 5, 9])), (vec![], Err(Fault::Arity)), (vec![1, 2, 3, 4], Err(Fault::Arity))] {
        eval(|_| app(f(), args.iter().map(|&n| q(n)).collect()), |mc, result| assert_eq!(result.map(|v| items(mc, v)), expect, "{args:?}"));
    }
}

#[test]
fn keyword_calls_reach_the_core_or_match_at_run_time() {
    type Args = Vec<(Option<&'static str>, i64)>;
    let cases: Vec<(Args, Result<Vec<i64>, Fault>)> = vec![
        (vec![(None, 1), (Some("b"), 2)], Ok(vec![1, 11, 2, 111])),
        (vec![(Some("a"), 7), (None, 1), (Some("b"), 2), (None, 5)], Ok(vec![1, 5, 2, 7])),
        (vec![(None, 1)], Err(Fault::Keyword)),
        (vec![(None, 1), (Some("b"), 2), (Some("c"), 3)], Err(Fault::Keyword)),
        (vec![(Some("b"), 2)], Err(Fault::Arity)),
    ];
    for (args, expect) in cases {
        // Each case is called in three ways. First, the callee is the lambda expression itself. Second, a `letrec` binds the lambda, and the call goes directly to its core. Third, the call goes through a variable that is assigned, so the keywords are matched when the call runs.
        eval(|mc| keyword_app(mc, keyword_lambda(mc), &args), |mc, result| assert_eq!(result.map(|v| items(mc, v)), expect, "written {args:?}"));
        eval(|mc| letrec(vec![(10, keyword_lambda(mc))], keyword_app(mc, var(10), &args)), |mc, result| assert_eq!(result.map(|v| items(mc, v)), expect, "bound {args:?}"));
        eval(
            |mc| letrec(vec![(10, keyword_lambda(mc))], seq(11, set(10, var(10)), keyword_app(mc, var(10), &args))),
            |mc, result| assert_eq!(result.map(|v| items(mc, v)), expect, "assigned {args:?}"),
        );
    }
    // If every keyword of a procedure has a default, a plain call can omit the keywords.
    fn defaulted<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
        static NEXT: AtomicU32 = AtomicU32::new(1 << 22);
        let params = vec![Formal { var: Var(0), keyword: None, default: None }, Formal { var: Var(1), keyword: Some(keyword(mc, "k")), default: Some(q(40)) }];
        Core::OptionalLambda(OptionalLambda { id: NEXT.fetch_add(1, Ordering::Relaxed), params, rest: None, body: Box::new(add(var(0), var(1))), name: None, at: None })
    }
    assert_eq!(number(|mc| letrec(vec![(10, defaulted(mc))], app(var(10), vec![q(2)]))), Ok(42));
    assert_eq!(number(|mc| let_(vec![(10, defaulted(mc))], app(var(10), vec![q(2)]))), Ok(42));
    assert_eq!(number(|mc| letrec(vec![(10, defaulted(mc))], keyword_app(mc, var(10), &[(Some("k"), 1), (None, 2)]))), Ok(3));
    assert_eq!(number(|mc| letrec(vec![(10, defaulted(mc))], app(var(10), vec![]))), Err(Fault::Arity));
}

#[test]
fn malformed_optional_lambdas_and_keyword_calls_dont_compile() {
    fn f<'gc>(id: u32, params: Vec<Formal<'gc>>, body: Core<'gc>) -> Core<'gc> {
        Core::OptionalLambda(OptionalLambda { id, params, rest: Some(Var(9)), body: Box::new(body), name: None, at: None })
    }
    fn formal<'gc>(var: u32, keyword: Option<Keyword<'gc>>, default: Option<Core<'gc>>) -> Formal<'gc> {
        Formal { var: Var(var), keyword, default }
    }
    // A default refers only to the parameters before it, not to its own parameter, a later one or the rest parameter.
    for seen in [0, 1, 2, 9] {
        let got = error(|_| f(0, vec![formal(0, None, Some(var(seen))), formal(1, None, Some(q(1))), formal(2, None, Some(q(2)))], q(0)));
        assert_eq!(got, CompileError::Unbound(Var(seen)));
    }
    assert_eq!(number(|_| app(f(0, vec![formal(0, None, None), formal(1, None, Some(var(0)))], add(var(0), var(1))), vec![q(4)])), Ok(8));
    assert_eq!(error(|_| f(7, vec![formal(0, None, Some(q(1))), formal(1, None, None)], q(0))), CompileError::Formals(7));
    assert_eq!(error(|mc| f(8, vec![formal(0, Some(keyword(mc, "k")), None), formal(1, Some(keyword(mc, "k")), None)], q(0))), CompileError::Formals(8));
    assert_eq!(error(|_| f(0, vec![formal(0, None, None), formal(0, None, Some(q(1)))], q(0))), CompileError::Rebound(Var(0)));
    assert_eq!(error(|mc| keyword_app(mc, q(0), &[(Some("k"), 1), (None, 2), (Some("k"), 3)])), CompileError::SameKeyword);
}

#[test]
fn keyword_call_arguments_are_evaluated_as_written() {
    // (letrec ([f (lambda (#:a a #:b b c) 0)]) (let ([log (box '())]) (f #:b (note 1) (note 2) #:a (note 3)) (unbox log))), where `note` conses onto the log.
    fn noted<'gc>(n: i64) -> Core<'gc> {
        prim(SetBox, vec![var(20), prim(Cons, vec![q(n), prim(Unbox, vec![var(20)])])])
    }
    eval(
        |mc| {
            fn formal<'gc>(mc: &Mutation<'gc>, var: u32, name: Option<&str>) -> Formal<'gc> {
                Formal { var: Var(var), keyword: name.map(|name| keyword(mc, name)), default: None }
            }
            let f = OptionalLambda { id: 1 << 23, params: vec![formal(mc, 0, Some("a")), formal(mc, 1, Some("b")), formal(mc, 2, None)], rest: None, body: Box::new(q(0)), name: None, at: None };
            fn arg<'gc>(mc: &Mutation<'gc>, name: Option<&str>, number: i64) -> Arg<'gc> {
                Arg { keyword: name.map(|name| keyword(mc, name)), value: noted(number) }
            }
            let call = Core::KeywordApp(Box::new(var(10)), vec![arg(mc, Some("b"), 1), arg(mc, None, 2), arg(mc, Some("a"), 3)], None);
            letrec(vec![(10, Core::OptionalLambda(f))], let_(vec![(20, prim(MakeBox, vec![Core::Quote(Value::NULL)]))], seq(21, call, prim(Unbox, vec![var(20)]))))
        },
        |mc, result| assert_eq!(result.map(|v| items(mc, v)), Ok(vec![3, 2, 1])),
    );
}

#[test]
fn requests() {
    // (let ((tag (make-continuation-prompt-tag)))
    //   (call-with-prompt tag (lambda (v) (+ v 1)) (lambda () (+ 100 (abort tag 5)))))
    fn request<'gc>(r: Request, args: Vec<Core<'gc>>) -> Core<'gc> {
        Core::Intrinsic(Prim::Request(r), args, None)
    }
    assert_eq!(
        number(|_| {
            let thunk = lambda(&[], None, add(q(100), request(Request::Abort, vec![var(0), q(5)])));
            let_(vec![(0, std_call("make-continuation-prompt-tag", vec![]))], request(Request::CallWithPrompt, vec![var(0), lambda(&[1], None, add(var(1), q(1))), thunk]))
        }),
        Ok(6)
    );
}

#[test]
fn bad_forms_dont_compile() {
    assert_eq!(error(|_| add(var(0), q(1))), CompileError::Unbound(Var(0)));
    // (let ((_ (let ((x 1)) x))) x): x is out of scope.
    assert_eq!(error(|_| seq(1, let_(vec![(0, q(1))], var(0)), var(0))), CompileError::Unbound(Var(0)));
    assert_eq!(error(|_| let_(vec![(0, q(1))], let_(vec![(0, q(2))], var(0)))), CompileError::Rebound(Var(0)));
    assert_eq!(error(|_| prim(Car, vec![])), CompileError::Arity { prim: Prim::Intrinsic(Car), expected: ragwort_bytecode_vm::ExpectedArity::Exactly(1), got: 0 });
    // ((lambda () 1) (lambda () 2)), both numbered 7.
    fn numbered<'gc>(body: Core<'gc>) -> Core<'gc> {
        Core::Lambda(Lambda { id: 7, params: Vec::new(), optional: 0, rest: None, body: Box::new(body), name: None, at: None })
    }
    assert_eq!(error(|_| app(numbered(q(1)), vec![numbered(q(2))])), CompileError::SameLambda(7));
    // Reject a lambda with one parameter but an optional-parameter count of two.
    assert_eq!(error(|_| Core::Lambda(Lambda { id: 7, params: vec![Var(0)], optional: 2, rest: None, body: Box::new(q(1)), name: None, at: None })), CompileError::TooManyOptional(7));
    assert_eq!(error(|_| Core::Intrinsic(Prim::Request(Request::Capture), vec![q(1)], None)), CompileError::Arity { prim: Prim::Request(Request::Capture), expected: ragwort_bytecode_vm::ExpectedArity::Exactly(2), got: 1 });
}


fn many<'gc>(n: u32) -> Vec<(u32, Core<'gc>)> {
    (0..n).map(|v| (v, q(i64::from(v)))).collect()
}

fn nums<'gc>(n: i64) -> Vec<Core<'gc>> {
    (0..n).map(q).collect()
}

fn ids(n: u32) -> Vec<u32> {
    (0..n).collect()
}

#[test]
fn big_frames_spill() {
    // (let ((v0 0) ... (v299 299)) (+ v0 v150 v299))
    assert_eq!(number(|_| let_(many(300), prim(Add, vec![var(0), var(150), var(299)]))), Ok(449));
    // (+ 1 1 ... 1), more arguments than a frame has registers.
    assert_eq!(number(|_| prim(Add, (0..300).map(|_| q(1)).collect())), Ok(300));
    // (+ 1 (+ 1 ... 0)), 200 deep: more temporaries than registers.
    assert_eq!(number(|_| (0..200).fold(q(0), |e, _| add(q(1), e))), Ok(200));
    // A call of spilled values: (let ((f (lambda (a b) (+ a b)))) (+ 1 (+ 1 ... (f 1 2))))
    assert_eq!(number(|_| let_(vec![(0, lambda(&[1, 2], None, add(var(1), var(2))))], (0..150).fold(app(var(0), vec![q(1), q(2)]), |e, _| add(q(1), e)))), Ok(153));
    // (f 0 1 ... 299) of a variadic f, through apply.
    eval(|_| app(lambda(&[], Some(0), var(0)), nums(300)), |mc, result| assert_eq!(items(mc, result.unwrap()), (0..300).collect::<Vec<_>>()));
    // A closure sharing spilled boxes: (let (... (v299 299)) (let ((f (lambda () (set! v299 (+ v299 v0 1))))) (f) (f) v299))
    assert_eq!(
        number(|_| {
            let bump = lambda(&[], None, set(299, prim(Add, vec![var(299), var(0), q(1)])));
            let_(many(300), let_(vec![(300, bump)], seq(301, app(var(300), vec![]), seq(302, app(var(300), vec![]), var(299)))))
        }),
        Ok(301)
    );
    // Non-constant spilled bindings (cannot be constant-folded away by cp0), plus a spilled Fix group.
    assert_eq!(
        number(|_| {
            let boxes: Vec<(u32, Core)> = (0..250).map(|v| (v, prim(MakeBox, vec![q(i64::from(v))]))).collect();
            let even = lambda(&[302], None, when(eq(var(302), q(0)), prim(Unbox, vec![var(249)]), app(var(301), vec![add(var(302), q(-1))])));
            let odd = lambda(&[303], None, when(eq(var(303), q(0)), prim(Unbox, vec![var(0)]), app(var(300), vec![add(var(303), q(-1))])));
            let body = letrec(vec![(300, even), (301, odd)], add(prim(Unbox, vec![var(100)]), app(var(300), vec![q(4)])));
            let_(boxes, body)
        }),
        Ok(349)
    );
    // A two-argument intrinsic with a spilled first argument and a second argument computed into spill
    // storage:
    // (let ((k (make-box 0))) (with-mark k 7 (lambda () (let ((v1 (make-box 1)) ... (v250 ...)) (+
    // (mark-value k (unbox v5)) (unbox v1) ... (unbox v250))))))
    assert_eq!(
        number(|_| {
            let boxes: Vec<(u32, Core)> = (1..=250).map(|v| (v, prim(MakeBox, vec![q(i64::from(v))]))).collect();
            let marked = std_call("mark-value", vec![var(0), prim(Unbox, vec![var(5)])]);
            let all = std::iter::once(marked).chain((1..=250).map(|v| prim(Unbox, vec![var(v)]))).collect();
            let thunk = lambda(&[], None, let_(boxes, prim(Add, all)));
            let_(vec![(0, prim(MakeBox, vec![q(0)]))], Core::Intrinsic(Prim::Request(Request::WithMark), vec![var(0), q(7), thunk], None))
        }),
        Ok(7 + 250 * 251 / 2)
    );
    // A join group in a spilled frame: (let ((v1 (make-box 1)) ... (v250 ...)) (+ (letrec ((even
    // (lambda (n) (if (eq? n 0) (unbox v250) (odd (+ n -1))))) (odd ...)) (even 4)) (unbox v1) ...
    // (unbox v250)))
    assert_eq!(
        number(|_| {
            let boxes: Vec<(u32, Core)> = (1..=250).map(|v| (v, prim(MakeBox, vec![q(i64::from(v))]))).collect();
            let even = lambda(&[302], None, when(eq(var(302), q(0)), prim(Unbox, vec![var(250)]), app(var(301), vec![add(var(302), q(-1))])));
            let odd = lambda(&[303], None, when(eq(var(303), q(0)), prim(Unbox, vec![var(1)]), app(var(300), vec![add(var(303), q(-1))])));
            let group = letrec(vec![(300, even), (301, odd)], app(var(300), vec![q(4)]));
            let all = std::iter::once(group).chain((1..=250).map(|v| prim(Unbox, vec![var(v)]))).collect();
            let_(boxes, prim(Add, all))
        }),
        Ok(250 + 250 * 251 / 2)
    );
}

/// Tests calls with `argc` arguments while `live` boxes remain live across the call, around the
/// boundary between working registers and scratch registers used for argument staging.
#[test]
fn calls_around_the_last_registers() {
    let stage = WINDOW as u32 / 4;
    for live in WINDOW as u32 / 2..WINDOW as u32 + 8 {
        for argc in [1, stage - 1, stage, stage + 1] {
            eval(
                move |_| {
                    let boxes = (0..live).map(|v| (v, prim(MakeBox, vec![q(i64::from(v))]))).collect();
                    let (f, rest, r) = (live, live + 1, live + 2);
                    let args = (0..argc).map(|i| prim(Unbox, vec![var(i % live)])).collect();
                    let sum = prim(Add, (0..live).map(|v| prim(Unbox, vec![var(v)])).collect());
                    let body = let_(vec![(r, app(var(f), args))], prim(Cons, vec![sum, var(r)]));
                    let_(boxes, let_(vec![(f, lambda(&[], Some(rest), var(rest)))], body))
                },
                move |mc, result| {
                    let mut want = vec![i64::from(live * (live - 1) / 2)];
                    want.extend((0..argc).map(|i| i64::from(i % live)));
                    assert_eq!(items(mc, result.unwrap()), want, "{live} live, {argc} arguments");
                },
            );
        }
    }
}

#[test]
fn lambdas_take_more_parameters_than_registers() {
    let max = u32::from(MAX_PARAMS);
    for n in [max - 1, max, max + 1, 100, 300] {
        let (mid, last) = (n / 2, n - 1);
        fn sum(params: u32, mid: u32, last: u32, args: i64) -> Result<i64, Fault> {
            number(move |_| app(lambda(&ids(params), None, prim(Add, vec![var(0), var(mid), var(last)])), nums(args)))
        }
        assert_eq!(sum(n, mid, last, i64::from(n)), Ok(i64::from(mid + last)), "{n} parameters");
        assert_eq!(sum(n, mid, last, i64::from(n) - 1), Err(Fault::Arity), "{n} parameters");
        assert_eq!(sum(n, mid, last, i64::from(n) + 1), Err(Fault::Arity), "{n} parameters");
        // (lambda (p0 ... . r) r), with 5 more arguments, and with none.
        for more in [0, 5] {
            let args = i64::from(n) + more;
            eval(move |_| app(lambda(&ids(n), Some(n), var(n)), nums(args)), move |mc, result| {
                assert_eq!(items(mc, result.unwrap()), (i64::from(n)..args).collect::<Vec<_>>(), "{n} parameters and a rest");
            });
        }
    }
    // Test captured and assigned parameters beyond the parameter-register range.
    assert_eq!(number(|_| app(app(lambda(&ids(300), None, lambda(&[], None, add(var(0), var(299)))), nums(300)), vec![])), Ok(299));
    assert_eq!(number(|_| app(lambda(&ids(300), None, seq(300, set(299, q(7)), var(299))), nums(300))), Ok(7));
}

#[test]
fn requests_take_any_number_of_arguments() {
    fn request<'gc>(r: Request, args: Vec<Core<'gc>>) -> Core<'gc> {
        Core::Intrinsic(Prim::Request(r), args, None)
    }
    // (call-with-prompt tag (lambda vs vs) (lambda () (abort tag 0 ... 299))), with the abort in
    // tail position and not.
    for tail in [true, false] {
        eval(
            move |_| {
                let mut args = vec![var(0)];
                args.extend(nums(300));
                let abort = request(Request::Abort, args);
                let body = if tail {
                    abort
                } else {
                    add(q(1), abort)
                };
                let thunk = lambda(&[], None, body);
                let_(vec![(0, std_call("make-continuation-prompt-tag", vec![]))], request(Request::CallWithPrompt, vec![var(0), lambda(&[], Some(1), var(1)), thunk]))
            },
            |mc, result| assert_eq!(items(mc, result.unwrap()), (0..300).collect::<Vec<_>>()),
        );
    }
}

/// Collects every instruction across a compiled thunk and all nested [`Bytecode`] / [`Closure`]
/// objects in its constant pool.
fn all_ops<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Vec<Op> {
    let closure = thunk.downcast::<Closure>(mc).unwrap();
    let code = closure.code(mc).unwrap();
    let mut ops = code.ops(mc).unwrap().to_vec();
    if let Some(cs) = Constants::of(code.constants(mc)) {
        for i in 0..cs.len(mc) as u32 {
            let v = cs.get(mc, i).unwrap();
            let sub = v
                .downcast::<Bytecode>(mc)
                .or_else(|| v.downcast::<Closure>(mc).and_then(|c| c.code(mc)));
            if let Some(bc) = sub {
                ops.extend_from_slice(bc.ops(mc).unwrap());
            }
        }
    }
    ops
}

fn has_box_op(ops: &[Op]) -> bool {
    ops.iter().any(|op| {
        matches!(called(op), Some(MakeBox | Unbox | SetBox))
    })
}

#[test]
fn assigned_variables_stay_in_registers_where_nothing_else_sees_them() {
    fn ops_of(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Vec<Op> {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| all_ops(mc, Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &build(mc)).unwrap()))
    }
    // An opaque call may capture a continuation.
    fn call<'gc>() -> Core<'gc> {
        app(Core::Ref(Place::Slot { slot: 0, checked: false }), vec![])
    }
    // (let ((x 1) (y 2)) (set! x (+ x y)) (+ x y))
    fn plain<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let_(vec![(0, q(1)), (1, q(2))], seq(2, set(0, add(var(0), var(1))), add(var(0), var(1))))
    }
    assert_eq!(number(plain), Ok(5));
    assert!(!has_box_op(&ops_of(plain)));
    // (let ((total 0)) (let loop ((i 10)) (if (eq? i 0) total (begin (set! total (+ total i)) (loop (+ i -1))))))
    fn summed<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let step = seq(3, set(0, add(var(0), var(2))), app(var(1), vec![add(var(2), q(-1))]));
        let_(vec![(0, q(0))], letrec(vec![(1, lambda(&[2], None, when(eq(var(2), q(0)), var(0), step)))], app(var(1), vec![q(10)])))
    }
    assert_eq!(number(summed), Ok(55));
    let ops = ops_of(summed);
    assert!(!has_box_op(&ops) && !ops.iter().any(|op| matches!(op, Op::NewClosure { .. })), "{ops:?}");
    // (let ((n 0)) (set! n 1) (f) n): `n` is assigned only before the call, so it is not boxed.
    assert!(!has_box_op(&ops_of(|_| let_(vec![(0, q(0))], seq(1, set(0, q(1)), seq(2, call(), var(0)))))));
    // (let ((n 0)) (f) (set! n 1) n): `n` is assigned after the call. A continuation captured by the call holds the old value of `n`, so `n` is boxed.
    assert!(has_box_op(&ops_of(|_| let_(vec![(0, q(0))], seq(1, call(), seq(2, set(0, q(1)), var(0)))))));
    // (let ((n 0)) (let loop ((i 3)) (if (eq? i 0) n (begin (set! n (+ n 1)) (f) (loop (+ i -1)))))):
    // `n` is assigned before the call, but the next iteration of the loop assigns it again after the call. So `n` is boxed.
    fn around<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let step = seq(3, set(0, add(var(0), q(1))), seq(4, call(), app(var(1), vec![add(var(2), q(-1))])));
        let_(vec![(0, q(0))], letrec(vec![(1, lambda(&[2], None, when(eq(var(2), q(0)), var(0), step)))], app(var(1), vec![q(3)])))
    }
    assert!(has_box_op(&ops_of(around)));
    // (let ((x 1)) (cons x (begin (set! x 2) x))): the first argument reads `x`, and the second argument assigns it. So `x` is boxed.
    fn argument<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let_(vec![(0, q(1))], prim(Cons, vec![var(0), seq(1, set(0, q(2)), var(0))]))
    }
    eval(argument, |mc, result| {
        let pair = Pair::of(result.unwrap()).unwrap();
        assert_eq!((pair.head(mc), pair.tail(mc)), (fix(1), fix(2)));
    });
    assert!(has_box_op(&ops_of(argument)));
    // (let ((v0 0) ... (v299 299)) (set! v299 (+ v299 v0 1)) (set! v299 (+ v299 1)) v299): `v299` is in a spill slot.
    fn spilled<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = seq(300, set(299, prim(Add, vec![var(299), var(0), q(1)])), seq(301, set(299, add(var(299), q(1))), var(299)));
        let_(many(300), body)
    }
    assert_eq!(number(spilled), Ok(301));
    assert!(!has_box_op(&ops_of(spilled)));
}

#[test]
fn long_sequences_compile_without_deep_recursion() {
    // (lambda (f) (f) (f) ... 0). A body of many forms has this shape: one wide `let` whose variables are unused.
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let calls = (1..100_000).map(|i| (i, app(var(0), vec![]))).collect();
        Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, let_(calls, q(0)))).unwrap();
    });
}

#[test]
fn many_effects_fold_without_deep_recursion() {
    // (let ((n 0)) (void (set! n (+ n 1)) ...) n): the effects of the arguments of `void` are kept as one flat sequence, not a deeply nested one.
    let n = number(|_| {
        let effects = (0..10_000).map(|_| set(0, add(var(0), q(1)))).collect();
        let_(vec![(0, q(0))], seq(1, prim(Intrinsic::Void, effects), var(0)))
    });
    assert_eq!(n, Ok(10_000));
    // (let ((n 0)) (vector (set! n (+ n 1)) ...) n): the vector is unused, so only the effects of its elements remain.
    let n = number(|_| {
        let effects = (0..10_000).map(|_| set(0, add(var(0), q(1)))).collect();
        let_(vec![(0, q(0))], seq(1, std_call("vector", effects), var(0)))
    });
    assert_eq!(n, Ok(10_000));
}

#[test]
fn deep_expressions_compile_on_a_small_stack() {
    const N: i64 = 100_000;
    // ((lambda (x) (+ 1 (+ 1 ... (+ 1 x)))) 0), with nothing in it to fold.
    fn sum<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        app(lambda(&[0], None, (0..N).fold(var(0), |e, _| add(q(1), e))), vec![q(0)])
    }
    // ((lambda (x) (if (eq? x 0) (if (eq? x 0) ... 7 1) 1) 1)) 0)
    fn ifs<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        app(lambda(&[0], None, (0..N).fold(q(7), |e, _| when(eq(var(0), q(0)), e, q(1)))), vec![q(0)])
    }
    // (lambda () (lambda () ... (lambda () 0))): each lambda is a separate closure.
    fn lambdas<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        (0..10_000).fold(q(0), |e, _| lambda(&[], None, e))
    }
    fn run() {
        let arena = Arena::new(1 << 26, 0);
        arena.mutate(|mc| {
            for core in [sum(mc), ifs(mc), lambdas(mc)] {
                Compiler::DEFAULT.compile_core(mc, None, &core).unwrap();
            }
        });
    }
    std::thread::Builder::new().stack_size(256 << 10).spawn(run).expect("spawned").join().expect("ran");
    assert_eq!(number(sum), Ok(N));
    assert_eq!(number(ifs), Ok(7));
}

#[test]
fn long_chains_of_definitions_compile_without_deep_recursion() {
    // (letrec ((f0 (lambda (x) (f1 x))) (f1 (lambda (x) (f2 x))) ... (fn (lambda (x) x))) f0).
    // The definitions of a body have this shape when each definition refers to the next.
    // Returns the variable of the parameter `x` of function `i`, in a chain of `count` functions.
    fn x_var(count: u32, i: u32) -> u32 {
        count + 1 + i
    }
    let n = 20_000;
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let mut binds: Vec<_> = (0..n).map(|i| (i, lambda(&[x_var(n, i)], None, app(var(i + 1), vec![var(x_var(n, i))])))).collect();
        binds.push((n, lambda(&[x_var(n, n)], None, var(x_var(n, n)))));
        Compiler::DEFAULT.compile_core(mc, None, &letrec(binds, var(0))).unwrap();
    });
    // (letrec ((f0 (lambda (x) (+ 1 (f1 x)))) ... (fn (lambda (x) x))) (f0 0)): inlining each
    // function into its caller nests the result as deep as the chain is long.
    let n = 10_000;
    let chain = number(move |_| {
        let mut binds: Vec<_> = (0..n).map(|i| (i, lambda(&[x_var(n, i)], None, add(q(1), app(var(i + 1), vec![var(x_var(n, i))]))))).collect();
        binds.push((n, lambda(&[x_var(n, n)], None, var(x_var(n, n)))));
        letrec(binds, app(var(0), vec![q(0)]))
    });
    assert_eq!(chain, Ok(i64::from(n)));
    // Each function is called once, so inline the entire chain and fold it to `n`, regardless of the
    // resulting nesting depth.
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let mut binds: Vec<_> = (0..n).map(|i| (i, lambda(&[x_var(n, i)], None, add(q(1), app(var(i + 1), vec![var(x_var(n, i))]))))).collect();
        binds.push((n, lambda(&[x_var(n, n)], None, var(x_var(n, n)))));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &letrec(binds, app(var(0), vec![q(0)]))).unwrap());
        assert!(matches!(ops[..], [Op::LoadConst { .. }, Op::Return { .. }]), "{} ops", ops.len());
    });
    // (letrec ((a0 0) (g0 (lambda (k) (if (eq? k 0) (+ a0 1) (g0 (+ k -1))))) (a1 (g0 1)) (g1 ...)
    // ... (an (g(n-1) 1))) an): values and loops are defined alternately, and each loop becomes a join.
    fn a_var(i: u32) -> u32 {
        3 * i
    }
    fn g_var(i: u32) -> u32 {
        3 * i + 1
    }
    fn k_var(i: u32) -> u32 {
        3 * i + 2
    }
    let interleaved = number(move |_| {
        let mut binds = vec![(a_var(0), q(0))];
        for i in 0..n {
            let again = app(var(g_var(i)), vec![add(var(k_var(i)), q(-1))]);
            binds.push((g_var(i), lambda(&[k_var(i)], None, when(eq(var(k_var(i)), q(0)), add(var(a_var(i)), q(1)), again))));
            binds.push((a_var(i + 1), app(var(g_var(i)), vec![q(1)])));
        }
        letrec(binds, var(a_var(n)))
    });
    assert_eq!(interleaved, Ok(i64::from(n)));
}

#[test]
fn deeply_nested_loops_compile_quickly() {
    // (let ((x 0)) (let l0 ((k0 1)) (if (eq? k0 0) (let l1 ((k1 1)) ... (begin (set! x (+ x 1)) x) ...)
    // (l0 (+ k0 -1)))))
    // Each nested loop becomes a join inside the enclosing loop's code.
    let x = number(|_| {
        let mut inner = seq(1000, set(0, add(var(0), q(1))), var(0));
        for i in (0..60).rev() {
            let (l, k) = (1 + 2 * i, 2 + 2 * i);
            let body = when(eq(var(k), q(0)), inner, app(var(l), vec![add(var(k), q(-1))]));
            inner = letrec(vec![(l, lambda(&[k], None, body))], app(var(l), vec![q(1)]));
        }
        let_(vec![(0, q(0))], inner)
    });
    assert_eq!(x, Ok(1));
}

#[test]
fn joins_go_where_they_are_called_however_deep() {
    // (let ((x 1)) (set! x 2) (let ((k (lambda (a) (+ x (+ x ... (+ x a)))))) (if (eq? x -1) -1 (if
    // (eq? x -2) -2 ... (if (eq? x 0) (k 1) (k 2))))))
    // The chain of `if`s and the body of `k` are both deep. Placing `k` as a join puts its body under the `if`s, so the combined code is deeper than either.
    let (ifs, height) = (200, 150);
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let mut code = var(2);
        for _ in 0..height {
            code = add(var(0), code);
        }
        let mut body = when(eq(var(0), q(0)), app(var(1), vec![q(1)]), app(var(1), vec![q(2)]));
        for i in 1..=ifs {
            body = when(eq(var(0), q(-i)), q(-i), body);
        }
        let expr = let_(vec![(0, q(1))], seq(3, set(0, q(2)), let_(vec![(1, lambda(&[2], None, code))], body)));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &expr).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(!ops.iter().any(|op| matches!(op, Op::NewClosure { .. })) && !has_box_op(&ops), "{ops:?}");
        let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        let Outcome::Done(value) = machine.run(mc).unwrap() else { panic!("the code only adds") };
        assert_eq!(value.as_fixnum(), Some(2 * height + 2));
    });
}

#[test]
fn values_are_made_where_they_go() {
    fn ops_of(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Vec<Op> {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &build(mc)).unwrap()))
    }
    fn moves(ops: &[Op]) -> usize {
        ops.iter().filter(|op| matches!(op, Op::Move { .. } | Op::Move2 { .. })).count()
    }
    // (lambda (x) (car x)): the argument is already in the register that the intrinsic reads.
    let ops = ops_of(|_| lambda(&[0], None, prim(Car, vec![var(0)])));
    assert!(moves(&ops) == 0 && ops.contains(&Op::TailIntrinsic { base: ARGS, args: 1, intrinsic: Car.to_u16() }), "{ops:?}");
    // (let loop ((xs '(1 2 3)) (acc '())) (if (null? xs) acc (loop (cdr xs) (cons (car xs) acc)))):
    // reuse each parameter's register for its next value only after all reads of the old value.
    fn reverse<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        fn nil<'gc>() -> Core<'gc> {
            Core::Quote(Value::NULL)
        }
        let list = prim(Cons, vec![q(1), prim(Cons, vec![q(2), prim(Cons, vec![q(3), nil()])])]);
        let step = app(var(0), vec![prim(Intrinsic::Cdr, vec![var(1)]), prim(Cons, vec![prim(Car, vec![var(1)]), var(2)])]);
        let body = when(prim(Intrinsic::IsNull, vec![var(1)]), var(2), step);
        letrec(vec![(0, lambda(&[1, 2], None, body))], app(var(0), vec![list, nil()]))
    }
    eval(reverse, |mc, result| assert_eq!(items(mc, result.unwrap()), [3, 2, 1]));
    let ops = ops_of(reverse);
    assert_eq!(moves(&ops), 0, "{ops:?}");
}

#[test]
fn forwarded_pairs_mean_what_they_did() {
    // (let ((p (cons 1 2))) (+ (car p) (cdr p)))
    fn sum<'gc>() -> Core<'gc> {
        let parts = add(prim(Intrinsic::Car, vec![var(2)]), prim(Intrinsic::Cdr, vec![var(2)]));
        app(lambda(&[0, 1], None, let_(vec![(2, prim(Intrinsic::Cons, vec![var(0), var(1)]))], parts)), vec![q(1), q(2)])
    }
    assert_eq!(number(|_| sum()), Ok(3));
    // ((lambda (f) (car (let ((x (f))) (cons x 1)))) (lambda () 5))
    fn in_let<'gc>() -> Core<'gc> {
        let car = prim(Intrinsic::Car, vec![let_(vec![(1, app(var(0), vec![]))], prim(Intrinsic::Cons, vec![var(1), q(1)]))]);
        app(lambda(&[0], None, car), vec![lambda(&[], None, q(5))])
    }
    assert_eq!(number(|_| in_let()), Ok(5));
    // ((lambda (f) (let ((p (cons (f) 1))) (car p))) (lambda () 7)): a part of the pair that is not a constant
    // or a variable is not forwarded. It stays where it is evaluated.
    fn called<'gc>() -> Core<'gc> {
        let body = let_(vec![(1, prim(Intrinsic::Cons, vec![app(var(0), vec![]), q(1)]))], prim(Intrinsic::Car, vec![var(1)]));
        app(lambda(&[0], None, body), vec![lambda(&[], None, q(7))])
    }
    assert_eq!(number(|_| called()), Ok(7));
    // ((lambda (a) (let ((p (cons a 0))) (set! a 9) (car p))) 1): a part that is assigned later is not forwarded.
    fn assigned<'gc>() -> Core<'gc> {
        let set = Core::Set(Place::Local(Var(0)), Box::new(q(9)));
        let body = let_(vec![(1, prim(Intrinsic::Cons, vec![var(0), q(0)]))], seq(2, set, prim(Intrinsic::Car, vec![var(1)])));
        app(lambda(&[0], None, body), vec![q(1)])
    }
    assert_eq!(number(|_| assigned()), Ok(1));
    // (let ((b (box 1))) (set-box! b 2) (unbox b)): boxes aren't forwarded through variables.
    fn boxed<'gc>() -> Core<'gc> {
        let body = seq(1, prim(Intrinsic::SetBox, vec![var(0), q(2)]), prim(Intrinsic::Unbox, vec![var(0)]));
        let_(vec![(0, prim(Intrinsic::MakeBox, vec![q(1)]))], body)
    }
    assert_eq!(number(|_| boxed()), Ok(2));
}

#[test]
fn micropass_optimizations() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        // 1. Unmutated captured variables are never boxed (`assign` pass only boxes `Set` vars).
        let unmutated_capture = lambda(&[0], None, lambda(&[], None, var(0)));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &unmutated_capture).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(!has_box_op(&ops), "immutable captured variable should not be boxed: {ops:?}");

        // 2. Mutually recursive `letrec` lambdas that escape compile to a single
        //    `Op::NewClosure { count: 2 }` with zero heap boxes (`letrec` fixing pass).
        let even = lambda(&[2], None, when(eq(var(2), q(0)), Core::Quote(Value::TRUE), app(var(1), vec![add(var(2), q(-1))])));
        let odd = lambda(&[3], None, when(eq(var(3), q(0)), Core::Quote(Value::FALSE), app(var(0), vec![add(var(3), q(-1))])));
        let mutual = letrec(vec![(0, even), (1, odd)], prim(Cons, vec![var(0), var(1)]));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &mutual).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(!has_box_op(&ops), "mutually recursive lambdas should not be boxed: {ops:?}");
        assert!(ops.iter().any(|op| matches!(op, Op::NewClosure { count: 2, .. })), "expected batch NewClosure(count: 2): {ops:?}");

        // 3. `cp0` folds constants, inlines local helpers, and eliminates `not` in `if` tests.
        //    (let ((inc (lambda (x) (+ x 1)))) (if (not (eq? (inc 41) 42)) 0 (inc 99))) -> 100
        let inc = lambda(&[1], None, add(var(1), q(1)));
        let test = prim(Not, vec![eq(app(var(0), vec![q(41)]), q(42))]);
        let folded = let_(vec![(0, inc)], when(test, q(0), app(var(0), vec![q(99)])));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &folded).unwrap();
        let ops = all_ops(mc, thunk);
        assert_eq!(ops.len(), 2, "expected constant-folded [LoadConst, Return], got {ops:?}");
        assert!(matches!(ops.as_slice(), [Op::LoadConst { .. }, Op::Return { .. }]));
        //    Comparisons fold too: (if (< 1 2 3) (<= 2 1) 0) -> #f
        let compared = when(prim(Intrinsic::Lt, vec![q(1), q(2), q(3)]), prim(Intrinsic::Le, vec![q(2), q(1)]), q(0));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &compared).unwrap());
        assert!(matches!(ops.as_slice(), [Op::LoadConst { .. }, Op::Return { .. }]), "{ops:?}");
        // Fold a small exponentiation, but leave an expensive one for runtime evaluation.
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &std_call("expt", vec![q(2), q(10)])).unwrap());
        assert!(matches!(ops.as_slice(), [Op::LoadConst { .. }, Op::Return { .. }]), "{ops:?}");
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &std_call("expt", vec![q(3), q(1_000_000)])).unwrap());
        assert!(ops.len() > 2, "{ops:?}");

        // 4. Inline imported intrinsic wrappers. `(+ x 1)` and calls to imported `add1` become `AddImm`
        // without procedure calls.
        let lib = exporting(mc, vec![
            ("add", lambda(&[], Some(0), Core::ApplyIntrinsic(Prim::Intrinsic(Add), vec![var(0)], None)), false),
            ("add1", lambda(&[0], None, add(var(0), q(1))), false),
        ]);
        let call_import = call(imported(mc, lib, "add"), vec![var(0), q(1)]);
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, call_import)).unwrap());
        assert!(
            matches!(ops.as_slice(), [.., Op::AddImm { dst, a: 1, imm: 1 }, Op::Return { src }] if dst == src),
            "expected imported `(+ x 1)` to compile to AddImm: {ops:?}"
        );
        let add1 = imported(mc, lib, "add1");
        let inner = call(add1, vec![var(0)]);
        let twice = call(add1, vec![inner]);
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, twice)).unwrap());
        assert!(!ops.iter().any(|op| matches!(op, Op::Call { .. } | Op::TailCall { .. })), "expected add1 to inline: {ops:?}");
        assert_eq!(ops.iter().filter(|op| matches!(op, Op::AddImm { imm: 1, .. })).count(), 2, "{ops:?}");

        // 4b. `(+ x k)`, `(+ k x)` and `(- x k)` with an `i16` fixnum `k` compile to `AddImm`;
        //     anything else stays a call of `+` or `-`.
        for (expr, imm) in [
            (add(var(0), q(1)), 1),
            (add(q(1), var(0)), 1),
            (prim(Intrinsic::Sub, vec![var(0), q(1)]), -1),
            (prim(Intrinsic::Sub, vec![var(0), q(-1)]), 1),
            (add(var(0), q(2)), 2),
            (prim(Intrinsic::Sub, vec![var(0), q(2)]), -2),
            (add(var(0), q(i64::from(i16::MAX))), i16::MAX),
            (prim(Intrinsic::Sub, vec![var(0), q(i64::from(i16::MAX))]), -i16::MAX),
            (add(var(0), q(i64::from(i16::MIN))), i16::MIN),
        ] {
            let thunk = Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, expr)).unwrap();
            let ops = all_ops(mc, thunk);
            assert!(
                ops.iter().any(|op| matches!(op, Op::AddImm { imm: i, .. } if *i == imm)),
                "expected AddImm({imm}): {ops:?}"
            );
        }
        for (expr, want) in [
            (add(var(0), q(i64::from(i16::MAX) + 1)), Add),
            (prim(Intrinsic::Sub, vec![var(0), q(i64::from(i16::MIN))]), Intrinsic::Sub),
            (prim(Intrinsic::Sub, vec![q(1), var(0)]), Intrinsic::Sub),
            (prim(Intrinsic::Sub, vec![var(0), q(0)]), Intrinsic::Sub),
            (add(var(0), var(0)), Add),
        ] {
            let thunk = Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, expr)).unwrap();
            let ops = all_ops(mc, thunk);
            assert!(!ops.iter().any(|op| matches!(op, Op::AddImm { .. })), "expected no AddImm: {ops:?}");
            assert!(
                ops.iter().any(|op| matches!(op, Op::TailIntrinsic { .. }) && called(op) == Some(want)),
                "expected TailIntrinsic({want:?}): {ops:?}"
            );
        }

        // 4c. Preserve a leading effect while exposing the following constant for optimization: `(+ (begin
        // (f) 1) x)` uses `AddImm`; `(+ (begin (f) 2) 3)` returns 5 after calling `f`.
        let effect_first = add(seq(9, app(var(1), vec![]), q(1)), var(0));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0, 1], None, effect_first)).unwrap());
        assert!(ops.iter().any(|op| matches!(op, Op::AddImm { imm: 1, .. })), "expected AddImm: {ops:?}");
        assert!(!ops.iter().any(|op| matches!(op, Op::TailIntrinsic { .. }) && called(op) == Some(Add)), "{ops:?}");
        let folds = add(seq(9, app(var(1), vec![]), q(2)), q(3));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0, 1], None, folds)).unwrap());
        assert!(!ops.iter().any(|op| matches!(op, Op::AddImm { .. }) || (matches!(op, Op::TailIntrinsic { .. }) && called(op) == Some(Add))), "{ops:?}");

        // 5. Store-to-load forwarding on `cadr`/`cons` and `unbox`/`box` eliminates allocations.
        //    (lambda (x y) (+ (cadr (cons x (cons y '()))) (unbox (box 1)))) -> (lambda (x y) (+ y 1))
        let cadr_cons = std_call("cadr", vec![prim(Cons, vec![var(0), prim(Cons, vec![var(1), Core::Quote(Value::NULL)])])]);
        let unbox_box = prim(Unbox, vec![prim(MakeBox, vec![q(1)])]);
        let forwarded = lambda(&[0, 1], None, add(cadr_cons, unbox_box));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &forwarded).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(!has_box_op(&ops), "expected (unbox (box 1)) to fold away: {ops:?}");
        assert!(
            !ops.iter().any(|op| (matches!(op, Op::Intrinsic { .. } | Op::Intrinsic1 { .. } | Op::Intrinsic2 { .. }) && called(op) == Some(Cons)) || runs(op, "cadr")),
            "expected (cadr (cons x (cons y '()))) to forward without Cons/Cadr: {ops:?}"
        );
        fn conses(ops: &[Op]) -> usize {
            ops.iter()
                .filter(|op| matches!(op, Op::Intrinsic { .. } | Op::Intrinsic1 { .. } | Op::Intrinsic2 { .. } | Op::TailIntrinsic { .. }) && called(op) == Some(Cons))
                .count()
        }
        // Forward fields from a pair bound to a variable, then remove the allocation when no uses remain:
        // (lambda (x y) (let ((p (cons x y))) (+ (car p) (cdr p)))) -> (lambda (x y) (+ x y))
        let parts = add(prim(Intrinsic::Car, vec![var(2)]), prim(Intrinsic::Cdr, vec![var(2)]));
        let bound = lambda(&[0, 1], None, let_(vec![(2, prim(Cons, vec![var(0), var(1)]))], parts));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &bound).unwrap());
        assert_eq!(conses(&ops), 0, "expected the bound pair to go: {ops:?}");
        // Forward through a `let` left by inlining:
        // (lambda (f) (car (let ((x (f))) (cons x 1)))) -> (lambda (f) (f))
        let in_let = lambda(&[0], None, prim(Intrinsic::Car, vec![let_(vec![(1, app(var(0), vec![]))], prim(Cons, vec![var(1), q(1)]))]));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &in_let).unwrap());
        assert_eq!(conses(&ops), 0, "expected the pair in the let to go: {ops:?}");
        // `list?` must reuse the existing pair rather than allocate it again.
        let listy = lambda(&[0], None, let_(vec![(1, prim(Cons, vec![var(0), Core::Quote(Value::NULL)]))], prim(Intrinsic::IsList, vec![var(1)])));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &listy).unwrap());
        assert_eq!(conses(&ops), 1, "{ops:?}");

        // 6. Tail-recursive local loop contifies into an in-frame backward branch with zero closures.
        let looping = lambda(&[1, 2], None, when(eq(var(1), q(0)), var(2), app(var(0), vec![add(var(1), q(-1)), add(var(2), var(1))])));
        let loop_expr = letrec(vec![(0, looping)], app(var(0), vec![q(10), q(0)]));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &loop_expr).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(
            !ops.iter().any(|op| matches!(op, Op::NewClosure { .. } | Op::TailCall { .. } | Op::Call { .. })),
            "expected tail-recursive loop to contify without closures or calls: {ops:?}"
        );
        assert!(
            ops.iter().any(jumps_back),
            "expected backward branch in contified loop: {ops:?}"
        );
    });

    // 7. `Let` dead-binding elimination and `car`/`cons` forwarding preserve left-to-right side-effect order.
    //    (let ((x 1)) ((lambda (a b) a) x (set! x 2))) -> 1 (not 2!)
    assert_eq!(
        number(|_| {
            let fst = lambda(&[1, 2], None, var(1));
            let_(vec![(0, q(1))], app(fst, vec![var(0), set(0, q(2))]))
        }),
        Ok(1)
    );
    //    (let ((x 1)) (+ (car (cons (begin (set! x (+ x 1)) x) (set! x 100))) x)) -> 2 + 100 = 102
    assert_eq!(
        number(|_| {
            let head = seq(1, set(0, add(var(0), q(1))), var(0));
            let tail = set(0, q(100));
            let_(vec![(0, q(1))], add(prim(Car, vec![prim(Cons, vec![head, tail])]), var(0)))
        }),
        Ok(102)
    );

    // 8. `procedure?` and `continuation?` fold on lambdas and dominating predicate branches.
    arena.mutate(|mc| {
        // (procedure? (lambda (x) x)) -> #t
        let proc_lam = prim(Intrinsic::IsProcedure, vec![lambda(&[0], None, var(0))]);
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &proc_lam).unwrap();
        let ops = all_ops(mc, thunk);
        assert_eq!(ops.len(), 2, "expected (procedure? (lambda ...)) to fold to #t: {ops:?}");

        // (continuation? (lambda (x) x)) -> #f
        let cont_lam = prim(Intrinsic::IsContinuation, vec![lambda(&[0], None, var(0))]);
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &cont_lam).unwrap();
        let ops = all_ops(mc, thunk);
        assert_eq!(ops.len(), 2, "expected (continuation? (lambda ...)) to fold to #f: {ops:?}");

        // Dominating `continuation?` implies `procedure?` (#t) and truthiness in `then`,
        // and dominating `procedure?` (#f) implies `continuation?` (#f) in `other`:
        // (lambda (x)
        //   (if (continuation? x)
        //       (if (procedure? x) (if x 1 2) 3)
        //       (if (procedure? x) 4 (if (continuation? x) 5 6))))
        // -> (lambda (x) (if (continuation? x) 1 (if (procedure? x) 4 6)))
        let inner_then = when(prim(Intrinsic::IsProcedure, vec![var(0)]), when(var(0), q(1), q(2)), q(3));
        let inner_else = when(
            prim(Intrinsic::IsProcedure, vec![var(0)]),
            q(4),
            when(prim(Intrinsic::IsContinuation, vec![var(0)]), q(5), q(6)),
        );
        let dom = lambda(&[0], None, when(prim(Intrinsic::IsContinuation, vec![var(0)]), inner_then, inner_else));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &dom).unwrap();
        let ops = all_ops(mc, thunk);
        let pred_calls = ops
            .iter()
            .filter(|op| {
                matches!(op, Op::Intrinsic { .. } | Op::Intrinsic1 { .. } | Op::BranchIntrinsic1 { .. })
                    && matches!(called(op), Some(Intrinsic::IsProcedure | Intrinsic::IsContinuation))
            })
            .count();
        assert_eq!(pred_calls, 2, "expected redundant dominating predicate checks to fold away: {ops:?}");

        // 8b. Fused `BranchIntrinsic1`, `Intrinsic1`/`2`, and branch inversion compile a
        //     list-length loop body to 3 instructions with zero `Move`s or `LoadAcc`s. The test is copied to the end of the loop.
        let list_len_loop = lambda(
            &[0, 1],
            None,
            letrec(
                vec![(
                    2,
                    lambda(
                        &[3, 4],
                        None,
                        when(
                            prim(Intrinsic::IsNull, vec![var(3)]),
                            var(4),
                            app(var(2), vec![prim(Intrinsic::Cdr, vec![var(3)]), add(var(4), var(1))]),
                        ),
                    ),
                )],
                app(var(2), vec![var(0), q(0)]),
            ),
        );
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &list_len_loop).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(
            ops.windows(5).any(|w| matches!(
                w,
                [
                    Op::BranchIntrinsic1 { intrinsic: IS_NULL, branch_if: true, offset: 3, .. },
                    Op::Cdr { .. },
                    Op::Add { .. },
                    Op::BranchIntrinsic1 { intrinsic: IS_NULL, branch_if: false, offset: -3, .. },
                    Op::Return { .. },
                ]
            )),
            "expected 3-instruction tight loop body followed by Return: {ops:?}"
        );
    });

    // 9. Nested contified loops compile with zero closures and zero calls (two backward `Jump`s).
    arena.mutate(|mc| {
        // (letrec ((outer (lambda (i total)
        //                   (if (eq? i 0)
        //                       total
        //                       (outer (+ i -1)
        //                              (letrec ((inner (lambda (j acc)
        //                                                (if (eq? j 0)
        //                                                    acc
        //                                                    (inner (+ j -1) (+ acc j))))))
        //                                (inner i total)))))))
        //   (outer 10 0))
        let inner_fn = lambda(
            &[3, 4],
            None,
            when(eq(var(3), q(0)), var(4), app(var(2), vec![add(var(3), q(-1)), add(var(4), var(3))])),
        );
        let inner_loop = letrec(vec![(2, inner_fn)], app(var(2), vec![var(1), var(5)]));
        let outer_fn = lambda(
            &[1, 5],
            None,
            when(eq(var(1), q(0)), var(5), app(var(0), vec![add(var(1), q(-1)), inner_loop])),
        );
        let nested_loops = letrec(vec![(0, outer_fn)], app(var(0), vec![q(10), q(0)]));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &nested_loops).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(
            !ops.iter().any(|op| matches!(op, Op::NewClosure { .. } | Op::Call { .. } | Op::TailCall { .. })),
            "expected nested tail loops to contify with zero closures/calls: {ops:?}"
        );
        let back_jumps = ops.iter().filter(|op| jumps_back(op)).count();
        assert_eq!(back_jumps, 2, "expected 2 backward branches for nested contified loops: {ops:?}");
        let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        let Outcome::Done(val) = machine.run(mc).unwrap() else { panic!() };
        assert_eq!(val.as_fixnum(), Some(220));
    });

    // 10. Spilled frame (>256 live variables) containing a contified loop whose body reads both
    //     register-resident and spill-slot-resident outer variables.
    assert_eq!(
        number(|_| {
            // Keep 260 distinct boxes live to force spilling. A contified loop reads the first and last boxes,
            // exercising both register and spill-slot access.
            let binds: Vec<_> = (0..260u32)
                .map(|i| (i, prim(MakeBox, vec![q(1)])))
                .collect();
            let sum_boxes = prim(Add, (0..260u32).map(|i| prim(Unbox, vec![var(i)])).collect());
            let loop_var = 300;
            let iter_var = 301;
            let acc_var = 302;
            let loop_fn = lambda(
                &[iter_var, acc_var],
                None,
                when(
                    eq(var(iter_var), q(0)),
                    var(acc_var),
                    app(
                        var(loop_var),
                        vec![add(var(iter_var), q(-1)), add(var(acc_var), sum_boxes)],
                    ),
                ),
            );
            let_(binds, letrec(vec![(loop_var, loop_fn)], app(var(loop_var), vec![q(3), q(0)])))
        }),
        Ok(260 * 3)
    );

    // 11. A fused branch whose target is past an `i16` offset branches the other way over a `Jump`.
    //     ((lambda (x f) (if (null? x) (+ (f) (f) ... 12000 times) 0)) '() (lambda () 1)) -> 12000
    assert_eq!(
        number(|_| {
            let calls = (0..12_000).map(|_| app(var(1), vec![])).collect();
            let far = lambda(&[0, 1], None, when(prim(Intrinsic::IsNull, vec![var(0)]), prim(Add, calls), q(0)));
            app(far, vec![Core::Quote(Value::NULL), lambda(&[], None, q(1))])
        }),
        Ok(12_000)
    );

    // 12. The literal list-length loop:
    //     (lambda (list) (let loop ((xs list) (len 0)) (if (null? xs) len (loop (cdr xs) (+ len 1)))))
    arena.mutate(|mc| {
        let body = lambda(
            &[3, 4],
            None,
            when(
                prim(Intrinsic::IsNull, vec![var(3)]),
                var(4),
                app(var(2), vec![prim(Intrinsic::Cdr, vec![var(3)]), add(var(4), q(1))]),
            ),
        );
        let length = lambda(&[0], None, letrec(vec![(2, body)], app(var(2), vec![var(0), q(0)])));
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &length).unwrap();
        let ops = all_ops(mc, thunk);
        // The whole loop: fused `null?` test, `cdr` in place, `(+ len 1)` as `AddImm` in place, and a copy of the test as the back-edge.
        assert!(
            ops.windows(5).any(|w| matches!(
                w,
                [
                    Op::BranchIntrinsic1 { a: xs, intrinsic: IS_NULL, branch_if: true, offset: 3 },
                    Op::Cdr { dst: xs2, a: xs3 },
                    Op::AddImm { dst: len, a: len2, imm: 1 },
                    Op::BranchIntrinsic1 { a: xs4, intrinsic: IS_NULL, branch_if: false, offset: -3 },
                    Op::Return { src: len3 },
                ] if xs == xs2 && xs == xs3 && xs == xs4 && len == len2 && len == len3
            )),
            "expected the 3-instruction list-length loop: {ops:?}"
        );

        // Run the compiled `length` on lists with 0, 1, and 1000 elements.
        let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        let Outcome::Done(length) = machine.run(mc).unwrap() else { panic!() };
        let pairs = Pairs::new(mc);
        for n in [0, 1, 1000] {
            let list = pairs.list(&(0..n).map(fix).collect::<Vec<_>>()).unwrap();
            let mut machine = Machine::start(mc, MIN_SEGMENT, length, &[list]).unwrap();
            let Outcome::Done(len) = machine.run(mc).unwrap() else { panic!() };
            assert_eq!(len.as_fixnum(), Some(n));
        }
    });
}

fn symbol<'gc>(mc: &Mutation<'gc>, name: &str) -> Value<'gc> {
    let symbols = Symbols::with_seed(mc, 1).unwrap();
    symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc)
}

/// Builds and runs a module that defines and exports `defs`, including assignments for definitions
/// marked mutable.
fn exporting<'gc>(mc: &Mutation<'gc>, defs: Vec<(&str, Core<'gc>, bool)>) -> Gc<'gc, ragwort_bytecode_vm::objects::Module> {
    exporting_with(mc, &[], defs)
}

/// Builds a module as [`exporting`] does, with named dependencies `imports`.
fn exporting_with<'gc>(mc: &Mutation<'gc>, imports: &[(&str, Import<'gc>)], defs: Vec<(&str, Core<'gc>, bool)>) -> Gc<'gc, ragwort_bytecode_vm::objects::Module> {
    let mut builder = ModuleBuilder::new(Value::FALSE, &Compiler::DEFAULT);
    let symbols = Symbols::with_seed(mc, 1).unwrap();
    for &(name, import) in imports {
        builder.import(symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc), import).unwrap();
    }
    let names: Vec<_> = defs.iter().map(|(name, _, _)| symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc)).collect();
    for (top, &name) in names.iter().enumerate() {
        builder.define(name, top as u32).unwrap();
    }
    builder.provide_all(mc).unwrap();
    builder.start(mc).unwrap();
    for (slot, (_, value, assigned)) in defs.into_iter().enumerate() {
        let slot = slot as u32;
        if assigned {
            builder.assign(slot).unwrap();
        }
        let thunk = builder.compile(mc, slot, Form::Define(slot, value)).unwrap();
        run_to_end(mc, thunk).unwrap();
    }
    builder.finish(mc).unwrap()
}

#[test]
fn items_refer_to_the_module_by_name() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let symbols = Symbols::of_arena(mc).unwrap();
        fn name<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, text: &str) -> Value<'gc> {
            symbols.intern_str(&Strings::new(mc), text).unwrap().value(mc)
        }
        let (f, g, x, plus) = (name(mc, symbols, "f"), name(mc, symbols, "g"), name(mc, symbols, "x"), name(mc, symbols, "plus"));
        fn global<'gc>(name: Value<'gc>) -> Core<'gc> {
            Core::Global(name, SyntaxSpan::default())
        }
        let lib = exporting_with(mc, &[], vec![("plus", lambda(&[0, 1], None, add(var(0), var(1))), false)]);
        // (define g (lambda () (f 1 #:k 2))), which calls the core of `f` although `f` is defined later.
        // (define f (lambda (a #:k [k 10]) (plus a k)))
        // (define x (g))
        // (set! x (plus x (f 5)))
        // x
        let call = Core::KeywordApp(Box::new(global(f)), vec![Arg { keyword: None, value: q(1) }, Arg { keyword: Some(keyword(mc, "k")), value: q(2) }], None);
        let params = vec![Formal { var: Var(0), keyword: None, default: None }, Formal { var: Var(1), keyword: Some(keyword(mc, "k")), default: Some(q(10)) }];
        let body = app(global(plus), vec![var(0), var(1)]);
        let made = Core::OptionalLambda(OptionalLambda { id: 0, params, rest: None, body: Box::new(body), name: None, at: None });
        let assign = Core::SetGlobal(x, Box::new(app(global(plus), vec![global(x), app(global(f), vec![q(5)])])), SyntaxSpan::default());
        fn define<'gc>(name: Value<'gc>, value: Core<'gc>) -> Item<'gc> {
            Item::Define(name, SyntaxSpan::default(), value)
        }
        let items = vec![define(g, lambda(&[], None, call)), define(f, made), define(x, app(global(g), vec![])), Item::Expr(assign), Item::Expr(global(x))];
        let mut builder = ModuleBuilder::new(Value::FALSE, &Compiler::DEFAULT);
        builder.import(plus, imported(mc, lib, "plus")).unwrap();
        for (i, item) in items.iter().enumerate() {
            builder.declare(mc, &mut NoModules, i as u32, item).unwrap();
        }
        builder.start(mc).unwrap();
        let mut last = Value::VOID;
        for (i, item) in items.into_iter().enumerate() {
            let thunk = builder.compile_item(mc, i as u32, item).unwrap().unwrap();
            let ops = all_ops(mc, thunk);
            assert!(!ops.iter().any(|op| matches!(op, Op::CallRequest { .. } | Op::TailCallRequest { .. })), "form {i}: {ops:?}");
            last = run_to_end(mc, thunk).unwrap();
        }
        assert_eq!(last, fix(3 + 15));

        // An unbound name is an error located at the name. So is an assignment to an import or to a keyword procedure.
        let span = SyntaxSpan::default();
        fn misuse(span: SyntaxSpan<'_>, kind: GlobalError) -> CompileError {
            CompileError::Global { kind, start: span.start(), end: span.end() }
        }
        assert_eq!(builder.compile_item(mc, 5, Item::Expr(global(name(mc, symbols, "nothing")))).unwrap_err(), misuse(span, GlobalError::Unbound));
        assert_eq!(builder.compile_item(mc, 5, Item::Expr(app(global(name(mc, symbols, "nothing")), vec![]))).unwrap_err(), misuse(span, GlobalError::Unbound));
        assert_eq!(builder.compile_item(mc, 5, Item::Expr(Core::SetGlobal(plus, Box::new(q(1)), span))).unwrap_err(), misuse(span, GlobalError::Immutable));
        assert_eq!(builder.compile_item(mc, 5, Item::Expr(Core::SetGlobal(f, Box::new(q(1)), span))).unwrap_err(), misuse(span, GlobalError::Immutable));
        assert_eq!(Compiler::DEFAULT.compile_core(mc, None, &global(x)).unwrap_err(), misuse(span, GlobalError::Unbound));
    });
}

/// Resolves the name `lib` to one module.
struct OnlyLib<'gc>(Gc<'gc, ragwort_bytecode_vm::objects::Module>);

impl<'gc> crate::module::Resolver<'gc> for OnlyLib<'gc> {
    fn resolve(&mut self, _: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, ragwort_bytecode_vm::objects::Module>> {
        if name == "lib" {
            Some(self.0)
        } else {
            None
        }
    }
}

#[test]
fn a_description_builds_a_whole_module() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let symbols = Symbols::of_arena(mc).unwrap();
        fn name<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, text: &str) -> Value<'gc> {
            symbols.intern_str(&Strings::new(mc), text).unwrap().value(mc)
        }
        let span = SyntaxSpan::default();
        fn global<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, span: SyntaxSpan<'gc>, text: &str) -> Core<'gc> {
            Core::Global(name(mc, symbols, text), span)
        }
        let lib = exporting_with(mc, &[], vec![("plus", lambda(&[0, 1], None, add(var(0), var(1))), false), ("minus", lambda(&[0], None, var(0)), false)]);
        fn require<'gc>(span: SyntaxSpan<'gc>, filters: Vec<Filter<SyntaxSpan<'gc>>>) -> Item<'gc> {
            Item::Require(vec![Require { spec: RequireSpec::module("lib".into(), span, filters), span }])
        }
        fn point<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, span: SyntaxSpan<'gc>, parent: Option<&str>) -> structs::Form<'gc> {
            structs::Form {
                name: (name(mc, symbols, "point"), span),
                span,
                parent: parent.map(|parent| (name(mc, symbols, parent), span)),
                fields: vec![structs::Declaration { name: name(mc, symbols, "x"), mutable: false, private: false, checked: false }, structs::Declaration { name: name(mc, symbols, "y"), mutable: true, private: false, checked: false }],
                flags: ragwort_bytecode_vm::structs::TypeFlags::empty(),
                constructors: Vec::new(),
            }
        }
        // (provide total (rename-out (sum add)) (struct-out point))
        // (require (only-in lib plus))
        // (struct point (x [y #:mutable]))
        // (define (sum p) (plus (point-x p) (point-y p)))
        // (define total (let ([p (point 1 2)]) (set-point-y! p 40) (sum p)))
        // total
        fn items<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, span: SyntaxSpan<'gc>, provided: &str, parent: Option<&str>) -> Description<'gc> {
            let mut locals = Locals::default();
            let (p, made, unused) = (locals.fresh(), locals.fresh(), locals.fresh());
            let sum = Core::Lambda(Lambda { id: locals.lambda(), optional: 0, params: vec![p], rest: None, body: Box::new(app(global(mc, symbols, span, "plus"), vec![app(global(mc, symbols, span, "point-x"), vec![Core::Ref(Place::Local(p))]), app(global(mc, symbols, span, "point-y"), vec![Core::Ref(Place::Local(p))])])), name: None, at: None });
            let set = app(global(mc, symbols, span, "set-point-y!"), vec![Core::Ref(Place::Local(made)), q(40)]);
            let total = Core::Let(vec![(made, app(global(mc, symbols, span, "point"), vec![q(1), q(2)]))], Box::new(Core::Let(vec![(unused, set)], Box::new(app(global(mc, symbols, span, "sum"), vec![Core::Ref(Place::Local(made))])))));
            let provides = vec![
                Provide::Variable { name: name(mc, symbols, provided), external: provided.into(), span },
                Provide::Variable { name: name(mc, symbols, "sum"), external: "add".into(), span },
                Provide::Struct { name: name(mc, symbols, "point"), constructors: true, span },
            ];
            let items = vec![
                Item::Provide(provides),
                require(span, vec![Filter::Only(vec![("plus".into(), span)])]),
                Item::Struct(point(mc, symbols, span, parent)),
                Item::Define(name(mc, symbols, "sum"), span, sum),
                Item::Define(name(mc, symbols, "total"), span, total),
                Item::Expr(global(mc, symbols, span, "total")),
            ];
            Description { name: name(mc, symbols, "made"), locals, items }
        }
        let built = items(mc, symbols, span, "total", None).build(mc, &mut OnlyLib(lib), &Compiler::DEFAULT).unwrap();
        let mut last = Value::VOID;
        for &thunk in &built.thunks {
            last = run_to_end(mc, thunk).unwrap();
        }
        assert_eq!((built.thunks.len(), last), (4, fix(41)));
        let interface = ragwort_compiler_interface(mc, built.module);
        let mut exported: Vec<&str> = interface.iter().map(|(name, _)| name).collect();
        exported.sort_unstable();
        assert_eq!(exported, ["add", "point", "point-x", "point-y", "point?", "set-point-y!", "struct:point", "total"]);

        // Each mistake in a declaration is reported with its span.
        assert_eq!(items(mc, symbols, span, "missing", None).build(mc, &mut OnlyLib(lib), &Compiler::DEFAULT).unwrap_err(), BuildError::Declare(ModuleError::NotDefined, span));
        assert_eq!(items(mc, symbols, span, "total", Some("plus")).build(mc, &mut OnlyLib(lib), &Compiler::DEFAULT).unwrap_err(), BuildError::Declare(ModuleError::Supertype, span));
        assert_eq!(items(mc, symbols, span, "total", None).build(mc, &mut NoModules, &Compiler::DEFAULT).unwrap_err(), BuildError::Declare(ModuleError::Resolve, span));
        let unprovided = Description { name: name(mc, symbols, "made"), locals: Locals::default(), items: vec![require(span, vec![Filter::Only(vec![("times".into(), span)])])] };
        assert_eq!(unprovided.build(mc, &mut OnlyLib(lib), &Compiler::DEFAULT).unwrap_err(), BuildError::Declare(ModuleError::NotProvided, span));
        // The require leaves out `minus`, so the name is unbound.
        let unbound = Description { name: name(mc, symbols, "made"), locals: Locals::default(), items: vec![require(span, vec![Filter::Only(vec![("plus".into(), span)])]), Item::Expr(global(mc, symbols, span, "minus"))] };
        assert_eq!(unbound.build(mc, &mut OnlyLib(lib), &Compiler::DEFAULT).unwrap_err(), BuildError::Compile(CompileError::Global { kind: GlobalError::Unbound, start: span.start(), end: span.end() }));
    });
}

#[test]
fn an_enum_declares_its_type_and_its_variants() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let symbols = Symbols::of_arena(mc).unwrap();
        fn name<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, text: &str) -> Value<'gc> {
            symbols.intern_str(&Strings::new(mc), text).unwrap().value(mc)
        }
        fn global<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, text: &str) -> Core<'gc> {
            Core::Global(name(mc, symbols, text), SyntaxSpan::default())
        }
        fn option<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>) -> structs::Enum<'gc> {
            let span = SyntaxSpan::default();
            let none = structs::Variant { name: (name(mc, symbols, "None"), span), fields: Vec::new() };
            let some = structs::Variant { name: (name(mc, symbols, "Some"), span), fields: vec![structs::Declaration { name: name(mc, symbols, "value"), mutable: false, private: false, checked: false }] };
            structs::Enum { name: (name(mc, symbols, "Option"), span), span, variants: vec![none, some], fold: false }
        }
        let span = SyntaxSpan::default();
        // (provide (enum-out Option))
        // (enum Option None (Some value))
        // (define picked (Option:Some 5))
        // (Option:Some-value picked) (Option? picked) (Option:None? Option:None) (Option:Some? Option:None) (Option? 5)
        let checks = [
            app(global(mc, symbols, "Option:Some-value"), vec![global(mc, symbols, "picked")]),
            app(global(mc, symbols, "Option?"), vec![global(mc, symbols, "picked")]),
            app(global(mc, symbols, "Option:None?"), vec![global(mc, symbols, "Option:None")]),
            app(global(mc, symbols, "Option:Some?"), vec![global(mc, symbols, "Option:None")]),
            app(global(mc, symbols, "Option?"), vec![q(5)]),
        ];
        let mut items = vec![
            Item::Provide(vec![Provide::Enum { name: name(mc, symbols, "Option"), span }]),
            Item::Enum(option(mc, symbols)),
            Item::Define(name(mc, symbols, "picked"), span, app(global(mc, symbols, "Option:Some"), vec![q(5)])),
        ];
        items.extend(checks.into_iter().map(Item::Expr));
        let built = Description { name: name(mc, symbols, "options"), locals: Locals::default(), items }.build(mc, &mut NoModules, &Compiler::DEFAULT).unwrap();
        let mut results = Vec::new();
        for &thunk in &built.thunks {
            results.push(run_to_end(mc, thunk).unwrap());
        }
        assert_eq!(results[2..], [fix(5), Value::TRUE, Value::TRUE, Value::FALSE, Value::FALSE]);
        let interface = ragwort_compiler_interface(mc, built.module);
        let mut exported: Vec<&str> = interface.iter().map(|(name, _)| name).collect();
        exported.sort_unstable();
        assert_eq!(exported, ["Option", "Option:None", "Option:None?", "Option:Some", "Option:Some-value", "Option:Some?", "Option?", "struct:Option:None", "struct:Option:Some"]);
        // A requiring module sees `Option:None` as the variant's one instance, and `Option` as the enum's type.
        let none = imported(mc, built.module, "Option:None").reference(mc).unwrap();
        let Core::Quote(none) = none else { panic!("an immutable export is a constant") };
        let kind = ragwort_bytecode_vm::objects::StructFields::kind(none.downcast::<ragwort_bytecode_vm::objects::Struct>(mc).unwrap(), mc).unwrap();
        assert_eq!(Structs(mc).variant_of(kind).map(|(_, position)| position), Some(0));
        let (def, option_kind) = imported(mc, built.module, "Option").struct_def(mc).unwrap();
        assert!(def.sealed && def.fields.is_empty());
        assert_eq!(Structs(mc).variants(option_kind.downcast(mc).unwrap()).len(), 2);
        // No struct can extend the enum.
        let extending = structs::Form { name: (name(mc, symbols, "Other"), span), span, parent: Some((name(mc, symbols, "Option"), span)), fields: Vec::new(), flags: ragwort_bytecode_vm::structs::TypeFlags::empty(), constructors: Vec::new() };
        let items = vec![Item::Enum(option(mc, symbols)), Item::Struct(extending)];
        let refused = Description { name: name(mc, symbols, "other"), locals: Locals::default(), items }.build(mc, &mut NoModules, &Compiler::DEFAULT);
        assert_eq!(refused.unwrap_err(), BuildError::Declare(ModuleError::Supertype, span));
    });
}

fn imported<'gc>(mc: &Mutation<'gc>, module: Gc<'gc, ragwort_bytecode_vm::objects::Module>, name: &str) -> Import<'gc> {
    let imports = Imports::all(mc, module).unwrap();
    imports.0.into_iter().find(|(n, _)| n == name).unwrap().1
}

fn run_to_end<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
    loop {
        match machine.run(mc).unwrap() {
            Outcome::Paused => {}
            Outcome::Done(value) => return Ok(value),
            Outcome::Raised(raised) => return Err(raised.downcast::<Condition>(mc).unwrap().failure(mc).unwrap().fault),
            _ => panic!("yielded"),
        }
    }
}

#[test]
fn modules_export_what_code_that_requires_them_needs() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        fn spread<'gc>(intrinsic: Intrinsic) -> Core<'gc> {
            Core::ApplyIntrinsic(Prim::Intrinsic(intrinsic), vec![var(0)], None)
        }
        let lib = exporting(mc, vec![
            ("sum", lambda(&[], Some(0), spread(Add)), false),
            ("sum-not", lambda(&[], Some(0), prim(Not, vec![spread(Add)])), false),
            ("car-cons", lambda(&[], Some(0), prim(Car, vec![spread(Cons)])), false),
            ("counter", q(0), true),
            ("five", q(5), false),
            // An immutable module-variable reference can be replaced with its value.
            ("first", lambda(&[0], None, add(var(0), slot(4))), false),
            // A mutable module-variable reference must read its current value at the call site.
            ("counted", lambda(&[0], None, add(var(0), slot(3))), false),
            // Call a procedure passed as an argument or obtained from a module variable.
            ("applied", lambda(&[0, 1], None, Core::App(Box::new(var(0)), vec![var(1), slot(4)], None)), false),
        ]);
        let interface = ragwort_compiler_interface(mc, lib);
        assert!(interface.get("sum").unwrap().inline.is_some());
        assert!(interface.get("counter").unwrap().mutable && interface.get("counter").unwrap().inline.is_none());
        assert!(interface.get("first").unwrap().inline.is_some() && interface.get("applied").unwrap().inline.is_some());
        assert!(interface.get("counted").unwrap().inline.is_none() && interface.get("nothing").is_none());
        // Inlining preserves the procedure call and supplies the module variable's value.
        let sum = imported(mc, lib, "sum").reference(mc).unwrap();
        let applied = call(imported(mc, lib, "applied"), vec![sum, q(2)]);
        assert!(matches!(&applied, Core::App(..)), "{applied:?}");
        assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &applied).unwrap()), Ok(fix(7)));
        // Compare inlined execution with the original call's behavior.
        for (name, want) in [("sum", fix(7)), ("sum-not", Value::FALSE), ("car-cons", fix(3)), ("first", fix(8))] {
            let count = if name == "first" {
                1
            } else {
                2
            };
            let call = call(imported(mc, lib, name), vec![q(3), q(4)].into_iter().take(count).collect());
            assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &call).unwrap()), Ok(want), "{name}");
        }
        // A reference to an immutable export is its value. A reference to a mutable export is a `module-ref` read.
        assert_eq!(imported(mc, lib, "five").reference(mc), Ok(Core::Quote(fix(5))));
        let counter = imported(mc, lib, "counter").reference(mc).unwrap();
        assert!(matches!(counter, Core::Intrinsic(Prim::Intrinsic(ModuleRef), _, None)), "{counter:?}");
        ragwort_bytecode_vm::objects::ModuleFields::items(lib, mc).set(mc, 3, fix(9));
        assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &counter).unwrap()), Ok(fix(9)));
        // An arity mismatch bypasses the template and remains an ordinary call that faults.
        let wrong = call(imported(mc, lib, "first"), vec![]);
        assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &wrong).unwrap()), Err(Fault::Arity));
        // Even when the template uses parameters out of order, evaluate arguments in source order so the
        // first argument's fault occurs first.
        let lib2 = exporting(mc, vec![
            ("swap", lambda(&[0, 1], None, prim(Cons, vec![var(1), var(0)])), false),
            ("rest-first", lambda(&[0], Some(1), prim(Cons, vec![var(1), var(0)])), false),
        ]);
        let faulting = vec![prim(Car, vec![q(1)]), prim(ragwort_bytecode_vm::Intrinsic::VectorRef, vec![constant(mc, &[]), q(0)])];
        let swapped = call(imported(mc, lib2, "swap"), faulting);
        assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &swapped).unwrap()), Err(Fault::WrongType));
        let ok = call(imported(mc, lib2, "swap"), vec![q(1), add(q(1), q(1))]);
        assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &prim(Car, vec![ok])).unwrap()), Ok(fix(2)));
        let rest = call(imported(mc, lib2, "rest-first"), vec![q(1), add(q(1), q(1)), q(3)]);
        let rest = run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &prim(Car, vec![rest])).unwrap()).unwrap();
        assert_eq!(items(mc, rest), [2, 3]);
        // An omitted optional argument becomes the unsupplied value, allowing its default test to fold:
        // (lambda (a [b]) (let ([c (if (eq? b #<unsupplied>) 100 b)]) (+ a c))).
        let default = when(eq(var(1), Core::Quote(Value::UNSUPPLIED)), q(100), var(1));
        let lib3 = exporting(mc, vec![("plus", optional_lambda(&[0, 1], 1, None, let_(vec![(2, default)], add(var(0), var(2)))), false)]);
        let plus = imported(mc, lib3, "plus");
        assert!(ragwort_compiler_interface(mc, lib3).get("plus").unwrap().inline.is_some());
        for (args, want) in [(vec![3], Ok(fix(103))), (vec![3, 4], Ok(fix(7))), (vec![], Err(Fault::Arity)), (vec![3, 4, 5], Err(Fault::Arity))] {
            let call = call(plus, args.iter().map(|&n| q(n)).collect());
            assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &call).unwrap()), want, "{args:?}");
        }
        let one = call(plus, vec![var(0)]);
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, one)).unwrap());
        assert!(matches!(ops.as_slice(), [.., Op::AddImm { imm: 100, .. }, Op::Return { .. }]), "expected the default to fold: {ops:?}");
        // Bind an argument used in both an `if` test and a branch so it is evaluated only once.
        let lib4 = exporting(mc, vec![("car-or", lambda(&[0], None, when(prim(ragwort_bytecode_vm::Intrinsic::IsPair, vec![var(0)]), prim(Car, vec![var(0)]), var(0))), false)]);
        let call = call(imported(mc, lib4, "car-or"), vec![prim(Cons, vec![q(1), q(2)])]);
        assert_eq!(run_to_end(mc, Compiler::DEFAULT.compile_core(mc, None, &call).unwrap()), Ok(fix(1)));
        // Reject references to immutable exports that have not been initialized.
        let mut builder = ModuleBuilder::new(Value::FALSE, &Compiler::DEFAULT);
        builder.define(symbol(mc, "x"), 0).unwrap();
        builder.provide_all(mc).unwrap();
        let unrun = builder.finish(mc).unwrap();
        assert_eq!(imported(mc, unrun, "x").reference(mc), Err(Unusable::Uninitialized));
    });
}

#[test]
fn intrinsic_calls_inline_into_the_modules_that_require_them() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        // The first module exports a wrapper of an intrinsic call, the second inlines that wrapper, and the third imports only the second.
        let lib = exporting_with(mc, &[], vec![("plus", lambda(&[0, 1], None, std_call("cons", vec![var(0), var(1)])), false)]);
        let plus = imported(mc, lib, "plus");
        let body = call(plus, vec![var(0), q(10)]);
        let mid = exporting_with(mc, &[("plus", plus)], vec![("add10", lambda(&[0], None, body), false)]);
        let add10 = imported(mc, mid, "add10");
        assert!(ragwort_compiler_interface(mc, mid).get("add10").unwrap().inline.is_some());
        let mut user = ModuleBuilder::new(Value::FALSE, &Compiler::DEFAULT);
        user.import(symbol(mc, "add10"), add10).unwrap();
        user.start(mc).unwrap();
        let call = call(add10, vec![q(5)]);
        let thunk = user.compile(mc, 0, Form::Expr(call)).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(ops.iter().any(|op| called(op) == Some(Intrinsic::Cons)), "{ops:?}");
        assert!(!ops.iter().any(|op| matches!(op, Op::Call { .. } | Op::TailCall { .. })), "{ops:?}");
        assert_eq!(made_pair(mc, run_to_end(mc, thunk)), Some((fix(5), fix(10))));
    });
}

#[test]
fn procedures_with_strings_and_thunks_inline() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        // `(define (pick x) (let ((unused (lambda () 1)) (once (lambda () "none"))) (if (eq? x 0) (once) x)))`. A `match` makes
        // procedures like `unused` and `once`.
        let text = Core::Quote(ragwort_common_types::string::from_str(&Strings::new(mc), "none").unwrap().value());
        let binds = vec![(1, lambda(&[], None, q(1))), (2, lambda(&[], None, text))];
        let body = let_(binds, when(eq(var(0), q(0)), app(var(2), vec![]), var(0)));
        let lib = exporting(mc, vec![("pick", lambda(&[0], None, body), false)]);
        let pick = imported(mc, lib, "pick");
        assert!(ragwort_compiler_interface(mc, lib).get("pick").unwrap().inline.is_some());
        let mut user = ModuleBuilder::new(Value::FALSE, &Compiler::DEFAULT);
        user.import(symbol(mc, "pick"), pick).unwrap();
        user.start(mc).unwrap();
        let thunk = user.compile(mc, 0, Form::Expr(call(pick, vec![q(0)]))).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(!ops.iter().any(|op| matches!(op, Op::Call { .. } | Op::TailCall { .. })), "{ops:?}");
        let made = run_to_end(mc, thunk).unwrap();
        let text = Strings::new(mc).string(made).map(|text| ragwort_common_types::string::chars(&Strings::new(mc), text).collect::<String>());
        assert_eq!(text.as_deref(), Some("none"));
    });
}

/// A call of an import whose template calls another import integrates both.
#[test]
fn nested_imports_are_integrated() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let lib = exporting_with(mc, &[], vec![("plus", lambda(&[0, 1], None, std_call("cons", vec![var(0), var(1)])), false)]);
        let plus = imported(mc, lib, "plus");
        let mid = exporting_with(mc, &[("plus", plus)], vec![("add10", lambda(&[0], None, call(plus, vec![var(0), q(10)])), false)]);
        let add10 = imported(mc, mid, "add10");
        let mut user = ModuleBuilder::new(Value::FALSE, &Compiler::DEFAULT);
        user.import(symbol(mc, "add10"), add10).unwrap();
        user.start(mc).unwrap();
        let thunk = user.compile(mc, 0, Form::Expr(call(add10, vec![q(5)]))).unwrap();
        let ops = all_ops(mc, thunk);
        assert!(!ops.iter().any(|op| matches!(op, Op::Call { .. } | Op::TailCall { .. })), "{ops:?}");
        assert_eq!(made_pair(mc, run_to_end(mc, thunk)), Some((fix(5), fix(10))));
    });
}

/// Returns the head and tail of the pair that a run made.
fn made_pair<'gc>(mc: &Mutation<'gc>, made: Result<Value<'gc>, Fault>) -> Option<(Value<'gc>, Value<'gc>)> {
    let pair = Pair::of(made.ok()?)?;
    Some((pair.head(mc), pair.tail(mc)))
}

fn ragwort_compiler_interface<'gc>(mc: &Mutation<'gc>, module: Gc<'gc, ragwort_bytecode_vm::objects::Module>) -> &'gc crate::module::Interface {
    crate::module::interface(mc, module).unwrap()
}

#[test]
fn module_builders_check_names_and_where_variables_are_defined() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let lib = exporting(mc, vec![("a", q(1), false), ("b", q(2), false)]);
        let (a, b, c) = (symbol(mc, "a"), symbol(mc, "b"), symbol(mc, "c"));
        let mut builder = ModuleBuilder::new(Value::FALSE, &Compiler::DEFAULT);
        assert_eq!(builder.define(a, 0), Ok(0));
        assert_eq!(builder.define(a, 1), Err(ModuleError::Duplicate));
        assert_eq!(builder.import(a, imported(mc, lib, "a")), Err(ModuleError::Conflict));
        assert_eq!(builder.import(b, imported(mc, lib, "b")), Ok(()));
        assert_eq!(builder.import(b, imported(mc, lib, "b")), Ok(()));
        assert_eq!(builder.import(b, imported(mc, lib, "a")), Err(ModuleError::Conflict));
        assert_eq!(builder.define(b, 1), Err(ModuleError::Conflict));
        assert_eq!(builder.define(c, 2), Ok(1));
        assert_eq!(builder.provide("a", a), Ok(()));
        assert_eq!(builder.provide("a", c), Err(ModuleError::Duplicate));
        // An import can be provided: the module passes it on.
        assert_eq!(builder.provide("b", b), Ok(()));
        assert_eq!(builder.provide("d", symbol(mc, "d")), Err(ModuleError::NotDefined));
        // References after an earlier defining form, or within the defining lambda itself, omit
        // initialization checks.
        assert_eq!(builder.place(0, 1, None), Place::Slot { slot: 0, checked: false });
        assert_eq!(builder.place(0, 0, None), Place::Slot { slot: 0, checked: true });
        assert_eq!(builder.place(1, 1, None), Place::Slot { slot: 1, checked: true });
        assert_eq!(builder.place(1, 2, Some(1)), Place::Slot { slot: 1, checked: false });
        assert_eq!(builder.place(1, 1, Some(0)), Place::Slot { slot: 1, checked: true });
        // Test require-spec selection and renaming.
        let all = Imports::all(mc, lib).unwrap();
        fn names(imports: Imports<'_>) -> Vec<String> {
            imports.0.into_iter().map(|(name, _)| name).collect::<Vec<_>>()
        }
        fn strings(names: &[&str]) -> Vec<String> {
            names.iter().map(|name| name.to_string()).collect::<Vec<_>>()
        }
        assert_eq!(names(all.clone()), ["a", "b"]);
        assert_eq!(names(all.clone().only(&strings(&["b"])).unwrap()), ["b"]);
        assert_eq!(names(all.clone().except(&strings(&["b"])).unwrap()), ["a"]);
        assert_eq!(all.clone().only(&strings(&["z"])).err(), Some("z".to_string()));
        assert_eq!(names(all.clone().prefix("lib:")), ["lib:a", "lib:b"]);
        assert_eq!(names(all.clone().rename(&[("a".into(), "x".into())]).unwrap()), ["x", "b"]);
        assert_eq!(all.rename(&[("z".into(), "x".into())]).err(), Some("z".to_string()));
    });
}

/// Returns whether `op` jumps or branches backward, as the end of a loop does.
fn jumps_back(op: &Op) -> bool {
    match *op {
        Op::Jump { offset } => offset < 0,
        Op::BranchIntrinsic1 { offset, .. } | Op::BranchIntrinsic2 { offset, .. } | Op::BranchCmp { offset, .. } | Op::BranchCmpImm { offset, .. } | Op::LoopNext { offset, .. } | Op::LoopNextImm { offset, .. } => offset < 0,
        _ => false,
    }
}

/// Counts all bytecode instruction forms that invoke `intrinsic`.
fn calls(ops: &[Op], intrinsic: Intrinsic) -> usize {
    ops.iter().filter(|op| called(op) == Some(intrinsic) || Intrinsic::of_own_op(**op) == Some(intrinsic)).count()
}

/// The number of `null?`, for patterns over branch forms.
const IS_NULL: u16 = Intrinsic::IsNull.to_u16();

/// Returns the intrinsic that `op` runs, if it is one of the intrinsic forms.
fn called(op: &Op) -> Option<Intrinsic> {
    match *op {
        Op::Intrinsic { intrinsic, .. }
        | Op::Intrinsic1 { intrinsic, .. }
        | Op::Intrinsic2 { intrinsic, .. }
        | Op::Intrinsic3 { intrinsic, .. }
        | Op::TailIntrinsic { intrinsic, .. }
        | Op::ApplyIntrinsic { intrinsic, .. }
        | Op::BranchIntrinsic1 { intrinsic, .. }
        | Op::BranchIntrinsic2 { intrinsic, .. } => Intrinsic::from_u16(intrinsic),
        _ => None,
    }
}

/// Returns the machine operation that `op` runs, if it is one of the machine forms.
fn machine(op: &Op) -> Option<MachineOp> {
    match *op {
        Op::Machine0 { op, .. }
        | Op::Machine1 { op, .. }
        | Op::Machine2 { op, .. }
        | Op::CallMachine { op, .. }
        | Op::TailCallMachine { op, .. }
        | Op::ApplyMachine { op, .. } => Some(op),
        _ => None,
    }
}

/// Builds a vector literal containing `xs`.
fn constant<'gc>(mc: &Mutation<'gc>, xs: &[i64]) -> Core<'gc> {
    let items: Vec<_> = xs.iter().map(|&x| fix(x)).collect();
    Core::Quote(ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&items).unwrap().value(mc))
}

/// Checks whether `core` compiles to a constant load alone.
fn folds<'gc>(mc: &Mutation<'gc>, core: Core<'gc>) -> bool {
    matches!(all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &core).unwrap()).as_slice(), [Op::LoadConst { .. }, Op::Return { .. }])
}

/// Counts remaining calls to `asked` in a one-parameter procedure with body `test`.
fn asked_in<'gc>(mc: &Mutation<'gc>, test: Core<'gc>, asked: Intrinsic) -> usize {
    calls(&all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, test)).unwrap()), asked)
}

#[test]
fn reads_of_constant_vectors_fold() {
    use Intrinsic::{IsPair, IsVector, VectorRef};
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        assert!(folds(mc, prim(VectorRef, vec![constant(mc, &[1, 2]), q(1)])));
        assert!(folds(mc, std_call("vector-length", vec![constant(mc, &[1, 2, 3])])));
        assert!(folds(mc, prim(IsVector, vec![constant(mc, &[])])));
        assert!(folds(mc, prim(IsVector, vec![q(1)])));

        // Preserve an out-of-bounds access so it faults at runtime.
        let past = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &prim(VectorRef, vec![constant(mc, &[1]), q(1)])).unwrap());
        assert_eq!(calls(&past, VectorRef), 1, "{past:?}");

        // Vectors created by `vector` are mutable, so their element reads cannot be constant-folded.
        let made = prim(VectorRef, vec![std_call("vector", vec![q(1), q(2)]), q(0)]);
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &made).unwrap());
        assert_eq!(calls(&ops, VectorRef), 1, "{ops:?}");

        // Under `(pair? x)`, `(vector? x)` is false, and under `(vector? x)`, it's true:
        // (lambda (x) (if (pair? x) (vector? x) (if (vector? x) (vector? x) 0))) has one test left.
        fn is<'gc>(intrinsic: Intrinsic) -> Core<'gc> {
            prim(intrinsic, vec![var(0)])
        }
        let tests = when(is(IsPair), is(IsVector), when(is(IsVector), is(IsVector), q(0)));
        let ops = all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &lambda(&[0], None, tests)).unwrap());
        assert_eq!(calls(&ops, IsVector), 1, "{ops:?}");

        // Infer related type predicates: an integer is a real and a number, but not a pair; a non-number
        // cannot be an integer. Integer status alone does not determine exactness, and number status does
        // not imply integer status.
        use Intrinsic::{IsExactInteger, IsIdentifier, IsInteger, IsList, IsNull, IsNumber, IsReal, IsSyntax};
        for (known, asked) in [
            (IsInteger, IsNumber),
            (IsInteger, IsReal),
            (IsExactInteger, IsInteger),
            (IsIdentifier, IsSyntax),
            (IsNull, IsList),
            (IsInteger, IsPair),
            (IsSyntax, IsNumber),
            (Intrinsic::IsStruct, IsPair),
            (IsVector, Intrinsic::IsStruct),
            (Intrinsic::IsStructType, Intrinsic::IsStruct),
            (Intrinsic::IsStruct, Intrinsic::IsStructType),
        ] {
            assert_eq!(asked_in(mc, when(is(known), is(asked), q(0)), asked), 0, "{asked:?} under {known:?}");
        }
        for (known, asked) in [(IsNumber, IsInteger), (IsSyntax, IsIdentifier), (IsReal, IsExactInteger)] {
            assert_eq!(asked_in(mc, when(is(known), q(0), is(asked)), asked), 0, "{asked:?} where not {known:?}");
            assert_eq!(asked_in(mc, when(is(known), is(asked), q(0)), asked), 1, "{asked:?} under {known:?}");
        }
        for (known, asked) in [(IsInteger, IsExactInteger), (IsList, IsPair), (IsPair, IsList)] {
            assert_eq!(asked_in(mc, when(is(known), is(asked), q(0)), asked), 1, "{asked:?} under {known:?}");
        }
    });
    assert_eq!(number(|mc| prim(VectorRef, vec![constant(mc, &[1, 2]), q(1)])), Ok(2));
    assert_eq!(number(|mc| std_call("vector-length", vec![constant(mc, &[1, 2, 3])])), Ok(3));
    assert_eq!(number(|mc| prim(VectorRef, vec![constant(mc, &[1]), q(1)])), Err(Fault::OutOfRange));
    eval(|mc| prim(IsVector, vec![constant(mc, &[])]), |_, v| assert_eq!(v, Ok(Value::TRUE)));
}

fn ops<'gc>(mc: &Mutation<'gc>, core: Core<'gc>) -> Vec<Op> {
    all_ops(mc, Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &core).unwrap())
}

#[test]
fn intrinsics_on_the_task_get_register_forms_and_unused_ones_go() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let tail = ops(mc, lambda(&[0], None, std_call("mark-value", vec![var(0), q(0)])));
        assert!(tail.iter().any(|op| matches!(op, Op::TailCallMachine { args: 2, .. }) && runs(op, "mark-value")), "{tail:?}");
        let used = ops(mc, lambda(&[0], None, prim(Cons, vec![std_call("mark-value", vec![var(0), q(0)]), std_call("co/running", vec![])])));
        assert!(used.iter().any(|op| matches!(op, Op::Machine2 { .. }) && runs(op, "mark-value")), "{used:?}");
        assert!(used.iter().any(|op| matches!(op, Op::Machine0 { .. }) && runs(op, "co/running")), "{used:?}");
        let unused = ops(mc, lambda(&[0], None, let_(vec![(1, std_call("mark-value", vec![var(0), q(0)]))], q(1))));
        assert!(!unused.iter().any(|op| runs(op, "mark-value")), "{unused:?}");
        // Retain faulting `FrameMarks` and effectful `SetWinders` operations even when their results are
        // unused.
        let faulting = ops(mc, lambda(&[0], None, let_(vec![(1, std_call("frame-marks", vec![var(0), q(0), var(0)]))], q(1))));
        assert!(faulting.iter().any(|op| matches!(op, Op::CallMachine { args: 3, .. }) && runs(op, "frame-marks")), "{faulting:?}");
        let setting = ops(mc, lambda(&[0], None, let_(vec![(1, std_call("set-winders!", vec![var(0)]))], q(1))));
        assert!(setting.iter().any(|op| matches!(op, Op::Machine1 { .. }) && runs(op, "set-winders!")), "{setting:?}");
        // Do not fold `MarkValue` even with constant arguments: its result depends on the runtime task.
        let constant = ops(mc, lambda(&[], None, std_call("mark-value", vec![q(1), q(2)])));
        assert!(constant.iter().any(|op| matches!(op, Op::TailCallMachine { .. }) && runs(op, "mark-value")), "{constant:?}");
    });
    assert_eq!(error(|_| std_call("mark-value", vec![q(1)])), CompileError::Arity { prim: standard("mark-value"), expected: ragwort_bytecode_vm::ExpectedArity::Exactly(2), got: 1 });
}

/// Adds fixnums.
struct AddHost;

impl HostCall for AddHost {
    const DEF: HostDef = HostDef { name: "add", arity: ragwort_bytecode_vm::ExpectedArity::AtLeast(0), flags: HostFlags::empty() };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        sum(cx)
    }
}

/// Adds fixnums, and may be dropped when unused.
struct AddDiscardable;

impl HostCall for AddDiscardable {
    const DEF: HostDef = HostDef { name: "add-discardable", arity: ragwort_bytecode_vm::ExpectedArity::AtLeast(0), flags: HostFlags::DISCARD };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        sum(cx)
    }
}

fn sum<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
    let mut sum = 0;
    for position in 0..cx.len() {
        let value = ragwort_bytecode_vm::host::arg(cx, position)?;
        sum += cx.as_integer(value).ok_or(Fault::WrongType)?;
    }
    Ok(Reply::Value(cx.integer(sum)?))
}

/// Calls a procedure with a value.
#[host_call(crate = ragwort_bytecode_vm::host, name = "call-with")]
fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, argument: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::Call(procedure, cx.list(&[argument])?))
}

/// The host calls of the tests.
#[derive(HostLibrary)]
#[host_library(crate = ragwort_bytecode_vm::host)]
enum Calc {
    #[host(AddHost)]
    Add,
    AddDiscardable,
    CallWith,
}

/// The host libraries of the machines that run the tests.
static HOSTS: [ragwort_bytecode_vm::HostLib; 1] = [ragwort_bytecode_vm::HostLib::of::<Calc>()];

/// What the compiled code of the tests can call.
const CALLABLE: ragwort_common_front::Callable = ragwort_common_front::Callable::new(&[Calc::DEFS]);

/// Returns a builder of a module whose code runs on a machine with the host calls of [`Calc`].
fn calc_module<'gc>(backend: &dyn BackendCompile) -> ModuleBuilder<'_, 'gc> {
    let mut builder = ModuleBuilder::new(Value::FALSE, backend);
    builder.set_callable(CALLABLE);
    builder
}

/// Returns the host call named `name` of [`Calc`].
fn calc(name: &str) -> Prim {
    CALLABLE.find(name).expect("a host call of the tests")
}

/// Returns the intrinsic or machine operation named `name` as a primitive.
fn standard(name: &str) -> Prim {
    if let Some(intrinsic) = Intrinsic::find(name) {
        return Prim::Intrinsic(intrinsic);
    }
    for &op in MachineOp::ALL {
        if op.name() == name {
            return Prim::Machine(op);
        }
    }
    panic!("no operation named {name}")
}

/// Returns whether `op` runs the intrinsic or machine operation named `name`.
fn runs(op: &Op, name: &str) -> bool {
    match standard(name) {
        Prim::Intrinsic(intrinsic) => called(op) == Some(intrinsic),
        Prim::Machine(machine_op) => machine(op) == Some(machine_op),
        _ => false,
    }
}

/// Calls the standard operation named `name`.
fn std_call<'gc>(name: &str, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(standard(name), args, None)
}

/// Returns whether `op` runs a host call.
fn is_host_op(op: &Op) -> bool {
    matches!(op, Op::CallHost { .. } | Op::TailCallHost { .. } | Op::ApplyHost { .. } | Op::TailApplyHost { .. })
}

/// Creates the test module with three uninitialized variables.
fn hosting<'gc>(mc: &Mutation<'gc>) -> Gc<'gc, ragwort_bytecode_vm::objects::Module> {
    Modules(mc).make(Value::FALSE, &[fix(0), fix(1), fix(2)]).unwrap()
}

fn slot<'gc>(slot: u32) -> Core<'gc> {
    Core::Ref(Place::Slot { slot, checked: false })
}

fn checked<'gc>(slot: u32) -> Core<'gc> {
    Core::Ref(Place::Slot { slot, checked: true })
}

fn define<'gc>(slot: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Set(Place::Slot { slot, checked: false }, Box::new(value))
}

fn set_checked<'gc>(slot: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Set(Place::Slot { slot, checked: true }, Box::new(value))
}

#[test]
fn module_variables_are_slots() {
    assert_eq!(number(|_| seq(9, define(0, q(5)), add(slot(0), q(1)))), Ok(6));
    assert_eq!(number(|_| checked(1)), Err(Fault::Unbound));
    assert_eq!(number(|_| set_checked(1, q(1))), Err(Fault::Unbound));
    assert_eq!(number(|_| seq(9, define(1, q(1)), seq(8, set_checked(1, q(2)), checked(1)))), Ok(2));
    // Evaluate a module load at its original position, not later at its use.
    assert_eq!(number(|_| seq(9, define(0, q(5)), let_(vec![(1, slot(0))], seq(8, define(0, q(7)), var(1))))), Ok(5));
    assert_eq!(number(|_| seq(9, define(0, q(5)), let_(vec![(1, checked(0))], seq(8, define(0, q(7)), var(1))))), Ok(5));
    // Closures retain their defining module and can call themselves through its variables.
    fn countdown<'gc>() -> Core<'gc> {
        lambda(&[0], None, when(eq(var(0), q(0)), q(0), app(slot(2), vec![add(var(0), q(-1))])))
    }
    assert_eq!(number(|_| seq(9, define(2, countdown()), app(slot(2), vec![q(10)]))), Ok(0));
    // (define sum (lambda (n) (if (eq? n 0) 0 (+ n (sum (+ n -1)))))) (sum 100)
    fn sum<'gc>() -> Core<'gc> {
        let sum = lambda(&[1], None, when(eq(var(1), q(0)), q(0), add(var(1), app(slot(2), vec![add(var(1), q(-1))]))));
        seq(9, define(2, sum), app(slot(2), vec![q(100)]))
    }
    assert_eq!(number(|_| sum()), Ok(5050));
    assert_eq!(number(|_| seq(9, define(0, lambda(&[0], None, add(var(0), q(1)))), app(checked(0), vec![q(41)]))), Ok(42));
    assert_eq!(error(|_| slot(3)), CompileError::UnknownSlot(3));
    assert_eq!(error(|_| define(3, q(1))), CompileError::UnknownSlot(3));
    assert_eq!(error(|_| Core::Intrinsic(Prim::Slot(SlotOp::Store, 0), vec![], None)), CompileError::Arity { prim: Prim::Slot(SlotOp::Store, 0), expected: ragwort_bytecode_vm::ExpectedArity::Exactly(1), got: 0 });
    assert_eq!(error(|_| Core::ApplyIntrinsic(Prim::Slot(SlotOp::Load, 0), vec![q(1)], None)), CompileError::Arity { prim: Prim::Slot(SlotOp::Load, 0), expected: ragwort_bytecode_vm::ExpectedArity::Exactly(0), got: 1 });
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        assert_eq!(Compiler::DEFAULT.compile_core(mc, None, &slot(0)), Err(CompileError::UnknownSlot(0)));
        // Remove unused unchecked loads, but preserve checked loads because they may fault.
        fn unused<'gc>(mc: &Mutation<'gc>, load: Core<'gc>) -> Vec<Op> {
            ops(mc, lambda(&[0], None, seq(1, load, q(1))))
        }
        assert!(!unused(mc, slot(0)).iter().any(|op| matches!(op, Op::LoadSlot { .. })));
        assert!(unused(mc, checked(0)).iter().any(|op| matches!(op, Op::LoadSlotChecked { slot: 0, .. })));
        let tail = ops(mc, lambda(&[0], None, slot(1)));
        assert!(tail.windows(2).any(|w| matches!(w, [Op::LoadSlot { dst, slot: 1 }, Op::Return { src }] if dst == src)), "{tail:?}");
        let stored = ops(mc, lambda(&[0], None, define(2, var(0))));
        assert!(stored.iter().any(|op| matches!(op, Op::StoreSlot { slot: 2, .. })), "{stored:?}");
    });
}

#[test]
fn other_modules_variables_are_read_with_module_ref() {
    fn module_ref<'gc>(mc: &Mutation<'gc>, defined: bool, k: Core<'gc>) -> Core<'gc> {
        let other = Modules(mc).make(Value::FALSE, &[fix(0)]).unwrap();
        if defined {
            ragwort_bytecode_vm::objects::ModuleFields::items(other, mc).set(mc, 0, fix(9));
        }
        prim(ModuleRef, vec![Core::Quote(Value::object(mc, other)), k])
    }
    assert_eq!(number(|mc| module_ref(mc, true, q(0))), Ok(9));
    assert_eq!(number(|mc| module_ref(mc, false, q(0))), Err(Fault::Unbound));
    assert_eq!(number(|mc| module_ref(mc, true, q(1))), Err(Fault::OutOfRange));
    assert_eq!(number(|_| prim(ModuleRef, vec![q(0), q(0)])), Err(Fault::WrongType));
}

fn host<'gc>(name: &str, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(calc(name), args, None)
}

/// Compiles `core` in a module whose code can call [`Calc`].
fn hosted_thunk<'gc>(mc: &Mutation<'gc>, core: Core<'gc>) -> Value<'gc> {
    let mut builder = calc_module(&Compiler::DEFAULT);
    builder.start(mc).unwrap();
    builder.compile(mc, 0, Form::Expr(core)).unwrap()
}

/// Compiles and runs the expression from `build` on a machine with the host calls of [`Calc`], returning its fixnum result.
fn hosted(build: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Result<i64, Fault> {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let mut machine = Machine::start(mc, MIN_SEGMENT, hosted_thunk(mc, build(mc)), &[]).unwrap();
        machine.set_hosts(&HOSTS);
        loop {
            match machine.run(mc).unwrap() {
                Outcome::Paused => {}
                Outcome::Done(value) => return Ok(value.as_fixnum().unwrap()),
                Outcome::Raised(raised) => return Err(raised.downcast::<Condition>(mc).unwrap().failure(mc).unwrap().fault),
                Outcome::Yielded(_) => panic!("yielded"),
            }
        }
    })
}

fn hosted_ops<'gc>(mc: &Mutation<'gc>, core: Core<'gc>) -> Vec<Op> {
    all_ops(mc, hosted_thunk(mc, core))
}

#[test]
fn host_calls_are_called_in_the_loop() {
    assert_eq!(hosted(|_| add(q(1), host("add", vec![q(10), q(20)]))), Ok(31));
    assert_eq!(hosted(|_| host("call-with", vec![lambda(&[0], None, add(var(0), q(1))), q(10)])), Ok(11));
    // A host call can be applied to a list. Arguments that do not fit in a frame are passed as one.
    assert_eq!(hosted(|_| Core::ApplyIntrinsic(calc("add"), vec![q(1), prim(Cons, vec![q(2), Core::Quote(Value::NULL)])], None)), Ok(3));
    assert_eq!(hosted(|_| host("add", (1..=60).map(q).collect())), Ok(1830));
    // The length of an applied list is checked when the call runs.
    assert_eq!(hosted(|_| Core::ApplyIntrinsic(calc("call-with"), vec![q(1), Core::Quote(Value::NULL)], None)), Err(Fault::Arity));
    assert_eq!(hosted(|_| host("add", vec![q(1), Core::Quote(Value::TRUE)])), Err(Fault::WrongType));
    let expected = ragwort_bytecode_vm::ExpectedArity::Exactly(2);
    assert_eq!(error(|_| host("call-with", vec![q(1)])), CompileError::Arity { prim: calc("call-with"), expected, got: 1 });
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let called = hosted_ops(mc, add(q(1), host("add", vec![q(10), q(20)])));
        assert!(called.iter().any(|op| matches!(op, Op::CallHost { args: 2, host: 0, .. })), "{called:?}");
        let tail = hosted_ops(mc, lambda(&[0], None, host("call-with", vec![var(0), q(1)])));
        assert!(tail.iter().any(|op| matches!(op, Op::TailCallHost { args: 2, host: 2, .. })), "{tail:?}");
        let wide = hosted_ops(mc, lambda(&[0], None, host("add", (0..60).map(|_| var(0)).collect())));
        assert!(wide.iter().any(|op| matches!(op, Op::TailApplyHost { host: 0, .. })), "{wide:?}");
        // An unused call is removed only when its host call may be dropped.
        fn unused(mc: &Mutation<'_>, name: &str) -> Vec<Op> {
            hosted_ops(mc, lambda(&[0], None, let_(vec![(1, host(name, vec![var(0)]))], q(1))))
        }
        assert!(unused(mc, "add").iter().any(is_host_op));
        assert!(!unused(mc, "add-discardable").iter().any(is_host_op));
    });
}

/// The standard intrinsics run in the loop: inside an expression, applied to a list, and with more arguments than a frame holds.
#[test]
fn standard_intrinsics_are_called_in_the_loop() {
    assert_eq!(number(|_| add(q(1), std_call("vector-ref", vec![std_call("vector", vec![q(10), q(20)]), q(1)]))), Ok(21));
    // An intrinsic can be applied to a list. Arguments that do not fit in a frame are passed as one.
    fn applied<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let made = Core::ApplyIntrinsic(standard("vector"), vec![q(1), prim(Cons, vec![q(2), Core::Quote(Value::NULL)])], None);
        std_call("vector-ref", vec![made, q(1)])
    }
    assert_eq!(number(applied), Ok(2));
    assert_eq!(number(|_| std_call("vector-ref", vec![std_call("vector", (1..=60).map(q).collect()), q(59)])), Ok(60));
    let expected = Intrinsic::Cons.def().expected_arity();
    assert_eq!(error(|_| std_call("cons", vec![q(1)])), CompileError::Arity { prim: Prim::Intrinsic(Intrinsic::Cons), expected, got: 1 });
    // An applied intrinsic needs a list, and the list's length is checked when the call runs.
    assert_eq!(error(|_| Core::ApplyIntrinsic(Prim::Intrinsic(Intrinsic::Cons), vec![], None)), CompileError::Arity { prim: Prim::Intrinsic(Intrinsic::Cons), expected: ragwort_bytecode_vm::ExpectedArity::AtLeast(1), got: 0 });
    assert_eq!(number(|_| Core::ApplyIntrinsic(Prim::Intrinsic(Intrinsic::Cons), vec![q(1), Core::Quote(Value::NULL)], None)), Err(Fault::Arity));
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let wide = ops(mc, lambda(&[0], None, std_call("vector", (0..60).map(|_| var(0)).collect())));
        assert!(wide.iter().any(|op| matches!(op, Op::ApplyIntrinsic { .. }) && called(op) == Some(Intrinsic::MakeVectorOf)), "{wide:?}");
        let tail = ops(mc, lambda(&[0], None, std_call("cons", vec![var(0), q(1)])));
        assert!(tail.iter().any(|op| called(op) == Some(Intrinsic::Cons)), "{tail:?}");
        // An unused call is removed only when its operation may be dropped.
        fn unused(mc: &Mutation<'_>, name: &str) -> Vec<Op> {
            ops(mc, lambda(&[0], None, let_(vec![(1, std_call(name, vec![var(0)]))], q(1))))
        }
        assert!(unused(mc, "make-vector").iter().any(|op| called(op) == Some(Intrinsic::MakeVector)));
        assert!(!unused(mc, "box").iter().any(|op| called(op).is_some()));
    });
}

#[test]
fn argument_order_hazard_boxing_and_deep_calls() {
    fn ops_of(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Vec<Op> {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| all_ops(mc, Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &build(mc)).expect("compiled")))
    }

    // 1. Correctness of boxing:
    // A) Primitive / intrinsic call: earlier argument reads x, later argument assigns x -> boxed.
    fn earlier_read_later_set<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let_(vec![(0, q(1))], prim(Cons, vec![var(0), seq(1, set(0, q(2)), q(3))]))
    }
    eval(earlier_read_later_set, |mc, result| {
        let pair = Pair::of(result.expect("success")).expect("pair");
        assert_eq!((pair.head(mc), pair.tail(mc)), (fix(1), fix(3)));
    });
    assert!(has_box_op(&ops_of(earlier_read_later_set)));

    // Vice versa: earlier argument assigns x, later argument reads x -> NOT boxed.
    fn earlier_set_later_read<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let_(vec![(0, q(1))], prim(Cons, vec![seq(1, set(0, q(2)), q(3)), var(0)]))
    }
    eval(earlier_set_later_read, |mc, result| {
        let pair = Pair::of(result.expect("success")).expect("pair");
        assert_eq!((pair.head(mc), pair.tail(mc)), (fix(3), fix(2)));
    });
    assert!(!has_box_op(&ops_of(earlier_set_later_read)));

    // B) Function application (Node::App): earlier argument reads x, later argument assigns x -> boxed.
    fn app_earlier_read_later_set<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        lambda(&[1], None, let_(vec![(0, q(10))], app(var(1), vec![var(0), seq(4, set(0, q(20)), q(30))])))
    }
    assert_eq!(number(|mc| app(app_earlier_read_later_set(mc), vec![lambda(&[2, 3], None, add(var(2), var(3)))])), Ok(40));
    assert!(has_box_op(&ops_of(app_earlier_read_later_set)));

    // Vice versa: earlier argument assigns x, later argument reads x -> NOT boxed.
    fn app_earlier_set_later_read<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        lambda(&[1], None, let_(vec![(0, q(10))], app(var(1), vec![seq(4, set(0, q(20)), q(30)), var(0)])))
    }
    assert_eq!(number(|mc| app(app_earlier_set_later_read(mc), vec![lambda(&[2, 3], None, add(var(2), var(3)))])), Ok(50));
    assert!(!has_box_op(&ops_of(app_earlier_set_later_read)));

    // 2. Wide and deeply nested calls completing rapidly:
    // Depth 250 nested calls with 4 arguments at each level and set! at the base.
    fn deep_nested<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let mut inner = seq(1001, set(0, add(var(0), q(1))), var(0));
        for _ in 0..250 {
            inner = app(var(1), vec![q(1), q(2), q(3), inner]);
        }
        let f = lambda(&[2, 3, 4, 5], None, add(var(2), var(5)));
        let_(vec![(0, q(0)), (1, f)], inner)
    }
    let start = std::time::Instant::now();
    assert_eq!(number(deep_nested), Ok(251));
    assert!(start.elapsed() < std::time::Duration::from_secs(2), "deeply nested calls should complete rapidly");

    // Wide call with 100 arguments where argument 0 reads x and argument 99 assigns x -> boxed.
    fn wide_call<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let mut args = Vec::with_capacity(100);
        args.push(var(0));
        for _ in 1..99 {
            args.push(q(0));
        }
        args.push(seq(1002, set(0, q(42)), q(0)));
        lambda(&[2], None, let_(vec![(0, q(1))], app(var(2), args)))
    }
    let start = std::time::Instant::now();
    let ops = ops_of(wide_call);
    assert!(has_box_op(&ops));
    assert!(start.elapsed() < std::time::Duration::from_secs(2), "wide call should complete rapidly");

    // Wide call vice versa: argument 0 assigns x and argument 99 reads x -> NOT boxed.
    fn wide_vice_versa<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let mut args = Vec::with_capacity(100);
        args.push(seq(1002, set(0, q(42)), q(0)));
        for _ in 1..99 {
            args.push(q(0));
        }
        args.push(var(0));
        lambda(&[2], None, let_(vec![(0, q(1))], app(var(2), args)))
    }
    let start = std::time::Instant::now();
    let ops = ops_of(wide_vice_versa);
    assert!(!has_box_op(&ops));
    assert!(start.elapsed() < std::time::Duration::from_secs(2), "wide call vice versa should complete rapidly");
}

#[test]
fn argument_hazards_are_found_among_many_assigned_variables() {
    const VARS: u32 = 70;
    const LAST: u32 = VARS - 1;
    // Assigns every variable, then builds `(cons hazard sum)`, where `sum` reads them all.
    fn program<'gc>(hazard: Core<'gc>) -> Core<'gc> {
        let mut sum = var(0);
        for v in 1..VARS {
            sum = add(sum, var(v));
        }
        let mut body = prim(Cons, vec![hazard, sum]);
        for v in 0..LAST {
            body = seq(1000 + v, set(v, q(5)), body);
        }
        let_((0..VARS).map(|v| (v, q(1))).collect(), body)
    }
    fn read_then_set<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        program(prim(Cons, vec![var(LAST), seq(2000, set(LAST, q(2)), q(3))]))
    }
    fn set_then_read<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        program(prim(Cons, vec![seq(2000, set(LAST, q(2)), q(3)), var(LAST)]))
    }
    fn boxes(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> bool {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| has_box_op(&all_ops(mc, Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &build(mc)).expect("compiled"))))
    }
    let total = i64::from(LAST) * 5 + 2;
    eval(read_then_set, |mc, result| {
        let outer = Pair::of(result.expect("success")).expect("pair");
        let inner = Pair::of(outer.head(mc)).expect("pair");
        assert_eq!((inner.head(mc), inner.tail(mc), outer.tail(mc)), (fix(1), fix(3), fix(total)));
    });
    eval(set_then_read, |mc, result| {
        let outer = Pair::of(result.expect("success")).expect("pair");
        let inner = Pair::of(outer.head(mc)).expect("pair");
        assert_eq!((inner.head(mc), inner.tail(mc), outer.tail(mc)), (fix(3), fix(2), fix(total)));
    });
    assert!(boxes(read_then_set));
    assert!(!boxes(set_then_read));
}

fn loop_<'gc>(label: u32, body: Core<'gc>) -> Core<'gc> {
    Core::Loop(Var(label), Vec::new(), Box::new(body))
}

fn break_<'gc>(label: u32) -> Core<'gc> {
    Core::Break(Var(label), Box::new(Core::Quote(Value::VOID)), SyntaxSpan::default())
}

fn continue_<'gc>(label: u32) -> Core<'gc> {
    Core::Continue(Var(label), Vec::new(), SyntaxSpan::default())
}

fn less<'gc>(a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    prim(Intrinsic::Lt, vec![a, b])
}

fn void<'gc>() -> Core<'gc> {
    Core::Quote(Value::VOID)
}

/// Builds a block of statements: a `let` for each statement but the last, which binds the statement to a variable that nothing reads. The variables are numbered from `first`.
fn block<'gc>(first: u32, mut statements: Vec<Core<'gc>>) -> Core<'gc> {
    let mut built = statements.pop().expect("a block has a statement");
    while let Some(statement) = statements.pop() {
        built = seq(first + statements.len() as u32, statement, built);
    }
    built
}

/// Compiles the expression from `build`, checks that its code makes no closure and calls nothing, and returns its fixnum result.
fn looped(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> i64 {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &build(mc)).unwrap();
        let ops = all_ops(mc, thunk);
        let outside = ops.iter().filter(|op| matches!(op, Op::NewClosure { .. } | Op::Call { .. } | Op::TailCall { .. })).count();
        assert_eq!(outside, 0, "{ops:?}");
        assert!(ops.iter().any(jumps_back), "{ops:?}");
        let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        let Outcome::Done(value) = machine.run(mc).unwrap() else { panic!("the loop did not finish") };
        value.as_fixnum().unwrap()
    })
}

/// A loop runs its body until a break, in the frame of the procedure that contains it: its code makes no closure and has no call.
#[test]
fn loops_run_their_body_until_a_break() {
    // i = 0; sum = 0; while i < 5 do sum = sum + i; i = i + 1 end; sum
    fn counted<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = when(less(var(0), q(5)), block(20, vec![set(1, add(var(1), var(0))), set(0, add(var(0), q(1)))]), break_(10));
        let_(vec![(0, q(0)), (1, q(0))], seq(2, loop_(10, body), var(1)))
    }
    assert_eq!(looped(counted), 10);
    // A loop is an expression whose value is void, and can be anywhere a value is needed.
    eval(|_| prim(Cons, vec![loop_(10, break_(10)), q(1)]), |mc, result| assert_eq!(Pair::of(result.unwrap()).unwrap().head(mc), Value::VOID));
    // The same loop as the last statement of a procedure, with the test at the end: repeat sum = sum + i; i = i + 1 until i == 4.
    fn repeated<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = block(20, vec![set(1, add(var(1), var(0))), set(0, add(var(0), q(1))), when(eq(var(0), q(4)), break_(10), void())]);
        let_(vec![(0, q(0)), (1, q(100))], seq(2, loop_(10, body), var(1)))
    }
    assert_eq!(looped(repeated), 106);
}

/// A break or a continue can be a statement in the middle of a block. The statements after it run only if it is not reached.
#[test]
fn a_break_or_a_continue_can_be_in_the_middle_of_a_block() {
    // i = 0; sum = 0; loop: i = i + 1; if 8 < i then break; if i == 3 then continue; sum = sum + i
    fn skipping<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = block(
            20,
            vec![set(0, add(var(0), q(1))), when(less(q(8), var(0)), break_(10), void()), when(eq(var(0), q(3)), continue_(10), void()), set(1, add(var(1), var(0)))],
        );
        let_(vec![(0, q(0)), (1, q(0))], seq(2, loop_(10, body), var(1)))
    }
    assert_eq!(looped(skipping), 1 + 2 + 4 + 5 + 6 + 7 + 8);
    // A block inside a branch, with a variable of its own and a jump in the middle: the code after the branch runs for the other rounds.
    fn scoped<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let inner = let_(vec![(3, add(var(0), var(0)))], block(30, vec![set(1, add(var(1), var(3))), when(less(q(4), var(3)), break_(10), void()), set(1, add(var(1), q(1000)))]));
        let body = block(20, vec![set(0, add(var(0), q(1))), when(less(var(0), q(100)), inner, void()), set(1, add(var(1), q(10)))]);
        let_(vec![(0, q(0)), (1, q(0))], seq(2, loop_(10, body), var(1)))
    }
    // Rounds 1 and 2 add 2 + 1000 + 10 and 4 + 1000 + 10. Round 3 adds 6 and breaks.
    assert_eq!(looped(scoped), 2 + 1010 + 4 + 1010 + 6);
}

/// A break or a continue names its loop, so an inner loop can leave or restart an outer one.
#[test]
fn jumps_reach_outer_loops_by_label() {
    // count = 0; i = 0
    // outer: i = i + 1; if 4 < i then break outer; j = 0
    //   inner: j = j + 1; if 3 < j then break inner
    //          if i == 2 and j == 2 then continue outer; if i == 4 and j == 1 then break outer; count = count + 1
    //   count = count + 100
    fn nested<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let inner = block(
            40,
            vec![
                set(3, add(var(3), q(1))),
                when(less(q(3), var(3)), break_(11), void()),
                when(eq(var(0), q(2)), when(eq(var(3), q(2)), continue_(10), void()), void()),
                when(eq(var(0), q(4)), when(eq(var(3), q(1)), break_(10), void()), void()),
                set(1, add(var(1), q(1))),
            ],
        );
        let outer = block(20, vec![set(0, add(var(0), q(1))), when(less(q(4), var(0)), break_(10), void()), set(3, q(0)), loop_(11, inner), set(1, add(var(1), q(100)))]);
        let_(vec![(0, q(0)), (1, q(0)), (3, q(0))], seq(2, loop_(10, outer), var(1)))
    }
    // i = 1 and i = 3 count three and then 100. i = 2 counts one and restarts the outer loop. i = 4 leaves it.
    assert_eq!(looped(nested), 103 + 1 + 103);
}

/// A lambda in a loop body captures the variables of the round it is made in, and cannot jump to the loop.
#[test]
fn lambdas_in_a_loop_capture_and_cannot_jump() {
    // i = 0; made = '(); while i < 3 do local copy = i; made = (cons (lambda () copy) made); i = i + 1 end
    fn capturing<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        fn nth<'gc>(skip: usize) -> Core<'gc> {
            let mut list = var(1);
            for _ in 0..skip {
                list = prim(Intrinsic::Cdr, vec![list]);
            }
            app(prim(Car, vec![list]), vec![])
        }
        let round = let_(vec![(3, var(0))], block(20, vec![set(1, prim(Cons, vec![lambda(&[], None, var(3)), var(1)])), set(0, add(var(0), q(1)))]));
        let body = when(less(var(0), q(3)), round, break_(10));
        let sum = add(prim(Intrinsic::Mul, vec![nth(0), q(100)]), add(prim(Intrinsic::Mul, vec![nth(1), q(10)]), nth(2)));
        let_(vec![(0, q(0)), (1, Core::Quote(Value::NULL))], seq(2, loop_(10, body), sum))
    }
    assert_eq!(number(capturing), Ok(210));
    assert_eq!(error(|_| loop_(10, seq(1, app(lambda(&[], None, break_(10)), vec![]), break_(10)))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| loop_(10, seq(1, lambda(&[], None, loop_(11, continue_(10))), break_(10)))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
}

/// A break or a continue outside its loop, or in a part that is evaluated for its value, does not compile.
#[test]
fn misplaced_jumps_dont_compile() {
    assert_eq!(error(|_| break_(10)), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| seq(1, loop_(10, break_(10)), continue_(10))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| loop_(10, continue_(11))), CompileError::Jump { label: Var(11), start: 0, end: 0 });
    assert_eq!(error(|_| loop_(10, add(q(1), break_(10)))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| loop_(10, when(continue_(10), q(1), break_(10)))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| let_(vec![(0, q(0))], loop_(10, set(0, break_(10))))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| let_(vec![(0, q(0))], loop_(10, app(var(0), vec![break_(10)])))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    // A label is a variable of its own.
    assert_eq!(error(|_| loop_(10, loop_(10, break_(10)))), CompileError::Rebound(Var(10)));
    assert_eq!(error(|_| let_(vec![(10, q(0))], loop_(10, break_(10)))), CompileError::Rebound(Var(10)));
}

fn block_<'gc>(label: u32, body: Core<'gc>) -> Core<'gc> {
    Core::Block(Var(label), Box::new(body))
}

fn break_with<'gc>(label: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Break(Var(label), Box::new(value), SyntaxSpan::default())
}

fn call_cc<'gc>(procedure: Core<'gc>) -> Core<'gc> {
    Core::Intrinsic(Prim::Request(Request::CallCc), vec![procedure], None)
}

/// A block evaluates to the value of its body, or to the value of a break of the block. A break of a loop gives the loop its value.
#[test]
fn blocks_evaluate_to_the_value_of_a_break() {
    // `(block b (when (eq? x 1) (break b 7)) 8)` with `x` as variable 0.
    fn leave<'gc>(x: i64) -> Core<'gc> {
        let_(vec![(0, q(x))], block_(10, seq(1, when(eq(var(0), q(1)), break_with(10, q(7)), void()), q(8))))
    }
    assert_eq!(number(|_| leave(1)), Ok(7));
    assert_eq!(number(|_| leave(2)), Ok(8));
    assert_eq!(number(|_| add(q(100), leave(1))), Ok(107));
    assert_eq!(number(|_| add(q(100), leave(2))), Ok(108));
    assert_eq!(number(|_| loop_(10, break_with(10, q(5)))), Ok(5));
    // A break of a block from a loop inside it leaves both.
    assert_eq!(number(|_| block_(20, seq(1, loop_(10, break_with(20, q(3))), q(4)))), Ok(3));
    // The value of a break is in tail position, and can itself break.
    assert_eq!(number(|_| block_(20, seq(1, block_(10, break_with(10, when(eq(q(1), q(1)), break_with(20, q(6)), q(2)))), q(4)))), Ok(6));
    // A continue cannot name a block, and a loop or block used as a value hides the loops around it.
    assert_eq!(error(|_| loop_(11, block_(10, continue_(10)))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| loop_(10, add(q(100), loop_(11, break_(10))))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
    assert_eq!(error(|_| block_(10, add(q(100), block_(11, break_with(10, q(1)))))), CompileError::Jump { label: Var(10), start: 0, end: 0 });
}

/// A `call/cc` whose continuation is only called where a break could be becomes a block. Other uses keep the `call/cc`.
#[test]
fn escape_only_call_cc_becomes_a_block() {
    fn check(name: &str, build: impl for<'gc> Fn(&Mutation<'gc>) -> Core<'gc>, expect: i64, becomes_a_block: bool) {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| {
            let thunk = Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &build(mc)).unwrap();
            let ops = all_ops(mc, thunk);
            let requests = ops.iter().any(|op| matches!(op, Op::CallRequest { request: Request::CallCc, .. } | Op::TailCallRequest { request: Request::CallCc, .. }));
            assert_eq!(requests, !becomes_a_block, "{name}: {ops:?}");
        });
        assert_eq!(number(build), Ok(expect), "{name}");
    }
    // `(call/cc (lambda (k) (when (< x 0) (k x)) 9))` with `x` as variable 0.
    fn early<'gc>(x: i64) -> Core<'gc> {
        let_(vec![(0, q(x))], call_cc(lambda(&[5], None, seq(1, when(less(var(0), q(0)), app(var(5), vec![var(0)]), void()), q(9)))))
    }
    check("escapes", |_| early(-3), -3, true);
    check("falls through", |_| early(3), 9, true);
    check("as a value", |_| add(q(100), early(-3)), 97, true);
    // `(call/cc (lambda (k) (let loop ((i 0)) (when (< i 5) (when (eq? i 3) (k i)) (loop (+ i 1)))) -1))`: the named `let` is carried,
    // so its lambda is code of the frame.
    fn named_let<'gc>(limit: i64) -> Core<'gc> {
        let round = seq(2, when(eq(var(0), q(3)), app(var(5), vec![var(0)]), void()), app(var(9), vec![add(var(0), q(1))]));
        let named = app(letrec(vec![(9, lambda(&[0], None, when(less(var(0), q(limit)), round, void())))], var(9)), vec![q(0)]);
        call_cc(lambda(&[5], None, seq(1, named, q(-1))))
    }
    check("named let", |_| named_let(5), 3, true);
    check("named let that ends", |_| named_let(2), -1, true);
    check("loop in tail position", |_| call_cc(lambda(&[5], None, app(letrec(vec![(9, lambda(&[0], None, when(eq(var(0), q(4)), app(var(5), vec![q(40)]), app(var(9), vec![add(var(0), q(1))]))))], var(9)), vec![q(0)]))), 40, true);
    // `(let ((n start)) (call/cc (lambda (k) (loop L (let ((x (guard e (if (eq? n 3) (break L 33) n) 0))) (when (< 5 x) (k x))
    // (set! n (+ n 1)))))))`. The code after the guard is a join, and the call of `k` passes its value to that join.
    fn guarded<'gc>(start: i64) -> Core<'gc> {
        let body = guard(2, when(eq(var(0), q(3)), break_with(10, q(33)), var(0)), q(0));
        let rest = seq(3, when(less(q(5), var(1)), app(var(5), vec![var(1)]), void()), set(0, add(var(0), q(1))));
        let_(vec![(0, q(start))], call_cc(lambda(&[5], None, loop_(10, let_(vec![(1, body)], rest)))))
    }
    check("join after a guard, break", |_| guarded(3), 33, true);
    check("join after a guard, escape", |_| guarded(4), 6, true);
    // `(let ((x start)) (call/cc (lambda (o) (call/cc (lambda (i) (let ((y (if (eq? x 0) (o 7) x))) (if (< y 0) (i 0) (+ y 1))))))))`:
    // a call of the outer continuation inside the inner block leaves both.
    fn nested<'gc>(start: i64) -> Core<'gc> {
        let inner = let_(vec![(1, when(eq(var(0), q(0)), app(var(5), vec![q(7)]), var(0)))], when(less(var(1), q(0)), app(var(6), vec![q(0)]), add(var(1), q(1))));
        let_(vec![(0, q(start))], call_cc(lambda(&[5], None, call_cc(lambda(&[6], None, inner)))))
    }
    check("nested, outer", |_| nested(0), 7, true);
    check("nested, inner", |_| nested(-1), 0, true);
    check("nested, through", |_| nested(5), 6, true);
    // The continuation in an argument, in a lambda, or in a loop whose procedure is also used as a value keeps the `call/cc`. The lambda
    // is in an assigned variable, so cp0 cannot integrate it.
    check("argument", |_| call_cc(lambda(&[5], None, add(q(1), app(var(5), vec![q(2)])))), 2, false);
    check("lambda", |_| call_cc(lambda(&[5], None, let_(vec![(6, lambda(&[7], None, app(var(5), vec![q(4)])))], seq(1, set(6, var(6)), app(var(6), vec![q(0)]))))), 4, false);
    // A lambda that cp0 integrates leaves the call of the continuation in an exit position.
    check("integrated lambda", |_| call_cc(lambda(&[5], None, app(lambda(&[6], None, app(var(5), vec![q(4)])), vec![q(0)]))), 4, true);
    check("used loop", |_| call_cc(lambda(&[5], None, letrec(vec![(9, lambda(&[0], None, app(var(5), vec![var(0)])))], let_(vec![(6, var(9))], seq(2, set(6, var(6)), app(var(6), vec![q(6)])))))), 6, false);
}

/// A loop body of thousands of statements, each of which can leave the loop, compiles without deep recursion.
#[test]
fn long_loop_bodies_compile() {
    const STATEMENTS: u32 = 3000;
    // i = 0; loop: i = i + 1; if i == 5000 then break; ... 3000 statements of `if i == k then continue` ...; break
    fn long<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let mut statements = vec![set(0, add(var(0), q(1)))];
        for number in 0..STATEMENTS {
            statements.push(when(eq(var(0), q(i64::from(number) + 1)), continue_(10), void()));
        }
        statements.push(break_(10));
        let_(vec![(0, q(0))], seq(2, loop_(10, block(100, statements)), var(0)))
    }
    // Each of the first 3000 rounds continues at its own statement. Round 3001 reaches the break.
    assert_eq!(number(long), Ok(i64::from(STATEMENTS) + 1));
}


fn guard<'gc>(v: u32, body: Core<'gc>, handler: Core<'gc>) -> Core<'gc> {
    Core::Guard(Box::new(ragwort_common_front::Guard { var: Var(v), body, handler, traced: true }))
}

fn raise<'gc>(value: Core<'gc>) -> Core<'gc> {
    Core::Intrinsic(Prim::Request(Request::Raise), vec![value], None)
}

/// `(letrec ((deep (lambda (n) (if (eq? n 0) (raise 7) (+ 1 (deep (+ n -1))))))) body)`, with `deep` as variable 20.
fn deep_raise<'gc>(body: Core<'gc>) -> Core<'gc> {
    let deep = lambda(&[21], None, when(eq(var(21), q(0)), raise(q(7)), add(q(1), app(var(20), vec![add(var(21), q(-1))]))));
    letrec(vec![(20, deep)], body)
}

#[test]
fn guards_catch_raises_and_faults() {
    // A fault in the guarding frame itself: `(+ 1 (guard (e) (car 5) 7))`.
    assert_eq!(number(|_| add(q(1), guard(0, prim(Car, vec![q(5)]), q(7)))), Ok(8));
    // The handler gets the condition: `(guard (e) (car 5) e)`.
    eval(|_| guard(0, prim(Car, vec![q(5)]), var(0)), |mc, result| {
        let condition = result.expect("caught").downcast::<Condition>(mc).expect("a condition");
        assert_eq!(condition.failure(mc).expect("a failure").fault, Fault::WrongType);
    });
    // A raise in a callee: `(letrec ((f (lambda (x) (+ 1 (raise x))))) (+ 1 (guard (e) (f 5) (+ e 10))))`.
    assert_eq!(number(|_| letrec(vec![(1, lambda(&[2], None, add(q(1), raise(var(2)))))], add(q(1), guard(0, app(var(1), vec![q(5)]), add(var(0), q(10)))))), Ok(16));
    // A raise 20 frames deep: `(guard (e) (deep 20) (+ e 100))`.
    assert_eq!(number(|_| deep_raise(guard(0, app(var(20), vec![q(20)]), add(var(0), q(100))))), Ok(107));
    // A raise in a handler goes to the guard around it: `(guard (e) (+ 1 (guard (f) (raise 5) (raise (+ f 1)))) (+ e 1000))`.
    assert_eq!(number(|_| guard(0, add(q(1), guard(1, raise(q(5)), raise(add(var(1), q(1))))), add(var(0), q(1000)))), Ok(1006));
    // A body that returns: `(+ 1 (guard (e) (deep 0) e))` would raise, so `(+ 1 (guard (e) (+ 2 3) e))`, with the body made of a call.
    assert_eq!(number(|_| letrec(vec![(1, lambda(&[2], None, add(var(2), q(3))))], add(q(1), guard(0, app(var(1), vec![q(2)]), var(0))))), Ok(6));
    // A variable assigned in the body has its new value in the handler and after the guard:
    // `(let ((x 1)) (+ (guard (e) (begin (set! x 2) (car 5)) x) (* 10 x)))`.
    fn assigned<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = seq(2, set(0, q(2)), prim(Car, vec![q(5)]));
        let_(vec![(0, q(1))], add(guard(1, body, var(0)), prim(Intrinsic::Mul, vec![q(10), var(0)])))
    }
    assert_eq!(number(assigned), Ok(22));
}

#[test]
fn guard_handlers_read_values_that_spilled() {
    // `(let ((v0 (same 0 1)) ... (v299 (same 299 1))) (guard (e) (deep 3) (+ e v0 ... v299)))`, where
    // `(same n k)` is `(if (eq? k 0) n (same n (+ k -1)))`. The values that the handler reads stay live across the body, and so does the
    // `dynamic-wind` state that the guard saved. More of them are live than the frame has registers for.
    fn spilled<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let count = 300u32;
        let mut sum = var(0);
        for index in 0..count {
            sum = add(sum, var(100 + index));
        }
        let binds = (0..count).map(|index| (100 + index, app(var(22), vec![q(i64::from(index)), q(1)]))).collect();
        let same = lambda(&[23, 24], None, when(eq(var(24), q(0)), var(23), app(var(22), vec![var(23), add(var(24), q(-1))])));
        deep_raise(letrec(vec![(22, same)], let_(binds, guard(0, app(var(20), vec![q(3)]), sum))))
    }
    assert_eq!(number(spilled), Ok(7 + 299 * 300 / 2));
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let thunk = Compiler::DEFAULT.compile_core(mc, None, &spilled(mc)).unwrap();
        let code = thunk.downcast::<Closure>(mc).unwrap().code(mc).unwrap();
        let ranges = code.guards(mc).unwrap().ranges(mc).unwrap();
        assert!(matches!(ranges[0].winders, Some(ragwort_bytecode_vm::Capture::Spill { .. })), "{ranges:?}");
        // The guard saves the `dynamic-wind` state with an instruction of its own.
        assert!(all_ops(mc, thunk).iter().any(|op| matches!(op, Op::LoadWinders { .. })));
    });
}

/// Counts the calls and the closures made in the ops of `thunk`.
fn calls_and_closures(ops: &[Op]) -> (usize, usize) {
    let calls = ops.iter().filter(|op| matches!(op, Op::Call { .. } | Op::TailCall { .. })).count();
    let closures = ops.iter().filter(|op| matches!(op, Op::NewClosure { .. })).count();
    (calls, closures)
}

/// `(letrec ([count (case-lambda [(n) (count n 0)] [(n acc) (if (eq? n 0) acc (count (+ n -1) (+ acc 2)))])]) body)`.
fn counting<'gc>(body: Core<'gc>) -> Core<'gc> {
    let start = clause(&[1], None, app(var(0), vec![var(1), q(0)]));
    let step = clause(&[2, 3], None, when(eq(var(2), q(0)), var(3), app(var(0), vec![add(var(2), q(-1)), add(var(3), q(2))])));
    letrec(vec![(0, case(vec![start, step]))], body)
}

#[test]
fn a_local_case_procedure_called_with_known_counts_becomes_a_procedure_for_each_clause() {
    // Each clause is a procedure of its own. The second one calls itself in tail position, so it is a loop.
    let arena = Arena::new(1 << 24, 0);
    let ops = arena.mutate(|mc| all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &counting(app(var(0), vec![q(5)]))).unwrap()));
    assert_eq!(calls_and_closures(&ops), (0, 0), "{ops:?}");
    assert_eq!(number(|_| counting(app(var(0), vec![q(5)]))), Ok(10));
    // A clause that no call runs is dropped, and calls with different counts can run the same rest clause.
    eval(
        |_| {
            let pick = case(vec![clause(&[], None, q(1)), clause(&[4], Some(5), var(5)), clause(&[6, 7], None, q(2))]);
            let both = prim(Cons, vec![prim(Car, vec![app(var(8), vec![q(1), q(2)])]), app(var(8), vec![q(1), q(2), q(3)])]);
            let_(vec![(8, pick)], both)
        },
        |mc, result| assert_eq!(items(mc, result.unwrap()), [2, 2, 3]),
    );
}

#[test]
fn a_local_case_procedure_stays_whole_unless_every_reference_is_a_call_some_clause_takes() {
    // The procedure is also a value: the pair holds it, and the call of its `car` goes through the VM.
    assert_eq!(number(|_| counting(let_(vec![(9, prim(Cons, vec![var(0), q(0)]))], app(prim(Car, vec![var(9)]), vec![q(4)])))), Ok(8));
    // An assigned procedure stays whole too.
    assert_eq!(number(|_| counting(seq(9, set(0, var(0)), app(var(0), vec![q(3)])))), Ok(6));
    // No clause takes three arguments. The call compiles, and fails when it runs.
    assert_eq!(number(|_| counting(when(eq(q(1), q(2)), app(var(0), vec![q(1), q(2), q(3)]), app(var(0), vec![q(2)])))), Ok(4));
    assert_eq!(number(|_| counting(app(var(0), vec![q(1), q(2), q(3)]))), Err(Fault::Arity));
}

#[test]
fn a_small_clause_of_an_escaping_case_procedure_is_inlined_even_if_another_clause_is_big() {
    // `(let ([f (case-lambda [(a) (+ a 1)] [(a b) (+ b (+ b ... a))])]) (car (cons (f 5) f)))`: `f` is a value too, so it stays whole.
    fn build<'gc>() -> Core<'gc> {
        let big = (0..20).fold(var(2), |sum, _| add(var(3), sum));
        let f = case(vec![clause(&[1], None, add(var(1), q(1))), clause(&[2, 3], None, big)]);
        let_(vec![(0, f)], prim(Car, vec![prim(Cons, vec![app(var(0), vec![q(5)]), var(0)])]))
    }
    let arena = Arena::new(1 << 24, 0);
    let ops = arena.mutate(|mc| all_ops(mc, Compiler::DEFAULT.compile_core(mc, None, &build()).unwrap()));
    assert_eq!(calls_and_closures(&ops).0, 0, "{ops:?}");
    assert_eq!(number(|_| build()), Ok(6));
}

#[path = "rules.rs"]
mod rules;

/// A local struct made from a read of another local struct's mutable field keeps the value read, after both are replaced by
/// their fields and the field is set. cp0 binds the read to a variable first, so the case is run without it too.
#[test]
fn a_struct_made_from_a_field_that_is_set_later_keeps_the_value_read() {
    let without_cp0 = Compiler { options: CompilerOptions { passes: Passes::all() - Passes::CP0, ..CompilerOptions::DEFAULT }, ..Compiler::DEFAULT };
    for compiler in [Compiler::DEFAULT, without_cp0] {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| {
            let pairs = Pairs::new(mc);
            let cell_fields = pairs.list(&[symbol(mc, "v")]).unwrap();
            let cell_flags = pairs.list(&[fix(i64::from(FieldFlags::MUTABLE.bits()))]).unwrap();
            let cell = Structs(mc).make_type(symbol(mc, "cell"), Value::FALSE, cell_fields, cell_flags, fix(0), Value::FALSE).unwrap();
            let duo_fields = pairs.list(&[symbol(mc, "first"), symbol(mc, "second")]).unwrap();
            let duo_flags = pairs.list(&[fix(0), fix(0)]).unwrap();
            let duo = Structs(mc).make_type(symbol(mc, "duo"), Value::FALSE, duo_fields, duo_flags, fix(0), Value::FALSE).unwrap();
            let cell = Core::Quote(Value::object(mc, cell));
            let duo = Core::Quote(Value::object(mc, duo));
            // (let ([a (cell 1)]) (let ([b (duo a.v 2)]) (set! a.v 99) b.first))
            let read = prim(Intrinsic::StructField, vec![var(0), q(0)]);
            let body = seq(2, prim(Intrinsic::StructSet, vec![var(0), cell.clone(), q(0), q(99)]), prim(Intrinsic::StructField, vec![var(1), q(0)]));
            let inner = let_(vec![(1, prim(Intrinsic::MakeStruct, vec![duo, read, q(2)]))], body);
            let code = let_(vec![(0, prim(Intrinsic::MakeStruct, vec![cell, q(1)]))], inner);
            let thunk = compiler.compile_core(mc, Some(hosting(mc)), &code).unwrap();
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
            assert!(matches!(machine.run(mc), Ok(Outcome::Done(value)) if value == fix(1)));
        });
    }
}

/// A `Fix` group of as many case procedures as the emitter can make together still compiles when splitting their clauses would
/// make the group too large.
#[test]
fn split_clauses_keep_a_fix_group_small_enough_to_make() {
    const COUNT: u32 = ragwort_common_compiler::MAX_FIX_GROUP as u32;
    let made = number(|_| {
        let mut binds = Vec::new();
        for index in 0..COUNT {
            let next = var(10 + (index + 1) % COUNT);
            let (one, count, sum) = (100 + 3 * index, 101 + 3 * index, 102 + 3 * index);
            let first = clause(&[one], None, add(q(1), app(next.clone(), vec![var(one), q(0)])));
            let fewer = prim(Intrinsic::Sub, vec![var(count), q(1)]);
            let second = clause(&[count, sum], None, when(eq(var(count), q(0)), var(sum), add(q(1), app(next, vec![fewer, var(sum)]))));
            binds.push((10 + index, case(vec![first, second])));
        }
        letrec(binds, app(var(10), vec![q(3)]))
    });
    assert_eq!(made, Ok(4));
}

/// A local box whose every use is `unbox` or `set-box!` becomes a variable, also when a loop reads and writes it. A box that
/// escapes stays.
#[test]
fn a_local_box_becomes_a_variable() {
    fn ops_of(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Vec<Op> {
        let arena = Arena::new(1 << 24, 0);
        arena.mutate(|mc| all_ops(mc, Compiler::DEFAULT.compile_core(mc, Some(hosting(mc)), &build(mc)).unwrap()))
    }
    // (let ([b (box 0)]) (letrec ([loop (lambda (i) (if (eq? i 0) (unbox b) (begin (set-box! b (+ (unbox b) 2)) (loop (- i 1)))))]) (loop 5)))
    fn counted<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let more = prim(SetBox, vec![var(0), add(prim(Unbox, vec![var(0)]), q(2))]);
        let next = app(var(1), vec![prim(Intrinsic::Sub, vec![var(2), q(1)])]);
        let body = when(eq(var(2), q(0)), prim(Unbox, vec![var(0)]), seq(3, more, next));
        let_(vec![(0, prim(MakeBox, vec![q(0)]))], letrec(vec![(1, lambda(&[2], None, body))], app(var(1), vec![q(5)])))
    }
    assert_eq!(number(counted), Ok(10));
    let ops = ops_of(counted);
    assert!(!has_box_op(&ops), "{ops:?}");
    // (let ([b (box 1)]) (set-box! b 2) b)
    let escaping = ops_of(|_| let_(vec![(0, prim(MakeBox, vec![q(1)]))], seq(1, prim(SetBox, vec![var(0), q(2)]), var(0))));
    assert!(has_box_op(&escaping), "{escaping:?}");
}
