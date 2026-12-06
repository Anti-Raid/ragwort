//! Each form runs through the quick compiler and the full compiler. The two must agree, and the tests check the answer.

use std::sync::atomic::{AtomicU32, Ordering};

use ragwort_front::{CaseLambda, Core, Guard, Lambda, Place, Prim, Var};
use ragwort_types::gc::{Arena, Gc, Mutation, Value};
use ragwort_types::syntax::SyntaxSpan;
use ragwort_vm::objects::{Bytecode, BytecodeFields, Closure, ClosureFields, Condition, ConditionFields};
use ragwort_vm::{Fault, CoreIntrinsic, MIN_SEGMENT, Machine, Op, Outcome, Request};

use super::*;

fn fix<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).unwrap()
}

fn q<'gc>(number: i64) -> Core<'gc> {
    Core::Quote(fix(number))
}

fn void<'gc>() -> Core<'gc> {
    Core::Quote(Value::VOID)
}

fn var<'gc>(number: u32) -> Core<'gc> {
    Core::Ref(Place::Local(Var(number)))
}

fn set<'gc>(number: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Set(Place::Local(Var(number)), Box::new(value))
}

fn prim<'gc>(intrinsic: CoreIntrinsic, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(Prim::Core(intrinsic), args, None)
}

fn request<'gc>(request: Request, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(Prim::Request(request), args, None)
}

fn add<'gc>(a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    prim(CoreIntrinsic::Add, vec![a, b])
}

fn eq<'gc>(a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    prim(CoreIntrinsic::Eq, vec![a, b])
}

fn less<'gc>(a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    prim(CoreIntrinsic::Lt, vec![a, b])
}

fn when<'gc>(test: Core<'gc>, then: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
    Core::If(Box::new(test), Box::new(then), Box::new(other))
}

fn let_<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    Core::Let(binds.into_iter().map(|(number, init)| (Var(number), init)).collect(), Box::new(body))
}

fn letrec<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    Core::Letrec(binds.into_iter().map(|(number, init)| (Var(number), init)).collect(), Box::new(body))
}

/// Evaluates `first` for its effect, binding it to variable `unused`, then `then`.
fn seq<'gc>(unused: u32, first: Core<'gc>, then: Core<'gc>) -> Core<'gc> {
    let_(vec![(unused, first)], then)
}

/// Returns a lambda ID that no other lambda of the tests has.
fn fresh_lambda() -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

fn lambda<'gc>(params: &[u32], rest: Option<u32>, body: Core<'gc>) -> Core<'gc> {
    Core::Lambda(clause(params, rest, body))
}

/// The lambda of a clause of a `case-lambda`.
fn clause<'gc>(params: &[u32], rest: Option<u32>, body: Core<'gc>) -> Lambda<'gc> {
    let id = fresh_lambda();
    Lambda { id, optional: 0, params: params.iter().map(|&number| Var(number)).collect(), rest: rest.map(Var), body: Box::new(body), name: None, at: None }
}

/// A `case-lambda` of `clauses`.
fn case<'gc>(clauses: Vec<Lambda<'gc>>) -> Core<'gc> {
    Core::CaseLambda(CaseLambda { id: fresh_lambda(), clauses, name: None, at: None })
}

fn app<'gc>(callee: Core<'gc>, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::App(Box::new(callee), args, None)
}

fn loop_<'gc>(label: u32, body: Core<'gc>) -> Core<'gc> {
    Core::Loop(Var(label), Box::new(body))
}

fn block_<'gc>(label: u32, body: Core<'gc>) -> Core<'gc> {
    Core::Block(Var(label), Box::new(body))
}

fn break_with<'gc>(label: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Break(Var(label), Box::new(value), SyntaxSpan::default())
}

fn continue_<'gc>(label: u32) -> Core<'gc> {
    Core::Continue(Var(label), SyntaxSpan::default())
}

fn guard<'gc>(number: u32, body: Core<'gc>, handler: Core<'gc>) -> Core<'gc> {
    Core::Guard(Box::new(Guard { var: Var(number), body, handler, traced: true }))
}

fn raise<'gc>(value: Core<'gc>) -> Core<'gc> {
    request(Request::Raise, vec![value])
}

fn slot<'gc>(slot: u32) -> Core<'gc> {
    Core::Ref(Place::Slot { slot, checked: false })
}

fn define<'gc>(slot: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Set(Place::Slot { slot, checked: false }, Box::new(value))
}

/// The group of the tests, with one operation: `add` adds fixnums.
struct Calc;

impl ragwort_vm::Group for Calc {
    const TABLE: &'static ragwort_vm::IntrinsicTable = &ragwort_vm::IntrinsicTable { name: "calc", ops: &[ragwort_vm::IntrinsicOp::value("add", -1, ragwort_vm::Traits::empty())] };

    fn call<'gc>(_: u16, _: &mut ragwort_vm::HostContext<'_, 'gc>, args: impl ragwort_vm::Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let mut sum = 0;
        for value in args.from(0) {
            sum += value.as_fixnum().ok_or(Fault::WrongType)?;
        }
        Ok(fix(sum))
    }
}

/// The groups of the machines that the tests run.
type Calc0 = ragwort_vm::intrinsics!(Calc);

/// Returns a call of `add` of `calc` with `args`.
fn calc_add<'gc>(args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(Prim::Intrinsic(ragwort_vm::Groups::of::<Calc0>().op(0, 0).unwrap()), args, None)
}

/// A module with three variables, named 0, 1 and 2.
fn hosting<'gc>(mc: &Mutation<'gc>) -> Gc<'gc, ragwort_vm::objects::Module> {
    ragwort_vm::module::new(mc, Value::FALSE, &[fix(0), fix(1), fix(2)]).unwrap()
}

/// What a form gave: a fixnum, a fault, or some other value.
#[derive(Debug, PartialEq, Eq)]
enum Got {
    Number(i64),
    Fault(Fault),
    /// A raise of a fixnum.
    Raised(i64),
    Other,
}

fn run_with(backend: &'static dyn ragwort_front::Backend, build: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Got {
    let mut arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let thunk = ragwort_front::compile(mc, Some(hosting(mc)), &build(mc), backend).unwrap();
        let mut machine = Machine::start(mc, ragwort_vm::Groups::of::<Calc0>(), MIN_SEGMENT, thunk, &[]).unwrap();
        loop {
            match machine.run(mc).unwrap() {
                Outcome::Paused => {}
                Outcome::Yielded(_) | Outcome::Deferred(_) => panic!("yielded"),
                Outcome::Done(value) => break value.as_fixnum().map_or(Got::Other, Got::Number),
                Outcome::Raised(raised) => {
                    break match raised.downcast::<Condition>(mc) {
                        Some(condition) => Got::Fault(condition.failure(mc).unwrap().fault),
                        None => raised.as_fixnum().map_or(Got::Other, Got::Raised),
                    };
                }
            }
        }
    })
}

/// Runs the form with both back ends, checks that they agree, and returns what the quick compiler's code gave.
fn both(build: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Got {
    let quick = run_with(&Quick, build);
    let full = run_with(&ragwort_compiler::Compiler, build);
    assert_eq!(quick, full, "the back ends disagree");
    quick
}

fn number(build: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> i64 {
    match both(build) {
        Got::Number(number) => number,
        other => panic!("{other:?}"),
    }
}

/// Returns the instructions of the quick compiler's code for the form, and of every function in its constants.
fn quick_ops(build: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Vec<Op> {
    let mut arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let thunk = compile(mc, Some(hosting(mc)), &build(mc)).unwrap();
        let code = thunk.downcast::<Closure>(mc).unwrap().code(mc).unwrap();
        let mut ops = code.ops(mc).unwrap().to_vec();
        let constants = ragwort_types::vector::AnyVector::of(code.constants(mc)).unwrap();
        for index in 0..constants.len(mc) {
            let constant = constants.get(mc, index).unwrap();
            let inner = constant.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).or_else(|| constant.downcast::<Bytecode>(mc));
            if let Some(inner) = inner {
                ops.extend(inner.ops(mc).unwrap().iter().copied());
            }
        }
        ops
    })
}

#[test]
fn quotes_branches_and_intrinsics() {
    assert_eq!(number(|_| when(eq(q(1), q(1)), add(q(2), q(3)), q(0))), 5);
    assert_eq!(number(|_| when(eq(q(1), q(2)), q(0), prim(CoreIntrinsic::Car, vec![prim(CoreIntrinsic::Cons, vec![q(4), q(5)])]))), 4);
    assert_eq!(both(|_| prim(CoreIntrinsic::Car, vec![q(5)])), run_with(&ragwort_compiler::Compiler, |_| prim(CoreIntrinsic::Car, vec![q(5)])));
}

#[test]
fn assigned_variables_are_shared_boxes() {
    // `(let ((x 1)) (let ((f (lambda () (set! x (+ x 1)) x))) (f) (f)))`
    assert_eq!(number(|_| let_(vec![(0, q(1))], let_(vec![(1, lambda(&[], None, seq(2, set(0, add(var(0), q(1))), var(0))))], seq(3, app(var(1), vec![]), app(var(1), vec![]))))), 3);
}

#[test]
fn recursion_and_tail_calls() {
    // `(letrec ((fact (lambda (n) (if (eq? n 0) 1 (* n (fact (+ n -1))))))) (fact 10))`
    fn fact<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = when(eq(var(1), q(0)), q(1), prim(CoreIntrinsic::Mul, vec![var(1), app(var(0), vec![add(var(1), q(-1))])]));
        letrec(vec![(0, lambda(&[1], None, body))], app(var(0), vec![q(10)]))
    }
    assert_eq!(number(fact), 3_628_800);
    // `f` is passed as a value, so it is a closure. Its tail calls keep the stack flat.
    fn count<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = when(eq(var(1), q(0)), q(7), app(var(0), vec![add(var(1), q(-1)), var(2)]));
        letrec(vec![(0, lambda(&[1, 2], None, body))], app(var(0), vec![q(1_000_000), var(0)]))
    }
    assert_eq!(number(count), 7);
    // Mutual recursion: `even?` and `odd?`.
    fn even<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let even = lambda(&[2], None, when(eq(var(2), q(0)), q(1), app(var(1), vec![add(var(2), q(-1))])));
        let odd = lambda(&[3], None, when(eq(var(3), q(0)), q(0), app(var(0), vec![add(var(3), q(-1))])));
        letrec(vec![(0, even), (1, odd)], app(var(10), vec![var(0), var(1)]))
    }
    fn even_called<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
        let_(vec![(10, lambda(&[11, 12], None, app(var(11), vec![q(1001)])))], even(mc))
    }
    assert_eq!(number(even_called), 0);
}

#[test]
fn letrec_of_values_starts_void() {
    // `(letrec ((a 1) (f (lambda () a))) (f))`
    assert_eq!(number(|_| letrec(vec![(0, q(1)), (1, lambda(&[], None, var(0)))], app(var(1), vec![]))), 1);
    // `(letrec ((a (f)) (f (lambda () 5))) a)`: `f` is still void when `a` is computed.
    assert_eq!(both(|_| letrec(vec![(0, app(var(1), vec![])), (1, lambda(&[], None, q(5)))], var(0))), Got::Fault(Fault::NotProcedure));
}

#[test]
fn loops_are_jumps() {
    // `(let ((i 0) (sum 0)) (loop L (if (eq? i 10) (break L) (begin (set! sum (+ sum i)) (set! i (+ i 1))))) sum)`
    fn summed<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let step = seq(4, set(1, add(var(1), var(0))), set(0, add(var(0), q(1))));
        let body = when(eq(var(0), q(10)), break_with(2, void()), step);
        let_(vec![(0, q(0)), (1, q(0))], seq(3, loop_(2, body), var(1)))
    }
    assert_eq!(number(summed), 45);
    let ops = quick_ops(summed);
    assert!(!ops.iter().any(|op| matches!(op, Op::NewClosure { .. } | Op::Call { .. } | Op::TailCall { .. })), "{ops:?}");
}

#[test]
fn breaks_of_blocks_give_their_value() {
    // `(+ 1 (block b (when (eq? x 1) (break b 7)) 8))`
    fn leave<'gc>(x: i64) -> Core<'gc> {
        let_(vec![(0, q(x))], add(q(1), block_(10, seq(1, when(eq(var(0), q(1)), break_with(10, q(7)), void()), q(8)))))
    }
    assert_eq!(number(|_| leave(1)), 8);
    assert_eq!(number(|_| leave(0)), 9);
}

#[test]
fn guards_catch_raises_and_faults() {
    assert_eq!(number(|_| add(q(1), guard(0, prim(CoreIntrinsic::Car, vec![q(5)]), q(7)))), 8);
    assert_eq!(number(|_| guard(0, raise(q(5)), var(0))), 5);
    // A raise from a callee, two frames down.
    fn deep<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let thrower = lambda(&[2], None, add(q(1), app(var(1), vec![var(2)])));
        let inner = lambda(&[3], None, raise(var(3)));
        letrec(vec![(1, inner), (0, thrower)], guard(4, app(var(0), vec![q(9)]), add(var(4), q(100))))
    }
    assert_eq!(number(deep), 109);
    // A raise in a handler goes to the guard around it.
    assert_eq!(number(|_| guard(0, guard(1, raise(q(1)), raise(add(var(1), q(1)))), var(0))), 2);
    assert_eq!(both(|_| guard(0, raise(q(1)), raise(q(3)))), Got::Raised(3));
}

#[test]
fn jumps_leave_guards() {
    // `(let ((i 0)) (loop L (guard e (if (eq? i 5) (break L) (begin (set! i (+ i 1)) (continue L))) 0)) i)`
    fn counted<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let body = when(eq(var(0), q(5)), break_with(1, void()), seq(3, set(0, add(var(0), q(1))), continue_(1)));
        let_(vec![(0, q(0))], seq(4, loop_(1, guard(2, body, q(0))), var(0)))
    }
    assert_eq!(number(counted), 5);
    // A raise after a break out of a guard does not reach that guard.
    fn after<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        guard(0, seq(1, loop_(2, guard(3, break_with(2, void()), q(99))), raise(q(3))), var(0))
    }
    assert_eq!(number(after), 3);
    // A break's value is computed inside the guard, so a raise there is caught by it.
    fn caught<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        add(q(1), block_(0, guard(1, break_with(0, raise(q(4))), add(var(1), q(10)))))
    }
    assert_eq!(number(caught), 15);
}

#[test]
fn multiple_values() {
    // `(call-with-values (lambda () (guard e (values 1 2) 0)) (lambda (a b) (+ a b)))`
    fn received<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let producer = lambda(&[], None, guard(0, prim(CoreIntrinsic::Values, vec![q(1), q(2)]), q(0)));
        let consumer = lambda(&[1, 2], None, add(var(1), var(2)));
        request(Request::Receive, vec![consumer, producer])
    }
    assert_eq!(number(received), 3);
    // A call's values pass through a guard in tail position.
    fn through<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let two = lambda(&[], None, prim(CoreIntrinsic::Values, vec![q(3), q(4)]));
        let producer = lambda(&[], None, guard(0, app(var(5), vec![]), q(0)));
        let consumer = lambda(&[1, 2], None, add(var(1), var(2)));
        let_(vec![(5, two)], request(Request::Receive, vec![consumer, producer]))
    }
    assert_eq!(number(through), 7);
    // A value that nothing uses is not checked: `(begin (values) (values 1 2) 5)`.
    assert_eq!(number(|_| seq(0, prim(CoreIntrinsic::Values, vec![]), seq(1, prim(CoreIntrinsic::Values, vec![q(1), q(2)]), q(5)))), 5);
    fn unused_call<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let none = lambda(&[], None, prim(CoreIntrinsic::Values, vec![]));
        let_(vec![(5, none)], seq(0, app(var(5), vec![]), q(6)))
    }
    assert_eq!(number(unused_call), 6);
}

#[test]
fn continuations_see_assignments() {
    // `(let ((k #f) (n 0)) (call/cc (lambda (c) (set! k c))) (set! n (+ n 1)) (if (< n 3) (k 0) n))`
    fn reentered<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let capture = request(Request::CallCc, vec![lambda(&[2], None, set(0, var(2)))]);
        let rest = seq(4, set(1, add(var(1), q(1))), when(less(var(1), q(3)), app(var(0), vec![q(0)]), var(1)));
        let_(vec![(0, Core::Quote(Value::FALSE)), (1, q(0))], seq(3, capture, rest))
    }
    assert_eq!(number(reentered), 3);
}

/// `(let ((v0 0) ... (v59 59)) body)`.
fn sixty<'gc>(body: Core<'gc>) -> Core<'gc> {
    let_((0..60).map(|number| (number, q(i64::from(number)))).collect(), body)
}

/// `(+ v0 (+ v1 ... v59))`.
fn sum_of_sixty<'gc>() -> Core<'gc> {
    let mut sum = var(59);
    for number in (0..59).rev() {
        sum = add(var(number), sum);
    }
    sum
}

#[test]
fn big_frames_spill() {
    assert_eq!(number(|_| sixty(sum_of_sixty())), 1770);
    // A closure captures spilled variables, and a guard's state is spilled.
    assert_eq!(number(|_| sixty(app(lambda(&[], None, guard(100, sum_of_sixty(), q(0))), vec![]))), 1770);
    // A call whose row of arguments is past the registers. The last argument reads every variable, so each one has a home.
    fn high<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let callee = lambda(&[100, 101, 102, 103], None, add(var(100), add(var(101), var(102))));
        sixty(app(callee, vec![var(57), var(58), var(59), sum_of_sixty()]))
    }
    assert_eq!(number(high), 174);
    let ops = quick_ops(high);
    assert!(ops.iter().any(|op| matches!(op, Op::NewSpill { .. })), "{ops:?}");
}

#[test]
fn wide_calls_and_parameters() {
    // A lambda of 20 parameters, called with 20 arguments.
    fn wide<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let params: Vec<u32> = (100..120).collect();
        let mut sum = var(119);
        for number in (100..119).rev() {
            sum = add(var(number), sum);
        }
        app(lambda(&params, None, sum), (0..20).map(q).collect())
    }
    assert_eq!(number(wide), 190);
    // The same call past the registers goes through `apply`.
    fn listed<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
        sixty(add(sum_of_sixty(), wide(mc)))
    }
    assert_eq!(number(listed), 1960);
    // A rest parameter after many parameters.
    fn rest<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let params: Vec<u32> = (100..118).collect();
        app(lambda(&params, Some(120), prim(CoreIntrinsic::Car, vec![var(120)])), (0..25).map(q).collect())
    }
    assert_eq!(number(rest), 18);
}

#[test]
fn a_case_lambda_runs_the_clause_that_takes_the_arguments() {
    // `(case-lambda [(a) (+ a 100)] [(a b) (+ a b)] [(a b . more) (car more)])`, defined in a module variable.
    fn clauses<'gc>() -> Core<'gc> {
        case(vec![clause(&[1], None, add(var(1), q(100))), clause(&[2, 3], None, add(var(2), var(3))), clause(&[4, 5], Some(6), prim(CoreIntrinsic::Car, vec![var(6)]))])
    }
    fn called<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let calls = add(app(slot(0), vec![q(1)]), add(app(slot(0), vec![q(1), q(2)]), app(slot(0), vec![q(1), q(2), q(3), q(4)])));
        seq(0, define(0, clauses()), calls)
    }
    assert_eq!(number(called), 107);
    // The compiler picks the clause of a direct call.
    assert_eq!(number(|_| app(clauses(), vec![q(5), q(6)])), 11);
    // `(apply f '(5 6 7))`
    fn applied<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
        let list = ragwort_types::pair::Pairs::new(mc).list(&[fix(5), fix(6), fix(7)]).unwrap();
        seq(0, define(0, clauses()), request(Request::Apply, vec![slot(0), Core::Quote(list)]))
    }
    assert_eq!(number(applied), 7);
    // A count that no clause takes, and a `case-lambda` without clauses.
    assert_eq!(both(|_| seq(0, define(0, clauses()), app(slot(0), vec![]))), Got::Fault(Fault::Arity));
    assert_eq!(both(|_| seq(0, define(0, case(Vec::new())), app(slot(0), vec![]))), Got::Fault(Fault::Arity));
    assert_eq!(both(|_| app(case(Vec::new()), vec![q(1)])), Got::Fault(Fault::Arity));
}

#[test]
fn a_narrow_clause_keeps_the_link_of_the_widest() {
    // The first clause spills. The second clause has 20 parameters, so the frame's link is past the registers of all of them.
    fn clauses<'gc>() -> Core<'gc> {
        let params: Vec<u32> = (100..120).collect();
        let spilled = add(var(150), sixty(sum_of_sixty()));
        case(vec![clause(&[150], None, spilled), clause(&params, None, add(var(100), var(119)))])
    }
    fn called<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let calls = add(app(slot(0), vec![q(1)]), app(slot(0), (0..20).map(q).collect()));
        seq(200, define(0, clauses()), calls)
    }
    assert_eq!(number(called), 1771 + 19);
}

#[test]
fn module_variables_and_intrinsics() {
    // `(define v0 (lambda (x) (+ x 1)))`, `(define v2 41)`, then `(v0 v2)`.
    fn defined<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let calls = app(slot(0), vec![slot(2)]);
        seq(0, define(0, lambda(&[1], None, add(var(1), q(1)))), seq(2, define(2, q(41)), calls))
    }
    assert_eq!(number(defined), 42);
    assert_eq!(number(|_| calc_add(vec![q(1), q(2), q(3)])), 6);
    assert_eq!(number(|_| add(q(1), calc_add(vec![q(4)]))), 5);
}

#[test]
fn switches_and_apply() {
    fn switched<'gc>(index: i64) -> Core<'gc> {
        Core::Switch(Box::new(q(index)), vec![q(10), q(11), q(12)], Box::new(q(99)))
    }
    assert_eq!(number(|_| switched(1)), 11);
    assert_eq!(number(|_| switched(7)), 99);
    // `(apply + 1 '(2 3))`
    fn applied<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
        let list = ragwort_types::pair::Pairs::new(mc).list(&[fix(2), fix(3)]).unwrap();
        Core::ApplyIntrinsic(Prim::Core(CoreIntrinsic::Add), vec![q(1), Core::Quote(list)], None)
    }
    assert_eq!(number(applied), 6);
}

#[test]
fn deep_expressions_compile_on_a_small_stack() {
    fn deep<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let mut built = q(0);
        for _ in 0..100_000 {
            built = add(q(1), built);
        }
        built
    }
    let handle = std::thread::Builder::new().stack_size(1 << 20).spawn(|| run_with(&Quick, deep)).unwrap();
    assert_eq!(handle.join().unwrap(), Got::Number(100_000));
}
