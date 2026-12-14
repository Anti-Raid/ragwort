use ragwort_types::external::{ExternalKind, ExternalRef, ExternalRefs};
use ragwort_types::gc::{Arena, Gc, Mutation, Value};
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::vector::Vectors;

use super::*;
use crate::Intrinsic::{Add, Car, Cons, Eq, MakeBox, SetBox, Unbox};
use crate::frame::{ExpectedArity, MAX_PARAMS, Shape};
use crate::objects::{Bytecode, BytecodeFields, ClauseTable, Closure, ClosureFields, Condition, ConditionFields, GuardTable, Tag};
use crate::objects::Module;
use crate::{Capture, Clause, Fault, GuardRange, Intrinsic, MachineOp, Op, Request, Run};
use ragwort_vm_core::module::Modules;
use crate::report::{Reports, VmCode};

fn fix<'gc>(n: i64) -> Value<'gc> {
    Value::fixnum(n).unwrap()
}

/// Definition of a single function within a test module, represented as `(arity, captures, bytecode_ops)`.
type Func<'a> = (i64, &'a [Capture], &'a [Op]);

/// Compiles functions that share a single constant table. The provided `constants` are placed first in the table, followed by the function closures themselves, such that function `i` is located at index `constants.len() + i`.
fn module<'gc>(mc: &Mutation<'gc>, constants: &[Value<'gc>], funcs: &[Func<'_>]) -> Vec<Gc<'gc, Bytecode>> {
    module_in(mc, None, constants, funcs)
}

/// Like [`module`], but attaches the resulting bytecode functions to the specified owning `Module` (if provided).
fn module_in<'gc>(mc: &Mutation<'gc>, owner: Option<Gc<'gc, Module>>, constants: &[Value<'gc>], funcs: &[Func<'_>]) -> Vec<Gc<'gc, Bytecode>> {
    let codes: Vec<_> = funcs
        .iter()
        .map(|&(arity, captures, ops)| {
            let (ops, captures) = (mc.frozen(Box::from(ops)).unwrap(), mc.frozen(Box::from(captures)).unwrap());
            Bytecode::new(mc, ops, Value::VOID, captures, arity, owner, Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).unwrap()
        })
        .collect();
    let mut table = constants.to_vec();
    table.extend(codes.iter().map(|&c| Value::object(mc, c)));
    let table = Vectors::new(mc).immutable_from_slice(&table).unwrap().value(mc);
    codes.iter().for_each(|c| c.set_constants(mc, table));
    codes
}

/// Gives `code` a guard table of `ranges`.
fn with_guards<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, ranges: &[GuardRange]) {
    code.set_guards(mc, Some(GuardTable::new(mc, mc.frozen(Box::from(ranges)).unwrap()).unwrap()));
}

/// Gives `code` the clause table `clauses`.
fn with_clauses<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, clauses: &[Clause]) {
    code.set_clauses(mc, Some(ClauseTable::new(mc, mc.frozen(crate::Clauses::new(Box::from(clauses))).unwrap()).unwrap()));
}

/// Sentinel constant value (`i64::MIN`) that [`call`] and [`outcome`] map to a consistent, shared prompt tag object in the constant table.
const TAG: i64 = i64::MIN;

fn table<'gc>(mc: &Mutation<'gc>, constants: &[i64]) -> Vec<Value<'gc>> {
    let tag = Value::object(mc, Tag::new(mc, Value::VOID).unwrap());
    constants.iter().map(|&n| if n == TAG {
        tag
    } else {
        fix(n)
    }).collect()
}

fn closure<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Value<'gc> {
    Value::object(mc, Closure::new(mc, Some(code), 0, Value::VOID).unwrap())
}

fn list<'gc>(mc: &Mutation<'gc>, items: &[i64]) -> Value<'gc> {
    let pairs = Pairs::new(mc);
    items.iter().rev().fold(Value::NULL, |tail, &n| pairs.cons(fix(n), tail).unwrap().value(mc))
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

/// Returns the fixnums in the proper list `list`, such as the values a [`collecting`] machine finished with.
fn fixnums<'gc>(mc: &Mutation<'gc>, list: Value<'gc>) -> Vec<i64> {
    spread(mc, list).iter().map(|value| value.as_fixnum().unwrap()).collect()
}

/// Returns the elements of the proper list `list`, such as the values a task yielded.
fn spread<'gc>(mc: &Mutation<'gc>, list: Value<'gc>) -> Vec<Value<'gc>> {
    Pairs::new(mc).elements(list).collect()
}

/// Creates a machine that calls `procedure` with `args` and finishes with the list of all the values it returned. A machine finishes with one value, so a test uses this function to observe several values.
fn collecting<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<Machine, Fault> {
    // `(lambda (f . args) (receive (lambda all all) f . args))`
    let all: Func<'_> = (-1, &[], &[Op::Return { src: 1 }]);
    let collect = [
        Op::NewClosure { dst: 5, count: 1, code: 1 },
        Op::Move { dst: 6, src: 1 },
        Op::Move { dst: 7, src: 2 },
        Op::TailApplyRequest { base: 5, args: 3, request: Request::Receive },
    ];
    let collector = closure(mc, module(mc, &[], &[(-2, &[], &collect), all])[0]);
    Machine::start(mc, MIN_SEGMENT, collector, &[&[procedure][..], args].concat())
}

/// Retrieves the underlying [`Fault`] code from an active or raised [`Condition`] object.
fn fault<'gc>(mc: &Mutation<'gc>, raised: Value<'gc>) -> Fault {
    raised.downcast::<Condition>(mc).unwrap().failure(mc).unwrap().fault
}

/// Runs `machine` to completion within a single GC step, automatically resuming execution through any intermediate [`Outcome::Paused`] states.
fn to_end<'gc>(mc: &Mutation<'gc>, machine: &mut Machine) -> Result<Outcome<'gc>, Fault> {
    loop {
        match machine.run(mc)? {
            Outcome::Paused => {}
            outcome => return Ok(outcome),
        }
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Goes on with a run that started with `first` through any pauses for the collector.
fn settled<'gc>(mc: &Mutation<'gc>, machine: &mut Machine, first: Result<Outcome<'gc>, Fault>) -> Result<Outcome<'gc>, Fault> {
    match first? {
        Outcome::Paused => to_end(mc, machine),
        outcome => Ok(outcome),
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Returns a finished machine with the test groups, and a coroutine that calls `code` for the host to enter.
fn hosted_calc<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> (Machine, Value<'gc>) {
    let machine = Machine::empty(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT).unwrap();
    (machine, Machine::make_coroutine(mc, closure(mc, code)).unwrap())
}

/// Executes `code` with `args` to completion in a single GC step. Fixnum returns are preserved directly, while linked lists representing digit sequences (e.g. `(1 2 3)`) are flattened into integers (e.g. `123`).
fn run<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, args: &[Value<'gc>]) -> Result<Vec<i64>, Fault> {
    let mut machine = collecting(mc, closure(mc, code), args)?;
    let values = match to_end(mc, &mut machine)? {
        Outcome::Done(value) => spread(mc, value),
        Outcome::Raised(raised) => return Err(fault(mc, raised)),
        Outcome::Paused | Outcome::Yielded(_) | Outcome::HostCall => unreachable!(),
    };
    Ok(values.iter().map(|&v| if Pair::of(v).is_some() {
        items(mc, v).iter().fold(0, |a, &n| a * 10 + n)
    } else {
        v.as_fixnum().unwrap()
    }).collect())
}

/// Steps the machine to completion across arena collection boundaries, allowing incremental GC between execution steps. Returns the final values as fixnums and the total number of execution steps required.
fn finish(arena: &mut Arena, mut machine: Machine) -> Result<(Vec<i64>, usize), Fault> {
    for runs in 1.. {
        let done = arena.step(|mc| -> Result<_, Fault> {
            Ok(match machine.run(mc)? {
                Outcome::Done(value) => Some(vec![value.as_fixnum().unwrap()]),
                Outcome::Raised(raised) => return Err(fault(mc, raised)),
                Outcome::Paused => None,
                Outcome::Yielded(_) | Outcome::HostCall => unreachable!(),
            })
        })
        .map_err(|_| Fault::OutOfMemory)??;
        if let Some(values) = done {
            return Ok((values, runs));
        }
    }
    unreachable!()
}

/// Initializes an arena and runs function 0 of the module with `args` to completion in a single execution step, returning the resulting values as fixnums.
fn call(constants: &[i64], funcs: &[Func<'_>], args: &[i64]) -> Result<Vec<i64>, Fault> {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let constants = table(mc, constants);
        let codes = module(mc, &constants, funcs);
        let args: Vec<_> = args.iter().map(|&n| fix(n)).collect();
        let mut machine = collecting(mc, closure(mc, codes[0]), &args)?;
        match to_end(mc, &mut machine)? {
            Outcome::Done(value) => Ok(fixnums(mc, value)),
            Outcome::Raised(raised) => Err(fault(mc, raised)),
            Outcome::Paused | Outcome::Yielded(_) | Outcome::HostCall => unreachable!(),
        }
    })
}

/// Initializes an arena, runs function 0 of the module to completion, and supplies the final [`Outcome`] to the provided `check` closure.
fn outcome(constants: &[i64], funcs: &[Func<'_>], check: impl for<'gc> FnOnce(&Mutation<'gc>, Outcome<'gc>)) {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let constants = table(mc, constants);
        let codes = module(mc, &constants, funcs);
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        check(mc, to_end(mc, &mut machine).unwrap());
    });
}

/// Bytecode implementation of recursive summation: `(define (sum n) (if (eq? 0 n) 0 (+ n (sum (+ n -1)))))`, referencing constant indices for `0` and `-1`.
const SUM: &[Op] = &[
    Op::LoadConst { dst: 3, index: 0 },
    Op::Move { dst: 4, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
    Op::LoadAcc { dst: 5 },
    Op::JumpIfFalse { test: 5, offset: 1 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 4, index: 1 },
    Op::Move { dst: 3, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 9 },
    Op::Move { dst: 8, src: 0 },
    Op::Call { base: 8, args: 1 },
    Op::LoadAcc { dst: 4 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 3 },
    Op::Return { src: 3 },
];

/// `(lambda (n) (case n [(0) 10] [(1) 20] [(2) 30] [else 99]))` as a jump table.
const PICK: &[Op] = &[
    Op::Switch { index: 1, low: 0, count: 3 },
    Op::Jump { offset: 3 },
    Op::Jump { offset: 4 },
    Op::Jump { offset: 5 },
    Op::Jump { offset: 6 },
    Op::LoadConst { dst: 3, index: 0 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 3, index: 1 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 3, index: 2 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 3, index: 3 },
    Op::Return { src: 3 },
];

#[test]
fn switches_jump_by_their_table() {
    for (arg, want) in [(0, 10), (1, 20), (2, 30), (3, 99), (-1, 99), (1 << 40, 99)] {
        assert_eq!(call(&[10, 20, 30, 99], &[(1, &[], PICK)], &[arg]), Ok(vec![want]), "{arg}");
    }
    // Each entry of the table must be a jump.
    let broken = [Op::Switch { index: 1, low: 0, count: 1 }, Op::Return { src: 1 }, Op::Return { src: 1 }];
    assert_eq!(call(&[], &[(1, &[], &broken)], &[0]), Err(Fault::Malformed));
    let short = [Op::Switch { index: 1, low: 0, count: 1 }, Op::Jump { offset: 0 }];
    assert_eq!(call(&[], &[(1, &[], &short)], &[5]), Err(Fault::Malformed));
    // A table can start at another fixnum, negative or not.
    let mut low = PICK.to_vec();
    for start in [-2, 100] {
        low[0] = Op::Switch { index: 1, low: start, count: 3 };
        for (arg, want) in [(start, 10), (start + 1, 20), (start + 2, 30), (start + 3, 99), (start - 1, 99)] {
            assert_eq!(call(&[10, 20, 30, 99], &[(1, &[], &low)], &[i64::from(arg)]), Ok(vec![want]), "{start} {arg}");
        }
    }
    // A table of keys takes the entry of the key that the value is. The keys are the constants 7, -3 and 1000.
    let mut keyed = PICK.to_vec();
    keyed[0] = Op::SwitchKeys { value: 1, count: 3, equal: false, keys: 4 };
    for (arg, want) in [(7, 10), (-3, 20), (1000, 30), (0, 99), (8, 99)] {
        assert_eq!(call(&[10, 20, 30, 99, 7, -3, 1000], &[(1, &[], &keyed)], &[arg]), Ok(vec![want]), "{arg}");
    }
}

#[test]
fn deep_recursion_crosses_segments() {
    assert_eq!(call(&[0, -1], &[(1, &[], SUM)], &[10_000]), Ok(vec![50_005_000]));
    assert_eq!(call(&[0, -1], &[(1, &[], SUM)], &[]), Err(Fault::Arity));
}

#[test]
fn calls_start_past_the_callers_link() {
    // In a single-argument function, register 2 stores the caller's return continuation link; setting the call base to register 2 would clobber the link, so the VM rejects it with `Fault::Malformed`.
    let clobber = [Op::Move { dst: 2, src: 1 }, Op::Call { base: 2, args: 0 }, Op::Return { src: 1 }];
    assert_eq!(call(&[], &[(1, &[], &clobber)], &[0]), Err(Fault::Malformed));
}

#[test]
fn a_finished_machine_stays_finished() {
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let codes = module(mc, &[fix(0), fix(-1)], &[(1, &[], SUM)]);
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[fix(3)]).unwrap();
        assert_eq!(to_end(mc, &mut machine), Ok(Outcome::Done(fix(6))));
        assert_eq!(machine.run(mc), Err(Fault::Finished));
    });
}

#[test]
fn runs_pause_so_the_arena_can_collect() {
    // Evaluates `(let loop ((n 200000) (acc 0)) (if (eq? 0 n) acc (loop (+ n -1) (car (cons (+ acc 1) n)))))`.
    // This creates 200,000 short-lived cons pairs—exceeding arena capacity multiple times over—verifying that VM execution pauses allow garbage collection to reclaim memory.
    let main = [
        Op::NewClosure { dst: 2, count: 1, code: 5 },
        Op::LoadConst { dst: 3, index: 3 },
        Op::LoadConst { dst: 4, index: 0 },
        Op::TailCall { base: 2, args: 2 },
    ];
    let looping = [
        Op::LoadConst { dst: 4, index: 0 },
        Op::Move { dst: 5, src: 1 },
        Op::Intrinsic { base: 4, args: 2, intrinsic: Eq.to_u16() },
        Op::LoadAcc { dst: 6 },
        Op::JumpIfFalse { test: 6, offset: 1 },
        Op::Return { src: 2 },
        Op::Move { dst: 4, src: 2 },
        Op::LoadConst { dst: 5, index: 1 },
        Op::Intrinsic { base: 4, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 4 },
        Op::Move { dst: 5, src: 1 },
        Op::Intrinsic { base: 4, args: 2, intrinsic: Cons.to_u16() },
        Op::LoadAcc { dst: 4 },
        Op::Intrinsic { base: 4, args: 1, intrinsic: Car.to_u16() },
        Op::LoadAcc { dst: 7 },
        Op::Move { dst: 4, src: 1 },
        Op::LoadConst { dst: 5, index: 2 },
        Op::Intrinsic { base: 4, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 6 },
        Op::Move { dst: 5, src: 0 },
        Op::TailCall { base: 5, args: 2 },
    ];
    let mut arena = Arena::new(1 << 20, 0);
    let machine = arena.mutate(|mc| {
        let codes = module(mc, &[fix(0), fix(1), fix(-1), fix(200_000)], &[(0, &[], &main), (2, &[], &looping)]);
        Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap()
    });
    let (values, runs) = finish(&mut arena, machine).unwrap();
    assert_eq!(values, [200_000]);
    let (majors, minors) = arena.collections();
    assert!(runs > 10 && majors + minors > 10, "{runs} runs, {majors} + {minors} collections");
    assert!(arena.peak() <= (1 << 20) - (1 << 20) / 16, "peak {}", arena.peak());
}

#[test]
fn rest_arguments_and_apply() {
    // Tests variadic rest arguments `(lambda (a . rest) (cons a rest))` and fixed-arity calls `(lambda (a b c) (+ a b c))`, followed by both non-tail and tail invocations of `(apply f x list)`.
    let variadic: Func<'_> = (-2, &[], &[Op::TailIntrinsic { base: 1, args: 2, intrinsic: Cons.to_u16() }]);
    let exact: Func<'_> = (3, &[], &[Op::TailIntrinsic { base: 1, args: 3, intrinsic: Add.to_u16() }]);
    let tail_apply: Func<'_> = (3, &[], &[Op::TailCallRequest { base: 1, args: 3, request: Request::Apply }]);
    let apply = [
        Op::Move { dst: 5, src: 1 },
        Op::Move { dst: 6, src: 2 },
        Op::Move { dst: 7, src: 3 },
        Op::CallRequest { base: 5, args: 3, request: Request::Apply },
        Op::LoadAcc { dst: 5 },
        Op::Return { src: 5 },
    ];
    let apply: Func<'_> = (3, &[], &apply);
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let codes = module(mc, &[], &[variadic, exact, tail_apply, apply]);
        let (variadic, exact) = (closure(mc, codes[0]), closure(mc, codes[1]));
        assert_eq!(run(mc, codes[0], &[fix(1), fix(2), fix(3)]), Ok(vec![123]));
        assert_eq!(run(mc, codes[0], &[fix(1)]), Ok(vec![1]));
        for entry in [2, 3] {
            assert_eq!(run(mc, codes[entry], &[variadic, fix(1), list(mc, &[2, 3])]), Ok(vec![123]));
            assert_eq!(run(mc, codes[entry], &[variadic, fix(1), Value::NULL]), Ok(vec![1]));
            assert_eq!(run(mc, codes[entry], &[exact, fix(1), list(mc, &[2, 3])]), Ok(vec![6]));
            assert_eq!(run(mc, codes[entry], &[exact, fix(1), list(mc, &[2])]), Err(Fault::Arity));
            assert_eq!(run(mc, codes[entry], &[exact, fix(1), list(mc, &[2, 3, 4])]), Err(Fault::Arity));
            assert_eq!(run(mc, codes[entry], &[exact, fix(1), fix(2)]), Err(Fault::WrongType));
            assert_eq!(run(mc, codes[entry], &[fix(5), fix(1), Value::NULL]), Err(Fault::NotProcedure));
        }
        assert_eq!(run(mc, codes[0], &[]), Err(Fault::Arity));
    });
}

#[test]
fn several_values_are_returned_but_not_loaded() {
    // Defines a procedure returning three values: `(define (three) (values 1 2 3))`.
    let three: Func<'_> = (
        0,
        &[],
        &[
            Op::LoadConst { dst: 2, index: 0 },
            Op::LoadConst { dst: 3, index: 1 },
            Op::LoadConst { dst: 4, index: 2 },
            Op::ReturnValues { src: 2, count: 3 },
        ],
    );
    let constants = [1, 2, 3, 0];

    // Returning multiple values directly from a task succeeds and unpacks them; attempting to pass them to a single-value operation like `(+ 1 (three))` raises a value-count error.
    let tail = &[Op::NewClosure { dst: 3, count: 1, code: 5 }, Op::TailCall { base: 3, args: 0 }];
    assert_eq!(call(&constants, &[(0, &[], tail), three], &[]), Ok(vec![1, 2, 3]));
    let add = &[
        Op::NewClosure { dst: 5, count: 1, code: 5 },
        Op::Call { base: 5, args: 0 },
        Op::LoadAcc { dst: 2 },
        Op::LoadConst { dst: 3, index: 0 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    assert_eq!(call(&constants, &[(0, &[], add), three], &[]), Err(Fault::ValueCount));
    // `ReturnReceived` returns a call's result unchanged. So `(define (again) (three))` passes the three values on even when it calls `three` with a non-tail call.
    let again = &[Op::NewClosure { dst: 5, count: 1, code: 5 }, Op::Call { base: 5, args: 0 }, Op::ReturnReceived];
    assert_eq!(call(&constants, &[(0, &[], again), three], &[]), Ok(vec![1, 2, 3]));

    // A return of zero values gives the receiver an empty list of values.
    let none = &[Op::ReturnValues { src: 2, count: 0 }];
    assert_eq!(call(&constants, &[(0, &[], none), three], &[]), Ok(vec![]));
}

#[test]
fn a_consumer_receives_what_a_producer_returns() {
    fn run(producer: u32, consumer: u32, receive: &[Op]) -> Result<Vec<i64>, Fault> {
        // `(define (three) (values 1 2 3))`, `(define (one) 7)` and `(define (sum . xs) (apply + xs))`.
        let three: Func<'_> = (
            0,
            &[],
            &[
                Op::LoadConst { dst: 2, index: 0 },
                Op::LoadConst { dst: 3, index: 1 },
                Op::LoadConst { dst: 4, index: 2 },
                Op::ReturnValues { src: 2, count: 3 },
            ],
        );
        let one: Func<'_> = (0, &[], &[Op::LoadConst { dst: 2, index: 3 }, Op::Return { src: 2 }]);
        let sum: Func<'_> = (-1, &[], &[Op::ApplyIntrinsic { base: 1, args: 1, intrinsic: Add.to_u16() }, Op::LoadAcc { dst: 3 }, Op::Return { src: 3 }]);
        let constants = [1, 2, 3, 7];
        let mut main = vec![Op::NewClosure { dst: 5, count: 1, code: consumer }, Op::NewClosure { dst: 6, count: 1, code: producer }];
        main.extend_from_slice(receive);
        call(&constants, &[(0, &[], &main), three, one, sum], &[])
    }
    fn with_arguments(receive: &[Op]) -> Vec<Op> {
        [&[Op::LoadConst { dst: 7, index: 0 }, Op::LoadConst { dst: 8, index: 3 }][..], receive].concat()
    }
    // Function 0 is the entry point. `producer` and `consumer` are the constant indexes of two of the other three functions.
    let (three_code, one_code, sum_code) = (5, 6, 7);
    let back = [Op::LoadAcc { dst: 2 }, Op::Return { src: 2 }];
    // These are the instructions the compiler emits: a call to the producer, then a receiving call to the consumer.
    let called = [&[Op::Call { base: 6, args: 0 }, Op::CallReceived { base: 5 }][..], &back].concat();
    let tail_called = [Op::Call { base: 6, args: 0 }, Op::TailCallReceived { base: 5 }];
    // This is the `receive` request. It pushes a record that calls the consumer when the producer returns.
    let requested = [&[Op::CallRequest { base: 5, args: 2, request: Request::Receive }][..], &back].concat();
    let tail_requested = [Op::TailCallRequest { base: 5, args: 2, request: Request::Receive }];
    for receive in [&called[..], &tail_called, &requested, &tail_requested] {
        assert_eq!(run(three_code, sum_code, receive), Ok(vec![6]), "{receive:?}");
        assert_eq!(run(one_code, sum_code, receive), Ok(vec![7]), "{receive:?}");
        // `one` takes no arguments, so it fails as the consumer of three values and of one value.
        assert_eq!(run(three_code, one_code, receive), Err(Fault::Arity), "{receive:?}");
        assert_eq!(run(one_code, one_code, receive), Err(Fault::Arity), "{receive:?}");
    }
    // A collecting call loads the values as one list. `apply` then spreads the list as the arguments of `sum`.
    let collected = [&[Op::Call { base: 6, args: 0 }, Op::LoadValues { dst: 6 }, Op::TailCallRequest { base: 5, args: 2, request: Request::Apply }][..]].concat();
    let collect_requested = [
        Op::Move { dst: 8, src: 6 },
        Op::CallRequest { base: 8, args: 1, request: Request::Collect },
        Op::LoadAcc { dst: 6 },
        Op::TailCallRequest { base: 5, args: 2, request: Request::Apply },
    ];
    for collect in [&collected[..], &collect_requested] {
        assert_eq!(run(three_code, sum_code, collect), Ok(vec![6]), "{collect:?}");
        assert_eq!(run(one_code, sum_code, collect), Ok(vec![7]), "{collect:?}");
    }
    // The producer's own arguments follow the producer. Here `sum` is both the producer and the consumer, and the producer is called with 1 and 7.
    let called = with_arguments(&[Op::Call { base: 6, args: 2 }, Op::TailCallReceived { base: 5 }]);
    let requested = with_arguments(&[Op::TailCallRequest { base: 5, args: 4, request: Request::Receive }]);
    for receive in [called, requested] {
        assert_eq!(run(sum_code, sum_code, &receive), Ok(vec![8]), "{receive:?}");
    }
}

/// Upvalue indices provided to function 0 when executing under the prelude, exposing core prelude procedures and the default prompt tag.
const CALL_CC: u32 = 0;
const GUARD: u32 = 1;
const RAISE: u32 = 2;
/// Bytecode implementation of runtime prelude primitives that Ragwort delegates to native code:
/// sets up a delimited prompt with Racket's default abort handler (which re-invokes an aborted thunk under the prompt),
/// implements `call/cc` via delimited capture and abort, and wraps exception-handling requests.
/// Returns `(run, upvalues)` where `run` evaluates a thunk under the prompt.
fn prelude<'gc>(mc: &Mutation<'gc>) -> (Value<'gc>, Vec<Value<'gc>>) {
    fn raising(request: Request) -> [Op; 2] {
        [Op::Move { dst: 3, src: 1 }, Op::TailCallRequest { base: 3, args: 1, request }]
    }
    let tag = Value::object(mc, Tag::new(mc, Value::VOID).unwrap());
    // In the prelude constant table, index 0 is reserved for the prompt tag; functions are indexed at `1 + i`.
    let default_handler = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::Move { dst: 4, src: 0 },
        Op::Move { dst: 5, src: 1 },
        Op::TailCallRequest { base: 3, args: 3, request: Request::CallWithPrompt },
    ];
    let run = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 1, code: 1 },
        Op::Move { dst: 5, src: 1 },
        Op::TailCallRequest { base: 3, args: 3, request: Request::CallWithPrompt },
    ];
    // Delimited control encoding of `call/cc`:
    // `(call/cc f) => (capture tag (lambda (k) (f (lambda (v) (abort tag (lambda () (k v)))))))`.
    let call_cc = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 1, code: 4 },
        Op::TailCallRequest { base: 3, args: 2, request: Request::Capture },
    ];
    let receiver = [Op::NewClosure { dst: 4, count: 1, code: 5 }, Op::LoadUpvalue { dst: 3, index: 0 }, Op::TailCall { base: 3, args: 1 }];
    let escape = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 1, code: 6 },
        Op::TailCallRequest { base: 3, args: 2, request: Request::Abort },
    ];
    let call_upvalue = [Op::LoadUpvalue { dst: 2, index: 0 }, Op::LoadUpvalue { dst: 3, index: 1 }, Op::TailCall { base: 2, args: 1 }];
    // `(guard thunk handler)` calls `thunk` under a guard of its own code. It saves the `dynamic-wind` state in register 4.
    let guard = [
        Op::CallMachine { base: 4, args: 0, op: MachineOp::Winders },
        Op::LoadAcc { dst: 4 },
        Op::Move { dst: 5, src: 1 },
        Op::Call { base: 5, args: 0 },
        Op::ReturnReceived,
        Op::LoadAcc { dst: 6 },
        Op::Move { dst: 5, src: 2 },
        Op::TailCall { base: 5, args: 1 },
    ];
    let raise = raising(Request::Raise);
    use Capture::{Register, Upvalue};
    let funcs: [Func<'_>; 8] = [
        (1, &[], &default_handler),
        (1, &[], &run),
        (1, &[], &call_cc),
        (1, &[Register(1)], &receiver),
        (1, &[Register(1)], &escape),
        (0, &[Upvalue(0), Register(1)], &call_upvalue),
        (2, &[], &guard),
        (1, &[], &raise),
    ];
    let codes = module(mc, &[tag], &funcs);
    with_guards(mc, codes[6], &[GuardRange { start: 3, end: 4, handler: 5, winders: Some(Register(4)), traced: true }]);
    (closure(mc, codes[1]), vec![closure(mc, codes[2]), closure(mc, codes[6]), closure(mc, codes[7]), tag])
}

/// Returns a procedure that calls `thunk` under a guard. If `thunk` raises, the guard calls `handler` with the raised value in place of `thunk`.
fn guarded<'gc>(mc: &Mutation<'gc>, handler: Value<'gc>, thunk: Value<'gc>) -> Value<'gc> {
    let code = [
        Op::LoadConst { dst: 2, index: 0 },
        Op::Call { base: 2, args: 0 },
        Op::ReturnReceived,
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 1 },
        Op::TailCall { base: 2, args: 1 },
    ];
    let code = module(mc, &[thunk, handler], &[(0, &[], &code)])[0];
    with_guards(mc, code, &[GuardRange { start: 1, end: 2, handler: 3, winders: None, traced: true }]);
    closure(mc, code)
}

/// Returns the prelude's `run` procedure and function 0 of `funcs` closed over the prelude's procedures, which `run` takes as its thunk.
fn prelude_main<'gc>(mc: &Mutation<'gc>, constants: &[i64], funcs: &[Func<'_>]) -> (Value<'gc>, Value<'gc>) {
    let (run, upvalues) = prelude(mc);
    let constants = table(mc, constants);
    let codes = module(mc, &constants, funcs);
    let main = Closure::new(mc, Some(codes[0]), upvalues.len(), Value::VOID).unwrap();
    upvalues.iter().enumerate().for_each(|(i, &v)| main.items(mc).set(mc, i, v));
    (run, Value::object(mc, main))
}

/// Executes function 0 within the prelude's delimited prompt environment—supplying prelude procedures as upvalues and directing VM faults to `raise`—and passes the final [`Outcome`] to `check`.
fn prelude_outcome(constants: &[i64], funcs: &[Func<'_>], check: impl for<'gc> FnOnce(&Mutation<'gc>, Outcome<'gc>)) {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let (run, main) = prelude_main(mc, constants, funcs);
        let mut machine = Machine::new(mc, MIN_SEGMENT, run, &[main]).unwrap();
        check(mc, to_end(mc, &mut machine).unwrap());
    });
}

/// Executes function 0 as [`prelude_outcome`] does and returns all the values it returned, which must be fixnums.
fn prelude_call(constants: &[i64], funcs: &[Func<'_>]) -> Vec<i64> {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let (run, main) = prelude_main(mc, constants, funcs);
        let mut machine = collecting(mc, run, &[main]).unwrap();
        match to_end(mc, &mut machine).unwrap() {
            Outcome::Done(value) => fixnums(mc, value),
            outcome => panic!("{outcome:?}"),
        }
    })
}

#[test]
fn prompts_take_aborts() {
    fn with(constants: &[i64], main: &[Op], handler: &[Op], thunk: &[Op]) -> Result<Vec<i64>, Fault> {
        call(constants, &[(0, &[], main), (2, &[], handler), (0, &[], thunk)], &[])
    }
    // Tests aborting to a prompt handler with multiple arguments:
    // `(+ 1000 (call-with-prompt tag (lambda (a b) (+ a b)) (lambda () (+ 1 (abort tag 5 2)))))` evaluates to 1007.
    let main = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 2, code: 6 },
        Op::CallRequest { base: 3, args: 3, request: Request::CallWithPrompt },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 1 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let handler = [Op::TailIntrinsic { base: 1, args: 2, intrinsic: Add.to_u16() }];
    let thunk = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::LoadConst { dst: 4, index: 2 },
        Op::LoadConst { dst: 5, index: 3 },
        Op::CallRequest { base: 3, args: 3, request: Request::Abort },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 4 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let constants = [TAG, 1000, 5, 2, 1];
    assert_eq!(with(&constants, &main, &handler, &thunk), Ok(vec![1007]));

    // When a thunk enclosed in a prompt returns normally without aborting, its return value passes directly through the prompt.
    assert_eq!(with(&constants, &main, &handler, &[Op::LoadConst { dst: 2, index: 4 }, Op::Return { src: 2 }]), Ok(vec![1001]));

    // Verifies that aborting to a tag without an active prompt or aborting to a non-tag value results in an appropriate fault.
    let fresh = [
        Op::Intrinsic { base: 3, args: 0, intrinsic: Intrinsic::MakePromptTag.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::CallRequest { base: 3, args: 1, request: Request::Abort },
    ];
    assert_eq!(with(&constants, &main, &handler, &fresh), Err(Fault::NoPrompt));
    assert_eq!(with(&constants, &main, &handler, &[Op::LoadConst { dst: 3, index: 1 }, Op::CallRequest { base: 3, args: 1, request: Request::Abort }]), Err(Fault::WrongType));
}

#[test]
fn composable_continuations_go_on_where_theyre_called() {
    // Tests invoking a captured delimited continuation `k` multiple times within the body:
    // `(+ 1000 (call-with-prompt tag h (lambda () (+ 1 (capture tag (lambda (k) (+ (k 1) (k 2))))))))`.
    let main = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 2, code: 7 },
        Op::CallRequest { base: 3, args: 3, request: Request::CallWithPrompt },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 1 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let handler = [Op::LoadConst { dst: 3, index: 5 }, Op::Return { src: 3 }];
    let thunk = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 1, code: 9 },
        Op::CallRequest { base: 3, args: 2, request: Request::Capture },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 2 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let twice = [
        Op::Move { dst: 4, src: 1 },
        Op::LoadConst { dst: 5, index: 2 },
        Op::Call { base: 4, args: 1 },
        Op::LoadAcc { dst: 3 },
        Op::Move { dst: 5, src: 1 },
        Op::LoadConst { dst: 6, index: 3 },
        Op::Call { base: 5, args: 1 },
        Op::LoadAcc { dst: 4 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::Return { src: 3 },
    ];
    let constants = [TAG, 1000, 1, 2, 10, 0];
    assert_eq!(call(&constants, &[(0, &[], &main), (-1, &[], &handler), (0, &[], &thunk), (1, &[], &twice)], &[]), Ok(vec![1006]));
    // Invokes captured continuation `(k 10)` in tail position.
    assert_eq!(call(&constants, &[(0, &[], &main), (-1, &[], &handler), (0, &[], &thunk), (1, &[], &[Op::Move { dst: 3, src: 1 }, Op::LoadConst { dst: 4, index: 4 }, Op::TailCall { base: 3, args: 1 }])], &[]), Ok(vec![1012]));

    // Tests escaping and resuming a delimited continuation outside the lifetime of its original prompt:
    // `(let ((kb (box 0))) (+ (call-with-prompt tag h (lambda () (+ 1 (capture tag (lambda (k) (set-box! kb k) 0))))) ((unbox kb) 10)))`.
    // Verifies that `k` resumes execution correctly in the outer caller context without an enclosing prompt.
    let main = [
        Op::LoadConst { dst: 2, index: 5 },
        Op::Intrinsic { base: 2, args: 1, intrinsic: MakeBox.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::LoadConst { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 2, code: 7 },
        Op::CallRequest { base: 3, args: 3, request: Request::CallWithPrompt },
        Op::LoadAcc { dst: 3 },
        Op::Intrinsic { base: 2, args: 1, intrinsic: Unbox.to_u16() },
        Op::LoadAcc { dst: 4 },
        Op::LoadConst { dst: 5, index: 4 },
        Op::Call { base: 4, args: 1 },
        Op::LoadAcc { dst: 4 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::Return { src: 3 },
    ];
    let keep = [
        Op::LoadUpvalue { dst: 3, index: 0 },
        Op::Move { dst: 4, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: SetBox.to_u16() },
        Op::LoadConst { dst: 4, index: 5 },
        Op::Return { src: 4 },
    ];
    use Capture::{Register, Upvalue};
    let funcs = [(0, &[][..], &main[..]), (-1, &[], &handler), (0, &[Register(2)], &thunk), (1, &[Upvalue(0)], &keep)];
    assert_eq!(call(&constants, &funcs, &[]), Ok(vec![12]));
}

#[test]
fn marks_are_dropped_on_return_and_replaced_in_tail_position() {
    // Verifies continuation mark scoping:
    // `(values (with-mark key 1 (lambda () (mark-value key 0))) (mark-value key 0))` yields `(1 0)`, showing that the mark is present during evaluation and cleared upon return.
    let main = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::LoadConst { dst: 4, index: 1 },
        Op::NewClosure { dst: 5, count: 1, code: 6 },
        Op::CallRequest { base: 3, args: 3, request: Request::WithMark },
        Op::LoadAcc { dst: 2 },
        Op::LoadConst { dst: 3, index: 0 },
        Op::LoadConst { dst: 4, index: 2 },
        Op::CallMachine { base: 3, args: 2, op: MachineOp::MarkValue },
        Op::LoadAcc { dst: 3 },
        Op::ReturnValues { src: 2, count: 2 },
    ];
    let get = [Op::LoadConst { dst: 2, index: 0 }, Op::LoadConst { dst: 3, index: 2 }, Op::TailCallMachine { base: 2, args: 2, op: MachineOp::MarkValue }];
    let constants = [TAG, 1, 0, 100_000, -1];
    assert_eq!(call(&constants, &[(0, &[], &main), (0, &[], &get)], &[]), Ok(vec![1, 0]));

    // Verifies that continuation marks set outside a prompt remain visible across prompt boundaries:
    // `(with-mark key 1 (lambda () (call-with-prompt (make-prompt-tag) h (lambda () (mark-value key 0)))))` reads the outer mark value `1`.
    let main = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::LoadConst { dst: 4, index: 1 },
        Op::NewClosure { dst: 5, count: 1, code: 6 },
        Op::TailCallRequest { base: 3, args: 3, request: Request::WithMark },
    ];
    let inner = [
        Op::Intrinsic { base: 2, args: 0, intrinsic: Intrinsic::MakePromptTag.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::NewClosure { dst: 3, count: 2, code: 7 },
        Op::TailCallRequest { base: 2, args: 3, request: Request::CallWithPrompt },
    ];
    let handler = [Op::LoadConst { dst: 3, index: 2 }, Op::Return { src: 3 }];
    let funcs = [(0, &[][..], &main[..]), (0, &[], &inner), (-1, &[], &handler), (0, &[], &get)];
    assert_eq!(call(&constants, &funcs, &[]), Ok(vec![1]));

    // Verifies tail-mark replacement behavior:
    // `(let loop ((n 100000)) (if (eq? 0 n) (mark-value key 0) (with-mark key n (lambda () (loop (+ n -1))))))`.
    // Each tail call replaces the current frame's continuation mark rather than allocating a new mark frame, executing in constant stack space within a small arena.
    let main = [Op::NewClosure { dst: 2, count: 1, code: 6 }, Op::LoadConst { dst: 3, index: 3 }, Op::TailCall { base: 2, args: 1 }];
    let looping = [
        Op::LoadConst { dst: 3, index: 2 },
        Op::Move { dst: 4, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
        Op::LoadAcc { dst: 5 },
        Op::JumpIfFalse { test: 5, offset: 3 },
        Op::LoadConst { dst: 3, index: 0 },
        Op::LoadConst { dst: 4, index: 2 },
        Op::TailCallMachine { base: 3, args: 2, op: MachineOp::MarkValue },
        Op::LoadConst { dst: 3, index: 0 },
        Op::Move { dst: 4, src: 1 },
        Op::NewClosure { dst: 5, count: 1, code: 7 },
        Op::TailCallRequest { base: 3, args: 3, request: Request::WithMark },
    ];
    let again = [
        Op::LoadUpvalue { dst: 2, index: 0 },
        Op::LoadUpvalue { dst: 4, index: 1 },
        Op::LoadConst { dst: 5, index: 4 },
        Op::Intrinsic { base: 4, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::TailCall { base: 2, args: 1 },
    ];
    let mut arena = Arena::new(1 << 20, 0);
    let machine = arena.mutate(|mc| {
        let constants = table(mc, &constants);
        let funcs = [(0, &[][..], &main[..]), (1, &[], &looping), (0, &[Capture::Register(0), Capture::Register(1)], &again)];
        Machine::new(mc, MIN_SEGMENT, closure(mc, module(mc, &constants, &funcs)[0]), &[]).unwrap()
    });
    assert_eq!(finish(&mut arena, machine).map(|(v, _)| v), Ok(vec![1]));
}

#[test]
fn deep_continuations_come_back_in_chunks() {
    // Recursively evaluates `sum` down 3,000 stack frames and captures the entire multi-chunk continuation `k` at the base case.
    // The driver routine then resumes `(k 1000)`, verifying that continuations spanning multiple stack chunks are captured and restored correctly.
    let sum = [
        Op::LoadConst { dst: 3, index: 0 },
        Op::Move { dst: 4, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
        Op::LoadAcc { dst: 5 },
        Op::JumpIfFalse { test: 5, offset: 3 },
        Op::LoadConst { dst: 6, index: 6 },
        Op::NewClosure { dst: 7, count: 1, code: 10 },
        Op::TailCallRequest { base: 6, args: 2, request: Request::Capture },
        Op::LoadConst { dst: 4, index: 1 },
        Op::Move { dst: 3, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 9 },
        Op::Move { dst: 8, src: 0 },
        Op::Call { base: 8, args: 1 },
        Op::LoadAcc { dst: 4 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::Return { src: 3 },
    ];
    let keep = [
        Op::LoadUpvalue { dst: 3, index: 0 },
        Op::Move { dst: 4, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: SetBox.to_u16() },
        Op::LoadConst { dst: 4, index: 0 },
        Op::Return { src: 4 },
    ];
    let main = [
        Op::LoadConst { dst: 2, index: 2 },
        Op::Intrinsic { base: 2, args: 1, intrinsic: MakeBox.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 0 },
        Op::Intrinsic { base: 2, args: 1, intrinsic: MakeBox.to_u16() },
        Op::LoadAcc { dst: 4 },
        Op::LoadConst { dst: 7, index: 6 },
        Op::NewClosure { dst: 8, count: 2, code: 8 },
        Op::LoadConst { dst: 10, index: 3 },
        Op::CallRequest { base: 7, args: 4, request: Request::CallWithPrompt },
        Op::LoadAcc { dst: 2 },
        Op::Intrinsic { base: 4, args: 1, intrinsic: Unbox.to_u16() },
        Op::LoadAcc { dst: 5 },
        Op::LoadConst { dst: 6, index: 4 },
        Op::Intrinsic { base: 5, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 6 },
        Op::Move { dst: 5, src: 4 },
        Op::Intrinsic { base: 5, args: 2, intrinsic: SetBox.to_u16() },
        Op::Move { dst: 5, src: 6 },
        Op::LoadConst { dst: 6, index: 4 },
        Op::Intrinsic { base: 5, args: 2, intrinsic: Eq.to_u16() },
        Op::LoadAcc { dst: 5 },
        Op::JumpIfFalse { test: 5, offset: 4 },
        Op::Intrinsic { base: 3, args: 1, intrinsic: Unbox.to_u16() },
        Op::LoadAcc { dst: 7 },
        Op::LoadConst { dst: 8, index: 5 },
        Op::TailCall { base: 7, args: 1 },
        Op::Return { src: 2 },
    ];
    let handler = [Op::LoadConst { dst: 3, index: 0 }, Op::Return { src: 3 }];
    let mut arena = Arena::new(1 << 24, 0);
    let machine = arena.mutate(|mc| {
        let tag = Value::object(mc, Tag::new(mc, Value::VOID).unwrap());
        let constants = [fix(0), fix(-1), Value::FALSE, fix(3000), fix(1), fix(1000), tag];
        let funcs: [Func<'_>; 4] =
            [(0, &[], &main), (-1, &[], &handler), (1, &[Capture::Register(3)], &sum), (1, &[Capture::Upvalue(0)], &keep)];
        let codes = module(mc, &constants, &funcs);
        Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap()
    });
    assert_eq!(finish(&mut arena, machine).map(|(v, _)| v), Ok(vec![4_502_500]));
}

#[test]
fn call_cc_from_the_prelude() {
    // Standard `call/cc` test verifying that calling continuation `(k 5)` aborts the intervening computation `(+ 100 ...)`:
    // `(+ 1 (call/cc (lambda (k) (+ 100 (k 5)))))` evaluates to 6.
    let main = [
        Op::LoadUpvalue { dst: 4, index: CALL_CC },
        Op::NewClosure { dst: 5, count: 1, code: 4 },
        Op::Call { base: 4, args: 1 },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 0 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let f = [
        Op::LoadConst { dst: 6, index: 1 },
        Op::Move { dst: 5, src: 1 },
        Op::Call { base: 5, args: 1 },
        Op::LoadAcc { dst: 4 },
        Op::LoadConst { dst: 3, index: 2 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::Return { src: 3 },
    ];
    assert_eq!(prelude_call(&[1, 5, 100], &[(0, &[], &main), (1, &[], &f)]), [6]);

    // Tests re-entering a `call/cc` continuation multiple times:
    // `(let ((n (box 0)) (kb (box 0))) (let ((v (call/cc (lambda (c) (set-box! kb c) 0)))) (set-box! n (+ (unbox n) 1)) (if (eq? (unbox n) 3) v ((unbox kb) (+ v 10)))))`.
    // Re-invokes `kb` until the mutation counter `n` reaches 3, accumulating the result.
    let reenter = [
        Op::LoadConst { dst: 2, index: 0 },
        Op::Intrinsic { base: 2, args: 1, intrinsic: MakeBox.to_u16() },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 1 },
        Op::Intrinsic { base: 2, args: 1, intrinsic: MakeBox.to_u16() },
        Op::LoadAcc { dst: 4 },
        Op::LoadUpvalue { dst: 6, index: CALL_CC },
        Op::NewClosure { dst: 7, count: 1, code: 6 },
        Op::Call { base: 6, args: 1 },
        Op::LoadAcc { dst: 5 },
        Op::Intrinsic { base: 3, args: 1, intrinsic: Unbox.to_u16() },
        Op::LoadAcc { dst: 8 },
        Op::LoadConst { dst: 9, index: 2 },
        Op::Intrinsic { base: 8, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 9 },
        Op::Move { dst: 8, src: 3 },
        Op::Intrinsic { base: 8, args: 2, intrinsic: SetBox.to_u16() },
        Op::Move { dst: 8, src: 9 },
        Op::LoadConst { dst: 9, index: 3 },
        Op::Intrinsic { base: 8, args: 2, intrinsic: Eq.to_u16() },
        Op::LoadAcc { dst: 8 },
        Op::JumpIfFalse { test: 8, offset: 1 },
        Op::Return { src: 5 },
        Op::Move { dst: 8, src: 5 },
        Op::LoadConst { dst: 9, index: 4 },
        Op::Intrinsic { base: 8, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 12 },
        Op::Intrinsic { base: 4, args: 1, intrinsic: Unbox.to_u16() },
        Op::LoadAcc { dst: 11 },
        Op::TailCall { base: 11, args: 1 },
    ];
    let keep = [
        Op::LoadUpvalue { dst: 3, index: 0 },
        Op::Move { dst: 4, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: SetBox.to_u16() },
        Op::LoadConst { dst: 4, index: 0 },
        Op::Return { src: 4 },
    ];
    assert_eq!(prelude_call(&[0, 0, 1, 3, 10], &[(0, &[], &reenter), (1, &[Capture::Register(4)], &keep)]), [20]);
}

#[test]
fn exceptions_from_the_prelude() {
    use Capture::Upvalue;
    // `(+ 1 (guard (lambda () (+ 100 (raise 5))) (lambda (e) (+ e 10))))` returns 16. The guard leaves the thunk, and the handler's value takes its place.
    let main = [
        Op::LoadUpvalue { dst: 4, index: GUARD },
        Op::NewClosure { dst: 5, count: 2, code: 5 },
        Op::Call { base: 4, args: 2 },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 3 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let thunk = [
        Op::LoadUpvalue { dst: 4, index: 0 },
        Op::LoadConst { dst: 5, index: 0 },
        Op::Call { base: 4, args: 1 },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 2 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let handler = [Op::Move { dst: 3, src: 1 }, Op::LoadConst { dst: 4, index: 1 }, Op::TailIntrinsic { base: 3, args: 2, intrinsic: Add.to_u16() }];
    let funcs = [(0, &[][..], &main[..]), (0, &[Upvalue(RAISE)], &thunk), (1, &[], &handler)];
    assert_eq!(prelude_call(&[5, 10, 100, 1], &funcs), [16]);

    // `(guard (lambda () (+ 1 (guard (lambda () (+ 1 (raise 5))) (lambda (e) (raise (+ e 1)))))) (lambda (e) (+ e 1000)))` returns 1006.
    // A raise in the handler of a guard goes to the guard outside it.
    let main = [Op::LoadUpvalue { dst: 2, index: GUARD }, Op::NewClosure { dst: 3, count: 2, code: 4 }, Op::TailCall { base: 2, args: 2 }];
    let outer_thunk = [
        Op::LoadUpvalue { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 2, code: 6 },
        Op::Call { base: 3, args: 2 },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 1 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let outer_handler = [Op::Move { dst: 3, src: 1 }, Op::LoadConst { dst: 4, index: 0 }, Op::TailIntrinsic { base: 3, args: 2, intrinsic: Add.to_u16() }];
    let inner_thunk = [
        Op::LoadUpvalue { dst: 3, index: 0 },
        Op::LoadConst { dst: 4, index: 2 },
        Op::Call { base: 3, args: 1 },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 1 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 2 },
        Op::Return { src: 2 },
    ];
    let inner_handler = [
        Op::Move { dst: 4, src: 1 },
        Op::LoadConst { dst: 5, index: 1 },
        Op::Intrinsic { base: 4, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 5 },
        Op::LoadUpvalue { dst: 4, index: 0 },
        Op::TailCall { base: 4, args: 1 },
    ];
    let funcs = [
        (0, &[][..], &main[..]),
        (0, &[Upvalue(GUARD), Upvalue(RAISE)], &outer_thunk),
        (1, &[], &outer_handler),
        (0, &[Upvalue(1)], &inner_thunk),
        (1, &[Upvalue(1)], &inner_handler),
    ];
    assert_eq!(prelude_call(&[1000, 1, 5], &funcs), [1006]);

    // A VM fault, such as `(car 5)` on a non-pair, becomes a condition object, and the guard passes it to its handler:
    // `(call/cc (lambda (k) (guard (lambda () (car 5)) k)))`.
    let f = [
        Op::LoadUpvalue { dst: 3, index: 0 },
        Op::NewClosure { dst: 4, count: 1, code: 3 },
        Op::Move { dst: 5, src: 1 },
        Op::TailCall { base: 3, args: 2 },
    ];
    let body = [Op::LoadConst { dst: 2, index: 0 }, Op::TailIntrinsic { base: 2, args: 1, intrinsic: Car.to_u16() }];
    let main = [Op::LoadUpvalue { dst: 2, index: CALL_CC }, Op::NewClosure { dst: 3, count: 1, code: 2 }, Op::TailCall { base: 2, args: 1 }];
    prelude_outcome(&[5], &[(0, &[], &main), (1, &[Upvalue(GUARD)], &f), (0, &[], &body)], |mc, outcome| {
        let Outcome::Done(value) = outcome else { panic!("{outcome:?}") };
        assert_eq!(fault(mc, value), Fault::WrongType);
    });

    // Executing `(raise 5)` with no guard terminates the run and returns `Outcome::Raised(5)`.
    let main = [Op::LoadUpvalue { dst: 2, index: RAISE }, Op::LoadConst { dst: 3, index: 0 }, Op::TailCall { base: 2, args: 1 }];
    prelude_outcome(&[5], &[(0, &[], &main)], |_, outcome| assert_eq!(outcome, Outcome::Raised(fix(5))));
}

#[test]
fn faults_go_to_the_raise_handler() {
    // Triggering a fault via `(car 5)` without an installed exception handler terminates execution, yielding `Outcome::Raised` containing a `Fault::WrongType` condition.
    let main = [Op::LoadConst { dst: 2, index: 0 }, Op::TailIntrinsic { base: 2, args: 1, intrinsic: Car.to_u16() }];
    outcome(&[5], &[(0, &[], &main)], |mc, outcome| {
        let Outcome::Raised(value) = outcome else { panic!("{outcome:?}") };
        assert_eq!(fault(mc, value), Fault::WrongType);
    });

    // A guard whose handler is not a procedure faults with `Fault::NotProcedure` when it catches.
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let constants = table(mc, &[5]);
        let thunk = guarded(mc, fix(3), closure(mc, module(mc, &constants, &[(0, &[], &main)])[0]));
        let mut machine = Machine::new(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        let Outcome::Raised(value) = to_end(mc, &mut machine).unwrap() else { panic!() };
        assert_eq!(fault(mc, value), Fault::NotProcedure);
    });

    // When a fault occurs within a nested call frame, the guard leaves the faulting frames, and the handler's value takes the place of the thunk's.
    let caller = [
        Op::NewClosure { dst: 3, count: 1, code: 4 },
        Op::Call { base: 3, args: 0 },
        Op::LoadAcc { dst: 3 },
        Op::LoadConst { dst: 2, index: 1 },
        Op::TailIntrinsic { base: 2, args: 2, intrinsic: Add.to_u16() },
    ];
    let handler = [Op::LoadConst { dst: 4, index: 2 }, Op::Return { src: 4 }];
    arena.mutate(|mc| {
        let constants = table(mc, &[5, 10, 32]);
        let codes = module(mc, &constants, &[(0, &[], &caller), (0, &[], &main), (1, &[], &handler)]);
        let thunk = guarded(mc, closure(mc, codes[2]), closure(mc, codes[0]));
        let mut machine = Machine::new(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        assert_eq!(to_end(mc, &mut machine).unwrap(), Outcome::Done(fix(32)));
    });
}

#[test]
fn equal_spends_fuel_as_it_goes() {
    // Structural equality comparison followed by an unconditional jump instruction:
    // `(let ((same (equal? v w))) (begin) same)`.
    let main = [
        Op::LoadConst { dst: 2, index: 0 },
        Op::LoadConst { dst: 3, index: 1 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Intrinsic::Equal.to_u16() },
        Op::LoadAcc { dst: 4 },
        Op::Jump { offset: 0 },
        Op::Return { src: 4 },
    ];
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let vectors = Vectors::new(mc);
        let items: Vec<_> = (0..10_240).map(fix).collect();
        let codes = module(mc, &[vectors.from_slice(&items).unwrap().value(mc), vectors.from_slice(&items).unwrap().value(mc)], &[(0, &[], &main)]);
        // The compared vector structures contain 10,241 total elements, which consumes 10 fuel units (1 unit per 1,024 elements), plus 1 unit for the element left over, plus 1 fuel unit for the jump instruction (12 fuel units total).
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        assert_eq!(to_end(mc, &mut machine).unwrap(), Outcome::Done(Value::TRUE));
        assert_eq!(machine.fuel(), u64::MAX - 12);

        // With less than 12 fuel units allocated (e.g. 9), comparison halts mid-execution with `Fault::OutOfFuel`, transitioning the task to finished so further runs return `Fault::Finished`.
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        machine.set_fuel(9);
        assert_eq!(to_end(mc, &mut machine), Err(Fault::OutOfFuel));
        assert_eq!(machine.run(mc), Err(Fault::Finished));

        // The comparison and the jump spend 12 units. A collection step is due here, so the machine pauses at the jump. A machine that pauses must have fuel left to continue. With 13 units it finishes with one unit left.
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        machine.set_fuel(13);
        assert_eq!(to_end(mc, &mut machine).unwrap(), Outcome::Done(Value::TRUE));
        assert_eq!(machine.fuel(), 1);
    });
}

#[test]
fn a_branch_whose_test_ends_the_step_runs_it_once() {
    // Evaluates `(if (make-string-builder 400000) 400000 0)`.
    // Allocating the 400,000-byte builder exhausts available arena memory, causing the execution step to pause at the branch instruction;
    // resuming execution steps past the branch without re-executing the condition allocation.
    let main = [
        Op::LoadConst { dst: 2, index: 0 },
        Op::LoadConst { dst: 3, index: 1 },
        Op::BranchIntrinsic1 { a: 2, intrinsic: Intrinsic::MakeStringBuilder.to_u16(), branch_if: true, offset: 1 },
        Op::Return { src: 3 },
        Op::Return { src: 2 },
    ];
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let codes = module(mc, &[fix(400_000), fix(0)], &[(0, &[], &main)]);
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        assert_eq!(machine.run(mc), Ok(Outcome::Paused));
        assert_eq!(machine.run(mc), Ok(Outcome::Done(fix(400_000))));
    });
}

#[test]
fn running_out_of_fuel_finishes_the_task() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let codes = module(mc, &[fix(0), fix(-1)], &[(1, &[], SUM)]);
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[fix(3000)]).unwrap();
        machine.set_fuel(2000);
        assert_eq!(to_end(mc, &mut machine), Err(Fault::OutOfFuel));
        assert_eq!(machine.fuel(), 0);
        assert_eq!(machine.run(mc), Err(Fault::Finished));
    });
}

#[test]
fn module_variables_are_checked_until_defined() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let instance = Modules(mc).make(Value::FALSE, &[fix(0), fix(1)]).unwrap();
        let constants = [Value::VOID, fix(5), fix(6)];
        let funcs: [Func<'_>; 6] = [
            (0, &[], &[Op::LoadSlotChecked { dst: 2, slot: 0 }, Op::Return { src: 2 }]),
            (0, &[], &[Op::LoadConst { dst: 2, index: 1 }, Op::StoreSlotChecked { src: 2, slot: 0 }, Op::Return { src: 2 }]),
            (
                0,
                &[],
                &[
                    Op::LoadConst { dst: 2, index: 1 },
                    Op::StoreSlot { src: 2, slot: 1 },
                    Op::LoadSlot { dst: 3, slot: 1 },
                    Op::LoadConst { dst: 2, index: 2 },
                    Op::StoreSlotChecked { src: 2, slot: 1 },
                    Op::LoadSlotChecked { dst: 4, slot: 1 },
                    Op::ReturnValues { src: 3, count: 2 },
                ],
            ),
            (0, &[], &[Op::LoadSlot { dst: 2, slot: 2 }, Op::Return { src: 2 }]),
            (0, &[], &[Op::StoreSlot { src: 1, slot: 2 }, Op::Return { src: 1 }]),
            (0, &[], &[Op::LoadSlotChecked { dst: 2, slot: 0 }, Op::Return { src: 2 }]),
        ];
        let mut codes = module_in(mc, Some(instance), &constants, &funcs);
        // Bytecode executed outside any module scope contains no module-level variable definitions.
        codes[5] = module(mc, &constants, &funcs[5..])[0];
        assert_eq!(run(mc, codes[0], &[]), Err(Fault::Unbound));
        assert_eq!(run(mc, codes[1], &[]), Err(Fault::Unbound));
        assert_eq!(run(mc, codes[2], &[]), Ok(vec![5, 6]));
        let slots = crate::objects::ModuleFields::items(instance, mc);
        assert_eq!((slots.get(0), slots.get(1)), (Value::UNDEFINED, fix(6)));
        for code in &codes[3..] {
            assert_eq!(run(mc, *code, &[]), Err(Fault::Malformed));
        }
    });
}


// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Implements `(call-with f x)` of `calc`: tail-invokes procedure `f` with argument `x`.
fn call_with<'s, 'gc>(cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    Ok(Reply::Call(args.get(0).unwrap(), Pairs::new(cx.mc()).list(&[args.get(1).unwrap()])?))
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn raise_host<'s, 'gc>(_: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    Ok(Reply::Raise(args.get(0).unwrap()))
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Implements `defer` of `calc`, which yields its argument to the host and waits for it.
fn defer_host<'s, 'gc>(cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    Ok(Reply::HostYield(Pairs::new(cx.mc()).list(&[args.get(0).unwrap()])?))
}

/// The data of an external reference in these tests. It notes when it is dropped.
struct Dropped(std::rc::Rc<std::cell::Cell<bool>>);

impl Drop for Dropped {
    fn drop(&mut self) {
        self.0.set(true);
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
type State = (Dropped, std::cell::Cell<i64>);

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// `Value::VALUES`, the marker the accumulator holds for several values, is not a value. A host cannot return it or pass it to a machine.
#[test]
fn the_values_marker_is_not_a_value_a_host_can_pass() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let tail: Func<'_> = (0, &[], &[Op::TailCallIntrinsic { base: 2, args: 0, index: REPLY_MARKER }]);
        let loaded: Func<'_> = (0, &[], &[Op::CallIntrinsic { base: 2, args: 0, index: REPLY_MARKER }, Op::LoadAcc { dst: 2 }, Op::Return { src: 2 }]);
        let same: Func<'_> = (1, &[], &[Op::Return { src: 1 }]);
        let codes = module(mc, &[], &[tail, loaded, same]);
        assert_eq!(run_in::<Calc0>(mc, codes[0], &[]), Err(Fault::WrongType));
        assert_eq!(run_in::<Calc0>(mc, codes[1], &[]), Err(Fault::WrongType));
        assert!(matches!(Machine::new(mc, MIN_SEGMENT, closure(mc, codes[2]), &[Value::VALUES]), Err(Fault::WrongType)));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn a_host_yield_waits_for_the_host() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        // A reply operation that yields to the host: `(+ 1 (defer 10))`.
        let code: &[Op] = &[
            Op::LoadConst { dst: 2, index: 0 },
            Op::CallIntrinsic { base: 2, args: 1, index: DEFER },
            Op::LoadAcc { dst: 3 },
            Op::AddImm { dst: 3, a: 3, imm: 1 },
            Op::Return { src: 3 },
        ];
        let code = module(mc, &[fix(10)], &[(0, &[], code)])[0];
        let (mut machine, co) = hosted_calc(mc, code);
        let first = machine.resume_coroutine(mc, co, &[]);
        let Ok(Outcome::Yielded(yielded)) = settled(mc, &mut machine, first) else { panic!("not waiting") };
        assert_eq!(Pairs::new(mc).elements(yielded).collect::<Vec<_>>(), [fix(10)]);
        // A resume without values gives the call no values, and the addition needs one.
        let first = machine.resume_coroutine(mc, co, &[]);
        let Ok(Outcome::Raised(raised)) = settled(mc, &mut machine, first) else { panic!("not raised") };
        assert_eq!(fault(mc, raised), Fault::ValueCount);
        let (mut machine, co) = hosted_calc(mc, code);
        let first = machine.resume_coroutine(mc, co, &[]);
        assert!(matches!(settled(mc, &mut machine, first), Ok(Outcome::Yielded(_))));
        let first = machine.resume_coroutine(mc, co, &[fix(41)]);
        assert_eq!(settled(mc, &mut machine, first), Ok(Outcome::Done(fix(42))));
        assert_eq!(machine.raise_in_coroutine(mc, co, fix(1)).err(), Some(Fault::NotPending));
        let (mut machine, co) = hosted_calc(mc, code);
        let first = machine.resume_coroutine(mc, co, &[]);
        assert!(matches!(settled(mc, &mut machine, first), Ok(Outcome::Yielded(_))));
        let first = machine.raise_in_coroutine(mc, co, fix(7));
        assert_eq!(settled(mc, &mut machine, first), Ok(Outcome::Raised(fix(7))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn the_first_task_does_not_wait_for_the_host() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        // `(defer 10)` in a run of the machine's first task, alone and in a guard that returns what it catches.
        let code: &[Op] = &[Op::LoadConst { dst: 2, index: 0 }, Op::TailCallIntrinsic { base: 2, args: 1, index: DEFER }];
        let handler = [Op::Return { src: 1 }];
        let codes = module(mc, &[fix(10)], &[(0, &[], code), (1, &[], &handler)]);
        let mut machine = Machine::start(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        let Ok(Outcome::Raised(raised)) = to_end(mc, &mut machine) else { panic!("not raised") };
        assert_eq!(fault(mc, raised), Fault::NoCoroutine);
        let thunk = guarded(mc, closure(mc, codes[1]), closure(mc, codes[0]));
        let mut machine = Machine::start(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT, thunk, &[]).unwrap();
        let Ok(Outcome::Done(caught)) = to_end(mc, &mut machine) else { panic!("not caught") };
        assert_eq!(fault(mc, caught), Fault::NoCoroutine);
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn intrinsics_spend_the_machines_fuel() {
    fn call(index: u32) -> [Op; 2] {
        [Op::LoadConst { dst: 2, index }, Op::TailIntrinsic { base: 2, args: 1, index: BURN }]
    }
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let (fifty, five_hundred) = (call(0), call(1));
        let codes = module(mc, &[fix(50), fix(500)], &[(0, &[], &fifty), (0, &[], &five_hundred)]);
        // A value operation runs in its instruction, as an intrinsic does, so only what `burn` charges is spent.
        for (code, left) in [(codes[0], Some(51)), (codes[1], None)] {
            let mut machine = Machine::start(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT, closure(mc, code), &[]).unwrap();
            machine.set_fuel(101);
            let outcome = to_end(mc, &mut machine);
            match left {
                Some(left) => assert_eq!((outcome, machine.fuel()), (Ok(Outcome::Done(Value::VOID)), left)),
                None => assert_eq!(outcome, Err(Fault::OutOfFuel)),
            }
        }
    });
}

/// Applies `intrinsic` to `args` outside any machine.
fn apply<'gc>(mc: &Mutation<'gc>, intrinsic: Intrinsic, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
    intrinsic.run(mc, args, &mut crate::Fuel { run: u64::MAX, rest: 0 })
}

/// `equal?` and table lookups compare external references with the equality function of their kind. `eq?` and `eqv?` compare them by identity.
#[test]
fn external_references_are_equal_as_their_kind_says() {
    struct UserId(u64);
    static USER_ID: ExternalKind<UserId> = ExternalKind::by_value("user-id", |first, second| first.0 == second.0, |id| id.0);
    static HANDLE: ExternalKind<u64> = ExternalKind::by_identity("handle");
    fn user<'gc>(mc: &Mutation<'gc>, externals: ExternalRefs<'_, 'gc>, id: u64) -> Value<'gc> {
        externals.make(&USER_ID, UserId(id), 0, Value::NULL).unwrap().value(mc)
    }
    fn handle<'gc>(mc: &Mutation<'gc>, externals: ExternalRefs<'_, 'gc>, number: u64) -> Value<'gc> {
        externals.make(&HANDLE, number, 0, Value::NULL).unwrap().value(mc)
    }
    fn truth<'gc>(flag: bool) -> Value<'gc> {
        if flag {
            Value::TRUE
        } else {
            Value::FALSE
        }
    }
    Arena::new(1 << 24, 0).mutate(|mc| {
        let externals = ExternalRefs::new(mc);
        let (ann, again, bo) = (user(mc, externals, 7), user(mc, externals, 7), user(mc, externals, 8));
        for (first, second, equal) in [(ann, again, true), (ann, ann, true), (ann, bo, false), (ann, handle(mc, externals, 7), false), (handle(mc, externals, 7), handle(mc, externals, 7), false), (ann, fix(7), false)] {
            assert_eq!(apply(mc, Intrinsic::Equal, &[first, second]), Ok(truth(equal)));
            assert_eq!(apply(mc, Intrinsic::Eqv, &[first, second]), Ok(truth(first == second)));
            assert_eq!(apply(mc, Intrinsic::Eq, &[first, second]), Ok(truth(first == second)));
        }
        // The same holds inside other data. Lists of equal references are equal, and a table finds a key when given an equal reference.
        let (one, other) = (Pairs::new(mc).list(&[ann, bo]).unwrap(), Pairs::new(mc).list(&[again, user(mc, externals, 8)]).unwrap());
        assert_eq!(apply(mc, Intrinsic::Equal, &[one, other]), Ok(Value::TRUE));
        let table = apply(mc, Intrinsic::MakeTableOf, &[ann, fix(1), handle(mc, externals, 7), fix(2)]).unwrap();
        assert_eq!(apply(mc, Intrinsic::TableRef, &[table, again, Value::FALSE]), Ok(fix(1)));
        assert_eq!(apply(mc, Intrinsic::TableRef, &[table, handle(mc, externals, 7), Value::FALSE]), Ok(Value::FALSE));
        assert_eq!(apply(mc, Intrinsic::TableHas, &[table, bo]), Ok(Value::FALSE));
        let same_entries = apply(mc, Intrinsic::MakeTableOf, &[fix(0), again]).unwrap();
        assert_eq!(apply(mc, Intrinsic::Equal, &[apply(mc, Intrinsic::MakeTableOf, &[fix(0), ann]).unwrap(), same_entries]), Ok(Value::TRUE));
    });
}

#[test]
fn external_references_tell_their_kind() {
    static USER_ID: ExternalKind<u64> = ExternalKind::by_identity("user-id");
    Arena::new(1 << 24, 0).mutate(|mc| {
        let user = ExternalRefs::new(mc).make(&USER_ID, 7, 0, Value::NULL).unwrap().value(mc);
        let name = ragwort_types::symbol::Symbols::of_arena(mc).unwrap().intern_str(&ragwort_types::string::Strings::new(mc), "user-id").unwrap().value(mc);
        assert_eq!(apply(mc, Intrinsic::IsExternal, &[user]), Ok(Value::TRUE));
        assert_eq!(Intrinsic::ExternalKind.run(mc, &[user], &mut crate::Fuel { run: u64::MAX, rest: 0 }), Ok(name));
        for other in [fix(7), name, Value::NULL] {
            assert_eq!(apply(mc, Intrinsic::IsExternal, &[other]), Ok(Value::FALSE));
            assert_eq!(Intrinsic::ExternalKind.run(mc, &[other], &mut crate::Fuel { run: u64::MAX, rest: 0 }), Err(Fault::WrongType));
        }
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn external_refs_hold_the_hosts_data_and_trace_their_value() {
    fn call(index: u32) -> [Op; 2] {
        [Op::LoadConst { dst: 2, index }, Op::TailIntrinsic { base: 2, args: 1, index: COUNT }]
    }
    let dropped = std::rc::Rc::new(std::cell::Cell::new(false));
    let mut arena = Arena::new(1 << 24, 1);
    arena.mutate(|mc| {
        let state: State = (Dropped(dropped.clone()), std::cell::Cell::new(0));
        static STATE: ExternalKind<State> = ExternalKind::by_identity("state");
        let external = ExternalRefs::new(mc).make(&STATE, state, 0, list(mc, &[1, 2])).unwrap();
        mc.set_root(0, external.value(mc));
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let external = mc.root(0);
        let (counted, wrong) = (call(0), call(1));
        let codes = module(mc, &[external, fix(3)], &[(0, &[], &counted), (0, &[], &wrong)]);
        assert_eq!((run_in::<Calc0>(mc, codes[0], &[]), run_in::<Calc0>(mc, codes[0], &[])), (Ok(vec![1]), Ok(vec![2])));
        assert_eq!(run_in::<Calc0>(mc, codes[1], &[]), Err(Fault::WrongType));
        assert_eq!(items(mc, ExternalRef::of(external).unwrap().kept(mc)), [1, 2]);
        assert!(ExternalRef::of(external).unwrap().data::<i64>(mc).is_none());
        mc.set_root(0, Value::NULL);
    });
    assert!(!dropped.get());
    arena.collect();
    arena.collect();
    assert!(dropped.get());
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// A coroutine that is waiting for its host does not resume while a collection step is due. The answer it was given is kept, and the next run delivers it.
#[test]
fn a_waiting_machine_pauses_for_the_collector_and_keeps_its_answer() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        // `(+ 1 (defer 10))`
        let code: &[Op] = &[
            Op::LoadConst { dst: 2, index: 0 },
            Op::CallIntrinsic { base: 2, args: 1, index: DEFER },
            Op::LoadAcc { dst: 3 },
            Op::AddImm { dst: 3, a: 3, imm: 1 },
            Op::Return { src: 3 },
        ];
        let code = module(mc, &[fix(10)], &[(0, &[], code)])[0];
        let mut waiting = [0; 3].map(|_| {
            let (mut machine, co) = hosted_calc(mc, code);
            let first = machine.resume_coroutine(mc, co, &[]);
            assert!(matches!(settled(mc, &mut machine, first), Ok(Outcome::Yielded(_))));
            (machine, co)
        });
        // Allocate until a collection step is due.
        let mut made = Value::NULL;
        while !mc.step_due() {
            made = Pairs::new(mc).cons(Value::TRUE, made).unwrap().value(mc);
        }
        let [(replied, replied_co), (raised, raised_co), (answered_twice, answered_twice_co)] = &mut waiting;
        assert_eq!(replied.resume_coroutine(mc, *replied_co, &[fix(41)]), Ok(Outcome::Paused));
        assert_eq!(replied.run(mc), Ok(Outcome::Done(fix(42))));
        assert_eq!(raised.raise_in_coroutine(mc, *raised_co, fix(7)), Ok(Outcome::Paused));
        assert_eq!(raised.run(mc), Ok(Outcome::Raised(fix(7))));
        // A second answer is refused while the first is kept.
        assert_eq!(answered_twice.raise_in_coroutine(mc, *answered_twice_co, fix(7)), Ok(Outcome::Paused));
        assert_eq!(answered_twice.raise_in_coroutine(mc, *answered_twice_co, fix(8)), Err(Fault::NotPending));
        assert_eq!(answered_twice.run(mc), Ok(Outcome::Raised(fix(7))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn what_the_host_raises_goes_to_the_raise_handler() {
    fn call(operation: u16) -> [Op; 3] {
        [Op::LoadConst { dst: 2, index: 0 }, Op::CallIntrinsic { base: 2, args: 1, index: operation }, Op::Return { src: 2 }]
    }
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let (raising, deferring) = (call(CALC_RAISE), call(DEFER));
        let handler = [Op::Return { src: 1 }];
        let codes = module(mc, &[fix(1)], &[(0, &[], &raising), (0, &[], &deferring), (1, &[], &handler)]);
        // The guard's handler returns the raised value.
        for (code, raised) in [(codes[0], fix(1)), (codes[1], fix(7))] {
            let thunk = guarded(mc, closure(mc, codes[2]), closure(mc, code));
            let mut machine = Machine::empty(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT).unwrap();
            let co = Machine::make_coroutine(mc, thunk).unwrap();
            let first = machine.resume_coroutine(mc, co, &[]);
            let mut outcome = settled(mc, &mut machine, first).unwrap();
            if let Outcome::Yielded(_) = outcome {
                let first = machine.raise_in_coroutine(mc, co, raised);
                outcome = settled(mc, &mut machine, first).unwrap();
            }
            assert_eq!(outcome, Outcome::Done(raised));
        }
    });
}

/// Creates the bytecode of a function of no arguments from `ops` and `constants`. If `keys` is `Some`, the code has one hint for each key.
fn hinted<'gc>(mc: &Mutation<'gc>, constants: &[Value<'gc>], ops: &[Op], keys: Option<&[Value<'gc>]>) -> Gc<'gc, Bytecode> {
    let frozen_ops = mc.frozen(Box::from(ops)).unwrap();
    let captures = mc.frozen(Box::<[Capture]>::from([])).unwrap();
    let hints = keys.map(|keys| {
        let hints = crate::objects::Hints::new(mc, crate::objects::HINT_SLOTS * keys.len(), Value::FALSE).unwrap();
        for (number, &key) in keys.iter().enumerate() {
            crate::objects::HintsFields::items(hints, mc).set(mc, crate::objects::HINT_SLOTS * number + crate::objects::HINT_KEY, key);
        }
        hints
    });
    let code = Bytecode::new(mc, frozen_ops, Value::VOID, captures, 0, None, Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, hints, None, None).unwrap();
    code.set_constants(mc, Vectors::new(mc).immutable_from_slice(constants).unwrap().value(mc));
    code
}

fn ended<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Result<Outcome<'gc>, Fault> {
    let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, code), &[]).unwrap();
    to_end(mc, &mut machine)
}

/// Runs `code` and returns the fault it ends with. The fault is either raised in the program as a condition or returned as the machine's error.
fn failed<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Fault {
    match ended(mc, code) {
        Ok(Outcome::Raised(condition)) => fault(mc, condition),
        Err(stopped) => stopped,
        outcome => panic!("{outcome:?}"),
    }
}

/// A hinted table instruction takes its key from its hint. It searches for the key the first time and writes the entry position into the hint. Code that refers to a hint it does not have is malformed.
#[test]
fn hinted_table_instructions_keep_where_a_key_was_found() {
    fn read(hint: u16) -> [Op; 4] {
        [Op::LoadConst { dst: 2, index: 0 }, Op::LoadConst { dst: 4, index: 1 }, Op::TableRefOrHinted { dst: 5, table: 2, default: 4, hint }, Op::Return { src: 5 }]
    }
    fn read_plain(hint: u16) -> [Op; 3] {
        [Op::LoadConst { dst: 2, index: 0 }, Op::TableRefHinted { dst: 5, table: 2, hint }, Op::Return { src: 5 }]
    }
    fn word<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, hint: usize) -> i64 {
        crate::objects::HintsFields::items(code.hints(mc).unwrap(), mc).get(crate::objects::HINT_SLOTS * hint + 1).as_fixnum().unwrap_or(0)
    }
    let write = [
        Op::LoadConst { dst: 2, index: 0 },
        Op::LoadConst { dst: 4, index: 1 },
        Op::TableSetHinted { dst: 5, table: 2, value: 4, hint: 1 },
        Op::TableRefOrHinted { dst: 6, table: 2, default: 2, hint: 0 },
        Op::Return { src: 6 },
    ];
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let table = ragwort_types::table::Tables::new(mc).make().unwrap();
        for key in 0..8 {
            table.set(mc, fix(key), fix(key * 10)).unwrap();
        }
        // The table has the key 7 at position 7, and does not have the key 99. Constant 1 is the default of the reads and the value of the write.
        let constants = [table.value(mc), fix(-1)];
        let found = hinted(mc, &constants, &read(0), Some(&[fix(7)]));
        assert_eq!((word(mc, found, 0), ended(mc, found), word(mc, found, 0)), (0, Ok(Outcome::Done(fix(70))), 7));
        // The second run reads the entry at the hinted position.
        assert_eq!((ended(mc, found), word(mc, found, 0)), (Ok(Outcome::Done(fix(70))), 7));
        // A read of a key that the table does not have returns the default and leaves the hint unchanged.
        let missing = hinted(mc, &constants, &read(1), Some(&[fix(7), fix(99)]));
        assert_eq!((ended(mc, missing), word(mc, missing, 1)), (Ok(Outcome::Done(fix(-1))), 0));
        // The form without a default register returns `#f` for a key that the table does not have.
        let plain = hinted(mc, &constants, &read_plain(0), Some(&[fix(7)]));
        assert_eq!((ended(mc, plain), ended(mc, plain), word(mc, plain, 0)), (Ok(Outcome::Done(fix(70))), Ok(Outcome::Done(fix(70))), 7));
        let plain_missing = hinted(mc, &constants, &read_plain(1), Some(&[fix(7), fix(99)]));
        assert_eq!((ended(mc, plain_missing), word(mc, plain_missing, 1)), (Ok(Outcome::Done(Value::FALSE)), 0));
        // A write sets the entry's value and keeps its position. A read of the same key through another hint returns the new value.
        let written = hinted(mc, &constants, &write, Some(&[fix(7), fix(7)]));
        assert_eq!((ended(mc, written), word(mc, written, 1), word(mc, written, 0), table.get(mc, fix(7))), (Ok(Outcome::Done(fix(-1))), 7, 7, Ok(Some(fix(-1)))));
        // An operand that is not a table is a type error. It is detected before the hint is read.
        let not_a_table = hinted(mc, &[fix(1), fix(-1)], &read(0), Some(&[fix(7)]));
        assert_eq!(failed(mc, not_a_table), Fault::WrongType);
        // Code with no hints, or with too few, is malformed.
        assert_eq!(failed(mc, hinted(mc, &constants, &read(0), None)), Fault::Malformed);
        assert_eq!(failed(mc, hinted(mc, &constants, &read(1), Some(&[fix(7)]))), Fault::Malformed);
        assert_eq!(failed(mc, hinted(mc, &constants, &read_plain(1), Some(&[fix(7)]))), Fault::Malformed);
        assert_eq!(failed(mc, hinted(mc, &constants, &write, Some(&[fix(7)]))), Fault::Malformed);
    });
}

/// Comparing two tables looks up each key of the first table in the second. Hashing and comparing a string key reads all its characters, and `equal?` spends fuel for that work.
#[test]
fn equal_spends_fuel_for_the_string_keys_of_tables() {
    let main = [
        Op::LoadConst { dst: 2, index: 0 },
        Op::LoadConst { dst: 3, index: 1 },
        Op::Intrinsic { base: 2, args: 2, intrinsic: Intrinsic::Equal.to_u16() },
        Op::LoadAcc { dst: 4 },
        Op::Jump { offset: 0 },
        Op::Return { src: 4 },
    ];
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let long = "k".repeat(1 << 20);
        let mut tables = Vec::new();
        for _ in 0..2 {
            let table = ragwort_types::table::Tables::new(mc).make().unwrap();
            let key = ragwort_types::string::from_str(&ragwort_types::string::Strings::new(mc), &long).unwrap().value();
            table.set(mc, key, fix(1)).unwrap();
            tables.push(table.value(mc));
        }
        let codes = module(mc, &tables, &[(0, &[], &main)]);
        // The comparisons are: the two tables (1), a key of 2^20 characters counted as one comparison for every 8 characters (131,072), and the key's value (1). These 131,074 comparisons cost 128 units of fuel, and one more for the 2 comparisons left over. The jump costs one more unit.
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        assert_eq!(to_end(mc, &mut machine).unwrap(), Outcome::Done(Value::TRUE));
        assert_eq!(machine.fuel(), u64::MAX - 130);
        let mut machine = Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap();
        machine.set_fuel(100);
        assert_eq!(to_end(mc, &mut machine), Err(Fault::OutOfFuel));
    });
}

/// The calls of a case procedure that `a_case_procedure_runs_the_first_clause_that_takes_the_arguments` makes from code: `(f a b)` and
/// `(f a)` from a frame, and `(f a b)` in tail position. Function 0 of the module is the case procedure.
const CALLERS: [Func<'static>; 3] = [
    (2, &[], &[Op::NewClosure { dst: 4, count: 1, code: 0 }, Op::Move2 { dst1: 5, src1: 1, dst2: 6, src2: 2 }, Op::Call { base: 4, args: 2 }, Op::LoadAcc { dst: 4 }, Op::Return { src: 4 }]),
    (1, &[], &[Op::NewClosure { dst: 3, count: 1, code: 0 }, Op::Move { dst: 4, src: 1 }, Op::Call { base: 3, args: 1 }, Op::LoadAcc { dst: 3 }, Op::Return { src: 3 }]),
    (2, &[], &[Op::NewClosure { dst: 4, count: 1, code: 0 }, Op::Move2 { dst1: 5, src1: 1, dst2: 6, src2: 2 }, Op::TailCall { base: 4, args: 2 }]),
];

#[test]
fn a_case_procedure_runs_the_first_clause_that_takes_the_arguments() {
    // `(case-lambda [(a) (identity a)] [(a b) (+ a b)] [(a b c . rest) rest])`. The first clause makes a call. Its frame has the link
    // past the parameters of the widest clause, as every frame of the procedure has, so the call starts above it.
    let case = [
        Op::Move { dst: 7, src: 1 },
        Op::NewClosure { dst: 6, count: 1, code: 4 },
        Op::Call { base: 6, args: 1 },
        Op::LoadAcc { dst: 6 },
        Op::Return { src: 6 },
        Op::TailIntrinsic { base: 1, args: 2, intrinsic: Add.to_u16() },
        Op::Return { src: 4 },
    ];
    let identity: Func<'_> = (1, &[], &[Op::Return { src: 1 }]);
    let tail_apply: Func<'_> = (3, &[], &[Op::TailCallRequest { base: 1, args: 3, request: Request::Apply }]);
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let codes = module(mc, &[], &[(1, &[], &case), CALLERS[0], CALLERS[1], CALLERS[2], identity, tail_apply]);
        with_clauses(mc, codes[0], &[Clause { arity: 1, pc: 0 }, Clause { arity: 2, pc: 5 }, Clause { arity: -4, pc: 6 }]);
        let procedure = closure(mc, codes[0]);
        // Calls that the machine starts.
        assert_eq!(run(mc, codes[0], &[fix(7)]), Ok(vec![7]));
        assert_eq!(run(mc, codes[0], &[fix(1), fix(2)]), Ok(vec![3]));
        assert_eq!(run(mc, codes[0], &[fix(1), fix(2), fix(3), fix(4), fix(5)]), Ok(vec![45]));
        assert_eq!(run(mc, codes[0], &[]), Err(Fault::Arity));
        // Calls from code, in a frame and in tail position.
        assert_eq!(run(mc, codes[1], &[fix(1), fix(2)]), Ok(vec![3]));
        assert_eq!(run(mc, codes[2], &[fix(7)]), Ok(vec![7]));
        assert_eq!(run(mc, codes[3], &[fix(1), fix(2)]), Ok(vec![3]));
        // Calls through `apply`, with some arguments in a list.
        assert_eq!(run(mc, codes[5], &[procedure, fix(1), list(mc, &[2])]), Ok(vec![3]));
        assert_eq!(run(mc, codes[5], &[procedure, fix(7), Value::NULL]), Ok(vec![7]));
        assert_eq!(run(mc, codes[5], &[procedure, fix(1), list(mc, &[2, 3, 4, 5])]), Ok(vec![45]));
        assert_eq!(run(mc, codes[5], &[procedure, fix(1), fix(2)]), Err(Fault::WrongType));
        assert_eq!(Reports(mc, VmCode).procedure_expected_arity(procedure), Some(ExpectedArity::OneOf { counts: 0, at_least: Some(1) }));
    });
}

#[test]
fn a_wide_first_clause_leaves_the_arguments_for_the_next_clause() {
    // The first clause takes more arguments than the registers hold, so binding gathers them into a list. A call that it refuses
    // goes to the second clause, `(lambda all all)`, with the arguments as they were passed.
    let ops = [Op::Return { src: 1 }, Op::Return { src: 1 }];
    let tail_apply: Func<'_> = (3, &[], &[Op::TailCallRequest { base: 1, args: 3, request: Request::Apply }]);
    let wide = i64::from(MAX_PARAMS) + 2;
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let codes = module(mc, &[], &[(wide, &[], &ops), tail_apply]);
        with_clauses(mc, codes[0], &[Clause { arity: wide, pc: 0 }, Clause { arity: -1, pc: 1 }]);
        let procedure = closure(mc, codes[0]);
        assert_eq!(run(mc, codes[0], &[fix(1), fix(2), fix(3)]), Ok(vec![123]));
        assert_eq!(run(mc, codes[1], &[procedure, fix(1), list(mc, &[2, 3])]), Ok(vec![123]));
        assert_eq!(Reports(mc, VmCode).procedure_expected_arity(procedure), Some(ExpectedArity::OneOf { counts: 0, at_least: Some(0) }));
    });
}

#[test]
fn a_procedure_without_clauses_refuses_every_call() {
    let caller: Func<'_> = (0, &[], &[Op::NewClosure { dst: 2, count: 1, code: 0 }, Op::Call { base: 2, args: 0 }, Op::LoadAcc { dst: 2 }, Op::Return { src: 2 }]);
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let codes = module(mc, &[], &[(Shape::NONE, &[], &[Op::Return { src: 0 }]), caller]);
        assert_eq!(run(mc, codes[0], &[]), Err(Fault::Arity));
        assert_eq!(run(mc, codes[0], &[fix(1)]), Err(Fault::Arity));
        assert_eq!(run(mc, codes[1], &[]), Err(Fault::Arity));
        let expected = Reports(mc, VmCode).procedure_expected_arity(closure(mc, codes[0]));
        assert_eq!(expected, Some(ExpectedArity::OneOf { counts: 0, at_least: None }));
        assert_eq!(expected.map(|expected| expected.to_string()).as_deref(), Some("takes no number of arguments"));
    });
}


/// `Value::VALUES`, the marker the accumulator holds for several values, is not a value. A machine does not take it as an argument.
#[test]
fn a_machine_refuses_the_values_marker_as_an_argument() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let same: Func<'_> = (1, &[], &[Op::Return { src: 1 }]);
        let codes = module(mc, &[], &[same]);
        assert!(matches!(Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[Value::VALUES]), Err(Fault::WrongType)));
    });
}

/// An external reference keeps its value through a collection that moves objects. The arena drops the host's data with the reference.
#[test]
fn external_refs_trace_their_value_and_drop_the_hosts_data() {
    let dropped = std::rc::Rc::new(std::cell::Cell::new(false));
    let mut arena = Arena::new(1 << 24, 1);
    arena.mutate(|mc| {
        static DROPPED: ExternalKind<Dropped> = ExternalKind::by_identity("dropped");
        let external = ExternalRefs::new(mc).make(&DROPPED, Dropped(dropped.clone()), 0, list(mc, &[1, 2])).unwrap();
        mc.set_root(0, external.value(mc));
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let external = ExternalRef::of(mc.root(0)).unwrap();
        assert_eq!(items(mc, external.kept(mc)), [1, 2]);
        assert!(external.data::<Dropped>(mc).is_some());
        assert!(external.data::<i64>(mc).is_none());
        mc.set_root(0, Value::NULL);
    });
    assert!(!dropped.get());
    arena.collect();
    arena.collect();
    assert!(dropped.get());
}

#[test]
fn a_run_pays_fuel_for_the_collections_before_it() {
    let main = [Op::LoadConst { dst: 2, index: 0 }, Op::Return { src: 2 }];
    let mut arena = Arena::new(1 << 24, 1);
    // A live vector of 1 MiB, which each full collection traces.
    let mut machines = arena.mutate(|mc| {
        let items: Vec<_> = (0..1 << 17).map(fix).collect();
        mc.set_root(0, Vectors::new(mc).from_slice(&items).unwrap().value(mc));
        let codes = module(mc, &[fix(7)], &[(0, &[], &main)]);
        let made = [(); 2].map(|()| Machine::new(mc, MIN_SEGMENT, closure(mc, codes[0]), &[]).unwrap());
        mc.take_collector_work(1);
        made
    });
    let [paying, short] = &mut machines;
    arena.collect();
    arena.mutate(|mc| {
        paying.set_fuel(1 << 20);
        assert_eq!(to_end(mc, paying).unwrap(), Outcome::Done(fix(7)));
        // One unit pays for 1,024 bytes of work, so tracing the vector costs at least 1,024 units.
        assert!(paying.fuel() <= (1 << 20) - 1024, "{} left", paying.fuel());
    });
    // A machine without fuel for the work of the collections before its run stops before its task starts.
    arena.collect();
    arena.mutate(|mc| {
        short.set_fuel(10);
        assert_eq!(to_end(mc, short), Err(Fault::OutOfFuel));
        assert_eq!(short.fuel(), 0);
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// An intrinsic group for the tests. Its operations are those of the test host functions, plus `double` and one that returns the
/// marker of several values.
#[derive(crate::Group)]
#[group(name = "calc", number = 274, calls = calc, replies = calc_reply)]
enum Calc {
    #[op("sum", -1, FOLD)] Sum,
    #[op("double", 1, FOLD)] Double,
    #[reply("call-with", 2)] CallWith,
    #[reply("raise", 1)] Raise,
    #[reply("defer", 1)] Defer,
    #[op("marker", 0)] Marker,
    #[reply("reply-marker", 0)] ReplyMarker,
    #[op("burn", 1)] Burn,
    #[op("count", 1)] Count,
    #[reply("outside", -1)] Outside,
    #[reply("then-outside", 2)] ThenOutside,
    #[op("build", 2)] Build,
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn calc<'gc>(op: Calc, cx: &mut HostContext<'_, 'gc>, args: impl crate::Operands<'gc>) -> Result<Value<'gc>, Fault> {
    match op {
        Calc::Sum => {
            cx.charge(args.count() as u64)?;
            let mut sum = 0;
            for value in args.from(0) {
                sum += value.as_fixnum().ok_or(Fault::WrongType)?;
            }
            Ok(fix(sum))
        }
        Calc::Double => Ok(fix(args.get(0).as_fixnum().ok_or(Fault::WrongType)? * 2)),
        Calc::Marker => Ok(Value::VALUES),
        Calc::Burn => {
            cx.charge(args.get(0).as_fixnum().ok_or(Fault::WrongType)? as u64)?;
            Ok(Value::VOID)
        }
        Calc::Count => {
            let (_, counted) = ExternalRef::of(args.get(0)).and_then(|external| external.data::<State>(cx.mc())).ok_or(Fault::WrongType)?;
            counted.set(counted.get() + 1);
            Ok(fix(counted.get()))
        }
        // `count` pairs in front of the second argument, as a large allocation that asks for a collection when the room is short.
        Calc::Build => {
            let count = usize::try_from(args.get(0).as_fixnum().ok_or(Fault::WrongType)?).map_err(|_| Fault::OutOfRange)?;
            let mc = cx.mc();
            // A pair takes three words.
            if mc.needs_collection(count.saturating_mul(24)) {
                return Err(Fault::NeedsCollection);
            }
            let pairs = Pairs::new(mc);
            let mut head = args.get(1);
            for index in 0..count {
                head = pairs.cons(fix(index as i64), head)?.value(mc);
            }
            Ok(head)
        }
        Calc::CallWith | Calc::Raise | Calc::Defer | Calc::ReplyMarker | Calc::Outside | Calc::ThenOutside => Err(Fault::Malformed),
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn calc_reply<'s, 'gc>(op: Calc, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    match op {
        Calc::CallWith => call_with(cx, args),
        Calc::Raise => raise_host(cx, args),
        Calc::Defer => defer_host(cx, args),
        Calc::ReplyMarker => Ok(Reply::Value(Value::VALUES)),
        Calc::Outside => Ok(Reply::HostCall),
        // `(then-outside f x)` calls `f` with `x`, then makes a host call of `outside` with the state and what `f` returned.
        Calc::ThenOutside => {
            let list = Pairs::new(cx.mc()).list(&[args.get(1).unwrap()])?;
            Ok(Reply::CallThen { procedure: args.get(0).unwrap(), args: list, then: Calc::Outside.op(), state: fix(-1) })
        }
        Calc::Sum | Calc::Double | Calc::Marker | Calc::Burn | Calc::Count | Calc::Build => Err(Fault::Malformed),
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const CALC_RAISE: u16 = Calc::Raise.op();
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const DEFER: u16 = Calc::Defer.op();
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const REPLY_MARKER: u16 = Calc::ReplyMarker.op();
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const BURN: u16 = Calc::Burn.op();
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const COUNT: u16 = Calc::Count.op();
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const OUTSIDE: u16 = Calc::Outside.op();
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const THEN_OUTSIDE: u16 = Calc::ThenOutside.op();

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// The groups of the tests: `calc` is group 0.
type Calc0 = crate::intrinsics!(Calc);

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Runs function 0 of `funcs` with the test groups to its end.
fn run_calc<'gc>(mc: &Mutation<'gc>, constants: &[Value<'gc>], funcs: &[Func<'_>]) -> Result<Outcome<'gc>, Fault> {
    let codes = module(mc, constants, funcs);
    let mut machine = Machine::start(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT, closure(mc, codes[0]), &[])?;
    to_end(mc, &mut machine)
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn value_intrinsics_run_in_their_instruction() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let constants = [fix(10), fix(20)];
        // `(+ 1 (sum 10 20))`, with the result in the accumulator.
        let summed: Func<'_> = (0, &[], &[
            Op::LoadConst { dst: 2, index: 0 },
            Op::LoadConst { dst: 3, index: 1 },
            Op::Intrinsic { base: 2, args: 2, index: 0 },
            Op::LoadAcc { dst: 4 },
            Op::AddImm { dst: 4, a: 4, imm: 1 },
            Op::Return { src: 4 },
        ]);
        assert_eq!(run_calc(mc, &constants, &[summed]), Ok(Outcome::Done(fix(31))));
        // `(sum)` in tail position.
        let empty: Func<'_> = (0, &[], &[Op::TailIntrinsic { base: 2, args: 0, index: 0 }]);
        assert_eq!(run_calc(mc, &constants, &[empty]), Ok(Outcome::Done(fix(0))));
        // `(sum (double 10) 20)` with register operands.
        let doubled: Func<'_> = (0, &[], &[
            Op::LoadConst { dst: 2, index: 0 },
            Op::LoadConst { dst: 3, index: 1 },
            Op::Intrinsic1 { dst: 2, a: 2, index: 1 },
            Op::Intrinsic2 { dst: 4, a: 2, b: 3, index: 0 },
            Op::Return { src: 4 },
        ]);
        assert_eq!(run_calc(mc, &constants, &[doubled]), Ok(Outcome::Done(fix(40))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn reply_intrinsics_call_raise_and_defer() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let constants = [fix(10), fix(1)];
        let inc: Func<'_> = (1, &[], &[Op::AddImm { dst: 1, a: 1, imm: 1 }, Op::Return { src: 1 }]);
        // `(+ 100 (call-with inc 10))`, then the same call in tail position.
        let called: Func<'_> = (0, &[], &[
            Op::NewClosure { dst: 2, count: 1, code: 3 },
            Op::LoadConst { dst: 3, index: 0 },
            Op::CallIntrinsic { base: 2, args: 2, index: 2 },
            Op::LoadAcc { dst: 4 },
            Op::AddImm { dst: 4, a: 4, imm: 100 },
            Op::Return { src: 4 },
        ]);
        assert_eq!(run_calc(mc, &constants, &[called, inc]), Ok(Outcome::Done(fix(111))));
        let tail: Func<'_> = (0, &[], &[
            Op::NewClosure { dst: 2, count: 1, code: 3 },
            Op::LoadConst { dst: 3, index: 0 },
            Op::TailCallIntrinsic { base: 2, args: 2, index: 2 },
        ]);
        assert_eq!(run_calc(mc, &constants, &[tail, inc]), Ok(Outcome::Done(fix(11))));
        // `(raise 1)`.
        let raised: Func<'_> = (0, &[], &[Op::LoadConst { dst: 2, index: 1 }, Op::CallIntrinsic { base: 2, args: 1, index: 3 }, Op::Return { src: 2 }]);
        assert_eq!(run_calc(mc, &constants, &[raised]), Ok(Outcome::Raised(fix(1))));
        // `(+ 1 (defer 10))` waits for the host, then goes on with its reply.
        let deferred: Func<'_> = (0, &[], &[
            Op::LoadConst { dst: 2, index: 0 },
            Op::CallIntrinsic { base: 2, args: 1, index: 4 },
            Op::LoadAcc { dst: 3 },
            Op::AddImm { dst: 3, a: 3, imm: 1 },
            Op::Return { src: 3 },
        ]);
        let codes = module(mc, &constants, &[deferred]);
        let (mut machine, co) = hosted_calc(mc, codes[0]);
        let first = machine.resume_coroutine(mc, co, &[]);
        let Ok(Outcome::Yielded(waiting)) = settled(mc, &mut machine, first) else { panic!("not waiting") };
        assert_eq!(Pairs::new(mc).elements(waiting).collect::<Vec<_>>(), [fix(10)]);
        let first = machine.resume_coroutine(mc, co, &[fix(41)]);
        assert_eq!(settled(mc, &mut machine, first), Ok(Outcome::Done(fix(42))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// `(+ 1 (outside 10))` with the test groups, and the procedure `inc` after it.
fn outside_codes<'gc>(mc: &Mutation<'gc>) -> Vec<Gc<'gc, Bytecode>> {
    let added: Func<'_> = (0, &[], &[
        Op::LoadConst { dst: 2, index: 0 },
        Op::CallIntrinsic { base: 2, args: 1, index: OUTSIDE },
        Op::LoadAcc { dst: 3 },
        Op::AddImm { dst: 3, a: 3, imm: 1 },
        Op::Return { src: 3 },
    ]);
    let inc: Func<'_> = (1, &[], &[Op::AddImm { dst: 1, a: 1, imm: 1 }, Op::Return { src: 1 }]);
    module(mc, &[fix(10)], &[added, inc])
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Returns a machine that waits for the answer to the host call of `code`.
fn waiting<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Machine {
    let mut machine = Machine::start(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT, closure(mc, code), &[]).unwrap();
    assert_eq!(to_end(mc, &mut machine), Ok(Outcome::HostCall));
    machine
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Returns the fault of the condition that `outcome` raised, and the name of the operation that it names.
fn raised_by<'gc>(mc: &Mutation<'gc>, outcome: Result<Outcome<'gc>, Fault>) -> (Fault, Option<&'static str>) {
    let Ok(Outcome::Raised(raised)) = outcome else { panic!("not raised: {outcome:?}") };
    let failure = raised.downcast::<Condition>(mc).unwrap().failure(mc).unwrap();
    (failure.fault, failure.operation.and_then(crate::report::Operation::name))
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// A host call ends the run in the machine's first task. Its arguments stay where the task roots them, so they survive collections
/// that move objects, and the answer is the value of the call.
#[test]
fn a_host_call_waits_between_steps() {
    let mut arena = Arena::new(1 << 24, 0);
    arena.set_evacuate_all(true);
    // `(+ 1 (outside x))`, called with a fresh pair.
    let code: &[Op] = &[
        Op::Move { dst: 3, src: 1 },
        Op::CallIntrinsic { base: 3, args: 1, index: OUTSIDE },
        Op::LoadAcc { dst: 4 },
        Op::AddImm { dst: 4, a: 4, imm: 1 },
        Op::Return { src: 4 },
    ];
    let mut machine = arena.mutate(|mc| {
        let codes = module(mc, &[], &[(1, &[], code)]);
        let made = Pairs::new(mc).cons(fix(5), Value::NULL).unwrap().value(mc);
        let mut machine = Machine::start(mc, crate::Groups::of::<Calc0>(), MIN_SEGMENT, closure(mc, codes[0]), &[made]).unwrap();
        assert_eq!(to_end(mc, &mut machine), Ok(Outcome::HostCall));
        machine
    });
    for _ in 0..3 {
        arena.step(|_| ()).unwrap();
        arena.collect();
    }
    arena.mutate(|mc| {
        let call = machine.pending_call(mc).unwrap();
        assert_eq!((call.index, call.args.len()), (OUTSIDE, 1));
        assert_eq!(Pair::of(call.args.get(0).unwrap()).unwrap().head(mc), fix(5));
        // Nothing else runs the machine while the call waits.
        assert_eq!(machine.run(mc), Err(Fault::NotPending));
        assert_eq!(machine.answer(mc, Reply::Value(fix(41))), Ok(Outcome::Done(fix(42))));
        assert!(machine.pending_call(mc).is_none());
        assert_eq!(machine.answer(mc, Reply::Value(fix(1))), Err(Fault::NotPending));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// The answer acts as the operation's reply would in the loop, and its faults name the operation.
#[test]
fn a_host_call_takes_any_reply() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let codes = outside_codes(mc);
        let inc = closure(mc, codes[1]);
        let pairs = Pairs::new(mc);
        let mut machine = waiting(mc, codes[0]);
        assert_eq!(machine.answer(mc, Reply::Raise(fix(7))), Ok(Outcome::Raised(fix(7))));
        let mut machine = waiting(mc, codes[0]);
        let args = pairs.list(&[fix(41)]).unwrap();
        let answered = machine.answer(mc, Reply::Call(inc, args));
        assert_eq!(settled(mc, &mut machine, answered), Ok(Outcome::Done(fix(43))));
        // A refused answer leaves the call waiting.
        let mut machine = waiting(mc, codes[0]);
        assert_eq!(machine.answer(mc, Reply::HostCall), Err(Fault::WrongType));
        assert!(machine.pending_call(mc).is_some());
        let answered = machine.answer(mc, Reply::Value(Value::VALUES));
        assert_eq!(raised_by(mc, answered), (Fault::WrongType, Some("outside")));
        // The machine's first task does not wait for the host.
        let mut machine = waiting(mc, codes[0]);
        let answered = machine.answer(mc, Reply::HostYield(Value::NULL));
        assert_eq!(raised_by(mc, answered), (Fault::NoCoroutine, Some("outside")));
        // `inc` returns 2, and `outside` goes on with the state and 2 in a second host call.
        let mut machine = waiting(mc, codes[0]);
        let args = pairs.list(&[fix(1)]).unwrap();
        let answered = machine.answer(mc, Reply::CallThen { procedure: inc, args, then: Calc::Outside.op(), state: fix(-1) });
        assert_eq!(settled(mc, &mut machine, answered), Ok(Outcome::HostCall));
        let call = machine.pending_call(mc).unwrap();
        assert_eq!((call.index, call.args.iter().collect::<Vec<_>>()), (OUTSIDE, vec![fix(-1), fix(2)]));
        assert_eq!(machine.answer(mc, Reply::Value(fix(9))), Ok(Outcome::Done(fix(10))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// A host call in tail position, after a call that goes on, and in a coroutine that the host entered.
#[test]
fn host_calls_from_any_place() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let tail: Func<'_> = (0, &[], &[Op::LoadConst { dst: 2, index: 0 }, Op::TailCallIntrinsic { base: 2, args: 1, index: OUTSIDE }]);
        // `(then-outside inc 1)`.
        let then: Func<'_> = (0, &[], &[
            Op::NewClosure { dst: 2, count: 1, code: 4 },
            Op::LoadConst { dst: 3, index: 1 },
            Op::TailCallIntrinsic { base: 2, args: 2, index: THEN_OUTSIDE },
        ]);
        let inc: Func<'_> = (1, &[], &[Op::AddImm { dst: 1, a: 1, imm: 1 }, Op::Return { src: 1 }]);
        let codes = module(mc, &[fix(10), fix(1)], &[tail, then, inc]);
        let mut machine = waiting(mc, codes[0]);
        assert_eq!(machine.pending_call(mc).unwrap().args.get(0), Some(fix(10)));
        assert_eq!(machine.answer(mc, Reply::Value(fix(9))), Ok(Outcome::Done(fix(9))));
        let mut machine = waiting(mc, codes[1]);
        let call = machine.pending_call(mc).unwrap();
        assert_eq!((call.index, call.args.iter().collect::<Vec<_>>()), (OUTSIDE, vec![fix(-1), fix(2)]));
        assert_eq!(machine.answer(mc, Reply::Value(fix(5))), Ok(Outcome::Done(fix(5))));
        let (mut machine, co) = hosted_calc(mc, outside_codes(mc)[0]);
        let first = machine.resume_coroutine(mc, co, &[]);
        assert_eq!(settled(mc, &mut machine, first), Ok(Outcome::HostCall));
        assert_eq!(machine.resume_coroutine(mc, co, &[]), Err(Fault::NotPending));
        assert_eq!(machine.answer(mc, Reply::Value(fix(1))), Ok(Outcome::Done(fix(2))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// An answer that yields to the host waits as a host function's yield does, and [`Machine::host_yielded`] says so.
#[test]
fn an_answer_can_yield_to_the_host() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let (mut machine, co) = hosted_calc(mc, outside_codes(mc)[0]);
        let first = machine.resume_coroutine(mc, co, &[]);
        assert_eq!(settled(mc, &mut machine, first), Ok(Outcome::HostCall));
        let values = Pairs::new(mc).list(&[fix(3)]).unwrap();
        let Ok(Outcome::Yielded(yielded)) = machine.answer(mc, Reply::HostYield(values)) else { panic!("not yielded") };
        assert_eq!(spread(mc, yielded), [fix(3)]);
        assert!(machine.host_yielded());
        let first = machine.resume_coroutine(mc, co, &[fix(41)]);
        assert_eq!(settled(mc, &mut machine, first), Ok(Outcome::Done(fix(42))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// An answer in a step that is due for the collector is applied, and then the run pauses.
#[test]
fn an_answer_pauses_for_the_collector() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let mut machine = waiting(mc, outside_codes(mc)[0]);
        while !mc.step_due() {
            Pairs::new(mc).cons(Value::NULL, Value::NULL).unwrap();
        }
        assert_eq!(machine.answer(mc, Reply::Value(fix(41))), Ok(Outcome::Paused));
        assert!(machine.pending_call(mc).is_none());
        assert_eq!(machine.run(mc), Ok(Outcome::Done(fix(42))));
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Fuel that the host charges for a call, and a cancel while it waits, stop the run, and [`Machine::unwind`] cleans up.
#[test]
fn a_waiting_host_call_can_be_stopped() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let codes = outside_codes(mc);
        let mut machine = waiting(mc, codes[0]);
        let left = machine.fuel();
        assert_eq!(machine.charge_fuel(10), Ok(()));
        assert_eq!(machine.fuel(), left - 10);
        assert_eq!(machine.charge_fuel(u64::MAX), Err(Fault::OutOfFuel));
        assert_eq!(machine.answer(mc, Reply::Value(fix(1))), Err(Fault::OutOfFuel));
        assert_eq!(raised_by(mc, machine.unwind(mc, 100)).0, Fault::OutOfFuel);
        let mut machine = waiting(mc, codes[0]);
        let token = crate::CancelToken::new();
        machine.set_cancel_token(token.clone());
        token.cancel();
        assert_eq!(machine.answer(mc, Reply::Value(fix(1))), Err(Fault::Cancelled));
        assert!(machine.pending_call(mc).is_none());
        assert_eq!(raised_by(mc, machine.unwind(mc, 100)).0, Fault::Cancelled);
    });
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Runs `ops` with the test groups and returns the fault it raised and the name of the operation that its report names. A fatal
/// fault names no operation.
fn failed_calc(ops: &[Op]) -> (Fault, Option<&'static str>) {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        match run_calc(mc, &[Value::TRUE], &[(0, &[], ops)]) {
            Ok(Outcome::Raised(raised)) => {
                let failure = raised.downcast::<Condition>(mc).unwrap().failure(mc).unwrap();
                (failure.fault, failure.operation.and_then(crate::report::Operation::name))
            }
            Err(fatal) => (fatal, None),
            Ok(other) => panic!("not raised: {other:?}"),
        }
    })
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
#[test]
fn a_intrinsic_call_that_does_not_fit_its_operation_fails() {
    // `(double #t)` faults in the group, and the report names `double`.
    assert_eq!(failed_calc(&[Op::LoadConst { dst: 2, index: 0 }, Op::Intrinsic1 { dst: 2, a: 2, index: 1 }, Op::Return { src: 2 }]), (Fault::WrongType, Some("double")));
    // `double` takes one argument.
    assert_eq!(failed_calc(&[Op::TailIntrinsic { base: 2, args: 0, index: 1 }]), (Fault::Arity, Some("double")));
    assert_eq!(failed_calc(&[Op::TailCallIntrinsic { base: 2, args: 0, index: 3 }]), (Fault::Arity, Some("raise")));
    // The marker of several values is not a value.
    assert_eq!(failed_calc(&[Op::TailIntrinsic { base: 2, args: 0, index: 5 }]), (Fault::WrongType, Some("marker")));
    // Malformed code is fatal: a value operation run as a reply operation, the other way round, and indexes past the operations.
    assert_eq!(failed_calc(&[Op::TailCallIntrinsic { base: 2, args: 0, index: 0 }]), (Fault::Malformed, None));
    assert_eq!(failed_calc(&[Op::TailIntrinsic { base: 2, args: 1, index: 3 }]), (Fault::Malformed, None));
    assert_eq!(failed_calc(&[Op::TailIntrinsic { base: 2, args: 0, index: 9 }]), (Fault::Malformed, None));
    assert_eq!(failed_calc(&[Op::TailIntrinsic { base: 2, args: 0, index: u16::MAX }]), (Fault::Malformed, None));
}

/// The code for the tests of operations that need a collection. It takes two values, a large count and a small count. It moves
/// the first value to register 20, fills a vector of the small count with the second value into the accumulator, clears the values'
/// registers, and makes a vector of the large count in a register. It returns a pair of the accumulator's vector and the first value.
/// Register 5 holds the return link.
const BUILDS: Func<'static> = (4, &[], &[
    Op::Move { dst: 20, src: 1 },
    Op::LoadConst { dst: 1, index: 0 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Intrinsic::MakeVector.to_u16() },
    Op::LoadConst { dst: 4, index: 0 },
    Op::LoadConst { dst: 6, index: 0 },
    Op::Intrinsic2 { dst: 7, a: 2, b: 6, intrinsic: Intrinsic::MakeVector.to_u16() },
    Op::LoadAcc { dst: 8 },
    Op::Move { dst: 9, src: 20 },
    Op::Intrinsic { base: 8, args: 2, intrinsic: Cons.to_u16() },
    Op::LoadAcc { dst: 10 },
    Op::Return { src: 10 },
]);

/// Calls [`BUILDS`] with its four arguments from register 55, so that the callee's register 20 lies past the window of the frame
/// that the run started in.
const CALLS_BUILDS: Func<'static> = (4, &[], &[
    Op::NewClosure { dst: 55, count: 1, code: 2 },
    Op::Move { dst: 56, src: 1 },
    Op::Move { dst: 57, src: 2 },
    Op::Move { dst: 58, src: 3 },
    Op::Move { dst: 59, src: 4 },
    Op::LoadConst { dst: 1, index: 0 },
    Op::LoadConst { dst: 4, index: 0 },
    Op::Call { base: 55, args: 4 },
    Op::LoadAcc { dst: 6 },
    Op::Return { src: 6 },
]);

/// Starts a machine that runs [`CALLS_BUILDS`] with `args`. The machine holds the arguments only in its registers.
fn builds<'gc>(mc: &Mutation<'gc>, args: &[Value<'gc>]) -> Machine {
    let codes = module(mc, &[Value::NULL], &[CALLS_BUILDS, BUILDS]);
    Machine::start(mc, MIN_SEGMENT, closure(mc, codes[0]), args).unwrap()
}

/// Makes about 2.4 MB of pairs that nothing keeps.
fn garbage(mc: &Mutation<'_>) {
    let pairs = Pairs::new(mc);
    let mut list = Value::NULL;
    for _ in 0..100_000 {
        list = pairs.cons(Value::NULL, list).unwrap().value(mc);
    }
}

/// Returns an external value whose data sets `dropped` when the arena frees it.
fn watched<'gc>(mc: &Mutation<'gc>, dropped: &std::rc::Rc<std::cell::Cell<bool>>) -> Value<'gc> {
    static WATCHED: ExternalKind<Dropped> = ExternalKind::by_identity("watched");
    ExternalRefs::new(mc).make(&WATCHED, Dropped(dropped.clone()), 0, Value::NULL).unwrap().value(mc)
}

/// An operation that needs more room than is left runs again inside a collecting scope. The collection frees the garbage of the
/// step, and the values that only the machine holds survive it: one in a register of a frame that the run called and one that the accumulator reaches.
#[test]
fn an_operation_that_needs_room_collects_inside_the_step() {
    let mut arena = Arena::new(4 << 20, 1);
    let in_register = std::rc::Rc::new(std::cell::Cell::new(false));
    let in_accumulator = std::rc::Rc::new(std::cell::Cell::new(false));
    arena.mutate(|mc| {
        garbage(mc);
        let args = [watched(mc, &in_register), fix(240_000), fix(3), watched(mc, &in_accumulator)];
        let before = mc.step_collections();
        let mut machine = builds(mc, &args);
        let Outcome::Done(result) = to_end(mc, &mut machine).unwrap() else { panic!("the run did not end with a value") };
        assert!(mc.step_collections() > before, "no collection ran inside the step");
        let pair = Pair::of(result).unwrap();
        assert_eq!(pair.tail(mc), args[0]);
        mc.set_root(0, result);
    });
    // The data of a value that the collection missed is freed by the next call that may free memory.
    arena.collect();
    assert!(!in_register.get(), "the value in a register was freed");
    assert!(!in_accumulator.get(), "the value that the accumulator reaches was freed");
}

/// A nested step cannot collect, so the same operation runs out of memory there.
#[test]
fn a_nested_step_runs_out_of_memory_instead() {
    let arena = Arena::new(4 << 20, 0);
    arena.mutate(|_| {
        arena.mutate(|mc| {
            garbage(mc);
            let mut machine = builds(mc, &[Value::NULL, fix(240_000), fix(3), Value::NULL]);
            assert_eq!(to_end(mc, &mut machine), Err(Fault::OutOfMemory));
        });
    });
}

