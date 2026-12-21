use ragwort_common_core::{Argument, Expected, ExpectedArity};
use ragwort_embedding_host::host::{self, HostCall, HostDef, HostFlags, Reply};

use super::*;

/// A library for the tests: `calc-twice` doubles a fixnum, `calc-call` calls a procedure with a value, `calc-raise` raises its
/// argument, `calc-wait` yields its arguments to the host and `calc-yield` yields its arguments from the running coroutine.
///
/// `calc-nest` runs a procedure in a nested run. See [`nested`].
#[derive(HostLibrary)]
#[host_library(crate = ragwort_embedding_host::host)]
pub(super) enum Calc {
    #[host(CalcTwice)]
    Twice,
    #[host(CalcCall)]
    Call,
    #[host(CalcRaise)]
    Raise,
    #[host(CalcWait)]
    Wait,
    #[host(CalcYield)]
    Yield,
    #[host(CalcText)]
    Text,
    #[host(nested::CalcNest)]
    Nest,
    #[host(CalcFor)]
    For,
    #[host(CalcForReply)]
    ForReply,
}

#[host_call(crate = ragwort_embedding_host::host, name = "calc-twice", flags = DISCARD)]
fn calc_twice<'gc, C: HostCx<'gc>>(cx: &mut C, number: C::Value) -> Result<i64, Fault> {
    let number = cx.as_integer(number).ok_or(Fault::WrongType)?;
    number.checked_mul(2).ok_or(Fault::OutOfRange)
}

#[host_call(crate = ragwort_embedding_host::host, name = "calc-call")]
fn calc_call<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::Call(procedure, cx.list(&[arg])?))
}

#[host_call(crate = ragwort_embedding_host::host, name = "calc-raise")]
fn calc_raise<'gc, C: HostCx<'gc>>(_cx: &mut C, raised: C::Value) -> Reply<C::Value> {
    Reply::Raise(raised)
}

/// Its second argument must be a string.
#[host_call(crate = ragwort_embedding_host::host, name = "calc-text")]
fn calc_text<'gc, C: HostCx<'gc>>(cx: &mut C, _first: C::Value, text: C::Value) -> Result<C::Value, Fault> {
    if cx.as_string(text)?.is_none() {
        return Err(Argument::new(1, Expected::String).wrong_type());
    }
    Ok(text)
}

/// `calc-wait` takes any number of arguments.
struct CalcWait;

impl HostCall for CalcWait {
    const DEF: HostDef = HostDef { name: "calc-wait", arity: ExpectedArity::AtLeast(0), flags: HostFlags::empty() };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        Ok(Reply::HostYield(listed(cx, 0)?))
    }
}

/// `calc-yield` takes any number of arguments.
struct CalcYield;

impl HostCall for CalcYield {
    const DEF: HostDef = HostDef { name: "calc-yield", arity: ExpectedArity::AtLeast(0), flags: HostFlags::empty() };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        Ok(Reply::Yield(listed(cx, 0)?))
    }
}

/// Returns the list of the arguments in `cx` from position `first` on.
fn listed<'gc, C: HostCx<'gc>>(cx: &mut C, first: usize) -> Result<C::Value, Fault> {
    let mut values = Vec::with_capacity(cx.len());
    for position in first..cx.len() {
        values.push(host::arg(cx, position)?);
    }
    cx.list(&values)
}

/// `calc-for` adds up the fixnums after its first argument, and runs for that argument. No number at all is a wrong number of
/// arguments.
struct CalcFor;

impl HostCall for CalcFor {
    const DEF: HostDef = HostDef { name: "calc-for", arity: ExpectedArity::AtLeast(1), flags: HostFlags::FOR_FIRST };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        Ok(Reply::Value(sum_for(cx)?))
    }
}

/// `calc-for-reply` is another `calc-for`, which returns a [`Reply`] of its own.
struct CalcForReply;

impl HostCall for CalcForReply {
    const DEF: HostDef = HostDef { name: "calc-for-reply", arity: ExpectedArity::AtLeast(1), flags: HostFlags::FOR_FIRST };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        Ok(Reply::Value(sum_for(cx)?))
    }
}

/// Adds up the fixnums after the first argument in `cx`.
fn sum_for<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Value, Fault> {
    if cx.len() < 2 {
        return Err(Fault::Arity);
    }
    let mut sum = 0i64;
    for position in 1..cx.len() {
        let value = host::arg(cx, position)?;
        let number = cx.as_integer(value).ok_or(Fault::WrongType)?;
        sum = sum.checked_add(number).ok_or(Fault::OutOfRange)?;
    }
    cx.integer(sum)
}

/// Another library, which a machine can have after `calc`.
#[derive(HostLibrary)]
#[host_library(crate = ragwort_embedding_host::host)]
pub(super) enum Other {
    OtherZero,
}

#[host_call(crate = ragwort_embedding_host::host, name = "other-zero")]
fn other_zero() -> i64 {
    0
}

/// The procedures that call the host calls of `calc`.
const CALC_PROCEDURES: &str = "(define (nest f) (rg/intr calc-nest f))
     (define (nest1 f x) (rg/intr calc-nest f x))
     (define (twice n) (rg/intr calc-twice n))
     (define (call-with f x) (rg/intr calc-call f x))
     (define (raise-it x) (rg/intr calc-raise x))
     (define (wait) (rg/intr calc-wait))
     (define (wait1 x) (rg/intr calc-wait x))
     (define (wait3 a b c) (rg/intr calc-wait a b c))
     (define doubled (twice 21))
     (define (yield0) (rg/intr calc-yield))
     (define (yield1 x) (rg/intr calc-yield x))
     (define (yield3 a b c) (rg/intr calc-yield a b c))
     (define (yield1-then x) (let ([got (rg/intr calc-yield x)]) (rg/intr cons 'got (rg/intr cons got '()))))";

/// A library whose procedures call the host calls of `calc`.
const CALC: [(&str, &str); 2] = [("calc.rg", CALC_PROCEDURES), ("provide.rg", "(provide (all-defined-out))")];

/// What a program ended with: the written form of its value, or a raised value.
#[derive(Debug, PartialEq, Eq)]
enum Ended {
    Done(String),
    Raised(String),
}

/// Creates a runtime with the library `lib/calc` registered.
fn calc_runtime() -> Runtime {
    let mut arena = arena();
    let loaded = arena.runtime.load_source("lib/calc", &CALC, &arena.libraries, &[], LOAD_FUEL).expect("the library loads");
    let Loaded::Ran { module, .. } = loaded else { panic!("lib/calc did not load") };
    arena.runtime.add_to_libraries(&arena.libraries, "lib/calc", &module).expect("room for the library");
    arena
}

/// Loads `text` as a module that requires nothing implicitly, in a runtime with `lib/calc`, and runs it. Returns what its last
/// form ended with, written or displayed as `write` says.
fn run_calc(text: &str, write: bool) -> Ended {
    let mut arena = calc_runtime();
    match arena.runtime.load_source("main", &[("main", text)], &arena.libraries, &[], LOAD_FUEL).expect("a load") {
        Loaded::Ran { last, .. } => Ended::Done(arena.runtime.print(&last, write).expect("the value prints")),
        Loaded::Raised { raised, .. } => Ended::Raised(arena.runtime.print(&raised, write).expect("the value prints")),
        Loaded::Failed { message, .. } => panic!("{text} did not load: {message}"),
    }
}

#[test]
fn a_library_calls_the_operations_of_its_groups() {
    let text = "(require lib/calc scheme/number scheme/list)
                (list doubled (twice 5) (call-with (lambda (x) (+ x 1)) 41) (rg/intr calc-twice 4))";
    assert_eq!(run_calc(text, true), Ended::Done("(42 10 42 8)".into()));
    assert_eq!(run_calc("(require lib/calc) (raise-it 'oops)", true), Ended::Raised("oops".into()));
    // A program's top level runs in the runtime's first task, where nothing waits for the host. The error does not name the host call.
    assert_eq!(run_calc("(require lib/calc) (wait)", true), Ended::Raised("#<error yield outside a coroutine>".into()));
}

const HEAD: &str = "(require scheme/number scheme/list scheme/coro scheme/error scheme/core scheme/vector scheme/dynamic-wind scheme/cont) ";

/// Runs `text` after [`HEAD`] and [`CALC_PROCEDURES`], and returns what the last form ended with.
fn run_main(text: &str) -> Ended {
    run_calc(&format!("{HEAD}{CALC_PROCEDURES} {text}"), true)
}

#[test]
#[ignore = "wasm: a host call's `Reply::Yield` is refused with no-coroutine"]
fn a_reply_yields_from_the_running_coroutine() {
    // One value, no value and three values go to the resumer. The values of each resume are the values of the call.
    let values = "(define co (make-coroutine (lambda ()
                    (let* ([a (yield1-then 1)] [b (call-with-values (lambda () (yield0)) list)])
                      (yield3 'x 'y 'z)
                      (list a b)))))
                  (list (co/resume co)
                        (call-with-values (lambda () (co/resume co 10)) list)
                        (call-with-values (lambda () (co/resume co 20 30)) list)
                        (co/resume co))";
    assert_eq!(run_main(values), Ended::Done("(1 () (x y z) ((got 10) (20 30)))".into()));
    // A yield in tail position: the value of the resume is the value that the coroutine returns.
    assert_eq!(run_main("(define co (make-coroutine (lambda () (yield1 5)))) (list (co/resume co) (co/resume co 6))"), Ended::Done("(5 6)".into()));
    // A value raised into the coroutine is raised at the call.
    let raised = "(define co (make-coroutine (lambda () (guard (e (#t (list 'caught e))) (yield0) 'not-raised))))
                  (co/resume co)
                  (co/resume-error co 'boom)";
    assert_eq!(run_main(raised), Ended::Done("(caught boom)".into()));
    // Deep below the call, the frames do not fit a parked switch. The yield goes through the outer loop.
    let deep = "(define (deep n) (if (= n 0) (yield1-then 'bottom) (car (list (deep (- n 1))))))
                (define co (make-coroutine (lambda () (deep 200))))
                (list (co/resume co) (co/resume co 'up))";
    assert_eq!(run_main(deep), Ended::Done("(bottom (got up))".into()));
    // Outside a coroutine, the call fails.
    let outside = "(guard (e (#t (error-object-kind e))) (yield1 1))";
    assert_eq!(run_main(outside), Ended::Done("no-coroutine".into()));
}

/// A raise costs fuel for the frames that its search for a guard looks at. An `after` thunk that raises makes the next search
/// look at the same frames again, so the calls that made the frames do not pay for the searches.
#[test]
#[ignore = "wasm: a raise does not charge fuel for the frames it searches"]
fn a_raise_pays_for_the_frames_it_searches() {
    // A guard, 2000 frames, then 100 winders. With `loud`, each `after` thunk raises, which is 100 searches of 2000 frames.
    // The outermost thunk raises last, so its value is the one caught.
    let text = "(define (dig n thunk) (if (= n 0) (thunk) (car (list (dig (- n 1) thunk)))))
                (define (winds k loud)
                  (if (= k 0)
                      (raise 'first)
                      (dynamic-wind (lambda () #f) (lambda () (winds (- k 1) loud)) (lambda () (if loud (raise k) #f)))))
                (define (run loud) (guard (e (#t e)) (dig 2000 (lambda () (winds 100 loud)))))
                (provide run)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "raises", &[text]), Ok(Ok("#<void>".into())));
    let call = arena.fuel_to_load("(require raises) 0");
    assert_eq!(arena.load_with_fuel("(require raises) (run #f)", call + 100_000), Ok(Ok("first".into())));
    assert_eq!(arena.load_with_fuel("(require raises) (run #t)", LOAD_FUEL), Ok(Ok("100".into())));
    assert_eq!(arena.load_with_fuel("(require raises) (run #t)", call + 100_000), Ok(Err(Fault::OutOfFuel)));
}

/// Runs `text` after [`HEAD`] and returns the value that it raised, as an error message shows it.
fn displayed(text: &str) -> String {
    let report = "(guard (e (#t (raise (list (error-object-message e) (error-object-who e) (error-object-irritants e)))))";
    let Ended::Raised(parts) = run_main(&format!("{report} {text})")) else { panic!("nothing was raised") };
    parts
}

const DEFINED: &str = "(define (double x) (* x 2)) (define (spread first . others) others) ";

/// Runs `text` after [`HEAD`] and [`DEFINED`], and returns the message of the error that it raised.
fn shown(text: &str) -> String {
    let Ended::Raised(message) = run_calc(&format!("{HEAD}{CALC_PROCEDURES} {DEFINED}{text}"), false) else { panic!("nothing was raised") };
    message
}

#[test]
#[ignore = "wasm: the faults of host calls have no who and no irritants"]
fn an_error_names_the_argument_that_was_wrong() {
    assert_eq!(shown("(rg/intr calc-text 1 2)"), "calc-text: wrong type of argument 2 (expected a string): 1 2");
    assert_eq!(displayed("(rg/intr calc-text 1 2)"), "(\"wrong type of argument 2 (expected a string)\" calc-text (1 2))");
    // The kind is the one of any value of the wrong type.
    assert_eq!(run_main("(guard (e (#t (error-object-kind e))) (rg/intr calc-text 1 2))"), Ended::Done("wrong-type".into()));
}

#[test]
#[ignore = "wasm: the faults of host calls have no who and no irritants"]
fn an_error_names_what_an_operation_ran_for() {
    let defined = DEFINED;
    // A named procedure, a symbol, and a procedure without a name. The first argument is not listed.
    assert_eq!(displayed(&format!("{defined}(rg/intr calc-for double \"hi\" 2)")), "(\"wrong type of argument\" double (\"hi\" 2))");
    assert_eq!(displayed("(rg/intr calc-for 'send-message 'x)"), "(\"wrong type of argument\" send-message (x))");
    // A pair of a name and what the host keeps with it, such as the number of a function.
    assert_eq!(displayed("(rg/intr calc-for '(send-message . 17) 'x)"), "(\"wrong type of argument\" send-message (x))");
    assert_eq!(displayed("(rg/intr calc-for '(17 . send-message) 'x)"), "(\"wrong type of argument\" calc-for ((17 . send-message) x))");
    assert_eq!(displayed("(rg/intr calc-for (lambda (x) x) 'x)"), "(\"wrong type of argument\" #f (x))");
    // A reply operation with the flag.
    assert_eq!(displayed(&format!("{defined}(rg/intr calc-for-reply double 'x)")), "(\"wrong type of argument\" double (x))");
    // A first argument that names nothing: the error names the operation, and lists every argument.
    assert_eq!(displayed("(rg/intr calc-for 5 'x)"), "(\"wrong type of argument\" calc-for (5 x))");
    // The whole message, as a host shows it. A wrong number of arguments is reported as for a call of the procedure.
    assert_eq!(shown("(rg/intr calc-for double \"hi\")"), "double: wrong type of argument: \"hi\"");
    assert_eq!(shown("(rg/intr calc-for (lambda (x) x) \"hi\")"), "wrong type of argument: \"hi\"");
    assert_eq!(shown("(rg/intr calc-for double)"), "double: wrong number of arguments (expected 1, got 0)");
    assert_eq!(shown("(rg/intr calc-for spread)"), "spread: wrong number of arguments (expected at least 1, got 0)");
    assert_eq!(shown("(rg/intr calc-for 'send-message)"), "send-message: wrong number of arguments (got 0)");
    assert_eq!(shown("(rg/intr calc-for '(send-message . 17))"), "send-message: wrong number of arguments (got 0)");
    assert_eq!(shown("(rg/intr calc-for '(send-message . 17) \"hi\")"), "send-message: wrong type of argument: \"hi\"");
    assert_eq!(shown("(rg/intr calc-twice 'a)"), "calc-twice: wrong type of argument: a");
}

#[path = "nested.rs"]
mod nested;
