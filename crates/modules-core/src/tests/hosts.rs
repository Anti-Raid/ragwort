//! Host calls end to end: the expander finds them by name, the compiler emits them, and the machine runs them.

use std::cell::Cell;

use ragwort_bytecode_compiler::Compiler;
use ragwort_common_front::{Backend, Ran};
use ragwort_bytecode_vm::{Argument, Expected, HostLib, Session};
use ragwort_bytecode_vm::host::{Called, HostCx, HostDef, HostFlags, HostLibrary, Reply, host_call};
use ragwort_bytecode_vm::ExpectedArity;

use super::*;

thread_local! {
    /// The calls of `count-kept`.
    static KEPT: Cell<i64> = const { Cell::new(0) };
    /// The calls of `count-dropped`.
    static DROPPED: Cell<i64> = const { Cell::new(0) };
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "shout", flags = DISCARD | REORDER)]
fn shout(text: String) -> String {
    text.to_uppercase()
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "sum-list")]
fn sum_list(items: Vec<i64>) -> Result<i64, Fault> {
    let mut sum = 0i64;
    for item in items {
        sum = sum.checked_add(item).ok_or(Fault::OutOfRange)?;
    }
    Ok(sum)
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "call-twice")]
fn call_twice<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value) -> Result<Reply<C::Value>, Fault> {
    if let Called::Raised(raised) = cx.call(procedure, &[])? {
        return Ok(Reply::Raise(raised));
    }
    Ok(cx.call(procedure, &[])?.into())
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "call-with")]
fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
    let args = cx.list(&[arg])?;
    Ok(Reply::Call(procedure, args))
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "raise-it")]
fn raise_it<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> Reply<C::Value> {
    Reply::Raise(value)
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "wait-host")]
fn wait_host<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::HostYield(cx.list(&[value])?))
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "yield-up")]
fn yield_up<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::Yield(cx.list(&[value])?))
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "keep")]
fn keep<'gc, C: HostCx<'gc>>(cx: &mut C, kept: C::Handle) -> Result<C::Value, Fault> {
    cx.root_value(&kept)
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "count-kept")]
fn count_kept() -> i64 {
    KEPT.set(KEPT.get() + 1);
    KEPT.get()
}

/// Has an effect although it is `DISCARD`, so a test sees whether the compiler dropped a call.
#[host_call(crate = ragwort_bytecode_vm::host, name = "count-dropped", flags = DISCARD)]
fn count_dropped() -> i64 {
    DROPPED.set(DROPPED.get() + 1);
    DROPPED.get()
}

#[derive(HostLibrary)]
#[host_library(crate = ragwort_bytecode_vm::host)]
enum Text {
    Shout,
    SumList,
}

#[derive(HostLibrary)]
#[host_library(crate = ragwort_bytecode_vm::host)]
enum Calls {
    CallTwice,
    CallWith,
    RaiseIt,
    WaitHost,
    YieldUp,
    Keep,
    CountKept,
    CountDropped,
}

static HOSTS: [HostLib; 2] = [HostLib::of::<Text>(), HostLib::of::<Calls>()];
const CALLABLE: Callable = Callable::new(&[Text::DEFS, Calls::DEFS]);

/// Runs `thunk` to its end in a machine with [`HOSTS`].
fn run_hosted<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
    machine.set_hosts(&HOSTS);
    loop {
        match machine.run(mc) {
            Ok(Outcome::Paused) => {}
            Ok(Outcome::Done(value)) => return Ok(value),
            Ok(Outcome::Raised(raised)) => return Err(raised.downcast::<Condition>(mc).expect("a condition").failure(mc).unwrap().fault),
            Ok(Outcome::Yielded(_)) => panic!("yielded"),
            Err(fault) => return Err(fault),
        }
    }
}

/// Loads the module `name` from `files` with [`CALLABLE`] and runs it. Returns the value of its last form.
fn last<'gc>(mc: &Mutation<'gc>, name: &str, files: &[&str]) -> Result<Result<Value<'gc>, Fault>, Error> {
    let symbols = Symbols::of(mc.root(0)).unwrap();
    let prelude = mc.root(1).downcast::<Module>(mc).unwrap();
    let sessions: Vec<SyntaxSession> = files.iter().map(|text| SyntaxSession::new(mc, text).unwrap()).collect();
    let files: Vec<&SyntaxSession> = sessions.iter().collect();
    let source = Source { name, callable: CALLABLE, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[prelude] };
    let loaded = load(mc, symbols, &source, &mut Registry)?;
    let mut value = Value::VOID;
    for thunk in loaded.thunks {
        match run_hosted(mc, thunk) {
            Ok(returned) => value = returned,
            Err(fault) => return Ok(Err(fault)),
        }
    }
    Ok(Ok(value))
}

/// Works like [`last`], and writes the value.
fn hosted(arena: &mut Arena, source: &str) -> Result<Result<String, Fault>, Error> {
    arena.mutate(|mc| {
        let value = last(mc, "hosted", &[source])?;
        Ok(value.map(|value| ragwort_printer_scheme::to_string(mc, value, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap()))
    })
}

#[test]
fn host_calls_read_their_arguments_and_return_values() {
    let mut arena = arena();
    assert_eq!(hosted(&mut arena, r#"(rg/intr shout "hi")"#), Ok(Ok("\"HI\"".into())));
    assert_eq!(hosted(&mut arena, "(rg/intr sum-list '(1 2 3))"), Ok(Ok("6".into())));
    assert_eq!(hosted(&mut arena, "(rg/intr keep 'kept)"), Ok(Ok("kept".into())));
    // In tail position, and spread.
    assert_eq!(hosted(&mut arena, r#"(define (loud text) (rg/intr shout text)) (loud "tail")"#), Ok(Ok("\"TAIL\"".into())));
    assert_eq!(hosted(&mut arena, "(rg/intr/apply sum-list (list '(4 5)))"), Ok(Ok("9".into())));
    assert_eq!(hosted(&mut arena, "(define (total items) (rg/intr/apply sum-list (list items))) (total '(1 2))"), Ok(Ok("3".into())));
}

#[test]
fn host_calls_refuse_wrong_arguments() {
    let mut arena = arena();
    assert_eq!(hosted(&mut arena, "(rg/intr shout 5)"), Ok(Err(Argument::new(0, Expected::String).wrong_type())));
    let item = Argument::new(0, Expected::I64).in_element().wrong_type();
    assert_eq!(hosted(&mut arena, "(rg/intr sum-list '(1 x))"), Ok(Err(item)));
    // An apply is counted when it runs.
    assert_eq!(hosted(&mut arena, r#"(rg/intr/apply shout '("a" "b"))"#), Ok(Err(Fault::Arity)));
    // A plain call is counted when it expands.
    assert!(hosted(&mut arena, "(rg/intr shout)").is_err());
}

#[test]
fn host_calls_reply_with_calls_raises_and_yields() {
    let mut arena = arena();
    assert_eq!(hosted(&mut arena, "(rg/intr call-with (lambda (x) (* x 3)) 7)"), Ok(Ok("21".into())));
    assert_eq!(hosted(&mut arena, "(define (first pair) (rg/intr call-with car pair)) (first '(4 5))"), Ok(Ok("4".into())));
    assert_eq!(hosted(&mut arena, "(guard (e (#t (list 'caught e))) (rg/intr raise-it 'oops))"), Ok(Ok("(caught oops)".into())));
    let yields = "(define co (make-coroutine (lambda () (+ 1 (rg/intr yield-up 5))))) (list (co/resume co) (co/resume co 10))";
    assert_eq!(hosted(&mut arena, yields), Ok(Ok("(5 11)".into())));
    assert_eq!(hosted(&mut arena, "(guard (e (#t (error-object-kind e))) (rg/intr yield-up 1))"), Ok(Ok("no-coroutine".into())));
}

#[test]
fn host_calls_call_into_the_program() {
    let mut arena = arena();
    let counted = "(define n 0) (rg/intr call-twice (lambda () (set! n (+ n 1)) n))";
    assert_eq!(hosted(&mut arena, counted), Ok(Ok("2".into())));
    let raised = "(guard (e (#t (list 'caught e))) (rg/intr call-twice (lambda () (raise 'boom))))";
    assert_eq!(hosted(&mut arena, raised), Ok(Ok("(caught boom)".into())));
    // A nested call runs like the machine's first task, which never yields.
    let across = "(define co (make-coroutine (lambda () (rg/intr call-twice (lambda () (co/yield 1))))))
                  (guard (e (#t (error-object-kind e))) (co/resume co))";
    assert_eq!(hosted(&mut arena, across), Ok(Ok("no-coroutine".into())));
    let deep = "(define (deep) (rg/intr call-twice deep)) (guard (e (#t (error-object-kind e))) (deep))";
    assert_eq!(hosted(&mut arena, deep), Ok(Ok("out-of-range".into())));
}

#[test]
fn the_compiler_drops_only_discardable_host_calls() {
    let mut arena = arena();
    KEPT.set(0);
    DROPPED.set(0);
    assert_eq!(hosted(&mut arena, "(define (f) (rg/intr count-kept) 1) (f)"), Ok(Ok("1".into())));
    assert_eq!(hosted(&mut arena, "(define (f) (rg/intr count-dropped) 1) (f)"), Ok(Ok("1".into())));
    assert_eq!((KEPT.get(), DROPPED.get()), (1, 0));
}

#[test]
fn a_host_call_with_a_standard_name_is_refused() {
    const CLASH: &[HostDef] = &[HostDef { name: "car", arity: ExpectedArity::Exactly(1), flags: HostFlags::empty() }];
    const TWICE: &[HostDef] = &[HostDef { name: "twice", arity: ExpectedArity::Exactly(1), flags: HostFlags::empty() }];
    assert_eq!(Callable::new(&[CLASH]).clash(), Some("car"));
    assert_eq!(Callable::new(&[TWICE, TWICE]).clash(), Some("twice"));
    assert_eq!(CALLABLE.clash(), None);
    let arena = arena();
    arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, "1").unwrap();
        let source = Source { name: "clash", callable: Callable::new(&[CLASH]), printer: None, files: &[&session], implicit: &[] };
        assert!(matches!(load(mc, symbols, &source, &mut Registry), Err(Error::Compile(ragwort_common_front::CompileError::HostName("car")))));
    });
}

#[test]
fn the_host_resumes_a_host_yield_through_the_backend() {
    let arena = arena();
    arena.mutate(|mc| {
        let body = last(mc, "waits", &["(lambda () (+ 1 (rg/intr wait-host 5)))"]).unwrap().unwrap();
        let mut machine = Machine::empty(mc, MIN_SEGMENT).unwrap();
        machine.set_hosts(&HOSTS);
        let mut session = Session { mc, machine: &mut machine };
        let coroutine = Compiler::make_coroutine(&mut session, body).unwrap();
        let mut ran = Compiler::resume(&mut session, coroutine, &[]).unwrap();
        while matches!(ran, Ran::Paused) {
            ran = Compiler::run(&mut session).unwrap();
        }
        let Ran::Yielded { values, host: true } = ran else { panic!("a host yield") };
        assert_eq!(Pairs::new(mc).elements(values).collect::<Vec<_>>(), [Value::fixnum(5).unwrap()]);
        let mut ran = Compiler::resume(&mut session, coroutine, &[Value::fixnum(10).unwrap()]).unwrap();
        while matches!(ran, Ran::Paused) {
            ran = Compiler::run(&mut session).unwrap();
        }
        assert!(matches!(ran, Ran::Done(value) if value == Value::fixnum(11).unwrap()));
    });
}
