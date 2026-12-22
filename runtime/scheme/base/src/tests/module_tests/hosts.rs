//! Host calls end to end: the expander finds them by name, the compiler emits them, and the runtime runs them.

use std::cell::Cell;

use ragwort_common_core::ExpectedArity;
use ragwort_embedding_host::host::{Called, HostDef, HostFlags, Reply};
use ragwort_common_front::Callable;

use super::*;

thread_local! {
    /// The calls of `count-kept`.
    static KEPT: Cell<i64> = const { Cell::new(0) };
    /// The calls of `count-dropped`.
    static DROPPED: Cell<i64> = const { Cell::new(0) };
}

#[host_call(crate = ragwort_embedding_host::host, name = "shout", flags = DISCARD | REORDER)]
fn shout(text: String) -> String {
    text.to_uppercase()
}

#[host_call(crate = ragwort_embedding_host::host, name = "sum-list")]
fn sum_list(items: Vec<i64>) -> Result<i64, Fault> {
    let mut sum = 0i64;
    for item in items {
        sum = sum.checked_add(item).ok_or(Fault::OutOfRange)?;
    }
    Ok(sum)
}

#[host_call(crate = ragwort_embedding_host::host, name = "call-twice")]
fn call_twice<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value) -> Result<Reply<C::Value>, Fault> {
    if let Called::Raised(raised) = cx.call(procedure, &[])? {
        return Ok(Reply::Raise(raised));
    }
    Ok(cx.call(procedure, &[])?.into())
}

#[host_call(crate = ragwort_embedding_host::host, name = "call-with")]
fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
    let args = cx.list(&[arg])?;
    Ok(Reply::Call(procedure, args))
}

#[host_call(crate = ragwort_embedding_host::host, name = "raise-it")]
fn raise_it<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> Reply<C::Value> {
    Reply::Raise(value)
}

#[host_call(crate = ragwort_embedding_host::host, name = "wait-host")]
fn wait_host<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::HostYield(cx.list(&[value])?))
}

#[host_call(crate = ragwort_embedding_host::host, name = "yield-up")]
fn yield_up<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::Yield(cx.list(&[value])?))
}

#[host_call(crate = ragwort_embedding_host::host, name = "keep")]
fn keep<'gc, C: HostCx<'gc>>(cx: &mut C, kept: C::Handle) -> Result<C::Value, Fault> {
    cx.root_value(&kept)
}

#[host_call(crate = ragwort_embedding_host::host, name = "count-kept")]
fn count_kept() -> i64 {
    KEPT.set(KEPT.get() + 1);
    KEPT.get()
}

/// Has an effect although it is `DISCARD`, so a test sees whether the compiler dropped a call.
#[host_call(crate = ragwort_embedding_host::host, name = "count-dropped", flags = DISCARD)]
fn count_dropped() -> i64 {
    DROPPED.set(DROPPED.get() + 1);
    DROPPED.get()
}

#[derive(HostLibrary)]
#[host_library(crate = ragwort_embedding_host::host)]
pub(super) enum Text {
    Shout,
    SumList,
}

#[derive(HostLibrary)]
#[host_library(crate = ragwort_embedding_host::host)]
pub(super) enum Calls {
    CallTwice,
    CallWith,
    RaiseIt,
    WaitHost,
    YieldUp,
    Keep,
    CountKept,
    CountDropped,
}

const CALLABLE: Callable = Callable::new(&[Text::DEFS, Calls::DEFS]);

/// Loads `source` as a module and runs it in a runtime that has the host calls of [`Text`] and [`Calls`]. Returns the written
/// form of its last form's value.
fn hosted(arena: &mut Runtime, source: &str) -> Result<Result<String, Fault>, Error> {
    module_in(arena, "hosted", &[source])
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
    // A raised error object has the kind of its fault, which does not name the argument.
    assert_eq!(hosted(&mut arena, "(rg/intr shout 5)"), Ok(Err(Fault::WrongType)));
    assert_eq!(hosted(&mut arena, "(rg/intr sum-list '(1 x))"), Ok(Err(Fault::WrongType)));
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
    assert_eq!(hosted(&mut arena, "(guard (e (#t (error-object-kind e))) (rg/intr yield-up 1))"), Ok(Ok("no-coroutine".into())));
}

/// A host call that replies with a yield yields from the running coroutine.
#[test]
#[ignore = "wasm: a host call's `Reply::Yield` is refused with no-coroutine"]
fn a_host_call_yields_from_the_running_coroutine() {
    let mut arena = arena();
    let yields = "(define co (make-coroutine (lambda () (+ 1 (rg/intr yield-up 5))))) (list (co/resume co) (co/resume co 10))";
    assert_eq!(hosted(&mut arena, yields), Ok(Ok("(5 11)".into())));
}

#[test]
fn host_calls_call_into_the_program() {
    let mut arena = arena();
    let counted = "(define n 0) (rg/intr call-twice (lambda () (set! n (+ n 1)) n))";
    assert_eq!(hosted(&mut arena, counted), Ok(Ok("2".into())));
    let raised = "(guard (e (#t (list 'caught e))) (rg/intr call-twice (lambda () (raise 'boom))))";
    assert_eq!(hosted(&mut arena, raised), Ok(Ok("(caught boom)".into())));
    let deep = "(define (deep) (rg/intr call-twice deep)) (guard (e (#t (error-object-kind e))) (deep))";
    assert_eq!(hosted(&mut arena, deep), Ok(Ok("out-of-range".into())));
}

/// A nested call runs like the runtime's first task, which never yields.
#[test]
#[ignore = "wasm: a yield inside a host call's callback yields the coroutine around the host call"]
fn a_callback_of_a_host_call_does_not_yield() {
    let mut arena = arena();
    let across = "(define co (make-coroutine (lambda () (rg/intr call-twice (lambda () (co/yield 1))))))
                  (guard (e (#t (error-object-kind e))) (co/resume co))";
    assert_eq!(hosted(&mut arena, across), Ok(Ok("no-coroutine".into())));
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
    // A runtime refuses host calls whose names clash, and names the call. `car` is the fourth call: the second of the second library.
    let (engine, module) = engine();
    let refused = WasmRuntime::with_module(engine, module, 1 << 24, CLASH_HOSTS).err();
    assert_eq!(refused, Some(ragwort_wasm_host_old::EngineError::HostName("car")));
}

/// A host call with a name of its own.
#[host_call(crate = ragwort_embedding_host::host, name = "clash-free")]
fn clash_free(number: i64) -> i64 {
    number
}

/// A host call with the name of a standard procedure.
#[host_call(crate = ragwort_embedding_host::host, name = "car")]
fn clash_car(number: i64) -> i64 {
    number
}

#[derive(HostLibrary)]
#[host_library(crate = ragwort_embedding_host::host)]
enum Clash {
    ClashFree,
    ClashCar,
}

static CLASH_LIBS: [WasmHostLib; 2] = [WasmHostLib::of::<Text>(), WasmHostLib::of::<Clash>()];
const CLASH_HOSTS: HostDispatch = HostDispatch { libs: &CLASH_LIBS };
