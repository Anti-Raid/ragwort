//! Values that the host holds on the current stack (`docs/wasm-abi/coroutines-records-and-calls.md`, section 4.4), and the
//! continuations of the runs above them. A host call keeps its values above the `sp` that compiled code left, and work outside
//! a host call keeps its values above the frames of every run it starts. A capture stops at the innermost entry or start
//! record, so no continuation holds a host value, and no throw writes over one.

use ragwort_bytecode_vm::host::HostLib;
use ragwort_bytecode_vm::{MIN_SEGMENT, Machine, Outcome};
use ragwort_common_core::Fault;
use ragwort_common_core::host::{HostCx, HostLibrary};
use ragwort_common_core::objects::ModuleFields;
use ragwort_common_front::{Backend, Callable, Ran};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_modules_core::{Source, load, load_with};
use ragwort_wasm_compiler::codegen::Compiled;
use ragwort_wasm_host::{Access, Export, HostDispatch, Wasm, WasmHostLib, WasmRuntime, WasmSession};
use ragwort_wasm_layout::WINDOW_SP;

use super::*;

/// Enough fuel for every program, so that only the step's slices pause them.
const FUEL: u64 = 1 << 34;

/// A small arena, so the strings that the host makes collect often.
const HEAP: u32 = 8 << 20;

mod hosts {
    use ragwort_common_core::Fault;
    use ragwort_common_core::host::{AsStr, Called, HostCx, HostKind, HostLibrary, Reply, host_call};

    /// Makes `count` strings, each with an export call, so the ones made before it are on the current stack when it may
    /// collect. Reads them all back at the end, and returns the sum of their lengths.
    #[host_call(crate = ragwort_common_core::host, name = "p43/hold")]
    fn hold<'gc, C: HostCx<'gc>>(cx: &mut C, count: i64) -> Result<i64, Fault> {
        let mut made = Vec::new();
        for index in 0..count {
            made.push(cx.string(&format!("held value number {index} of the host call, long enough to live in the arena"))?);
        }
        let mut total = 0;
        for (index, string) in made.into_iter().enumerate() {
            let text = cx.str_text(string)?;
            if text != format!("held value number {index} of the host call, long enough to live in the arena") {
                return Err(Fault::Malformed);
            }
            total += text.len() as i64;
        }
        Ok(total)
    }

    /// Makes `count` strings, as [`hold`] does, and yields them to the host in a list.
    #[host_call(crate = ragwort_common_core::host, name = "p43/hold-wait")]
    fn hold_wait<'gc, C: HostCx<'gc>>(cx: &mut C, count: i64) -> Result<Reply<C::Value>, Fault> {
        let mut made = Vec::new();
        for index in 0..count {
            let string = cx.string(&format!("waiting value number {index}, long enough to live in the arena"))?;
            made.push(<AsStr as HostKind<'gc, C>>::value(cx, string));
        }
        Ok(Reply::HostYield(cx.list(&made)?))
    }

    /// Calls `procedure` with `arg` after the host call returns.
    #[host_call(crate = ragwort_common_core::host, name = "p43/call-with")]
    fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
        let args = cx.list(&[arg])?;
        Ok(Reply::Call(procedure, args))
    }

    /// Calls `procedure` with `arg` as a callback, and returns what it returned or raises what it raised.
    #[host_call(crate = ragwort_common_core::host, name = "p43b/call-procedure")]
    fn call_procedure<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
        Ok(Reply::from(cx.call(procedure, &[arg])?))
    }

    /// Makes `count` strings, calls `procedure` with `count` as a callback, checks that every string still reads as it was
    /// made, and returns the callback's fixnum plus the strings' total length.
    #[host_call(crate = ragwort_common_core::host, name = "p43b/hold-across-call")]
    fn hold_across_call<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, count: i64) -> Result<i64, Fault> {
        let mut made = Vec::new();
        for index in 0..count {
            made.push(cx.string(&format!("value number {index} held across a callback, long enough to live in the arena"))?);
        }
        let counted = cx.integer(count)?;
        let returned = match cx.call(procedure, &[counted])? {
            Called::Done(value) => cx.as_integer(value).ok_or(Fault::WrongType)?,
            Called::Raised(_) => return Err(Fault::WrongType),
        };
        let mut total = 0;
        for (index, string) in made.into_iter().enumerate() {
            let text = cx.str_text(string)?;
            if text != format!("value number {index} held across a callback, long enough to live in the arena") {
                return Err(Fault::Malformed);
            }
            total += text.len() as i64;
        }
        Ok(returned + total)
    }

    /// Calls `procedure` with no arguments as a callback, which must return a string, makes `count` more strings, and
    /// returns the length of the callback's string read after them.
    #[host_call(crate = ragwort_common_core::host, name = "p43b/string-back")]
    fn string_back<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, count: i64) -> Result<i64, Fault> {
        // The result is only looked at after the garbage, so nothing but the context holds it while the garbage collects.
        let returned = match cx.call(procedure, &[])? {
            Called::Done(value) => value,
            Called::Raised(_) => return Err(Fault::WrongType),
        };
        for index in 0..count {
            cx.string(&format!("garbage number {index} made after the callback, long enough to live in the arena"))?;
        }
        let returned = cx.as_str(returned).ok_or(Fault::WrongType)?;
        let text = cx.str_text(returned)?;
        if !text.starts_with("made by the callback") {
            return Err(Fault::Malformed);
        }
        Ok(text.len() as i64)
    }

    /// Calls `procedure` twice as a callback, each call returning a new string, makes `count` more strings, and returns the
    /// lengths of both results read after them. The second run replaces what the first left in the runtime, so only the
    /// context holds the first result.
    #[host_call(crate = ragwort_common_core::host, name = "p43c/strings-back")]
    fn strings_back<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, count: i64) -> Result<i64, Fault> {
        let mut results = Vec::new();
        for _ in 0..2 {
            match cx.call(procedure, &[])? {
                Called::Done(value) => results.push(value),
                Called::Raised(_) => return Err(Fault::WrongType),
            }
        }
        for index in 0..count {
            cx.string(&format!("garbage number {index} made after the callbacks, long enough to live in the arena"))?;
        }
        let mut total = 0;
        for result in results {
            let result = cx.as_str(result).ok_or(Fault::WrongType)?;
            let text = cx.str_text(result)?;
            if !text.starts_with("made by the callback") {
                return Err(Fault::Malformed);
            }
            total += text.len() as i64;
        }
        Ok(total)
    }

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Lib {
        #[host(Hold)]
        Hold,
        #[host(HoldWait)]
        HoldWait,
        #[host(CallWith)]
        CallWith,
        #[host(CallProcedure)]
        CallProcedure,
        #[host(HoldAcrossCall)]
        HoldAcrossCall,
        #[host(StringBack)]
        StringBack,
        #[host(StringsBack)]
        StringsBack,
    }
}

static DEFS: &[&[ragwort_common_core::host::HostDef]] = &[hosts::Lib::DEFS];
static LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<hosts::Lib>()];
static VM_LIBS: [HostLib; 1] = [HostLib::of::<hosts::Lib>()];

/// Finds no module.
struct NoModules;

impl<'gc> ragwort_common_front::module::Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>> {
        None
    }
}

/// Compiles `source` for wasm and loads it into a new runtime of [`HEAP`] bytes with the hosts of [`hosts::Lib`].
fn loaded(source: &str) -> (WasmRuntime<Wasmtime>, Vec<ragwort_wasm_host::WasmProgram<Wasmtime>>) {
    let (programs, slots) = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::new(DEFS), printer: None, files: &files, implicit: &[] };
        let loaded = load_with(mc, symbols, &source, &mut NoModules, &Wasm::<Wasmtime>::new()).expect("the wasm back end compiles it");
        let mut programs = Vec::new();
        for thunk in loaded.thunks {
            programs.push(Compiled::from_value(mc, thunk).expect("a program value").expect("a program value"));
        }
        (programs, loaded.module.items(mc).len() as u32)
    });
    let engine = &test_engine().0;
    let mut runtime = test_runtime(HEAP, HostDispatch { libs: &LIBS });
    let module = runtime.make_module(slots).expect("a module");
    let mut loaded = Vec::new();
    for compiled in &programs {
        loaded.push(runtime.load(engine, compiled, &module).expect("the program loads"));
    }
    (runtime, loaded)
}

/// Runs `program` to its end in the session, going on after each pause, and returns its result.
fn run_to_end<'gc>(session: &mut WasmSession<'_, 'gc, Wasmtime>, program: &ragwort_wasm_host::WasmProgram<Wasmtime>) -> Ran<'gc, Wasm<Wasmtime>> {
    let mut ran = session.start(program).expect("the run starts");
    while matches!(ran, Ran::Paused) {
        ran = Wasm::<Wasmtime>::run(session).expect("the run goes on");
    }
    ran
}

/// Returns the fixnum of `ran`, which must be a finished run.
fn fixnum(ran: &Ran<'_, Wasm<Wasmtime>>) -> i64 {
    let Ran::Done(value) = ran else { panic!("the run did not return") };
    let bits = value.bits();
    assert_eq!(bits & 1, 0, "not a fixnum");
    bits as i64 >> 1
}

/// Returns `sp` of the current stack, as the stack window shows it.
fn sp(session: &mut WasmSession<'_, '_, Wasmtime>) -> u32 {
    let instance = session.instance();
    let mut result = [0];
    instance.call(Export::StackWindow, &[], &mut result).expect("gc_stack_window");
    let mut word = [0; 4];
    instance.read(result[0] as u32 + WINDOW_SP, &mut word).expect("the window");
    u32::from_le_bytes(word)
}

/// Makes `count` strings outside a host call, which the session holds on the current stack until the step ends.
fn hold_outside<'gc>(session: &mut WasmSession<'_, 'gc, Wasmtime>, count: usize) -> Vec<ragwort_wasm_host::WasmStr<'gc>> {
    let mut made = Vec::new();
    for index in 0..count {
        let text = format!("outside value number {index}, long enough to live in the arena");
        made.push(session.with_cx(|cx| cx.string(&text)).expect("a string"));
    }
    made
}

/// Checks that the strings of [`hold_outside`] still read as they were made.
fn check_outside<'gc>(session: &mut WasmSession<'_, 'gc, Wasmtime>, made: &[ragwort_wasm_host::WasmStr<'gc>]) {
    for (index, string) in made.iter().enumerate() {
        let text = session.with_cx(|cx| cx.str_text(*string)).expect("the text");
        assert_eq!(text, format!("outside value number {index}, long enough to live in the arena"));
    }
}

/// Runs every form of `source` on the VM with the hosts of [`hosts::Lib`], and returns the last form's fixnum.
fn on_vm(source: &str) -> i64 {
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let src = Source { name: "main", callable: Callable::new(DEFS), printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &src, &mut NoModules).expect("the VM compiles it");
        let mut last = i64::MIN;
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("a machine");
            machine.set_hosts(&VM_LIBS);
            machine.set_fuel(FUEL);
            last = loop {
                match machine.run(mc).expect("a run") {
                    Outcome::Paused => {}
                    Outcome::Done(value) => break value.to_bits() as i64 >> 1,
                    other => panic!("the VM ended with {other:?}"),
                }
            };
        }
        last
    })
}

/// A multi-shot continuation, captured below a host call that holds values and re-entered twice.
const MULTI_SHOT: &str = "(define saved #f)
    (define n 0)
    (define (go)
      (let ((v (rg/req call/cc (lambda (k) (set! saved k) 0))))
        (set! n (rg/intr + n 1))
        (rg/intr p43/hold 40)
        (if (rg/intr < n 3) (saved (rg/intr + v 10)) (rg/intr + v n))))
    (go)";

#[test]
fn a_multi_shot_continuation_re_enters_twice_above_the_host_s_values() {
    let (mut runtime, programs) = loaded(MULTI_SHOT);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            for program in &programs[..programs.len() - 1] {
                run_to_end(session, program);
            }
            let made = hold_outside(session, 30);
            let before = sp(session);
            let ran = run_to_end(session, &programs[programs.len() - 1]);
            assert_eq!(fixnum(&ran), 23);
            // The run's frames and the host calls' values are gone; the session's values are where they were.
            assert_eq!(sp(session), before);
            check_outside(session, &made);
        })
        .expect("a step");
    assert_eq!(on_vm(MULTI_SHOT), 23);
}

/// One-shot and multi-shot continuations thrown after a host call that held values returned.
const THROWN_AFTER_A_HOST_CALL: &str = "(define (once) (rg/intr + 1 (rg/req call/1cc (lambda (k) (rg/intr p43/hold 40) (k 41)))))
    (define (full) (rg/intr + 2 (rg/req call/cc (lambda (k) (rg/intr p43/hold 40) (k 40)))))
    (define (deep k i) (if (rg/intr = i 0) (begin (rg/intr p43/hold 20) (k 100)) (rg/intr + 1 (deep k (rg/intr - i 1)))))
    (define (cut) (rg/intr + 3 (rg/req call/1cc (lambda (k) (deep k 50)))))
    (rg/intr + (once) (rg/intr + (full) (cut)))";

#[test]
fn continuations_thrown_after_a_host_call_land_where_they_were_captured() {
    let (mut runtime, programs) = loaded(THROWN_AFTER_A_HOST_CALL);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let made = hold_outside(session, 30);
            let before = sp(session);
            for program in &programs[..programs.len() - 1] {
                run_to_end(session, program);
            }
            let last = fixnum(&run_to_end(session, &programs[programs.len() - 1]));
            assert_eq!(last, 42 + 42 + 103);
            assert_eq!(sp(session), before);
            check_outside(session, &made);
        })
        .expect("a step");
    assert_eq!(on_vm(THROWN_AFTER_A_HOST_CALL), 42 + 42 + 103);
}

/// A continuation captured in a procedure that a host call calls back, and invoked after the host call returned.
const CALLED_BACK: &str = "(define saved #f)
    (define count 0)
    (define (cb x) (rg/intr + x (rg/req call/cc (lambda (k) (set! saved k) 0))))
    (define (main)
      (let ((r (rg/intr p43/call-with cb 10)))
        (rg/intr p43/hold 20)
        (set! count (rg/intr + count 1))
        (if (rg/intr < count 3) (saved (rg/intr * count 100)) r)))
    (main)";

#[test]
fn a_continuation_from_a_callback_behaves_as_on_the_vm() {
    let (mut runtime, programs) = loaded(CALLED_BACK);
    let wasm = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let made = hold_outside(session, 30);
            for program in &programs[..programs.len() - 1] {
                run_to_end(session, program);
            }
            let last = fixnum(&run_to_end(session, &programs[programs.len() - 1]));
            check_outside(session, &made);
            last
        })
        .expect("a step");
    assert_eq!(wasm, on_vm(CALLED_BACK));
    assert_eq!(wasm, 210);
}

/// A coroutine that yields to the host from a host call that held values, then captures and re-enters a continuation.
const WAITS: &str = "(define saved #f)
    (define n 0)
    (rg/intr make-coroutine
      (lambda ()
        (let ((got (rg/intr p43/hold-wait 5)))
          (let ((v (rg/req call/cc (lambda (k) (set! saved k) 0))))
            (set! n (rg/intr + n 1))
            (rg/intr p43/hold 20)
            (if (rg/intr < n 3) (saved (rg/intr + v got)) (rg/intr + v n))))))";

#[test]
fn a_coroutine_that_waits_for_the_host_goes_on_with_its_continuations() {
    let (mut runtime, programs) = loaded(WAITS);
    let coroutine = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let mut last = None;
            for program in &programs {
                let Ran::Done(value) = run_to_end(session, program) else { panic!("a form did not return") };
                last = Some(Wasm::<Wasmtime>::handle(session, value).expect("a handle"));
            }
            last.expect("the coroutine")
        })
        .expect("a step");
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let made = hold_outside(session, 20);
            let co = Wasm::<Wasmtime>::value(session, &coroutine).expect("the coroutine");
            let Ran::Yielded { values, host } = Wasm::<Wasmtime>::resume(session, co, &[]).expect("the resume") else {
                panic!("the coroutine did not wait");
            };
            assert!(host);
            let items = session.with_cx(|cx| cx.list_items(values)).expect("a list").expect("a proper list");
            assert_eq!(items.len(), 5);
            for (index, item) in items.iter().enumerate() {
                let text = session
                    .with_cx(|cx| {
                        let string = cx.as_str(*item).ok_or(Fault::WrongType)?;
                        cx.str_text(string)
                    })
                    .expect("the text");
                assert_eq!(text, format!("waiting value number {index}, long enough to live in the arena"));
            }
            check_outside(session, &made);
        })
        .expect("a step");
    let done = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let made = hold_outside(session, 20);
            let co = Wasm::<Wasmtime>::value(session, &coroutine).expect("the coroutine");
            let answer = session.with_cx(|cx| cx.integer(7)).expect("a number");
            let mut ran = Wasm::<Wasmtime>::resume(session, co, &[answer]).expect("the second resume");
            while matches!(ran, Ran::Paused) {
                ran = Wasm::<Wasmtime>::run(session).expect("the run goes on");
            }
            check_outside(session, &made);
            fixnum(&ran)
        })
        .expect("a step");
    // `got` is 7: `v` goes 0, 7, 14, and the third pass returns 14 + 3.
    assert_eq!(done, 17);
}

/// A loop long enough to pause.
const PAUSES: &str = "(define (count n) (rg/loop loop ((i n) (acc 0)) (if (rg/intr = i 0) (rg/break loop acc) (rg/continue loop (rg/intr - i 1) (rg/intr + acc 1)))))
    (count 30000000)";

#[test]
fn a_paused_run_does_not_go_on_over_values_held_since_it_paused() {
    let (mut runtime, programs) = loaded(PAUSES);
    let program = &programs[programs.len() - 1];
    for earlier in &programs[..programs.len() - 1] {
        runtime.step(|session| run_to_end(session, earlier).is_done()).expect("a step");
    }
    let paused = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            matches!(session.start(program).expect("the run starts"), Ran::Paused)
        })
        .expect("a step");
    assert!(paused, "the loop did not pause");
    runtime
        .step(|session| {
            // The run's frames are below the values held since the pause; going on would write over them.
            let made = hold_outside(session, 3);
            assert_eq!(Wasm::<Wasmtime>::run(session).err(), Some(Fault::NotPending));
            check_outside(session, &made);
        })
        .expect("a step");
    // The step ended, and its values with it, so the run goes on.
    let mut ran = runtime.step(|session| Wasm::<Wasmtime>::run(session).expect("the run goes on").is_done()).expect("a step");
    while !ran {
        ran = runtime.step(|session| Wasm::<Wasmtime>::run(session).expect("the run goes on").is_done()).expect("a step");
    }
}

/// Whether a run ended.
trait Ended {
    fn is_done(&self) -> bool;
}

impl Ended for Ran<'_, Wasm<Wasmtime>> {
    fn is_done(&self) -> bool {
        !matches!(self, Ran::Paused)
    }
}

/// A host call that holds more values than a new coroutine's segment has room for.
const GROWS: &str = "(define co (rg/intr make-coroutine (lambda () (rg/intr p43/hold 400))))
    (rg/req co/resume co)";

#[test]
fn a_host_call_grows_a_small_coroutine_segment_for_its_values() {
    let (mut runtime, programs) = loaded(GROWS);
    let done = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            for program in &programs[..programs.len() - 1] {
                run_to_end(session, program);
            }
            fixnum(&run_to_end(session, &programs[programs.len() - 1]))
        })
        .expect("a step");
    let one = "held value number 0 of the host call, long enough to live in the arena".len() as i64;
    // Each of the 400 texts is as long as the first, plus a digit or two more.
    assert!(done > 400 * one, "{done}");
    assert_eq!(done, on_vm(GROWS));
}

/// Runs `source` on wasm and on the VM, and checks that both end with the fixnum `expected`.
fn agrees(source: &str, expected: i64) {
    let (mut runtime, programs) = loaded(source);
    let (last, earlier) = programs.split_last().expect("a form");
    for program in earlier {
        runtime.step(|session| matches!(run_to_end(session, program), Ran::Done(_))).expect("a step");
    }
    let last = runtime.step(|session| fixnum(&run_to_end(session, last))).expect("a step");
    assert_eq!(last, expected, "wasm");
    assert_eq!(on_vm(source), expected, "the VM");
}

#[test]
fn a_host_call_calls_back_and_gets_the_result() {
    agrees("(rg/intr p43b/call-procedure (lambda (x) (rg/intr + x 1)) 41)", 42);
}

#[test]
fn a_callback_s_raise_comes_back_to_the_host() {
    agrees("(rg/guard e (rg/intr p43b/call-procedure (lambda (x) (rg/req raise x)) 7) (rg/intr + e 100))", 107);
}

#[test]
fn the_host_s_values_survive_a_callback_that_allocates() {
    // The callback makes 40 strings in a host call of its own; the host's 30 strings stay below its run.
    let source = "(rg/intr p43b/hold-across-call (lambda (n) (rg/intr p43/hold 40)) 30)";
    agrees(source, on_vm(source));
}

#[test]
fn a_callback_s_result_survives_the_host_s_later_allocations() {
    let source = r#"(rg/intr p43b/string-back (lambda () (rg/intr string-append "made by the callback, " "long enough to live in the arena")) 4000)"#;
    agrees(source, "made by the callback, long enough to live in the arena".len() as i64);
}

#[test]
fn the_results_of_two_callbacks_survive_the_host_s_later_allocations() {
    // The second callback's run replaces the first one's result in the runtime, so only the host's hold keeps it.
    let source = r#"(rg/intr p43c/strings-back (lambda () (rg/intr string-append "made by the callback, " "long enough to live in the arena")) 4000)"#;
    agrees(source, 2 * "made by the callback, long enough to live in the arena".len() as i64);
}

#[test]
fn callbacks_nest_through_host_calls() {
    agrees("(define (f n) (if (rg/intr = n 0) 0 (rg/intr + 1 (rg/intr p43b/call-procedure f (rg/intr - n 1))))) (f 6)", 6);
}

#[test]
fn callbacks_nested_too_deep_fail_cleanly() {
    // Past `MAX_NESTED` the host call fails with `out-of-range` on both back ends, and the script catches it.
    agrees("(define (f n) (if (rg/intr = n 0) 0 (rg/intr + 1 (rg/intr p43b/call-procedure f (rg/intr - n 1))))) (rg/guard e (f 50) -1)", -1);
}

#[test]
fn a_callback_that_yields_fails_cleanly() {
    agrees("(rg/guard e (rg/intr p43b/call-procedure (lambda (x) (rg/req co/yield x)) 1) -2)", -2);
}

#[test]
fn a_long_callback_pauses_and_goes_on() {
    // Enough work to pass a slice, so the callback's run pauses inside the host call and collects there.
    let source = "(rg/intr p43b/call-procedure (lambda (n) (let loop ((i 0) (s 0)) (if (rg/intr < i n) (loop (rg/intr + i 1) (rg/intr + s 1)) s))) 3000000)";
    agrees(source, 3000000);
}
