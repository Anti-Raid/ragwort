//! Engine traps during a run. A fuel or epoch limit of the engine may stop compiled code or the runtime part way, so the
//! `WasmRuntime` refuses every later call, and a new one runs.

use std::cell::RefCell;

use ragwort_embedding_host::Fault;
use ragwort_common_types::gc::Value;
use ragwort_wasm_host::{HostDispatch, Wasm, WasmHostLib, WasmRuntime};

use super::*;

thread_local! {
    /// The engine whose epoch `p41/tick` advances.
    static TICKED: RefCell<Option<wasmtime::Engine>> = const { RefCell::new(None) };
}

mod hosts {
    use ragwort_embedding_host::Fault;
    use ragwort_embedding_host::host::{HostCx, HostLibrary, Reply, host_call};

    /// Advances the epoch of the engine in `TICKED`, so the run's deadline passes while compiled code runs.
    #[host_call(crate = ragwort_embedding_host::host, name = "p41/tick")]
    fn tick<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        super::TICKED.with(|ticked| {
            if let Some(engine) = ticked.borrow().as_ref() {
                engine.increment_epoch();
            }
        });
        Ok(Reply::Value(cx.void()))
    }

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_embedding_host::host)]
    pub enum Lib {
        #[host(Tick)]
        Tick,
    }
}

static LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<hosts::Lib>()];

#[test]
fn an_epoch_interrupt_mid_run_breaks_the_runtime_and_a_new_one_runs() {
    let engine = Wasmtime::with_limits(false, true).expect("an engine with epochs");
    let bytes = crate::runtime_asset();
    let runtime_module = engine.load(&bytes).expect("the runtime compiles");
    TICKED.with(|ticked| *ticked.borrow_mut() = Some(engine.engine().clone()));

    // The loop never ends: the tick passes the deadline, and the loop's next epoch check traps.
    let mut runtime = WasmRuntime::with_module(&engine, &runtime_module, 32 << 20, HostDispatch { libs: &LIBS }).expect("the runtime starts");
    let spin = load_last(&mut runtime, "(lambda () (rg/intr p41/tick) (rg/loop l ((i 0)) (rg/continue l (rg/intr + i 1))))", 1 << 32);
    let stopped = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 40);
            session.instance().set_epoch_deadline(1);
            let body = Wasm::<Wasmtime>::value(session, &spin)?;
            let coroutine = Wasm::<Wasmtime>::make_coroutine(session, body)?;
            Wasm::<Wasmtime>::resume(session, coroutine, &[]).map(|_| ())
        })
        .expect("a step");
    assert_eq!(stopped, Err(Fault::OutOfFuel));
    assert!(runtime.state().borrow().broken().is_some(), "the trap broke the runtime");

    // Every later call is refused, before any export call.
    assert_eq!(runtime.step(|_| ()).err(), Some(Fault::Finished));
    assert_eq!(runtime.make_libraries().err(), Some(Fault::Finished));
    assert_eq!(runtime.collect().err(), Some(Fault::Finished));

    // A new runtime of the same engine runs.
    let mut fresh = WasmRuntime::with_module(&engine, &runtime_module, 32 << 20, HostDispatch { libs: &LIBS }).expect("a new runtime");
    let answer = load_last(&mut fresh, "(rg/intr * 6 7)", 1 << 32);
    let result = fresh.step(|session| Wasm::<Wasmtime>::value(session, &answer).map(|value| value.bits())).expect("a step");
    assert_eq!(result, Ok(Value::fixnum(42).expect("a fixnum").to_bits()));
    TICKED.with(|ticked| ticked.borrow_mut().take());
}

#[test]
fn a_trap_in_an_export_that_the_host_calls_breaks_the_runtime() {
    let engine = Wasmtime::with_limits(true, false).expect("an engine with fuel");
    let bytes = crate::runtime_asset();
    let module = engine.load(&bytes).expect("the runtime compiles");
    let mut runtime = WasmRuntime::with_module(&engine, &module, 1 << 24, HostDispatch::NONE).expect("the runtime starts");
    let made = runtime
        .step(|session| {
            // The engine's fuel runs out inside the export that makes the string.
            session.instance().set_fuel(10).expect("fuel is on");
            session.with_cx(|cx| ragwort_embedding_host::host::HostCx::string(cx, "made outside a run").map(|_| ()))
        })
        .expect("the step starts");
    assert!(made.is_err());
    assert!(runtime.state().borrow().broken().is_some(), "the trap broke the runtime");
    assert!(matches!(runtime.step(|_| ()), Err(Fault::Finished)));
    // A new runtime works.
    let mut fresh = WasmRuntime::with_module(&engine, &module, 1 << 24, HostDispatch::NONE).expect("a new runtime starts");
    let length = fresh
        .step(|session| {
            session.with_cx(|cx| {
                let text = ragwort_embedding_host::host::HostCx::string(cx, "abc")?;
                ragwort_embedding_host::host::HostCx::str_len(cx, text)
            })
        })
        .expect("a step");
    assert_eq!(length, Ok(3));
}
