//! Engine traps during a run. A fuel or epoch limit of the engine may stop compiled code or the runtime part way, so the
//! `WasmRuntime` refuses every later call, and a new one runs.

use std::cell::RefCell;

use ragwort_common_core::Fault;
use ragwort_common_core::host::HostLibrary;
use ragwort_common_core::objects::ModuleFields;
use ragwort_common_front::{Backend, Callable, Ran};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_modules_core::{Source, load_with};
use ragwort_wasm_compiler::codegen::Compiled;
use ragwort_wasm_host::{HostDispatch, LoadError, Wasm, WasmHostLib, WasmRuntime};

use super::*;

thread_local! {
    /// The engine whose epoch `p41/tick` advances.
    static TICKED: RefCell<Option<wasmtime::Engine>> = const { RefCell::new(None) };
}

mod hosts {
    use ragwort_common_core::Fault;
    use ragwort_common_core::host::{HostCx, HostLibrary, Reply, host_call};

    /// Advances the epoch of the engine in `TICKED`, so the run's deadline passes while compiled code runs.
    #[host_call(crate = ragwort_common_core::host, name = "p41/tick")]
    fn tick<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        super::TICKED.with(|ticked| {
            if let Some(engine) = ticked.borrow().as_ref() {
                engine.increment_epoch();
            }
        });
        Ok(Reply::Value(cx.void()))
    }

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Lib {
        #[host(Tick)]
        Tick,
    }
}

static DEFS: &[&[ragwort_common_core::host::HostDef]] = &[hosts::Lib::DEFS];
static LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<hosts::Lib>()];

/// Finds no module.
struct NoModules;

impl<'gc> ragwort_common_front::module::Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>> {
        None
    }
}

/// Compiles `source`, one form, with the hosts of [`hosts::Lib`]. Returns its program and the module's count of variables.
fn compile(source: &str) -> (Compiled, u32) {
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::new(DEFS), printer: None, files: &files, implicit: &[] };
        let loaded = load_with(mc, symbols, &source, &mut NoModules, &Wasm::<Wasmtime>::new()).expect("the wasm back end compiles it");
        let thunk = loaded.thunks.first().copied().expect("one form");
        (Compiled::from_value(mc, thunk).expect("a program value").expect("a program value"), loaded.module.items(mc).len() as u32)
    })
}

#[test]
fn an_epoch_interrupt_mid_run_breaks_the_runtime_and_a_new_one_runs() {
    let engine = Wasmtime::with_limits(false, true).expect("an engine with epochs");
    let bytes = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm")).expect("the runtime asset");
    let runtime_module = engine.load(&bytes).expect("the runtime compiles");
    TICKED.with(|ticked| *ticked.borrow_mut() = Some(engine.engine().clone()));

    // The loop never ends: the tick passes the deadline, and the loop's next epoch check traps.
    let (spin, slots) = compile("(let () (rg/intr p41/tick) (rg/loop l ((i 0)) (rg/continue l (rg/intr + i 1))))");
    let mut runtime = WasmRuntime::with_module(&engine, &runtime_module, 32 << 20, HostDispatch { libs: &LIBS }).expect("the runtime starts");
    let module = runtime.make_module(slots).expect("a module");
    let program = runtime.load(&engine, &spin, &module).expect("the program loads");
    let stopped = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 40);
            session.instance().set_epoch_deadline(1);
            session.start(&program).map(|ran| matches!(ran, Ran::Paused))
        })
        .expect("a step");
    assert_eq!(stopped, Err(Fault::OutOfFuel));
    assert!(runtime.state().borrow().broken().is_some(), "the trap broke the runtime");

    // Every later call is refused, before any export call.
    assert_eq!(runtime.step(|_| ()).err(), Some(Fault::Finished));
    assert_eq!(runtime.make_module(1).err(), Some(Fault::Finished));
    assert_eq!(runtime.collect().err(), Some(Fault::Finished));
    assert_eq!(runtime.load(&engine, &spin, &module).err(), Some(LoadError::Fault(Fault::Finished)));

    // A new runtime of the same engine runs.
    let (answer, slots) = compile("(rg/intr * 6 7)");
    let mut fresh = WasmRuntime::with_module(&engine, &runtime_module, 32 << 20, HostDispatch { libs: &LIBS }).expect("a new runtime");
    let module = fresh.make_module(slots).expect("a module");
    let program = fresh.load(&engine, &answer, &module).expect("the program loads");
    let result = fresh
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 20);
            match session.start(&program).expect("the run ends") {
                Ran::Done(value) => value.bits(),
                _ => panic!("the run did not end with a value"),
            }
        })
        .expect("a step");
    assert_eq!(result, Value::fixnum(42).expect("a fixnum").to_bits());
    TICKED.with(|ticked| ticked.borrow_mut().take());
}

#[test]
fn a_trap_in_an_export_that_the_host_calls_breaks_the_runtime() {
    let engine = Wasmtime::with_limits(true, false).expect("an engine with fuel");
    let bytes = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm")).expect("the runtime asset");
    let module = engine.load(&bytes).expect("the runtime compiles");
    let mut runtime = WasmRuntime::with_module(&engine, &module, 1 << 24, HostDispatch::NONE).expect("the runtime starts");
    let made = runtime
        .step(|session| {
            // The engine's fuel runs out inside the export that makes the string.
            session.instance().set_fuel(10).expect("fuel is on");
            session.with_cx(|cx| ragwort_common_core::host::HostCx::string(cx, "made outside a run").map(|_| ()))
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
                let text = ragwort_common_core::host::HostCx::string(cx, "abc")?;
                ragwort_common_core::host::HostCx::str_len(cx, text)
            })
        })
        .expect("a step");
    assert_eq!(length, Ok(3));
}
