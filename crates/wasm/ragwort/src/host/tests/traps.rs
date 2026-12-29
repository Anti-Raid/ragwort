//! Engine traps. A fuel or epoch limit of the engine can stop the runtime or compiled code part way, so every later call into that
//! runtime fails. Other runtimes of the engine go on.

use ragwort_wasm_engine::{Access, Engine, TrapKind};
use ragwort_wasm_wasmtime::Wasmtime;

use super::support::{FUEL, Loader, asset};
use crate::host::base::Export;
use crate::host::{HostFunctions, Fault, Runtime};

/// The heap of the runtimes of these tests.
const HEAP: u32 = 16 << 20;

const SPIN: &str = "(rg/loop l ((i 0)) (rg/continue l (rg/intr + i 1)))";

/// Checks that `loader`'s runtime refuses every call.
fn is_broken(loader: &mut Loader) {
    assert!(loader.runtime.host().is_err());
    assert!(loader.runtime.collect().is_err());
    assert!(loader.load_with("main", &[("main", "1")], &[], FUEL).is_err());
}

#[test]
fn a_trap_mid_run_breaks_the_runtime_and_a_new_one_runs() {
    let engine = Wasmtime::with_limits(true, true).expect("an engine with limits");
    let module = engine.load(&asset()).expect("the runtime compiles");

    // Fuel for the load, but not for a loop that never ends.
    let mut loader = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("the runtime starts"));
    loader.runtime.instance().set_fuel(1 << 28).expect("fuel is on");
    let before = loader.runtime.instance().fuel().expect("fuel is on");
    assert_eq!(loader.number("(rg/intr + 10 32)"), 42);
    assert!(loader.runtime.instance().fuel().expect("fuel is on") < before);
    assert!(loader.load_with("spin", &[("spin", SPIN)], &[], 1 << 50).is_err());
    is_broken(&mut loader);

    // An epoch deadline that passes while the loop runs.
    let mut loader = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("a new runtime starts"));
    loader.runtime.instance().set_epoch_deadline(1);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            std::thread::sleep(std::time::Duration::from_millis(100));
            engine.increment_epoch();
        });
        assert!(loader.load_with("spin", &[("spin", SPIN)], &[], 1 << 50).is_err());
    });
    is_broken(&mut loader);

    // A cleared deadline stops nothing.
    let mut loader = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("a new runtime starts"));
    loader.runtime.instance().set_epoch_deadline(1);
    loader.runtime.instance().clear_epoch_deadline();
    engine.increment_epoch();
    assert_eq!(loader.number("(rg/intr * 6 7)"), 42);
}

#[test]
fn a_compaction_keeps_the_deadline() {
    let engine = Wasmtime::with_limits(false, true).expect("an engine with limits");
    let module = engine.load(&asset()).expect("the runtime compiles");
    for cleared in [false, true] {
        let mut loader = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("the runtime starts"));
        assert_eq!(loader.number("(rg/intr * 6 7)"), 42);
        loader.runtime.instance().set_epoch_deadline(1);
        if cleared {
            loader.runtime.instance().clear_epoch_deadline();
        }
        assert!(loader.runtime.compact().expect("room for a copy").modules > 0);
        engine.increment_epoch();
        if cleared {
            assert_eq!(loader.number("(rg/intr * 6 7)"), 42);
        } else {
            is_broken(&mut loader);
        }
    }
}

#[test]
fn a_trap_in_an_export_that_the_host_calls_breaks_the_runtime() {
    let engine = Wasmtime::with_limits(true, true).expect("an engine with limits");
    let module = engine.load(&asset()).expect("the runtime compiles");
    let mut loader = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("the runtime starts"));
    // The engine's fuel runs out inside the export that does the collector's work.
    loader.runtime.instance().set_fuel(10).expect("fuel is on");
    assert_eq!(loader.runtime.host().err(), Some(Fault::OutOfFuel));
    is_broken(&mut loader);

    let mut loader = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("a new runtime starts"));
    loader.runtime.instance().set_epoch_deadline(1);
    engine.increment_epoch();
    let trap = loader.runtime.instance().call(Export::Cons, &[2, 4], &mut [0]).expect_err("the deadline passed");
    assert_eq!(trap.kind, TrapKind::Interrupted);
    is_broken(&mut loader);
}
