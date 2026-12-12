//! Nested runs: a host function runs code in its own runtime while a run is in progress.

use std::cell::Cell;

use super::*;

ragwort_vm::group! {
    /// Operations that run code in the runtime in [`RUNTIME`], from inside a run. See [`nest`].
    enum Nest in "nest" replies nest {
        Deeper = reply("deeper", 1),
        Text = reply("run-text", 1),
        Wind = reply("wind", 2),
        Tick = reply("tick", 0),
    }
}

thread_local! {
    /// The number of `(tick)` calls.
    static TICKS: Cell<i64> = const { Cell::new(0) };
}

/// What `deeper` and `run-text` return for a nested run that failed.
const TOO_DEEP: i64 = -1000;
const OUT_OF_FUEL: i64 = -2000;
const OUT_OF_MEMORY: i64 = -3000;
const RAISED: i64 = -4000;
const FAILED: i64 = -9000;

/// The modules that `(run-text index)` runs.
const TEXTS: [&str; 6] = [
    // Ticks until its fuel is used up.
    "(require scheme) (let loop () (rg/intr tick) (loop))",
    // Spins until its fuel is used up. Its exit ticks.
    "(require scheme) (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (rg/intr tick)))",
    // Fills the arena.
    "(require scheme) (let loop ([kept '()]) (loop (cons (make-vector 1000 0) kept)))",
    "(require scheme) (raise 'oops)",
    // Runs the first text one level deeper, five times.
    "(require scheme) (let loop ([i 0]) (if (< i 5) (begin (rg/intr run-text 0) (loop (+ i 1))) i))",
    "(require scheme) (+ 20 22)",
];

/// `(deeper count)` returns 0 for a count of 0. Otherwise it runs a module that adds 1 to `(deeper (- count 1))`.
/// `(run-text index)` runs the module [`TEXTS`]`[index]`. Both return the module's value, or one of the constants above.
/// `(tick)` counts a call.
///
/// `(wind count ticks)` runs a module that ticks until its fuel is used up, with an exit that ticks `ticks` times. Before it
/// ticks, it calls `(wind (- count 1) ticks)`. For a count of 0, it runs the first text.
fn nest<'s, 'gc>(operation: Nest, _: &mut ragwort_vm::HostContext<'s, 'gc>, args: ragwort_vm::HostArgs<'s, 'gc>) -> Result<ragwort_vm::Reply<'gc>, Fault> {
    let argument = args.get(0).and_then(ragwort_types::gc::Value::as_fixnum).unwrap_or(0);
    let answer = match operation {
        Nest::Tick => {
            TICKS.set(TICKS.get() + 1);
            TICKS.get()
        }
        Nest::Deeper if argument == 0 => 0,
        Nest::Deeper => ran(format!("(require scheme) (+ 1 (rg/intr deeper {}))", argument - 1)),
        Nest::Wind if argument == 0 => ran(TEXTS[0].to_owned()),
        Nest::Wind => {
            let ticks = args.get(1).and_then(ragwort_types::gc::Value::as_fixnum).unwrap_or(0);
            ran(format!(
                "(require scheme) (dynamic-wind (lambda () #f) (lambda () (rg/intr wind {} {ticks}) (let spin () (rg/intr tick) (spin))) (lambda () (let loop ([i 0]) (if (< i {ticks}) (begin (rg/intr tick) (loop (+ i 1))) #f))))",
                argument - 1
            ))
        }
        Nest::Text => match TEXTS.get(argument as usize) {
            Some(text) => ran((*text).to_owned()),
            None => FAILED,
        },
    };
    Ok(ragwort_vm::Reply::Value(ragwort_types::gc::Value::fixnum(answer).ok_or(Fault::OutOfRange)?))
}

/// Runs a module of `text` in the runtime in [`RUNTIME`]. Returns its value, or the constant for its error.
fn ran(text: String) -> i64 {
    let ragwort = RUNTIME.with(|runtime| runtime.borrow().clone()).expect("a runtime to reach");
    match nesting(text).run(&ragwort) {
        Ok((_, Value::Integer(value))) => value,
        Err(Error::TooDeep) => TOO_DEEP,
        Err(Error::OutOfFuel) => OUT_OF_FUEL,
        Err(Error::OutOfMemory) => OUT_OF_MEMORY,
        Err(Error::Raised { .. }) => RAISED,
        _ => FAILED,
    }
}

/// A module of `text` that can name the operations of [`Nest`].
fn nesting(text: impl Into<String>) -> ModuleBuilder {
    ModuleBuilder::new("main").file("main.rg", text.into()).intrinsics(&[Nest::TABLE])
}

/// A runtime with the `nest` group, set as the one its operations reach. The tick count starts at 0.
fn nestable(limits: Limits) -> Ragwort {
    let groups = ragwort_vm::Groups::of::<ragwort_vm::Standard<ragwort_vm::intrinsics!(Nest)>>();
    let bundle = Ragwort::build_bundle_with(&[&SCHEME], 64 << 20, groups).expect("the bundle builds");
    let ragwort = Ragwort::with_groups(bundle, groups, limits).expect("a runtime starts");
    RUNTIME.with(|runtime| *runtime.borrow_mut() = Some(ragwort.clone()));
    TICKS.set(0);
    ragwort
}

/// Runs a module of `text` at the top level of `ragwort`, then forgets the runtime in [`RUNTIME`].
fn top(ragwort: &Ragwort, text: &str) -> Result<Value, Error> {
    let ran = nesting(text).run(ragwort).map(|(_, value)| value);
    RUNTIME.with(|runtime| *runtime.borrow_mut() = None);
    ran
}

/// A nested run returns its value to the host function that started it, at any depth within the limit.
#[test]
fn a_host_function_runs_code_in_its_runtime() {
    let ragwort = nestable(LIMITS);
    assert_eq!(top(&ragwort, "(require scheme) (+ 100 (rg/intr deeper 6) (rg/intr run-text 5))").unwrap(), Value::Integer(148));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

/// A run deeper than the limit is refused, and the runs around it go on.
#[test]
fn nested_runs_stop_at_the_depth_limit() {
    let ragwort = nestable(Limits { depth: 3, ..LIMITS });
    assert_eq!(top(&ragwort, "(require scheme) (rg/intr deeper 3)").unwrap(), Value::Integer(3));
    let ragwort = nestable(Limits { depth: 3, ..LIMITS });
    assert_eq!(top(&ragwort, "(require scheme) (rg/intr deeper 10)").unwrap(), Value::Integer(3 + TOO_DEEP));
    let ragwort = nestable(Limits { depth: 0, ..LIMITS });
    assert_eq!(top(&ragwort, "(require scheme) (rg/intr deeper 1)").unwrap(), Value::Integer(TOO_DEEP));
}

/// Runs a module of `text` with `fuel` for the top level and returns its ticks. The run may end out of fuel.
fn ticks(fuel: u64, text: &str) -> i64 {
    let ragwort = nestable(Limits { fuel, ..LIMITS });
    assert!(matches!(top(&ragwort, text), Ok(_) | Err(Error::OutOfFuel)));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
    TICKS.get()
}

/// Nested runs draw on the fuel of the top level. A program that starts one after another, at one level or two, gets no more
/// work done than one that spends the same fuel itself. A nested run gets only what the run around it has left.
#[test]
fn nested_runs_spend_the_fuel_of_the_run_around_them() {
    const FUEL: u64 = 2_000_000;
    let alone = ticks(FUEL, TEXTS[0]);
    let nested = ticks(FUEL, TEXTS[4]);
    let twice = ticks(FUEL, "(require scheme) (let loop ([i 0]) (if (< i 5) (begin (rg/intr run-text 4) (loop (+ i 1))) i))");
    let late = ticks(FUEL, "(require scheme) (let spin ([i 0]) (if (< i 600000) (spin (+ i 1)) (rg/intr run-text 0)))");
    assert!(alone > 10_000, "{alone}");
    assert!(nested > 0 && nested <= alone, "{nested} of {alone}");
    assert!(twice > 0 && twice <= alone, "{twice} of {alone}");
    assert!(late > 0 && late * 10 <= alone * 9, "{late} of {alone}");
}

/// Runs that are nested six deep and run out of fuel at every level stay within the fuel of the top level. Their exits, which
/// all run out of fuel too, stay within its cleanup fuel. A tick in a loop costs two units of fuel or more.
#[test]
fn nested_runs_and_their_exits_stay_within_the_fuel() {
    const FUEL: u64 = 2_000_000;
    let ragwort = nestable(Limits { fuel: FUEL, ..LIMITS });
    top(&ragwort, "(require scheme) (rg/intr wind 6 0)").expect("the top level returns");
    let ticks = TICKS.get() as u64;
    assert!(ticks > FUEL / 4 && ticks * 2 <= FUEL, "{ticks}");
    let ragwort = nestable(Limits { fuel: FUEL, ..LIMITS });
    top(&ragwort, "(require scheme) (rg/intr wind 6 40000)").expect("the top level returns");
    let ticks = TICKS.get() as u64;
    assert!(ticks > FUEL / 4 && ticks * 2 <= FUEL + LIMITS.cleanup_fuel, "{ticks}");
}

/// A nested run that runs out of fuel runs its exits, and its host function hears of it. The runtime stays usable.
#[test]
fn a_nested_run_out_of_fuel_runs_its_exits() {
    let ragwort = nestable(Limits { fuel: 500_000, ..LIMITS });
    assert_eq!(top(&ragwort, "(require scheme) (rg/intr run-text 1)").unwrap(), Value::Integer(OUT_OF_FUEL));
    assert_eq!(TICKS.get(), 1);
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

/// A value raised in a nested run ends that run only.
#[test]
fn a_nested_run_that_raises_ends_alone() {
    let ragwort = nestable(LIMITS);
    assert_eq!(top(&ragwort, "(require scheme) (+ 1 (rg/intr run-text 3))").unwrap(), Value::Integer(1 + RAISED));
}

/// A nested run that fills the arena poisons the runtime, as a top level does.
#[test]
fn a_nested_run_out_of_memory_poisons_the_runtime() {
    let ragwort = nestable(Limits { heap: 4 << 20, ..LIMITS });
    assert!(matches!(top(&ragwort, "(require scheme) (rg/intr run-text 2)"), Err(Error::OutOfMemory | Error::Poisoned)));
    assert!(matches!(main("1").run(&ragwort), Err(Error::Poisoned)));
}

/// The machines of nested runs are kept and restarted. After the top level, a few stay.
#[test]
fn the_machines_of_nested_runs_are_kept() {
    let ragwort = nestable(Limits { heap: 16 << 20, ..LIMITS });
    let text = "(require scheme) (let loop ([i 0]) (if (< i 300) (begin (rg/intr deeper 2) (loop (+ i 1))) i))";
    assert_eq!(top(&ragwort, text).unwrap(), Value::Integer(300));
    assert_eq!(ragwort.raw().idle_machines(), 3);
    let ragwort = nestable(LIMITS);
    assert_eq!(top(&ragwort, "(require scheme) (rg/intr deeper 6)").unwrap(), Value::Integer(6));
    assert_eq!(ragwort.raw().idle_machines(), 4);
}

/// Measures the host stack of nested runs. `NEST_DEPTH` runs nest on a thread with a stack of `NEST_STACK_KB`. A stack that is
/// too small ends the process.
#[test]
#[ignore = "run by hand with NEST_DEPTH and NEST_STACK_KB"]
fn nested_runs_fit_a_stack() {
    let depth: usize = std::env::var("NEST_DEPTH").ok().and_then(|text| text.parse().ok()).unwrap_or(200);
    let stack: usize = std::env::var("NEST_STACK_KB").ok().and_then(|text| text.parse().ok()).unwrap_or(8192);
    let thread = std::thread::Builder::new().stack_size(stack << 10).spawn(move || {
        let ragwort = nestable(Limits { depth, ..LIMITS });
        match top(&ragwort, &format!("(require scheme) (rg/intr deeper {depth})")) {
            Ok(Value::Integer(value)) => Ok(value),
            Ok(_) => Err("not an integer".to_owned()),
            Err(error) => Err(error.to_string()),
        }
    });
    let ran = thread.expect("a thread starts").join().expect("the thread ends");
    assert_eq!(ran, Ok(depth as i64));
}
