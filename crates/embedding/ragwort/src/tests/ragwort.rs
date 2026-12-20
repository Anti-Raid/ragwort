use std::rc::Rc;

use crate::{Bundle, CancelToken, Charged, Error, Fault, Limits, ModuleBuilder, Ragwort, SCHEME, Value};

thread_local! {
    /// Scheme's prebuilt modules, built once for the tests of a thread.
    static BUNDLE: Rc<Bundle> = Rc::new(Ragwort::build_bundle(&[&SCHEME], 64 << 20).expect("Scheme's bundle builds"));
}

/// The limits of most tests.
const LIMITS: Limits = Limits { heap: 64 << 20, fuel: 10_000_000, cleanup_fuel: 100_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };

fn ragwort(limits: Limits) -> Ragwort {
    Ragwort::new(BUNDLE.with(Rc::clone), limits).expect("a runtime starts")
}

/// A module `main` of one file.
fn main(text: &'static str) -> ModuleBuilder {
    ModuleBuilder::new("main").file("main.rg", text)
}

/// Runs `builder` and returns the value of its last form.
fn last_value(builder: ModuleBuilder, ragwort: &Ragwort) -> Result<Value, Error> {
    builder.run(ragwort).map(|(_, value)| value)
}

/// The runtime compares two values as `eqv?` and `equal?` do. A value of another runtime is refused.
#[test]
fn the_runtime_compares_values() {
    let ragwort = ragwort(LIMITS);
    let text = "(require scheme) (list 1 \"two\" (vector 3))";
    let first = last_value(main(text), &ragwort).unwrap();
    let second = last_value(main(text), &ragwort).unwrap();
    assert!(ragwort.eqv(&first, &first).unwrap() && !ragwort.eqv(&first, &second).unwrap());
    assert!(ragwort.equal(&first, &second).unwrap() && !ragwort.equal(&first, &Value::Integer(1)).unwrap());
    assert!(ragwort.eqv(&Value::Integer(7), &Value::Integer(7)).unwrap() && !ragwort.eqv(&Value::Integer(7), &Value::Float(7.0)).unwrap());
    let other = self::ragwort(LIMITS);
    let foreign = last_value(main(text), &other).unwrap();
    assert!(matches!(ragwort.eqv(&first, &foreign), Err(Error::Foreign)));
    assert!(matches!(ragwort.equal(&first, &foreign), Err(Error::Foreign)));
}

#[test]
fn run_returns_the_last_value() {
    let ragwort = ragwort(LIMITS);
    assert_eq!(last_value(main("(require scheme) (define x 20) (+ x 1) (* x 2)"), &ragwort).unwrap(), Value::Integer(40));
    assert_eq!(last_value(main("(require scheme) (define x 1)"), &ragwort).unwrap(), Value::Void);
}

#[test]
fn a_module_requires_another_by_name() {
    let ragwort = ragwort(LIMITS);
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide twice) (define (twice x) (* 2 x))").run(&ragwort).unwrap();
    assert_eq!(util.name(), "util");
    let main = ModuleBuilder::new("main").file("main.rg", "(require util) (twice 21)").require(&util);
    assert_eq!(last_value(main, &ragwort).unwrap(), Value::Integer(42));
}

#[test]
fn a_module_imports_prebuilt_and_other_modules_implicitly() {
    let ragwort = ragwort(LIMITS);
    assert_eq!(last_value(ModuleBuilder::new("main").file("main.rg", "(+ 1 2)").implicit_prebuilt("scheme"), &ragwort).unwrap(), Value::Integer(3));
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide answer) (define answer 42)").run(&ragwort).unwrap();
    assert_eq!(last_value(ModuleBuilder::new("main").file("main.rg", "answer").implicit(&util), &ragwort).unwrap(), Value::Integer(42));
    let missing = ModuleBuilder::new("main").file("main.rg", "1").implicit_prebuilt("no/such");
    assert!(matches!(missing.run(&ragwort), Err(Error::UnknownModule(name)) if name == "no/such"));
}

#[test]
fn a_compile_error_names_the_file_and_place() {
    let ragwort = ragwort(LIMITS);
    let failed = ModuleBuilder::new("main").file("a.rg", "(require scheme)").file("b.rg", "\n  (frobnicate 1)").run(&ragwort);
    let Err(Error::Compile(message)) = failed else { panic!("a compile error") };
    assert!(message.starts_with("b.rg:2:4: "), "{message}");
    // An unbound name of Scheme says which prebuilt module has it.
    let Err(Error::Compile(message)) = main("(car '(1))").run(&ragwort) else { panic!("a compile error") };
    assert!(message.starts_with("main.rg:1:2: ") && message.contains("`car` is in `scheme/"), "{message}");
}

#[test]
fn a_raised_value_is_reported() {
    let ragwort = ragwort(LIMITS);
    let failed = ModuleBuilder::new("main").file("main.rg", "(require scheme) (error \"boom\" 1)").run(&ragwort);
    let Err(Error::Raised { message, value }) = failed else { panic!("a raised value") };
    assert!(message.contains("boom"), "{message}");
    assert!(matches!(value, Value::Error(_)));
    // The runtime goes on.
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn a_run_out_of_fuel_runs_its_exits() {
    let ragwort = ragwort(Limits { fuel: 100_000, ..LIMITS });
    let (flag, _) = ModuleBuilder::new("flag")
        .file(
            "flag.rg",
            "(require scheme) (provide flag spin) (define flag (box #f)) (define (spin) (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (set-box! flag #t))))",
        )
        .run(&ragwort)
        .unwrap();
    let spin = ModuleBuilder::new("main").file("main.rg", "(require flag) (spin)").require(&flag);
    assert!(matches!(spin.run(&ragwort), Err(Error::OutOfFuel)));
    let read = ModuleBuilder::new("main").file("main.rg", "(require scheme flag) (unbox flag)").require(&flag);
    assert_eq!(last_value(read, &ragwort).unwrap(), Value::Boolean(true));
}

#[test]
fn a_module_does_not_keep_its_runtime_alive() {
    let ragwort = ragwort(LIMITS);
    let (module, _) = ModuleBuilder::new("main").file("main.rg", "1").run(&ragwort).unwrap();
    assert!(module.ragwort().is_some());
    drop(ragwort);
    assert!(module.ragwort().is_none());
}

#[test]
fn a_module_of_another_runtime_is_refused() {
    let (first, second) = (ragwort(LIMITS), ragwort(LIMITS));
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide one) (define one 1)").run(&first).unwrap();
    let main = ModuleBuilder::new("main").file("main.rg", "(require util) one").require(&util);
    assert!(matches!(main.run(&second), Err(Error::Foreign)));
}

#[test]
fn running_out_of_memory_poisons_the_runtime() {
    let ragwort = ragwort(Limits { heap: 4 << 20, ..LIMITS });
    let huge = main("(require scheme) (make-vector 10000000 0)");
    assert!(matches!(huge.run(&ragwort), Err(Error::OutOfMemory)));
    assert!(matches!(main("1").run(&ragwort), Err(Error::Poisoned)));
}

/// An intrinsic that builds a list too long for the room left collects inside its step first. Before, the garbage of the last
/// run made the second run fail in a 16 MB heap, depending on where the collector was in its cycle.
#[test]
fn a_long_reverse_collects_the_garbage_of_the_last_run() {
    let ragwort = ragwort(Limits { heap: 16 << 20, ..LIMITS });
    for round in 0..3 {
        let reversed = main("(require scheme) (define (build i acc) (if (= i 0) acc (build (- i 1) (cons i acc)))) (length (reverse (build 125000 '())))");
        let value = last_value(reversed, &ragwort);
        assert!(matches!(value, Ok(Value::Integer(125_000))), "round {round}: {value:?}");
    }
}

#[test]
fn a_compile_stops_when_its_fuel_is_used_up() {
    let ragwort = ragwort(Limits { compile_fuel: 100_000, ..LIMITS });
    // A macro that never returns.
    let spin = main("(require scheme) (define-syntax spin (lambda (stx) (let loop () (loop)))) (spin)");
    let Err(Error::Compile(message)) = spin.run(&ragwort) else { panic!("compiled") };
    assert!(message.contains("out of fuel"), "{message}");
    // A file of many requires.
    let requires = "(require scheme) ".repeat(5_000);
    let Err(Error::Compile(message)) = ModuleBuilder::new("main").file("main.rg", requires).run(&ragwort) else { panic!("compiled") };
    assert!(message.contains("out of fuel"), "{message}");
    // The runtime goes on.
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn code_too_large_for_the_heap_does_not_compile() {
    let ragwort = ragwort(Limits { heap: 8 << 20, ..LIMITS });
    // Each branch result stays live until the call, so the sets of live values grow with the square of the count.
    let text = format!("(require scheme) (define (f x) (vector {}))", "(or x 1) ".repeat(3_000));
    let Err(Error::Compile(message)) = ModuleBuilder::new("main").file("main.rg", text).run(&ragwort) else { panic!("compiled") };
    assert!(message.contains("code too large"), "{message}");
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn a_top_level_that_yields_raises_an_error() {
    let ragwort = ragwort(LIMITS);
    let Err(Error::Raised { message, .. }) = main("(require scheme) (co/yield 1)").run(&ragwort) else { panic!("not raised") };
    assert!(message.contains("yield outside a coroutine"), "{message}");
    // A guard catches it, and the runtime goes on.
    assert_eq!(last_value(main("(require scheme) (guard (e (#t 7)) (co/yield 1))"), &ragwort).unwrap(), Value::Integer(7));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn a_coroutine_lives_across_runs() {
    let ragwort = ragwort(LIMITS);
    ragwort.set_idle_coroutines(Some(2)).unwrap();
    // Six counters, so some leave the idle list and are compacted.
    let source = "(require scheme) (provide counters)
        (define (counter) (make-coroutine (lambda () (let loop ([n 1]) (co/yield n) (loop (+ n 1))))))
        (define counters (vector (counter) (counter) (counter) (counter) (counter) (counter)))";
    let (counters, _) = ModuleBuilder::new("counters").file("counters.rg", source).run(&ragwort).unwrap();
    let total = "(require scheme counters) (let loop ([i 0] [sum 0]) (if (= i 6) sum (loop (+ i 1) (+ sum (co/resume (vector-ref counters i))))))";
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), Value::Integer(6));
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), Value::Integer(12));
    // A top level that yields fails with an error. The counters go on.
    assert!(matches!(main("(require scheme) (co/yield 1)").run(&ragwort), Err(Error::Raised { .. })));
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), Value::Integer(18));
}

#[test]
fn a_macro_that_loops_runs_out_of_its_budget() {
    let ragwort = ragwort(LIMITS);
    let source = "(require scheme) (define-syntax spin (lambda (stx) (let loop () (loop)))) (spin)";
    let Err(Error::Compile(message)) = main(source).run(&ragwort) else { panic!("not a compile error") };
    assert!(message.ends_with("macro transformer ran out of fuel"), "{message}");
    // The runtime still works.
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn a_fault_names_its_message_and_code() {
    assert_eq!(Error::Fault(Fault::Malformed).to_string(), "the executor stopped: malformed bytecode (malformed)");
}

#[test]
fn a_module_given_again_by_name_replaces_the_first() {
    let ragwort = ragwort(LIMITS);
    let (first, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide which) (define which 1)").run(&ragwort).unwrap();
    let (second, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide which) (define which 2)").run(&ragwort).unwrap();
    let builder = main("(require scheme util) which").require(&first).require(&second);
    assert_eq!(last_value(builder, &ragwort).unwrap(), Value::Integer(2));
}

/// A host library with one call, `triple`.
#[derive(crate::host::HostLibrary)]
#[host_library(crate = crate::host)]
enum Tripling {
    Triple,
}

#[crate::host::host_call(crate = crate::host, name = "triple")]
fn triple(number: i64) -> Result<i64, Fault> {
    number.checked_mul(3).ok_or(Fault::OutOfRange)
}

/// A prebuilt library that calls `triple`, also in its top level.
static TRIPLED: crate::PrebuiltModule = crate::PrebuiltModule {
    name: "lib/tripled",
    implicit: &[&SCHEME],
    files: &[crate::ModuleFile::scheme("tripled.rg", "(provide nine triple) (define (triple n) (rg/intr triple n)) (define nine (triple 3))")],
    printer: None,
    requires: &[],
};

/// A bundle built with host calls runs them in its top levels. A runtime loads it only if its host calls start with the bundle's.
#[test]
fn a_bundle_calls_the_host_calls_it_was_built_with() {
    let bundle = Rc::new(Ragwort::build_bundle_with_hosts(&[&SCHEME, &TRIPLED], 64 << 20, crate::hosts!(Tripling)).expect("the bundle builds"));
    let ragwort = Ragwort::with_hosts(Rc::clone(&bundle), crate::hosts!(Tripling, Reenter), LIMITS).expect("a runtime starts");
    assert_eq!(last_value(main("(require scheme lib/tripled) (+ nine (triple 5))"), &ragwort).unwrap(), Value::Integer(24));
    assert!(matches!(Ragwort::with_hosts(Rc::clone(&bundle), crate::hosts!(Reenter, Tripling), LIMITS), Err(Error::Hosts(_))));
    assert!(matches!(Ragwort::new(Rc::clone(&bundle), LIMITS), Err(Error::Hosts(_))));
    // Without the host calls, the library does not compile.
    assert!(Ragwort::build_bundle(&[&SCHEME, &TRIPLED], 64 << 20).is_err());
}

/// `hosts!` fills the tables of both back ends from the same library types, in the same order, and a runtime refuses hosts
/// whose wasm tables are not those of its declarations.
#[test]
fn hosts_hold_the_tables_of_both_back_ends() {
    let hosts = crate::hosts!(Tripling, Reenter);
    assert_eq!(hosts.wasm.len(), hosts.libs.len());
    for ((vm, wasm), defs) in hosts.libs.iter().zip(hosts.wasm).zip(hosts.defs) {
        assert_eq!(vm.defs, *defs);
        assert_eq!(wasm.defs, *defs);
    }
    let missing = crate::Hosts { wasm: &[], ..hosts };
    assert!(matches!(Ragwort::with_hosts(BUNDLE.with(Rc::clone), missing, LIMITS), Err(Error::Hosts(_))));
}

/// A host library whose one operation reaches the runtime in [`RUNTIME`] from inside a run. See [`reenter`].
#[derive(crate::host::HostLibrary)]
#[host_library(crate = crate::host)]
enum Reenter {
    #[host(ReenterCall)]
    Reenter,
}

thread_local! {
    /// The runtime that `reenter` reaches.
    static RUNTIME: std::cell::RefCell<Option<Ragwort>> = const { std::cell::RefCell::new(None) };
}

/// `(reenter mode)`. Mode 0 runs another module and returns its value. Mode 1 makes 10,000 pairs in a nested step and
/// returns their count. Mode 2 asks for a step and returns 2 if it gets one. Mode 3 panics. Mode 4 cancels the runtime's runs
/// and returns 4.
#[crate::host::host_call(name = "reenter", crate = crate::host)]
fn reenter_call(mode: i64) -> i64 {
    let ragwort = RUNTIME.with(|runtime| runtime.borrow().clone()).expect("a runtime to reach");
    match mode {
        0 => match last_value(main("7"), &ragwort) {
            Ok(Value::Integer(value)) => value,
            _ => -1,
        },
        1 => ragwort.raw().mutate(made_pairs).expect("a nested step"),
        2 => {
            let stepped = ragwort.raw().step(|_| ()).is_ok();
            if stepped {
                2
            } else {
                0
            }
        }
        4 => {
            ragwort.cancel_token().cancel();
            4
        }
        _ => panic!("a host function panics"),
    }
}

/// Makes a list of 10,000 pairs and returns its length.
fn made_pairs(mc: &ragwort_common_types::gc::Mutation<'_>) -> i64 {
    let pairs = ragwort_common_types::pair::Pairs::new(mc);
    let mut list = ragwort_common_types::gc::Value::NULL;
    for _ in 0..10_000 {
        list = pairs.cons(ragwort_common_types::gc::Value::NULL, list).expect("room for a pair").value(mc);
    }
    pairs.list_len(list).map_or(0, |len| len as i64)
}

/// Runs `(reenter mode)` in a runtime with the `reenter` host library, which `reenter` reaches through [`RUNTIME`].
fn reentered(ragwort: &Ragwort, mode: i64) -> Result<Value, Error> {
    let text = format!("(require scheme) (rg/intr reenter {mode})");
    let builder = ModuleBuilder::new("main").file("main.rg", text);
    builder.run(ragwort).map(|(_, value)| value)
}

/// A runtime with the `reenter` host library, set as the one that `reenter` reaches.
fn reentrant(limits: Limits) -> Ragwort {
    let ragwort = Ragwort::with_hosts(BUNDLE.with(Rc::clone), crate::hosts!(Reenter), limits).expect("a runtime starts");
    RUNTIME.with(|runtime| *runtime.borrow_mut() = Some(ragwort.clone()));
    ragwort
}

/// A host function reaches its runtime while the runtime runs it. It runs code there, and its steps nest in the step of the run.
/// A panic poisons the runtime.
#[test]
fn a_host_function_reaches_its_runtime() {
    let ragwort = reentrant(LIMITS);
    assert_eq!(reentered(&ragwort, 0).unwrap(), Value::Integer(7));
    assert_eq!(reentered(&ragwort, 1).unwrap(), Value::Integer(10_000));
    assert_eq!(reentered(&ragwort, 2).unwrap(), Value::Integer(2));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| reentered(&ragwort, 3)));
    assert!(panicked.is_err());
    assert!(matches!(last_value(main("1"), &ragwort), Err(Error::Poisoned)));
    RUNTIME.with(|runtime| *runtime.borrow_mut() = None);
}

/// A run that is cancelled ends at its next slice. Its `dynamic-wind` exits run, and the runtime runs code again once the token is
/// reset.
#[test]
fn a_cancelled_run_ends_and_runs_its_exits() {
    let ragwort = reentrant(LIMITS);
    let state = ModuleBuilder::new("state").file("state.rg", "(require scheme) (provide left mark!) (define left 0) (define (mark!) (set! left 1))");
    let (state, _) = state.run(&ragwort).unwrap();
    assert_eq!(state.get::<i64>("left").unwrap(), 0);
    let text = "(require scheme state) (dynamic-wind (lambda () #f) (lambda () (rg/intr reenter 4) (let loop () (loop))) (lambda () (mark!)))";
    let spin = ModuleBuilder::new("main").file("main.rg", text).require(&state);
    assert!(matches!(spin.run(&ragwort), Err(Error::Cancelled)));
    assert_eq!(state.get::<i64>("left").unwrap(), 1);
    // The flag stays set, so the next call runs nothing.
    assert!(matches!(last_value(main("1"), &ragwort), Err(Error::Cancelled)));
    ragwort.cancel_token().reset();
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
    RUNTIME.with(|runtime| *runtime.borrow_mut() = None);
}

/// Any thread cancels a runtime through a clone of its token.
#[test]
fn a_cancel_token_is_set_from_another_thread() {
    let ragwort = ragwort(LIMITS);
    let token = ragwort.cancel_token();
    std::thread::spawn(move || token.cancel()).join().expect("the thread ends");
    assert!(matches!(last_value(main("1"), &ragwort), Err(Error::Cancelled)));
    // A new token replaces the one that is set.
    ragwort.set_cancel_token(CancelToken::new());
    assert_eq!(last_value(main("1"), &ragwort).unwrap(), Value::Integer(1));
}

/// `Module::get` converts what a module provides, also what it passes on from another module. It reads no other definition
/// and no macro.
#[test]
fn a_module_gives_what_it_provides() {
    let ragwort = ragwort(LIMITS);
    let text = "(require scheme) (provide count name twice) (define count 3) (define name \"bot\") (define secret 9) (define-syntax twice (syntax-rules () [(_ x) (* 2 x)]))";
    let (inner, _) = ModuleBuilder::new("inner").file("inner.rg", text).run(&ragwort).unwrap();
    assert_eq!(inner.get::<i64>("count").unwrap(), 3);
    assert_eq!(inner.get::<String>("name").unwrap(), "bot");
    assert_eq!(inner.get::<Value>("count").unwrap(), Value::Integer(3));
    assert!(matches!(inner.get::<i64>("name"), Err(Error::Conversion(_))));
    // A charged type limits the copy by itself, with no run in progress.
    assert_eq!(inner.get::<Charged<String, 1>>("name").unwrap().0, "bot");
    assert!(matches!(inner.get::<Charged<String, 0>>("name"), Err(Error::OutOfFuel)));
    assert!(matches!(inner.get::<i64>("secret"), Err(Error::NotProvided(name)) if name == "secret"));
    assert!(matches!(inner.get::<Value>("twice"), Err(Error::NotProvided(_))));
    let outer = ModuleBuilder::new("outer").file("outer.rg", "(require inner) (provide count)").require(&inner);
    let (outer, _) = outer.run(&ragwort).unwrap();
    assert_eq!(outer.get::<i64>("count").unwrap(), 3);
    drop(ragwort);
    assert!(matches!(outer.get::<i64>("count"), Err(Error::Dropped)));
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
mod intervals {
use super::*;

/// A pair of numbers in order, which only [`Intervals::MakeInterval`] makes.
#[derive(crate::vm::BuiltinStruct)]
#[builtin(crate = crate::vm, name = "interval", constructor = Intervals::MakeInterval)]
struct Interval<'gc> {
    low: crate::gc::Value<'gc>,
    high: crate::gc::Value<'gc>,
}

#[derive(crate::vm::Group)]
#[group(crate = crate::vm, name = "intervals", number = 261, calls = intervals, structs(Interval))]
enum Intervals {
    // It refuses some arguments, so it is not `DISCARD`.
    #[op("make-interval", 2, builds = Interval)] MakeInterval,
    // Breaks its `builds`: it returns its argument.
    #[op("fake-interval", 1, builds = Interval)] FakeInterval,
}

fn intervals<'gc>(operation: Intervals, cx: &mut crate::vm::HostContext<'_, 'gc>, args: impl crate::vm::Operands<'gc>) -> Result<crate::gc::Value<'gc>, Fault> {
    let mc = cx.mc();
    match operation {
        Intervals::MakeInterval => {
            let low = args.get(0).as_fixnum().ok_or(Fault::WrongType)?;
            let high = args.get(1).as_fixnum().ok_or(Fault::WrongType)?;
            if low > high {
                return Err(Fault::OutOfRange);
            }
            Ok(Interval { low: args.get(0), high: args.get(1) }.make(mc)?.value(mc))
        }
        Intervals::FakeInterval => Ok(args.get(0)),
    }
}

/// The derives of `ragwort::vm` declare a group and its struct with this crate alone. The name of the struct calls its
/// constructor.
#[test]
fn an_embedder_declares_a_struct_and_its_constructor() {
    let groups = crate::Groups::of::<crate::vm::Standard<crate::vm::intrinsics!(Intervals)>>();
    let bundle = Ragwort::build_bundle_with(&[&SCHEME], 64 << 20, groups).expect("the bundle builds");
    let ragwort = Ragwort::with_groups(bundle, groups, LIMITS).expect("a runtime starts");
    let width = "(require scheme) (rg/builtin-struct interval) (let ([made (interval 2 9)]) (- (interval-high made) (interval-low made)))";
    let builder = ModuleBuilder::new("main").file("main.rg", width).intrinsics(&[Intervals::TABLE]);
    assert_eq!(builder.run(&ragwort).map(|(_, value)| value).unwrap(), Value::Integer(7));
    let refused = "(require scheme) (rg/builtin-struct interval) (interval 9 2)";
    let builder = ModuleBuilder::new("main").file("main.rg", refused).intrinsics(&[Intervals::TABLE]);
    assert!(builder.run(&ragwort).is_err());
}

/// An operation that returns what its `builds` does not promise fails with an error that names both structs. A guard catches it.
#[test]
fn a_broken_builds_names_both_structs() {
    let groups = crate::Groups::of::<crate::vm::Standard<crate::vm::intrinsics!(Intervals)>>();
    let bundle = Ragwort::build_bundle_with(&[&SCHEME], 64 << 20, groups).expect("the bundle builds");
    let ragwort = Ragwort::with_groups(bundle, groups, LIMITS).expect("a runtime starts");
    let run = |text: &'static str| ModuleBuilder::new("main").file("main.rg", text).intrinsics(&[Intervals::TABLE]).run(&ragwort).map(|(_, value)| value);
    let message = |result: Result<Value, Error>| match result {
        Err(Error::Raised { message, .. }) => message.lines().next().unwrap_or_default().to_owned(),
        other => format!("{other:?}"),
    };
    let other = "(require scheme) (struct point (x)) (rg/intr fake-interval (point 1))";
    assert_eq!(message(run(other)), "error: fake-interval: returned an instance of struct point but declared it would return an instance of struct interval");
    assert_eq!(message(run("(require scheme) (rg/intr fake-interval 5)")), "error: fake-interval: returned a value that is not a struct but declared it would return an instance of struct interval: 5");
    let caught = "(require scheme) (guard (e [(error-object? e) (symbol->string (error-object-kind e))]) (rg/intr fake-interval 5))";
    let kind = run(caught).expect("the guard catches it");
    assert_eq!(<String as crate::FromValue>::from_value(kind, &ragwort).expect("a string"), "not-built");
}
}

/// The garbage of nested steps is collected once the step of the run ends. A run whose host function makes many times the heap
/// limit in garbage, a little at each call, finishes.
#[test]
fn nested_steps_are_collected_after_the_run_step() {
    let ragwort = reentrant(Limits { heap: 8 << 20, ..LIMITS });
    let text = "(require scheme) (let loop ([i 0]) (if (< i 200) (begin (rg/intr reenter 1) (loop (+ i 1))) i))";
    let builder = ModuleBuilder::new("main").file("main.rg", text);
    let ran = builder.run(&ragwort).map(|(_, value)| value);
    RUNTIME.with(|runtime| *runtime.borrow_mut() = None);
    assert_eq!(ran.unwrap(), Value::Integer(200));
}


#[path = "nested.rs"]
mod nested;
