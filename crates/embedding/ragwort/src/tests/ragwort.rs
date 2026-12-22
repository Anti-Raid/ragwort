//! Runtimes on the wasm runtime: a bundle of Scheme's modules, runs with requires, reading what a module provides, errors with
//! their position, host calls by name, warnings, limits, cancelling, and blame.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::OnceLock;

use ragwort_wasm_host_old::Engine;
use ragwort_wasm_wasmtime::Wasmtime;

use crate::{
    Bundle, CancelToken, CompilerOptions, EngineOptions, Error, Fault, Hosts, Limits, ModuleBuilder, Ragwort, SCHEME, Shown, Value,
};

thread_local! {
    /// Scheme's modules, with the host calls of the tests, made once for the tests of a thread.
    static BUNDLE: Rc<Bundle> = Rc::new(bundle_of(&[&SCHEME], crate::hosts!(Cancelling, Reenter)).expect("the bundle builds"));
    /// The token that the host call `cancel-now` cancels.
    static TOKEN: RefCell<Option<CancelToken>> = const { RefCell::new(None) };
    /// The runtime that `reenter` reaches.
    static RUNTIME: RefCell<Option<Ragwort>> = const { RefCell::new(None) };
}

/// The runtime that the tests run: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names, such as a stress build.
fn runtime_asset() -> Vec<u8> {
    match std::env::var_os("RAGWORT_TEST_RUNTIME") {
        Some(path) => std::fs::read(&path).expect("the runtime that RAGWORT_TEST_RUNTIME names"),
        None => crate::RUNTIME.to_vec(),
    }
}

/// Makes a bundle of the runtime that every test shares, as compiling it takes far longer than any test.
fn bundle_of(modules: &[&'static crate::PrebuiltModule], hosts: Hosts) -> Result<Bundle, Error> {
    static COMPILED: OnceLock<(Wasmtime, <Wasmtime as Engine>::Module)> = OnceLock::new();
    let (engine, runtime) = COMPILED.get_or_init(|| {
        let engine = Wasmtime::with_options(EngineOptions::DEFAULT).expect("the engine starts");
        let runtime = engine.load(&runtime_asset()).expect("the runtime compiles");
        (engine, runtime)
    });
    Bundle::with_runtime(engine.clone(), runtime.clone(), modules, hosts)
}

/// The limits of most tests. The heap fits the runtime's region.
const LIMITS: Limits = Limits { heap: 48 << 20, fuel: 100_000_000, compile_fuel: 100_000_000, depth: Limits::DEPTH };

fn ragwort(limits: Limits) -> Ragwort {
    Ragwort::new(BUNDLE.with(Rc::clone), limits).expect("a runtime starts")
}

/// A module `main` of one file.
fn main(text: impl Into<String>) -> ModuleBuilder {
    ModuleBuilder::new("main").file("main.rg", text.into())
}

/// Runs `builder` and returns the value of its last form.
fn last_value(builder: ModuleBuilder, ragwort: &Ragwort) -> Result<Shown, Error> {
    let (_, value) = builder.run(ragwort)?;
    Ok(value)
}

/// The value of a run that gave the integer `integer`.
fn integer(integer: i64) -> Shown {
    Shown::Value(Value::Integer(integer))
}

/// Returns the first line of `message`: the error, without the traceback.
fn first_line(message: &str) -> &str {
    message.lines().next().unwrap_or("")
}

/// Returns the message of the error that `text` raises.
fn raised(ragwort: &Ragwort, text: &str) -> String {
    match main(text.to_string()).run(ragwort) {
        Err(Error::Raised { message, .. }) => message,
        Err(error) => panic!("{text}: {error:?}"),
        Ok(_) => panic!("{text}: nothing raised"),
    }
}

/// A host library with one call, `cancel-now`, which cancels the token in [`TOKEN`].
#[derive(crate::host::HostLibrary)]
#[host_library(crate = crate::host)]
enum Cancelling {
    CancelNow,
}

#[crate::host::host_call(crate = crate::host, name = "cancel-now")]
fn cancel_now() -> i64 {
    TOKEN.with_borrow(|token| {
        if let Some(token) = token {
            token.cancel();
        }
    });
    0
}

/// A host library whose one operation reaches the runtime in [`RUNTIME`] from inside a run. See [`reenter_call`].
#[derive(crate::host::HostLibrary)]
#[host_library(crate = crate::host)]
enum Reenter {
    #[host(ReenterCall)]
    Reenter,
}

/// `(reenter mode)`. Mode 0 runs another module and returns 1 if the runtime was busy. Mode 4 cancels the runtime's runs and
/// returns 4. Any other mode panics.
#[crate::host::host_call(name = "reenter", crate = crate::host)]
fn reenter_call(mode: i64) -> i64 {
    let ragwort = RUNTIME.with(|runtime| runtime.borrow().clone()).expect("a runtime to reach");
    match mode {
        0 => {
            let busy = matches!(main("7").run(&ragwort), Err(Error::Busy));
            if busy {
                1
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

/// A runtime set as the one that `reenter` reaches.
fn reentrant(limits: Limits) -> Ragwort {
    let ragwort = ragwort(limits);
    RUNTIME.with(|runtime| *runtime.borrow_mut() = Some(ragwort.clone()));
    ragwort
}

#[test]
fn plain_values_compare_as_eqv_and_equal() {
    assert!(Value::Integer(7).eqv(&Value::Integer(7)) && !Value::Integer(7).eqv(&Value::Float(7.0)));
    assert!(Value::Float(f64::NAN).eqv(&Value::Float(f64::NAN)) && !Value::Float(0.0).eqv(&Value::Float(-0.0)));
    assert!(Value::Char('a').equal(&Value::Char('a')) && !Value::Null.equal(&Value::Nil));
}

#[test]
fn run_returns_the_last_value() {
    let ragwort = ragwort(LIMITS);
    assert_eq!(last_value(main("(require scheme) (define x 20) (+ x 1) (* x 2)"), &ragwort).unwrap(), integer(40));
    assert_eq!(last_value(main("(require scheme) (define x 1)"), &ragwort).unwrap(), Shown::Value(Value::Void));
}

#[test]
fn values_come_back_as_immediates_or_written() {
    let ragwort = ragwort(LIMITS);
    let cases: [(&str, Shown); 8] = [
        ("#t", Shown::Value(Value::Boolean(true))),
        ("'()", Shown::Value(Value::Null)),
        ("#nil", Shown::Value(Value::Nil)),
        ("#\\x", Shown::Value(Value::Char('x'))),
        ("-7", integer(-7)),
        ("1.5", Shown::Value(Value::Float(1.5))),
        ("(list 1 \"two\" 'three)", Shown::Written("(1 \"two\" three)".to_string())),
        ("(expt 2 100)", Shown::Written("1267650600228229401496703205376".to_string())),
    ];
    for (source, expected) in cases {
        assert_eq!(last_value(main(format!("(require scheme) {source}")), &ragwort).unwrap(), expected, "{source}");
    }
}

#[test]
fn a_module_requires_another_by_name() {
    let ragwort = ragwort(LIMITS);
    let (util, value) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide twice) (define (twice x) (* 2 x))").run(&ragwort).unwrap();
    assert_eq!((util.name(), value), ("util", Shown::Value(Value::Void)));
    assert_eq!(last_value(main("(require util) (twice 21)").require(&util), &ragwort).unwrap(), integer(42));
    // Without the require, `util` is unknown.
    assert!(matches!(main("(require util) (twice 21)").run(&ragwort), Err(Error::Compile(_))));
}

#[test]
fn a_module_imports_prebuilt_and_other_modules_implicitly() {
    let ragwort = ragwort(LIMITS);
    assert_eq!(last_value(main("(+ 1 2)").implicit_prebuilt("scheme"), &ragwort).unwrap(), integer(3));
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide answer) (define answer 42)").run(&ragwort).unwrap();
    assert_eq!(last_value(main("answer").implicit(&util), &ragwort).unwrap(), integer(42));
    let missing = main("1").implicit_prebuilt("no/such");
    assert!(matches!(missing.run(&ragwort), Err(Error::UnknownModule(name)) if name == "no/such"));
}

#[test]
fn a_module_given_again_by_name_replaces_the_first() {
    let ragwort = ragwort(LIMITS);
    let (first, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide which) (define which 1)").run(&ragwort).unwrap();
    let (second, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide which) (define which 2)").run(&ragwort).unwrap();
    let builder = main("(require scheme util) which").require(&first).require(&second);
    assert_eq!(last_value(builder, &ragwort).unwrap(), integer(2));
}

#[test]
fn several_files_make_one_module() {
    let ragwort = ragwort(LIMITS);
    let builder = ModuleBuilder::new("main").file("a.rg", "(require scheme) (define a 40)").file("b.rg", "(+ a 2)");
    assert_eq!(last_value(builder, &ragwort).unwrap(), integer(42));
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
    let Err(Error::Compile(message)) = ModuleBuilder::new("main").file("a.rg", "(require scheme)\n(+ 1 nope)").run(&ragwort) else { panic!("a compile error") };
    assert_eq!(message, "a.rg:2:6: undefined identifier");
}

#[test]
fn a_raised_value_is_reported() {
    let ragwort = ragwort(LIMITS);
    let Err(Error::Raised { message, value }) = main("(require scheme) (error \"boom\" 1)").run(&ragwort) else { panic!("a raised value") };
    assert!(message.contains("boom"), "{message}");
    assert!(matches!(value, Shown::Written(_)), "{value:?}");
    let Err(Error::Raised { message, value }) = main("(require scheme) (raise 7)").run(&ragwort) else { panic!("a raised value") };
    assert_eq!(value, integer(7));
    assert!(message.contains('7'), "{message}");
    // The runtime goes on.
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), integer(3));
}

#[test]
fn a_compile_returns_its_warnings() {
    let ragwort = ragwort(LIMITS);
    let source = "(require scheme)\n(define (f x) (case (type-of x) [(strng) 1] [else 2]))\n(f 1)";
    let (module, value) = main(source).run(&ragwort).unwrap();
    assert_eq!(value, integer(2));
    assert_eq!(module.warnings(), ["main.rg:2:35: warning: unknown type-of kind: this datum will never match".to_string()]);
}

/// `Module::get` reads what a module provides, also what it passes on from another module. It reads no other definition and
/// no macro.
#[test]
fn a_module_gives_what_it_provides() {
    let ragwort = ragwort(LIMITS);
    let text = "(require scheme) (provide count name twice bump!) (define count 3) (define name \"bot\") (define secret 9) (define (bump!) (set! count (+ count 1))) (define-syntax twice (syntax-rules () [(_ x) (* 2 x)]))";
    let (inner, _) = ModuleBuilder::new("inner").file("inner.rg", text).run(&ragwort).unwrap();
    assert_eq!(inner.get("count").unwrap(), integer(3));
    assert_eq!(inner.get("name").unwrap(), Shown::Written("\"bot\"".to_string()));
    assert!(matches!(inner.get("secret"), Err(Error::NotProvided(name)) if name == "secret"));
    assert!(matches!(inner.get("twice"), Err(Error::NotProvided(_))));
    // A `set!` since the top level shows.
    last_value(main("(require inner) (bump!)").require(&inner), &ragwort).unwrap();
    assert_eq!(inner.get("count").unwrap(), integer(4));
    let (outer, _) = ModuleBuilder::new("outer").file("outer.rg", "(require inner) (provide count)").require(&inner).run(&ragwort).unwrap();
    assert_eq!(outer.get("count").unwrap(), integer(4));
    drop(ragwort);
    assert!(matches!(outer.get("count"), Err(Error::Dropped)));
}

#[test]
fn a_module_does_not_keep_its_runtime_alive() {
    let ragwort = ragwort(LIMITS);
    let (module, _) = main("1").run(&ragwort).unwrap();
    assert!(module.ragwort().is_some());
    drop(ragwort);
    assert!(module.ragwort().is_none());
}

#[test]
fn a_module_of_another_runtime_is_refused() {
    let (first, second) = (ragwort(LIMITS), ragwort(LIMITS));
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide one) (define one 1)").run(&first).unwrap();
    assert!(matches!(main("(require util) one").require(&util).run(&second), Err(Error::Foreign)));
    assert!(matches!(main("one").implicit(&util).run(&second), Err(Error::Foreign)));
}

#[test]
fn out_of_fuel_is_an_error() {
    let ragwort = ragwort(Limits { fuel: 1_000, compile_fuel: 2_000_000, ..LIMITS });
    let result = main("(require scheme) (let loop ([n 0]) (loop (+ n 1)))").run(&ragwort);
    assert!(matches!(result, Err(Error::OutOfFuel)), "{result:?}");
}

/// Decision A: a run that stops for lack of fuel runs no `dynamic-wind` exits.
#[test]
fn a_run_out_of_fuel_does_not_run_its_exits() {
    let ragwort = ragwort(Limits { fuel: 100_000, ..LIMITS });
    let (flag, _) = ModuleBuilder::new("flag")
        .file(
            "flag.rg",
            "(require scheme) (provide flag spin) (define flag (box #f)) (define (spin) (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (set-box! flag #t))))",
        )
        .run(&ragwort)
        .unwrap();
    assert!(matches!(main("(require flag) (spin)").require(&flag).run(&ragwort), Err(Error::OutOfFuel)));
    let read = main("(require scheme flag) (unbox flag)").require(&flag);
    assert_eq!(last_value(read, &ragwort).unwrap(), Shown::Value(Value::Boolean(false)));
}

/// The steps of the host before and after a run, such as building the table of the modules it requires, get fuel of their own.
#[test]
fn a_run_after_one_out_of_fuel_has_fuel_for_its_requires() {
    let ragwort = ragwort(Limits { fuel: 100_000, ..LIMITS });
    let (spin, _) = ModuleBuilder::new("spin").file("spin.rg", "(provide spin) (define (spin) (let loop () (loop)))").run(&ragwort).unwrap();
    assert!(matches!(main("(require spin) (spin)").require(&spin).run(&ragwort), Err(Error::OutOfFuel)));
    assert_eq!(last_value(main("1").require(&spin), &ragwort).unwrap(), Shown::Value(Value::Integer(1)));
    assert!(matches!(main("(require spin) (spin)").require(&spin).run(&ragwort), Err(Error::OutOfFuel)));
    assert_eq!(spin.get("spin").map(|shown| matches!(shown, Shown::Written(_))).ok(), Some(true));
}

#[test]
fn running_out_of_memory_is_an_error() {
    let ragwort = ragwort(Limits { heap: 4 << 20, ..LIMITS });
    let huge = main("(require scheme) (make-vector 10000000 0)");
    assert!(matches!(huge.run(&ragwort), Err(Error::OutOfMemory)));
}

/// An intrinsic that builds a list too long for the room left collects first. The garbage of the last run does not make the
/// next one fail.
#[test]
fn a_long_reverse_collects_the_garbage_of_the_last_run() {
    let ragwort = ragwort(Limits { heap: 16 << 20, ..LIMITS });
    for round in 0..3 {
        let reversed = main("(require scheme) (define (build i acc) (if (= i 0) acc (build (- i 1) (cons i acc)))) (length (reverse (build 125000 '())))");
        let value = last_value(reversed, &ragwort);
        assert!(matches!(value, Ok(Shown::Value(Value::Integer(125_000)))), "round {round}: {value:?}");
    }
}

/// A compile and the top level share one allowance, so a compile that uses it up ends as a run does.
#[test]
fn a_compile_stops_when_its_fuel_is_used_up() {
    let ragwort = ragwort(Limits { fuel: 0, compile_fuel: 100_000, ..LIMITS });
    // A macro that never returns.
    let spin = main("(require scheme) (define-syntax spin (lambda (stx) (let loop () (loop)))) (spin)");
    assert!(matches!(spin.run(&ragwort), Err(Error::OutOfFuel)));
    // A file of many requires.
    let requires = "(require scheme) ".repeat(5_000);
    assert!(matches!(main(requires).run(&ragwort), Err(Error::OutOfFuel)));
    // The runtime goes on.
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), integer(3));
}

#[test]
fn code_too_large_for_the_heap_does_not_compile() {
    let ragwort = ragwort(Limits { heap: 8 << 20, ..LIMITS });
    // Each branch result stays live until the call, so the sets of live values grow with the square of the count.
    let text = format!("(require scheme) (define (f x) (vector {}))", "(or x 1) ".repeat(3_000));
    let failed = main(text).run(&ragwort);
    assert!(matches!(failed, Err(Error::Compile(ref message)) if message.contains("code too large")) || matches!(failed, Err(Error::OutOfMemory)), "{failed:?}");
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), integer(3));
}

#[test]
fn a_top_level_that_yields_raises_an_error() {
    let ragwort = ragwort(LIMITS);
    let message = raised(&ragwort, "(require scheme) (co/yield 1)");
    assert!(message.contains("yield outside a coroutine"), "{message}");
    // A guard catches it, and the runtime goes on.
    assert_eq!(last_value(main("(require scheme) (guard (e (#t 7)) (co/yield 1))"), &ragwort).unwrap(), integer(7));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), integer(3));
}

#[test]
fn a_coroutine_lives_across_runs() {
    let ragwort = ragwort(LIMITS);
    // Does nothing: the runtime does not compact idle coroutines.
    ragwort.set_idle_coroutines(Some(2)).unwrap();
    let source = "(require scheme) (provide counters)
        (define (counter) (make-coroutine (lambda () (let loop ([n 1]) (co/yield n) (loop (+ n 1))))))
        (define counters (vector (counter) (counter) (counter) (counter) (counter) (counter)))";
    let (counters, _) = ModuleBuilder::new("counters").file("counters.rg", source).run(&ragwort).unwrap();
    let total = "(require scheme counters) (let loop ([i 0] [sum 0]) (if (= i 6) sum (loop (+ i 1) (+ sum (co/resume (vector-ref counters i))))))";
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), integer(6));
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), integer(12));
    // A top level that yields fails with an error. The counters go on.
    assert!(matches!(main("(require scheme) (co/yield 1)").run(&ragwort), Err(Error::Raised { .. })));
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), integer(18));
}

#[test]
fn a_fault_names_its_message_and_code() {
    assert_eq!(Error::Fault(Fault::Malformed).to_string(), "the executor stopped: malformed bytecode (malformed)");
}

#[test]
fn an_imported_procedure_with_a_constant_inlines_into_its_caller() {
    let ragwort = ragwort(LIMITS);
    let util = "(require scheme) (provide pick) (define (pick i) (vector-ref #(red green blue) i))";
    let (util, _) = ModuleBuilder::new("util").file("util.rg", util).run(&ragwort).expect("util loads");
    // The template of `pick` holds a vector, which the inlined copy reads from `util`'s program vector.
    assert_eq!(last_value(main("(require util) (pick 1)").require(&util), &ragwort).unwrap(), Shown::Written("green".to_string()));
    let Err(Error::Raised { message, .. }) = main("(require util) (pick 7)").require(&util).run(&ragwort) else { panic!("a raise") };
    // Inlined, the failing `vector-ref` is in `main`'s code: called, it would be in `pick`'s, at `util.rg`.
    assert!(message.contains("main.rg:1") && !message.contains("util.rg"), "{message}");
}

/// A `car` of a non-pair names `car` and its argument in the message.
#[test]
fn an_inline_car_failure_names_car_and_its_argument() {
    let ragwort = ragwort(LIMITS);
    let message = raised(&ragwort, "(require scheme) (define (f x) (car x)) (f 5)");
    assert_eq!(first_line(&message), "error: car: wrong type of argument: 5");
}

/// A prelude procedure whose `else` cp0 moved into a join keeps its inlined frame and the caller's line when that `else`
/// raises: the join runs in the frame of the code around it.
#[test]
fn a_raise_in_an_inlined_branch_join_keeps_its_frames() {
    let ragwort = ragwort(LIMITS);
    let message = raised(&ragwort, "(require scheme)\n(max 1 'a)");
    assert!(message.contains("\n  in max [inlined] (scheme/number:") && message.ends_with("\n  at main.rg:2"), "{message}");
}

#[test]
fn spread_intrinsic_calls_give_their_values_and_errors() {
    let ragwort = ragwort(LIMITS);
    let values = [
        ("(apply + '(1 2 3 4))", 10),
        ("(apply + 1 2 '(3 4))", 10),
        ("(rg/intr/apply + 1 '(2 3))", 6),
        ("(string-length (apply string-append (list \"ab\" \"c\" \"def\")))", 6),
        ("(apply max 3 '(9 2))", 9),
        ("(apply + '())", 0),
    ];
    for (expression, expected) in values {
        assert_eq!(last_value(main(format!("(require scheme) {expression}")), &ragwort).unwrap(), integer(expected), "{expression}");
    }
    // The first lines that the VM gave for the same errors.
    let errors = [
        ("(apply + 1 '(2 . 3))", "error: argument list is not a proper list"),
        ("(apply + 1 'x)", "error: argument list is not a proper list"),
        ("(apply + 1 '(2 a))", "error: +: wrong type of argument: 1 2 a"),
        ("(rg/intr/apply string-append \"a\" '(1))", "error: string-append: wrong type of argument: \"a\" 1"),
    ];
    for (expression, expected) in errors {
        let message = raised(&ragwort, &format!("(require scheme) {expression}"));
        assert_eq!(first_line(&message), expected, "{expression}");
    }
}

#[test]
fn procedural_macros_and_datatypes_run() {
    // A module-local `syntax-case` macro, one that calls `define-for-syntax` code, and `define-datatype` with `cases`, whose
    // transformers the runtime runs while it compiles.
    let source = "(require scheme)
(define-for-syntax double (lambda (n) (* 2 n)))
(define-syntax swap! (lambda (stx) (syntax-case stx () ((_ a b) #'(let ((t a)) (set! a b) (set! b t))))))
(define-syntax const-doubled (lambda (stx) (syntax-case stx () ((_ n) (datum->syntax stx (double (syntax->datum #'n)))))))
(define-datatype shape shape? (disc (r number?)) (quad (s number?)))
(define (area x) (cases shape x (disc (r) (* 3 r r)) (quad (s) (* s s))))
(define p 1)
(define q 2)
(swap! p q)
(+ (* 1000 p) (* 100 q) (const-doubled 21) (area (disc 2)) (area (quad 3)))";
    assert_eq!(last_value(main(source), &ragwort(LIMITS)).unwrap(), integer(2163));
}

#[test]
fn source_calls_host_calls_by_name() {
    let ragwort = ragwort(LIMITS);
    assert_eq!(last_value(main("(rg/intr cancel-now)"), &ragwort).unwrap(), integer(0));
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
    requires: &[],
};

/// A bundle's modules call the bundle's host calls, also in their top levels. Without the host calls, they do not load.
#[test]
fn a_bundle_calls_its_host_calls() {
    let bundle = bundle_of(&[&SCHEME, &TRIPLED], crate::hosts!(Tripling)).expect("the bundle builds");
    let ragwort = Ragwort::new(bundle, LIMITS).expect("a runtime starts");
    assert_eq!(last_value(main("(require scheme lib/tripled) (+ nine (triple 5))"), &ragwort).unwrap(), integer(24));
    let bare = bundle_of(&[&SCHEME, &TRIPLED], crate::Hosts::NONE).expect("the bundle builds");
    assert!(matches!(Ragwort::new(bare, LIMITS), Err(Error::Compile(_))));
}

/// A bundle refuses hosts whose tables are not those of their declarations.
#[test]
fn hosts_must_match_their_declarations() {
    let hosts = crate::hosts!(Tripling, Reenter);
    for (wasm, defs) in hosts.wasm.iter().zip(hosts.defs) {
        assert_eq!(wasm.defs, *defs);
    }
    let missing = crate::Hosts { wasm: &[], ..hosts };
    assert!(matches!(bundle_of(&[&SCHEME], missing), Err(Error::Hosts(_))));
}

/// A host library whose call has the name of the standard primitive `car`.
#[derive(crate::host::HostLibrary)]
#[host_library(crate = crate::host)]
enum Shadowing {
    ShadowCar,
}

#[crate::host::host_call(crate = crate::host, name = "car")]
fn shadow_car(number: i64) -> i64 {
    number
}

/// A bundle refuses a host call named like a standard primitive, and names it.
#[test]
fn a_host_call_named_like_a_primitive_is_refused_by_name() {
    let refused = bundle_of(&[&SCHEME], crate::hosts!(Tripling, Shadowing));
    let Err(Error::Hosts(message)) = refused else { panic!("the bundle refuses the hosts") };
    assert_eq!(message, "host call `car` has the name of a standard primitive");
}

/// A host call that calls the API of its own runtime while it runs gets [`Error::Busy`]. A panic poisons the runtime.
#[test]
fn a_host_call_cannot_run_a_module_of_its_runtime() {
    let ragwort = reentrant(LIMITS);
    assert_eq!(last_value(main("(require scheme) (rg/intr reenter 0)"), &ragwort).unwrap(), integer(1));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), integer(3));
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| main("(require scheme) (rg/intr reenter 3)").run(&ragwort)));
    assert!(panicked.is_err());
    assert!(matches!(main("1").run(&ragwort), Err(Error::Poisoned)));
    RUNTIME.with(|runtime| *runtime.borrow_mut() = None);
}

/// A run that is cancelled ends at its next pause, without running its `dynamic-wind` exits. The flag stays set, so the next
/// call runs nothing, and the runtime runs code again once the token is reset.
#[test]
fn a_cancelled_run_ends() {
    let ragwort = reentrant(LIMITS);
    let (state, _) = ModuleBuilder::new("state").file("state.rg", "(require scheme) (provide left mark!) (define left 0) (define (mark!) (set! left 1))").run(&ragwort).unwrap();
    let text = "(require scheme state) (dynamic-wind (lambda () #f) (lambda () (rg/intr reenter 4) (let loop () (loop))) (lambda () (mark!)))";
    assert!(matches!(main(text).require(&state).run(&ragwort), Err(Error::Cancelled)));
    assert!(matches!(main("1").run(&ragwort), Err(Error::Cancelled)));
    ragwort.cancel_token().reset();
    assert_eq!(state.get("left").unwrap(), integer(0));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), integer(3));
    RUNTIME.with(|runtime| *runtime.borrow_mut() = None);
}

/// A loop that a host call cancels part way ends with `Cancelled` through a token that the runtime was given.
#[test]
fn a_run_that_the_host_cancels_ends_with_cancelled() {
    let token = CancelToken::new();
    TOKEN.with_borrow_mut(|slot| *slot = Some(token.clone()));
    let ragwort = ragwort(LIMITS);
    ragwort.set_cancel_token(token.clone());
    let source = "(require scheme) (rg/intr cancel-now) (let loop ([n 0]) (loop (+ n 1)))";
    assert!(matches!(main(source).run(&ragwort), Err(Error::Cancelled)));
    token.reset();
    assert_eq!(last_value(main("(require scheme) 3"), &ragwort).unwrap(), integer(3));
    TOKEN.with_borrow_mut(|slot| *slot = None);
}

/// Any thread cancels a runtime through a clone of its token.
#[test]
fn a_cancel_token_is_set_from_another_thread() {
    let ragwort = ragwort(LIMITS);
    let token = ragwort.cancel_token();
    std::thread::spawn(move || token.cancel()).join().expect("the thread ends");
    assert!(matches!(main("1").run(&ragwort), Err(Error::Cancelled)));
    // A new token replaces the one that is set.
    ragwort.set_cancel_token(CancelToken::new());
    assert_eq!(last_value(main("1"), &ragwort).unwrap(), integer(1));
}

/// A module whose two procedures call helpers defined after them, and whose last line raises in `outer{which}`, called through a
/// vector so that only the helper can be inlined.
fn own_calls(which: u32) -> ModuleBuilder {
    let text = format!(
        "(require scheme)\n(define (outer1 x) (+ 1 (h1 x)))\n(define (outer2 x) (+ 1 (h2 x)))\n(define (h1 y) (car y))\n(define (h2 y) (car y))\n((vector-ref (vector outer{which}) 0) 5)"
    );
    main(text)
}

/// Returns whether the helper of `outer{which}` was inlined, as the trace of what `builder` raised shows.
fn helper_inlined(builder: ModuleBuilder, ragwort: &Ragwort, which: u32) -> bool {
    let Err(Error::Raised { message, .. }) = builder.run(ragwort) else { panic!("a raised value") };
    let inlined = format!("in h{which} [inlined] (main.rg:");
    let called = format!("in h{which} (main.rg:");
    assert!(message.contains(&inlined) || message.contains(&called), "{message}");
    message.contains(&inlined)
}

/// Returns the default options with an own-inline limit of `limit`.
fn own_limit(limit: u32) -> CompilerOptions {
    CompilerOptions { own_inline_limit: Some(limit), ..CompilerOptions::DEFAULT }
}

#[test]
fn compiler_options_are_set_per_bundle_and_per_module() {
    let ragwort = ragwort(LIMITS);
    assert!(helper_inlined(own_calls(2), &ragwort, 2));
    assert!(!helper_inlined(own_calls(2).compiler_options(own_limit(0)), &ragwort, 2));
    // Each helper's template has two nodes, so a limit of two inlines the first call only.
    assert!(helper_inlined(own_calls(1).compiler_options(own_limit(2)), &ragwort, 1));
    assert!(!helper_inlined(own_calls(2).compiler_options(own_limit(2)), &ragwort, 2));
    assert!(helper_inlined(own_calls(2).compiler_options(CompilerOptions::DEFAULT), &ragwort, 2));
    // A bundle's options are the default of its runtimes' modules, which a module's own options replace.
    let bundle = bundle_of(&[&SCHEME], Hosts::NONE).expect("the bundle builds");
    let off = Ragwort::new(bundle.with_compiler_options(own_limit(0)), LIMITS).expect("a runtime starts");
    assert!(!helper_inlined(own_calls(1), &off, 1));
    assert!(helper_inlined(own_calls(1).compiler_options(CompilerOptions::DEFAULT), &off, 1));
    assert_eq!(last_value(main("(require scheme) (define (f x) (* x 2)) (f 21)"), &off).unwrap(), integer(42));
}
