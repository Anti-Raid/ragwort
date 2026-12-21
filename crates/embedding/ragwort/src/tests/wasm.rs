//! The wasm back end of [`crate::wasm`]: a bundle of Scheme's modules, runs with requires, reading a module's variables, errors
//! with their position, host calls by name, warnings, cancelling, and blame. Each result that the VM also gives is checked
//! against it.

use std::cell::RefCell;
use std::rc::Rc;

use crate::wasm::{EngineOptions, Shown, WasmBundle, WasmRagwort};
use crate::{CancelToken, Error, Limits, ModuleBuilder, Ragwort, SCHEME, Value};

thread_local! {
    /// Scheme's modules for the wasm runtime, compiled once for the tests of a thread.
    static WASM_BUNDLE: Rc<WasmBundle> = Rc::new(WasmBundle::build_runtime(&runtime_asset(), &[&SCHEME], EngineOptions::DEFAULT, crate::hosts!(Cancelling)).expect("the wasm bundle builds"));
    /// Scheme's bundle for the VM.
    static VM_BUNDLE: Rc<crate::Bundle> = Rc::new(Ragwort::build_bundle(&[&SCHEME], 64 << 20).expect("Scheme's bundle builds"));
    /// The token that the host call `cancel-now` cancels.
    static TOKEN: RefCell<Option<CancelToken>> = const { RefCell::new(None) };
}

/// The runtime that the tests run: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names, such as a stress build.
fn runtime_asset() -> Vec<u8> {
    match std::env::var_os("RAGWORT_TEST_RUNTIME") {
        Some(path) => std::fs::read(&path).expect("the runtime that RAGWORT_TEST_RUNTIME names"),
        None => crate::wasm::RUNTIME.to_vec(),
    }
}

/// The limits of these tests. The heap fits the runtime's region.
const LIMITS: Limits = Limits { heap: 48 << 20, fuel: 100_000_000, cleanup_fuel: 100_000, compile_fuel: 100_000_000, depth: Limits::DEPTH };

fn wasm() -> WasmRagwort {
    WasmRagwort::new(WASM_BUNDLE.with(Rc::clone), LIMITS).expect("a wasm runtime starts")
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

#[test]
fn a_run_requires_a_module_and_returns_its_last_value() {
    let ragwort = wasm();
    let (util, value) = ragwort.run("util", &[("util.rg", "(require scheme) (provide twice) (define (twice x) (* 2 x))")], &[]).unwrap();
    assert_eq!((util.name(), value), ("util", Shown::Value(Value::Void)));
    let (_, value) = ragwort.run("main", &[("main.rg", "(require util) (twice 21)")], &[&util]).unwrap();
    assert_eq!(value, Shown::Value(Value::Integer(42)));
    // Without the require, `util` is unknown.
    assert!(matches!(ragwort.run("main", &[("main.rg", "(require util) (twice 21)")], &[]), Err(Error::Compile(_))));
}

#[test]
fn values_come_back_as_immediates_or_written() {
    let ragwort = wasm();
    let cases: [(&str, Shown); 8] = [
        ("#t", Shown::Value(Value::Boolean(true))),
        ("'()", Shown::Value(Value::Null)),
        ("#nil", Shown::Value(Value::Nil)),
        ("#\\x", Shown::Value(Value::Char('x'))),
        ("-7", Shown::Value(Value::Integer(-7))),
        ("1.5", Shown::Value(Value::Float(1.5))),
        ("(list 1 \"two\" 'three)", Shown::Written("(1 \"two\" three)".to_string())),
        ("(expt 2 100)", Shown::Written("1267650600228229401496703205376".to_string())),
    ];
    for (source, expected) in cases {
        let text = format!("(require scheme) {source}");
        let (_, value) = ragwort.run("main", &[("main.rg", &text)], &[]).unwrap();
        assert_eq!(value, expected, "{source}");
    }
}

#[test]
fn a_module_variable_is_read_by_name() {
    let ragwort = wasm();
    let (module, _) = ragwort.run("main", &[("main.rg", "(require scheme) (provide x) (define x 5) (define (bump!) (set! x (+ x 1))) (bump!)")], &[]).unwrap();
    assert_eq!(ragwort.get(&module, "x").unwrap(), Shown::Value(Value::Integer(6)));
    assert!(matches!(ragwort.get(&module, "nope"), Err(Error::NotProvided(name)) if name == "nope"));
}

#[test]
fn an_imported_procedure_with_a_constant_inlines_into_its_caller() {
    let ragwort = wasm();
    let util = "(require scheme) (provide pick) (define (pick i) (vector-ref #(red green blue) i))";
    let (util, _) = ragwort.run("util", &[("util.rg", util)], &[]).expect("util loads");
    // The template of `pick` holds a vector, which the inlined copy reads from `util`'s program vector.
    let (_, value) = ragwort.run("main", &[("main.rg", "(require util) (pick 1)")], &[&util]).expect("it runs");
    assert_eq!(value, Shown::Written("green".to_string()));
    let Err(Error::Raised { message, .. }) = ragwort.run("main", &[("main.rg", "(require util) (pick 7)")], &[&util]) else { panic!("a raise") };
    // Inlined, the failing `vector-ref` is in `main`'s code: called, it would be in `pick`'s, at `util.rg`.
    assert!(message.contains("main.rg:1") && !message.contains("util.rg"), "{message}");
}

#[test]
fn errors_name_where_they_are() {
    let ragwort = wasm();
    let source = "(require scheme)\n(+ 1 nope)";
    let Err(Error::Compile(message)) = ragwort.run("main", &[("a.rg", source)], &[]) else { panic!("a compile error") };
    let vm = Ragwort::new(VM_BUNDLE.with(Rc::clone), LIMITS).expect("a VM runtime starts");
    let Err(Error::Compile(vm_message)) = ModuleBuilder::new("main").file("a.rg", source).run(&vm) else { panic!("a compile error on the VM") };
    assert_eq!(message, vm_message);
    let Err(Error::Raised { message, value }) = ragwort.run("main", &[("main.rg", "(require scheme) (raise 7)")], &[]) else { panic!("a raise") };
    assert_eq!(value, Value::Integer(7));
    assert!(message.contains('7'), "{message}");
}

#[test]
fn a_compile_returns_its_warnings() {
    let ragwort = wasm();
    let source = "(require scheme)\n(define (f x) (case (type-of x) [(strng) 1] [else 2]))\n(f 1)";
    let (module, value) = ragwort.run("main", &[("main.rg", source)], &[]).unwrap();
    assert_eq!(value, Shown::Value(Value::Integer(2)));
    assert_eq!(module.warnings(), ["main.rg:2:35: warning: unknown type-of kind: this datum will never match".to_string()]);
}

#[test]
fn several_files_make_one_module() {
    let ragwort = wasm();
    let files = [("a.rg", "(require scheme) (define a 40)"), ("b.rg", "(+ a 2)")];
    let (_, value) = ragwort.run("main", &files, &[]).unwrap();
    assert_eq!(value, Shown::Value(Value::Integer(42)));
}

#[test]
fn source_calls_host_calls_by_name() {
    let ragwort = wasm();
    let (_, value) = ragwort.run("main", &[("main.rg", "(rg/intr cancel-now)")], &[]).unwrap();
    assert_eq!(value, Shown::Value(Value::Integer(0)));
}

#[test]
fn set_idle_coroutines_does_nothing_on_wasm() {
    let ragwort = wasm();
    assert!(ragwort.set_idle_coroutines(Some(1)).is_ok());
    let (_, value) = ragwort.run("main", &[("main.rg", "(require scheme) 1")], &[]).unwrap();
    assert_eq!(value, Shown::Value(Value::Integer(1)));
}

/// A loop that a host call cancels part way ends with `Cancelled` on both back ends, and both runtimes run again once the
/// token is reset.
#[test]
fn a_run_that_the_host_cancels_ends_with_cancelled_on_both_back_ends() {
    let source = "(require scheme) (rg/intr cancel-now) (let loop ([n 0]) (loop (+ n 1)))";
    let token = CancelToken::new();
    TOKEN.with_borrow_mut(|slot| *slot = Some(token.clone()));
    let wasm = wasm();
    wasm.set_cancel_token(token.clone());
    assert!(matches!(wasm.run("main", &[("main.rg", source)], &[]), Err(Error::Cancelled)));
    let vm = Ragwort::with_hosts(VM_BUNDLE.with(Rc::clone), crate::hosts!(Cancelling), LIMITS).expect("a VM runtime starts");
    vm.set_cancel_token(token.clone());
    token.reset();
    assert!(matches!(ModuleBuilder::new("main").file("main.rg", source).run(&vm), Err(Error::Cancelled)));
    token.reset();
    let (_, value) = wasm.run("again", &[("again.rg", "(require scheme) 3")], &[]).unwrap();
    assert_eq!(value, Shown::Value(Value::Integer(3)));
    let (_, value) = ModuleBuilder::new("again").file("again.rg", "(require scheme) 3").run(&vm).unwrap();
    assert_eq!(value, Value::Integer(3));
    TOKEN.with_borrow_mut(|slot| *slot = None);
}

/// A `car` of a non-pair names `car` and its argument in the message, on both back ends.
#[test]
fn an_inline_car_failure_names_car_and_its_argument() {
    let source = "(require scheme) (define (f x) (car x)) (f 5)";
    let wasm = wasm();
    let Err(Error::Raised { message: wasm_message, .. }) = wasm.run("main", &[("main.rg", source)], &[]) else { panic!("a raise on wasm") };
    let vm = Ragwort::new(VM_BUNDLE.with(Rc::clone), LIMITS).expect("a VM runtime starts");
    let Err(Error::Raised { message: vm_message, .. }) = ModuleBuilder::new("main").file("main.rg", source).run(&vm) else { panic!("a raise on the VM") };
    assert_eq!(first_line(&wasm_message), first_line(&vm_message));
    assert!(wasm_message.contains("car") && wasm_message.contains('5'), "{wasm_message}");
}

/// A prelude procedure whose `else` cp0 moved into a join keeps its inlined frame and the caller's line when that `else` raises, on
/// both back ends: the join runs in the frame of the code around it.
#[test]
fn a_raise_in_an_inlined_branch_join_keeps_its_frames() {
    let source = "(require scheme)\n(max 1 'a)";
    let wasm = wasm();
    let Err(Error::Raised { message: wasm_message, .. }) = wasm.run("main", &[("main.rg", source)], &[]) else { panic!("a raise on wasm") };
    let vm = Ragwort::new(VM_BUNDLE.with(Rc::clone), LIMITS).expect("a VM runtime starts");
    let Err(Error::Raised { message: vm_message, .. }) = ModuleBuilder::new("main").file("main.rg", source).run(&vm) else { panic!("a raise on the VM") };
    for message in [&wasm_message, &vm_message] {
        assert!(message.contains("\n  in max [inlined] (scheme/number:") && message.ends_with("\n  at main.rg:2"), "{message}");
    }
}

#[test]
fn spread_intrinsic_calls_agree_with_the_vm() {
    let vm = Ragwort::new(VM_BUNDLE.with(Rc::clone), LIMITS).expect("a VM runtime starts");
    let values = [
        ("(apply + '(1 2 3 4))", 10),
        ("(apply + 1 2 '(3 4))", 10),
        ("(rg/intr/apply + 1 '(2 3))", 6),
        ("(string-length (apply string-append (list \"ab\" \"c\" \"def\")))", 6),
        ("(apply max 3 '(9 2))", 9),
        ("(apply + '())", 0),
    ];
    for (expression, expected) in values {
        let source = format!("(require scheme) {expression}");
        let (_, wasm_value) = wasm().run("main", &[("main.rg", &source)], &[]).unwrap();
        let (_, vm_value) = ModuleBuilder::new("main").file("main.rg", source.clone()).run(&vm).unwrap();
        assert_eq!(wasm_value, Shown::Value(Value::Integer(expected)), "{expression}");
        assert_eq!(vm_value, Value::Integer(expected), "{expression}");
    }
    // An improper list, a last argument that is no list, and a wrong argument among the list's elements raise the same error on
    // both back ends.
    for expression in ["(apply + 1 '(2 . 3))", "(apply + 1 'x)", "(apply + 1 '(2 a))", "(rg/intr/apply string-append \"a\" '(1))"] {
        let source = format!("(require scheme) {expression}");
        let Err(Error::Raised { message: wasm_message, .. }) = wasm().run("main", &[("main.rg", &source)], &[]) else { panic!("a raise on wasm: {expression}") };
        let Err(Error::Raised { message: vm_message, .. }) = ModuleBuilder::new("main").file("main.rg", source.clone()).run(&vm) else { panic!("a raise on the VM: {expression}") };
        assert_eq!(first_line(&wasm_message), first_line(&vm_message), "{expression}");
    }
}

#[test]
fn procedural_macros_and_datatypes_run_on_both_back_ends() {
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
    let (_, wasm_value) = wasm().run("main", &[("main.rg", source)], &[]).unwrap();
    let vm = Ragwort::new(VM_BUNDLE.with(Rc::clone), LIMITS).expect("a VM runtime starts");
    let (_, vm_value) = ModuleBuilder::new("main").file("main.rg", source).run(&vm).unwrap();
    assert_eq!(wasm_value, Shown::Value(Value::Integer(2163)));
    assert_eq!(vm_value, Value::Integer(2163));
}

/// Returns the first line of `message`: the error, without the traceback.
fn first_line(message: &str) -> &str {
    message.lines().next().unwrap_or("")
}

#[test]
fn out_of_fuel_is_an_error() {
    let limits = Limits { fuel: 1_000, compile_fuel: 2_000_000, ..LIMITS };
    let ragwort = WasmRagwort::new(WASM_BUNDLE.with(Rc::clone), limits).expect("a wasm runtime starts");
    let result = ragwort.run("main", &[("main.rg", "(require scheme) (let loop ([n 0]) (loop (+ n 1)))")], &[]);
    assert!(matches!(result, Err(Error::OutOfFuel)), "{result:?}");
}
