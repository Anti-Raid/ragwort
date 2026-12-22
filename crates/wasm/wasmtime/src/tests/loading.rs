//! Loading source inside the runtime with `gc_load_module` (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20): a failed load leaves the runtime as it
//! was, untrusted source of any size fails with a status and never traps, and a load collects while it runs.

use ragwort_wasm_host_old::{Export, HostDispatch, Wasm, WasmRuntime, WasmSession};
use ragwort_wasm_host_old::layout::{ERROR_SENTINEL, STATUS_OUT_OF_MEMORY as ERR_OUT_OF_MEMORY, VALUE_FALSE, VALUE_NULL, VALUE_TRUE};

use super::*;

/// The heap of the runtimes of these tests.
const HEAP: u32 = 48 << 20;
/// The heap of the tests that fill it or make several times its size of garbage. A stress run collects so often that its time
/// grows with this.
const SMALL_HEAP: u32 = 12 << 20;

/// Loads `source` as the module `name` with `gc_load_module`. Returns whether every form ran and the module, or the raised
/// value, or the status of a failure. A trap fails the test.
fn load_in(session: &mut WasmSession<'_, '_, Wasmtime>, name: &str, source: &str, libraries: u64) -> Result<(bool, u64), i32> {
    // The strings stay in the scope until the step ends, so a collection inside the load keeps them.
    let name_value = kept_string(session, name);
    let source_value = kept_string(session, source);
    let instance = session.instance();
    let mut result = [0];
    instance.call(Export::LastErrorAddr, &[], &mut result).expect("gc_last_error_addr");
    let error_word = result[0] as u32;
    instance.call(Export::LoadModule, &[name_value, source_value, libraries, VALUE_FALSE], &mut result).expect("gc_load_module does not trap");
    if result[0] == ERROR_SENTINEL {
        let mut status = [0; 4];
        instance.read(error_word, &mut status).expect("the last-error word");
        return Err(i32::from_le_bytes(status));
    }
    let pair = result[0];
    instance.call(Export::Car, &[pair], &mut result).expect("gc_car");
    let ran = result[0] == VALUE_TRUE;
    instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
    Ok((ran, result[0]))
}

/// Makes a string of `text` that the scope keeps until the step ends.
fn kept_string(session: &mut WasmSession<'_, '_, Wasmtime>, text: &str) -> u64 {
    session
        .with_cx(|cx| {
            let string = ragwort_embedding_host::host::HostCx::string(cx, text)?;
            Ok::<u64, ragwort_embedding_host::Fault>(ragwort_embedding_host::host::HostCx::str_value(cx, string).bits())
        })
        .expect("the string is made")
}

/// Records `module`, what a load returned, in `libraries` under `name`.
fn register(session: &mut WasmSession<'_, '_, Wasmtime>, libraries: u64, key: u64, loaded: u64) {
    // `loaded` is held nowhere a collection sees, so nothing between the load and the table write allocates: the key was made
    // before the load, and the table write keeps its own arguments.
    let instance = session.instance();
    let mut result = [0];
    instance.call(Export::VectorRef, &[loaded, 0], &mut result).expect("gc_vector_ref");
    let module = result[0];
    instance.call(Export::TableSet, &[libraries, key, module], &mut result).expect("gc_table_set");
}

/// Loads every library of Scheme and the `scheme` umbrella into a new table, and returns the table in a root slot.
pub(crate) fn prelude(runtime: &mut WasmRuntime<Wasmtime>) -> ragwort_wasm_host_old::WasmHandle {
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Loads collect while their forms run, so the table goes to a root slot at once.
            let made = result[0];
            let handle = session.with_cx(|cx| ragwort_embedding_host::host::HostCx::root(cx, cx.value_from_bits(made))).expect("a root slot");
            let mut pending: Vec<(&str, &str)> = ragwort_embedding_modules::MODULES.to_vec();
            pending.push(ragwort_embedding_modules::SCHEME);
            // A library loads once the libraries it requires have, so the list goes round until each has.
            let mut misses = 0;
            while let Some((name, text)) = pending.first().copied() {
                pending.remove(0);
                let libraries = libraries_of(session, &handle);
                let key = kept_string(session, name);
                match load_in(session, name, text, libraries) {
                    Ok((true, loaded)) => {
                        register(session, libraries, key, loaded);
                        misses = 0;
                    }
                    other => {
                        misses += 1;
                        assert!(misses <= pending.len() + 1, "the library {name} does not load: {other:?}");
                        pending.push((name, text));
                    }
                }
            }
            handle
        })
        .expect("a step")
}

/// Returns the value in the root slot of `handle`, inside a step.
pub(crate) fn libraries_of(session: &mut WasmSession<'_, '_, Wasmtime>, handle: &ragwort_wasm_host_old::WasmHandle) -> u64 {
    session.with_cx(|cx| ragwort_embedding_host::host::HostCx::root_value(cx, handle).map(|value| value.bits())).expect("the table")
}

/// A module that builds a list too long for the arena.
const TOO_LONG: &str = "(require scheme)
(define (build n acc) (if (= n 0) acc (build (- n 1) (cons n acc))))
(length (build 100000000 (quote ())))";

/// A small module with a definition, and one that requires it.
const PRINTER: &str = "(require scheme)
(provide show)
(define (show v) (if (number? v) (number->string v) \"?\"))";
const USER: &str = "(require scheme printer)
(string-length (show (+ 1 2)))";

#[test]
fn a_failed_load_leaves_later_loads_working() {
    let mut runtime = test_runtime(SMALL_HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    // Running out of memory fails the step, so the host goes on in the next one.
    let failed = runtime.step(|session| {
        Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
        let table = libraries_of(session, &libraries);
        load_in(session, "long", TOO_LONG, table).map(|(ran, _)| ran)
    });
    assert!(matches!(failed, Ok(Err(ERR_OUT_OF_MEMORY)) | Err(_)), "{failed:?}");
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, &libraries);
            let key = kept_string(session, "printer");
            let (ran, printer) = load_in(session, "printer", PRINTER, table).expect("a module loads after the failure");
            assert!(ran);
            register(session, table, key, printer);
            let (ran, user) = load_in(session, "user", USER, table).expect("a module that requires it loads");
            assert!(ran);
            let mut result = [0];
            session.instance().call(Export::VectorRef, &[user, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(result[0], fixnum(1));
        })
        .expect("a step");
}

/// Returns a source of `functions` definitions in the style of the corpus file `compile-speed/big.rg`.
fn big_source(functions: usize) -> String {
    let mut text = String::from("(require scheme)\n");
    for index in 0..functions {
        text.push_str(&format!(
            "(define (sum{index} v n)\n  (let loop ([i 0] [acc 0])\n    (if (< i n)\n        (loop (+ i 1) (if (even? i) (+ acc (* {index} (vector-ref v i))) (- acc i)))\n        (if (> acc 100) (string-append \"big\" (number->string acc)) \"small\"))))\n(define (pick{index} xs)\n  (map (lambda (x) (+ x {index})) (filter odd? xs)))\n(define (name{index} event)\n  (cond [(equal? event \"join\") 1] [(equal? event \"leave\") 2] [(equal? event \"ban\") 3] [else 0]))\n"
        ));
    }
    text
}

#[test]
fn a_huge_source_fails_with_a_status() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    let failed = runtime.step(|session| {
        Wasm::<Wasmtime>::set_fuel(session, 1 << 34);
        let table = libraries_of(session, &libraries);
        load_in(session, "big", &big_source(12_000), table).map(|(ran, _)| ran)
    });
    assert!(matches!(failed, Ok(Err(ERR_OUT_OF_MEMORY)) | Err(_)), "{failed:?}");
    still_loads(&mut runtime, &libraries);
}

/// Loads a small module in a new step, as a host does after a load failed.
fn still_loads(runtime: &mut WasmRuntime<Wasmtime>, libraries: &ragwort_wasm_host_old::WasmHandle) {
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, libraries);
            let (ran, _) = load_in(session, "printer", PRINTER, table).expect("a module loads after the failure");
            assert!(ran);
        })
        .expect("a step");
}

/// Returns the next number of a linear congruential generator, so the random sources are the same on every run.
fn next_random(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state >> 33
}

/// Returns about `bytes` bytes of random tokens: brackets, symbols, numbers, strings, quotes and comments.
fn random_source(seed: u64, bytes: usize) -> String {
    let mut state = seed;
    let mut text = String::from("(require scheme)\n");
    let tokens = ["(", ")", "[", "]", "'", "`", ",", ",@", "#(", "x", "define", "lambda", "let", "if", "123", "-4.5", "\"s\"", "#t", "#\\a", ";c\n", "#;", ".", "#u8(", "|", "#|", "|#", "1/2", "#e1.5"];
    while text.len() < bytes {
        let token = tokens[next_random(&mut state) as usize % tokens.len()];
        text.push_str(token);
        text.push(' ');
    }
    text
}

#[test]
fn large_and_random_sources_never_trap() {
    let mut sources = Vec::new();
    let mut list = String::from("(define x '(");
    for index in 0..700_000 {
        list.push_str(&format!("{} ", index % 1000));
    }
    list.push_str("))");
    sources.push(("long-list", list));
    sources.push(("long-string", format!("(define s \"{}\")", "a".repeat(4 << 20))));
    sources.push(("long-symbol", format!("(define {} 1)", "s".repeat(2 << 20))));
    sources.push(("deep-quote", format!("(define x '{}{})", "(".repeat(200_000), ")".repeat(200_000))));
    sources.push(("deep-call", format!("(require scheme)\n(define x {}0{})", "(+ 1 ".repeat(100_000), ")".repeat(100_000))));
    let mut symbols = String::from("(define x '(");
    for index in 0..300_000 {
        symbols.push_str(&format!("s{index} "));
    }
    symbols.push_str("))");
    sources.push(("many-symbols", symbols));
    for seed in 1..4 {
        sources.push(("random", random_source(seed, 2 << 20)));
    }
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    for (name, source) in &sources {
        // Any status or result will do; a trap fails `load_in`.
        let ended = runtime.step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 34);
            let table = libraries_of(session, &libraries);
            load_in(session, name, source, table).map(|(ran, _)| ran)
        });
        eprintln!("{name}: {ended:?}");
        still_loads(&mut runtime, &libraries);
    }
}


/// A module whose forms make far more garbage than the arena holds, and keep one list in a variable across it.
const CHURN: &str = "(require scheme)
(define (build n acc) (if (= n 0) acc (build (- n 1) (cons n acc))))
(define kept (build 1000 (quote ())))
(define (churn n) (if (= n 0) (quote done) (begin (build 100000 (quote ())) (churn (- n 1)))))
(churn 75)
(define also (vector kept (string-append \"a\" \"b\")))
(churn 75)
(+ (length kept) (length (vector-ref also 0)) (string-length (vector-ref also 1)))";

#[test]
fn a_load_collects_while_its_forms_run() {
    let mut runtime = test_runtime(SMALL_HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 34);
            let table = libraries_of(session, &libraries);
            let (ran, loaded) = load_in(session, "churn", CHURN, table).expect("the load collects instead of running out");
            assert!(ran);
            let mut result = [0];
            session.instance().call(Export::VectorRef, &[loaded, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(result[0], fixnum(2002));
        })
        .expect("a step");
}


/// Loads `source` as the module `main` in a runtime with the prelude, and returns what it returned: `(#t . #(module value warnings))`
/// with the value's bits, `(#f . raised)`, or `(#nil . error)`.
pub(super) fn load_main(source: &str) -> (u64, u64) {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, &libraries);
            let name = kept_string(session, "main");
            let text = kept_string(session, source);
            let instance = session.instance();
            let mut result = [0];
            instance.call(Export::LoadModule, &[name, text, table, VALUE_FALSE], &mut result).expect("gc_load_module does not trap");
            assert_ne!(result[0], ERROR_SENTINEL, "the load fails with a status");
            let pair = result[0];
            instance.call(Export::Car, &[pair], &mut result).expect("gc_car");
            let head = result[0];
            instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
            let tail = result[0];
            if head == VALUE_TRUE {
                instance.call(Export::VectorRef, &[tail, 1], &mut result).expect("gc_vector_ref");
                return (head, result[0]);
            }
            (head, tail)
        })
        .expect("a step")
}

#[test]
fn tracebacks_and_blame_match_the_bytecode_back_end() {
    // The bytecode back end gives these lists for the same source named `main` (as in the corpus files `cmp/tb`, `zd/g1` and
    // `tableopt/has`). Each check that holds adds its bit to the result.
    let source = r#"(require scheme)
(define (inner x) (vector-ref x 9))
(define (middle x) (+ 1 (inner x)))
(define (outer x) (+ 1 (middle x)))
(define (car-of x) (car x))
(define call #f)
(set! call (lambda (f . a) (let ((r (apply f a))) r)))
(define (tail f x) (f x))
(+ (if (equal? (guard (e (#t (error-object-traceback e))) (outer (vector 1)))
               '((inner "main" 2) (middle "main" 3) (outer "main" 4) (#f "main" 9))) 1 0)
   (if (equal? (guard (e (#t (error-object-traceback e))) (call tail car-of 5))
               '((car-of "main" 5) (#f "(...tail calls...)" #f) (call "main" 7) (#f "main" 11))) 2 0)
   (if (equal? (guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e)))) (table-has? 5 'x))
               '(wrong-type table-has? (5 x))) 4 0))"#;
    assert_eq!(load_main(source), (VALUE_TRUE, fixnum(7)));
}

#[test]
fn debug_info_and_traceback_walk_the_records() {
    // Level 0 is the request; level 1 is the frame that made it; a tail call leaves a gap. (`lines` and `wrapper` are called
    // through vectors, so that neither is inlined.)
    let source = r#"(require scheme)
(define (named) (let ((r (debug/info 1 "n"))) r))
(define (lines) (let ((r (debug/traceback))) r))
(define (wrapper) ((vector-ref (vector lines) 0)))
(+ (if (equal? (call-with-values (lambda () (debug/info 0 "sln")) list) '("[native]" -1 "info")) 1 0)
   (if (equal? (named) "named") 2 0)
   (if (equal? (let ((r ((vector-ref (vector wrapper) 0)))) r) "main:3 function lines\n(...tail calls...)\nmain:7\n") 4 0)
   (if (equal? (call-with-values (lambda () (debug/info named "na")) list) '("named" 0 #f)) 8 0))"#;
    assert_eq!(load_main(source), (VALUE_TRUE, fixnum(15)));
}

/// Loads `source` as `main`, which must fail to read, expand or compile, and returns the error's kind, message and
/// irritants: the module's name, then the line and column where the error starts.
fn load_error(source: &str) -> (&'static str, String, Vec<i64>) {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, &libraries);
            let (_, error) = load_in(session, "main", source, table).expect("the load returns");
            let instance = session.instance();
            let mut result = [0];
            instance.call(Export::ErrorKind, &[error], &mut result).expect("gc_error_kind");
            let kind = ragwort_embedding_host::Fault::KINDS[result[0] as usize];
            instance.call(Export::ErrorMessage, &[error], &mut result).expect("gc_error_message");
            let message = result[0];
            instance.call(Export::ErrorIrritants, &[error], &mut result).expect("gc_error_irritants");
            let mut at = result[0];
            let mut numbers = Vec::new();
            while at != VALUE_NULL {
                instance.call(Export::Car, &[at], &mut result).expect("gc_car");
                if let Some(number) = as_fixnum(result[0]) {
                    numbers.push(number);
                }
                instance.call(Export::Cdr, &[at], &mut result).expect("gc_cdr");
                at = result[0];
            }
            let message = session
                .with_cx(|cx| {
                    let message = cx.value_from_bits(message);
                    ragwort_embedding_host::host::HostCx::as_string(cx, message)
                })
                .expect("a message")
                .expect("a string");
            (kind, message, numbers)
        })
        .expect("a step")
}

#[test]
fn load_errors_say_what_and_where() {
    // The irritants after the file are the line, the column, and the byte offsets where the wrong part starts and ends.
    let cases = [
        ("(require scheme)\n(define x (car '(1 2))", "unclosed list, string, or comment", [2, 1], "("),
        ("(require scheme)\n(+ 1 (frobnicate 1))", "undefined identifier", [2, 7], "frobnicate"),
        ("(require scheme)\n(define y 1)\n  (let 5)", "bad syntax", [3, 8], "5"),
    ];
    for (source, problem, place, wrong) in cases {
        let (kind, message, numbers) = load_error(source);
        assert_eq!((kind, message.as_str(), &numbers[..2]), ("syntax", problem, &place[..]), "{source}");
        let [start, end] = numbers[2..] else { panic!("no span: {numbers:?}") };
        assert_eq!(&source[start as usize..end as usize], wrong, "{source}");
    }
}

/// A source of `count` definitions, each its own top-level form, and a last form that adds a few of them up.
fn many_forms(count: usize) -> String {
    let mut source = String::from("(require scheme)\n");
    for index in 0..count {
        source.push_str(&format!("(define (f{index} x) (+ x {index}))\n"));
    }
    source.push_str("(+ (f0 1) (f1 1) (f2 1))\n");
    source
}

#[test]
fn the_forms_of_a_load_share_a_few_modules() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    let before = runtime.live_modules();
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, &libraries);
            let (ran, loaded) = load_in(session, "many", &many_forms(200), table).expect("the load runs");
            assert!(ran);
            let mut result = [0];
            session.instance().call(Export::VectorRef, &[loaded, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(result[0], fixnum(6));
        })
        .expect("a step");
    // The 201 forms run no code while they compile, so they share modules, which the host links once each. Their code fits
    // the open module's cap of 256 KiB, so it fills one module, not 201.
    assert_eq!(runtime.live_modules() - before, 1);
}

/// A library with a counter that later loads can see.
const COUNTER: &str = "(require scheme)
(provide bump! seen)
(define count 0)
(define (bump!) (set! count (+ count 1)))
(define (seen) count)";

#[test]
fn a_raise_part_way_keeps_what_the_forms_before_it_did() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, &libraries);
            let key = kept_string(session, "counter");
            let (ran, loaded) = load_in(session, "counter", COUNTER, table).expect("the counter loads");
            assert!(ran);
            register(session, table, key, loaded);
            // The forms run in order: the first counts, the second raises, and the third never runs.
            let (ran, raised) = load_in(session, "main", "(require scheme counter) (bump!) (raise 7) (bump!)", table).expect("the load runs");
            assert!(!ran);
            assert_eq!(raised, fixnum(7));
            let mut result = [0];
            let (ran, loaded) = load_in(session, "after", "(require scheme counter) (seen)", table).expect("the load runs");
            assert!(ran);
            session.instance().call(Export::VectorRef, &[loaded, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(result[0], fixnum(1));
        })
        .expect("a step");
}

#[test]
fn a_program_reads_an_assigned_library_variable_as_it_is_now() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, &libraries);
            let key = kept_string(session, "tally");
            // `total` is not the first variable, so a read of the wrong slot shows.
            let source = "(require scheme) (provide add! total) (define other 1) (set! other 2) (define total 10) (define (add! n) (set! total (+ total n)))";
            let (ran, loaded) = load_in(session, "tally", source, table).expect("the library loads");
            assert!(ran);
            register(session, table, key, loaded);
            let program = "(require scheme tally) (define (read) total) (define before (read)) (add! 5) (+ (* 100 before) (read))";
            let (ran, loaded) = load_in(session, "main", program, table).expect("the load runs");
            assert!(ran);
            let mut result = [0];
            session.instance().call(Export::VectorRef, &[loaded, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(result[0], fixnum(1015));
        })
        .expect("a step");
}

#[test]
fn case_lambda_clauses_and_inner_closures_read_what_they_captured() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let table = libraries_of(session, &libraries);
            // The vector keeps the procedures unknown to the compiler, so each call runs a closure and reads its upvalues.
            let program = "(require scheme)
(define (make a b c) (case-lambda [() c] [(x) (+ a x)] [(x y) (lambda (z) (+ (* 1000 a) (* 100 b) (* 10 c) x y z))]))
(define made (vector (make 1 2 3) (make 4 5 6)))
(define (pick i) (vector-ref made i))
(+ (* 1000000 ((pick 0))) (* 100000 ((pick 1) 2)) (((pick 1) 1 1) 1))";
            let (ran, loaded) = load_in(session, "main", program, table).expect("the load runs");
            assert!(ran);
            let mut result = [0];
            session.instance().call(Export::VectorRef, &[loaded, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(result[0], fixnum(3_000_000 + 600_000 + 4_563));
        })
        .expect("a step");
}

#[test]
fn a_macro_runs_in_the_load_that_defines_it() {
    // The compile-time code runs as soon as it is compiled, so each finishes the module that it is in; the runtime forms
    // after it still share one.
    let source = "(require scheme)
(define-for-syntax triple (lambda (n) (* 3 n)))
(define-syntax tripled (lambda (stx) (datum->syntax stx (triple 4))))
(define a (tripled))
(define-syntax twice (syntax-rules () ((_ e) (+ e e))))
(+ a (twice 5))";
    assert_eq!(load_main(source), (VALUE_TRUE, fixnum(22)));
}

/// A second runtime of an engine that loads the same source as the first gets the modules that the first compiled: the
/// engine's memo grows only once.
#[test]
fn a_second_runtime_reuses_the_modules_that_the_first_compiled() {
    let engine = Wasmtime::new().expect("an engine");
    let module = engine.load(&super::runtime_asset()).expect("the runtime compiles");
    let mut first = ragwort_wasm_host_old::WasmRuntime::with_module(&engine, &module, HEAP, HostDispatch::NONE).expect("a runtime");
    prelude(&mut first);
    let compiled = engine.compiled_modules();
    assert!(compiled > 0, "the prelude's modules are kept");
    let mut second = ragwort_wasm_host_old::WasmRuntime::with_module(&engine, &module, HEAP, HostDispatch::NONE).expect("a runtime");
    prelude(&mut second);
    assert_eq!(engine.compiled_modules(), compiled, "the second runtime compiled nothing new");
}

/// A pool of one runtime holds every module that the runtime loads, refuses a second runtime, and gives the memory of a dropped
/// one to the next with nothing left in it.
#[test]
fn a_pool_bounds_the_runtimes_and_reuses_their_memory() {
    let pooling = Some(Pooling { runtimes: 1 });
    let options = EngineOptions { inlining: false, parallel_compilation: false, pooling, ..EngineOptions::DEFAULT };
    let engine = Wasmtime::with_options(options).expect("the engine starts");
    let module = engine.load(&runtime_asset()).expect("the runtime compiles");
    for _ in 0..2 {
        let mut runtime = WasmRuntime::with_module(&engine, &module, HEAP, HostDispatch::NONE).expect("the pool has room");
        for number in 1..4 {
            load_last(&mut runtime, &format!("(define v (rg/intr make-vector 1000 {number})) (rg/intr vector-ref v 999)"), 1 << 32);
        }
        assert!(WasmRuntime::with_module(&engine, &module, HEAP, HostDispatch::NONE).is_err(), "the pool holds one runtime");
    }
}
