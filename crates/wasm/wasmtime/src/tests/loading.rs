//! Loading source inside the runtime with `gc_load_module` (`ABI.md`, section 4.20): a failed load leaves the runtime as it
//! was, untrusted source of any size fails with a status and never traps, and a load collects while it runs.

use ragwort_common_front::Backend;
use ragwort_common_types::gc::Value;
use ragwort_wasm_host::{Engine, Export, HostDispatch, Wasm, WasmRuntime, WasmSession};
use ragwort_wasm_layout::{ERR_OUT_OF_MEMORY, ERROR_SENTINEL};

use super::*;

/// The heap of the runtimes of these tests.
const HEAP: u32 = 48 << 20;

/// A stand-in for `scheme/debug`, whose requests compiled code does not run yet.
const DEBUG_STUB: &str = "(provide (all-var-defined-out))
(define debug/info (lambda args #f))
(define debug/traceback (lambda args #f))
";

/// Makes a string of `text` in the runtime.
fn string_in(instance: &mut <Wasmtime as Engine>::Instance, text: &str) -> u64 {
    let mut result = [0];
    let len = text.len() as u64;
    instance.call(Export::ScratchReserve, &[len], &mut result).expect("gc_scratch_reserve");
    instance.write(result[0] as u32, text.as_bytes()).expect("the text fits");
    let mut address = [0];
    instance.call(Export::LastErrorAddr, &[], &mut address).expect("gc_last_error_addr");
    instance.call(Export::StringFromScratch, &[len], &mut result).expect("gc_string_from_scratch");
    let made = result[0];
    if made == ERROR_SENTINEL {
        let mut status = [0; 4];
        instance.read(address[0] as u32, &mut status).expect("the last-error word");
        panic!("the string is not made: status {}", i32::from_le_bytes(status));
    }
    made
}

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
    instance.call(Export::LoadModule, &[name_value, source_value, libraries], &mut result).expect("gc_load_module does not trap");
    if result[0] == ERROR_SENTINEL {
        let mut status = [0; 4];
        instance.read(error_word, &mut status).expect("the last-error word");
        return Err(i32::from_le_bytes(status));
    }
    let pair = result[0];
    instance.call(Export::Car, &[pair], &mut result).expect("gc_car");
    let ran = result[0] == Value::TRUE.to_bits();
    instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
    Ok((ran, result[0]))
}

/// Makes a string of `text` that the scope keeps until the step ends.
fn kept_string(session: &mut WasmSession<'_, '_, Wasmtime>, text: &str) -> u64 {
    session
        .with_cx(|cx| {
            let string = ragwort_common_core::host::HostCx::string(cx, text)?;
            Ok::<u64, ragwort_common_core::Fault>(ragwort_common_core::host::HostCx::str_value(cx, string).bits())
        })
        .expect("the string is made")
}

/// Records `module`, what a load returned, in `libraries` under `name`.
fn register(session: &mut WasmSession<'_, '_, Wasmtime>, libraries: u64, name: &str, loaded: u64) {
    let instance = session.instance();
    let mut result = [0];
    instance.call(Export::Car, &[loaded], &mut result).expect("gc_car");
    let module = result[0];
    let key = string_in(instance, name);
    instance.call(Export::TableSet, &[libraries, key, module], &mut result).expect("gc_table_set");
}

/// Loads every library of Scheme and the `scheme` umbrella into a new table, and returns the table in a root slot.
fn prelude(runtime: &mut WasmRuntime<Wasmtime>) -> ragwort_wasm_host::WasmHandle {
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 32);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Loads collect while their forms run, so the table goes to a root slot at once.
            let made = result[0];
            let handle = session.with_cx(|cx| ragwort_common_core::host::HostCx::root(cx, cx.value_from_bits(made))).expect("a root slot");
            let mut pending: Vec<(&str, &str)> = Vec::new();
            for (name, text) in ragwort_scheme::MODULES {
                if name == "scheme/debug" {
                    pending.push((name, DEBUG_STUB));
                } else {
                    pending.push((name, text));
                }
            }
            pending.push(ragwort_scheme::SCHEME);
            // A library loads once the libraries it requires have, so the list goes round until each has.
            let mut misses = 0;
            while let Some((name, text)) = pending.first().copied() {
                pending.remove(0);
                let libraries = libraries_of(session, &handle);
                match load_in(session, name, text, libraries) {
                    Ok((true, loaded)) => {
                        register(session, libraries, name, loaded);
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
fn libraries_of(session: &mut WasmSession<'_, '_, Wasmtime>, handle: &ragwort_wasm_host::WasmHandle) -> u64 {
    session.with_cx(|cx| ragwort_common_core::host::HostCx::root_value(cx, handle).map(|value| value.bits())).expect("the table")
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
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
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
            let (ran, printer) = load_in(session, "printer", PRINTER, table).expect("a module loads after the failure");
            assert!(ran);
            register(session, table, "printer", printer);
            let (ran, user) = load_in(session, "user", USER, table).expect("a module that requires it loads");
            assert!(ran);
            let mut result = [0];
            session.instance().call(Export::Cdr, &[user], &mut result).expect("gc_cdr");
            assert_eq!(result[0], Value::fixnum(1).expect("a fixnum").to_bits());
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
fn still_loads(runtime: &mut WasmRuntime<Wasmtime>, libraries: &ragwort_wasm_host::WasmHandle) {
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
(churn 300)
(define also (vector kept (string-append \"a\" \"b\")))
(churn 300)
(+ (length kept) (length (vector-ref also 0)) (string-length (vector-ref also 1)))";

#[test]
fn a_load_collects_while_its_forms_run() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let libraries = prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1 << 34);
            let table = libraries_of(session, &libraries);
            let (ran, loaded) = load_in(session, "churn", CHURN, table).expect("the load collects instead of running out");
            assert!(ran);
            let mut result = [0];
            session.instance().call(Export::Cdr, &[loaded], &mut result).expect("gc_cdr");
            assert_eq!(result[0], Value::fixnum(2002).expect("a fixnum").to_bits());
        })
        .expect("a step");
}
