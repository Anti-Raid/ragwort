//! Programs from source on the wasm back end. Each source loads inside the runtime (`gc_load_module`), runs on wasmtime, and
//! must give the result that the VM gave. The VM's results are recorded in [`super::vm_recorded`], since the VM was deleted.

use ragwort_embedding_host::Fault;
use ragwort_wasm_host::layout::{VALUE_FALSE, VALUE_NULL, VALUE_TRUE, VALUE_VOID};
use ragwort_wasm_host::{Export, HostDispatch, Loaded, Ran, Wasm, WasmHandle, WasmRuntime, WasmSession};

use super::*;

/// The fuel of each run, as hosts give it.
const FUEL: u64 = 10_000_000;

/// The fuel of each load, which also reads, expands and compiles the source.
const LOAD_FUEL: u64 = 1 << 32;

/// A result, the same on both back ends.
#[derive(Clone, Debug, PartialEq)]
enum Seen {
    Fixnum(i64),
    Boolean(bool),
    /// A value of another kind, by its bits on the VM or in the runtime, which differ.
    Other,
    /// A raise of an error object of this fault kind.
    Raised(&'static str),
}

fn seen_bits(bits: u64) -> Seen {
    if bits & 1 == 0 {
        return Seen::Fixnum(bits as i64 >> 1);
    }
    if bits == VALUE_TRUE || bits == VALUE_FALSE {
        return Seen::Boolean(bits == VALUE_TRUE);
    }
    Seen::Other
}

/// Returns what the VM gave for every form of `source`: the `Debug` form of the last form's result, recorded before the VM
/// was deleted.
fn on_vm(source: &str) -> &'static str {
    vm_recorded::vm_recorded(&format!("ragwort_wasm_wasmtime::programs::{source}"))
}

/// Returns the fault kind of the error object `raised`.
fn error_kind(session: &mut WasmSession<'_, '_, Wasmtime>, raised: u64) -> &'static str {
    let mut results = [0];
    session.instance().call(Export::ErrorKind, &[raised], &mut results).expect("gc_error_kind");
    Fault::KINDS[results[0] as usize]
}

/// Loads `source` as the module `main` with `gc_load_module`, requiring from `libraries`. Returns how its last form ended, and
/// the last form's value if every form ran.
fn load_main(runtime: &mut WasmRuntime<Wasmtime>, libraries: &WasmHandle, source: &str) -> (Seen, Option<WasmHandle>) {
    match runtime.load_source("main", &[("main", source)], libraries, &[], LOAD_FUEL).expect("the load runs") {
        Loaded::Ran { last, .. } => {
            let seen = runtime.step(|session| Wasm::<Wasmtime>::value(session, &last).map(|value| seen_bits(value.bits()))).expect("a step");
            (seen.expect("the last value"), Some(last))
        }
        Loaded::Raised { raised, .. } => {
            let kind = runtime
                .step(|session| {
                    let value = Wasm::<Wasmtime>::value(session, &raised).expect("the raised value");
                    error_kind(session, value.bits())
                })
                .expect("a step");
            (Seen::Raised(kind), None)
        }
        Loaded::Failed { message, .. } => panic!("the source does not load: {message}"),
    }
}

/// Runs `thunk`, a procedure of no arguments, as the body of a new coroutine on `fuel`, and goes on after each pause. Returns
/// how it ended and the count of pauses.
fn run_thunk(runtime: &mut WasmRuntime<Wasmtime>, thunk: &WasmHandle, fuel: u64) -> (Result<Seen, Fault>, u32) {
    let mut outcome = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, fuel);
            let body = Wasm::<Wasmtime>::value(session, thunk)?;
            let coroutine = Wasm::<Wasmtime>::make_coroutine(session, body)?;
            Wasm::<Wasmtime>::resume(session, coroutine, &[]).map(|ran| ended(session, ran))
        })
        .expect("a step");
    let mut pauses = 0;
    while let Ok(None) = outcome {
        pauses += 1;
        outcome = runtime.step(|session| Wasm::<Wasmtime>::run(session).map(|ran| ended(session, ran))).expect("a step");
    }
    (outcome.map(|seen| seen.unwrap_or(Seen::Other)), pauses)
}

/// How a run on wasmtime ended, read inside its last step.
fn ended(session: &mut WasmSession<'_, '_, Wasmtime>, ran: Ran<'_>) -> Option<Seen> {
    match ran {
        Ran::Done(value) => Some(seen_bits(value.bits())),
        Ran::Raised(value) => Some(Seen::Raised(error_kind(session, value.bits()))),
        Ran::Paused => None,
        Ran::Yielded { .. } => panic!("the program yielded"),
    }
}

/// Runs every form of `source` on wasmtime and returns the last form's result.
fn on_wasm(source: &str) -> Seen {
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    load_main(&mut runtime, &libraries, source).0
}

/// Runs `source` on wasmtime, checks that it gives what the VM gave, and returns the result.
fn agree(source: &str) -> Seen {
    let seen = on_wasm(source);
    assert_eq!(format!("{seen:?}"), on_vm(source), "{source}");
    seen
}

#[test]
fn programs_from_source_run_on_wasmtime_as_on_the_vm() {
    assert_eq!(agree("(rg/intr + 40 2)"), Seen::Fixnum(42));
    // Module variables, across forms.
    assert_eq!(agree("(define x 40) (define y (rg/intr + x 1)) (rg/intr + y 1)"), Seen::Fixnum(42));
    assert_eq!(agree("(define v '#(1 2 3)) (rg/intr vector-ref v 2)"), Seen::Fixnum(3));
    assert_eq!(agree("(if (rg/intr < 1 2) 'yes 'no)"), Seen::Other);
    assert_eq!(agree("(rg/intr eq? (rg/intr car '(a b)) 'a)"), Seen::Boolean(true));
    // A fault raises the same error on both.
    assert_eq!(agree("(rg/intr car 5)"), Seen::Raised("wrong-type"));
}

#[test]
fn the_forms_of_a_file_link_into_one_module() {
    // Several forms with loops, closures, constants, table reads and module variables, each with its own functions,
    // table slots, globals and cells.
    let source = "(define t (rg/intr make-table)) (rg/intr table-set! t 'k 5)
        (define v '#(1 2 3))
        (define f (lambda (x) (rg/intr + x 1)))
        (define n (rg/loop l ((i 0) (acc 0)) (if (rg/intr = i 1000) (rg/break l acc) (rg/continue l (rg/intr + i 1) (rg/intr + acc (rg/intr table-ref t 'k 0))))))
        (rg/intr + n (rg/intr vector-ref v 2) (if (rg/intr procedure? f) 1 0))";
    assert_eq!(agree(source), Seen::Fixnum(5004));
}

#[test]
fn a_long_loop_pauses_and_goes_on() {
    let source = "(define n 300000) (rg/loop loop ((i n) (acc 0)) (if (rg/intr = i 0) (rg/break loop acc) (rg/continue loop (rg/intr - i 1) (rg/intr + acc i))))";
    assert_eq!(agree(source), Seen::Fixnum(45_000_150_000));
    // The same loop in a procedure that the host runs pauses at step boundaries, and the host goes on with it.
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    let thunk = format!("(lambda () {source})");
    let thunk = load_main(&mut runtime, &libraries, &thunk).1.expect("a procedure");
    let (seen, pauses) = run_thunk(&mut runtime, &thunk, FUEL);
    assert_eq!(seen, Ok(Seen::Fixnum(45_000_150_000)));
    assert!(pauses > 0, "the loop never paused");
}

#[test]
fn calls_guards_and_debug_requests_compile() {
    let seen = agree("(define (f x) (rg/intr + x 1)) (f 2)");
    assert_eq!(seen, Seen::Fixnum(3));
    let seen = agree("(rg/guard e (rg/intr raise 42) e)");
    assert_eq!(seen, Seen::Fixnum(42));
    // Every request compiles now: a debug request at level 0 is the request itself, line -1.
    let seen = agree("(rg/intr debug-info 0 \"l\")");
    assert_eq!(seen, Seen::Fixnum(-1));
}

#[test]
fn a_run_out_of_fuel_fails_and_the_runtime_runs_the_next_program() {
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    let forever = load_main(&mut runtime, &libraries, "(lambda () (rg/loop forever () 0))").1.expect("a procedure");
    let answer = load_main(&mut runtime, &libraries, "(lambda () (rg/intr + 40 2))").1.expect("a procedure");
    assert_eq!(run_thunk(&mut runtime, &forever, 1000).0, Err(Fault::OutOfFuel));
    assert_eq!(run_thunk(&mut runtime, &answer, 1000).0, Ok(Seen::Fixnum(42)));
}

/// Calls `procedure` with `args` through `gc_call`, an export that runs it from inside the runtime, and returns whether it
/// returned and what it returned or raised, or the export's status if it failed. The arguments are fixnums, and each call
/// holds the list it is given, so a collection inside the step frees nothing that this needs.
fn call_inside(session: &mut WasmSession<'_, '_, Wasmtime>, procedure: u64, args: &[u64]) -> Result<(bool, u64), i32> {
    let instance = session.instance();
    let mut result = [0];
    let mut list = VALUE_NULL;
    for arg in args.iter().rev() {
        instance.call(Export::Cons, &[*arg, list], &mut result).expect("gc_cons");
        list = result[0];
    }
    instance.call(Export::LastErrorAddr, &[], &mut result).expect("gc_last_error_addr");
    let error_word = result[0] as u32;
    instance.call(Export::Call, &[procedure, list], &mut result).expect("gc_call");
    if result[0] == ragwort_wasm_host::layout::ERROR_SENTINEL {
        let mut status = [0; 4];
        instance.read(error_word, &mut status).expect("the last-error word");
        return Err(i32::from_le_bytes(status));
    }
    let pair = result[0];
    instance.call(Export::Car, &[pair], &mut result).expect("gc_car");
    let returned = result[0] == VALUE_TRUE;
    instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
    Ok((returned, result[0]))
}

#[test]
fn an_export_of_the_runtime_runs_compiled_procedures_inside_it() {
    let source = "(define (sum-and-pair x y) (rg/intr cons (rg/intr + x y) (rg/intr vector x y)))
                  (define (next x) (rg/intr + x 1))
                  (define (bad) (rg/intr car 5))
                  (define (count n) (rg/loop loop ((i n) (acc 0)) (if (rg/intr = i 0) (rg/break loop acc) (rg/continue loop (rg/intr - i 1) (rg/intr + acc i)))))
                  (rg/intr vector sum-and-pair next bad count)";
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    let loaded = load_main(&mut runtime, &libraries, source).1.expect("the procedures");
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let procedures = Wasm::<Wasmtime>::value(session, &loaded).expect("the vector").bits();
            let procedure = |session: &mut WasmSession<'_, '_, Wasmtime>, index: u64| {
                let mut result = [0];
                session.instance().call(Export::VectorRef, &[procedures, index], &mut result).expect("gc_vector_ref");
                result[0]
            };

            // Several arguments, and allocations of the procedure, which go through the runtime's exports.
            let sum_and_pair = procedure(session, 0);
            let (returned, pair) = call_inside(session, sum_and_pair, &[fixnum(40), fixnum(2)]).expect("the call ends");
            assert!(returned);
            let mut result = [0];
            session.instance().call(Export::Car, &[pair], &mut result).expect("gc_car");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(42));
            session.instance().call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
            session.instance().call(Export::VectorRef, &[result[0], 1], &mut result).expect("gc_vector_ref");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(2));
            // One argument.
            let next = procedure(session, 1);
            assert_eq!(call_inside(session, next, &[fixnum(41)]).map(|(returned, value)| (returned, seen_bits(value))), Ok((true, Seen::Fixnum(42))));
            // A raise comes back as the raised value.
            let bad = procedure(session, 2);
            let (returned, raised) = call_inside(session, bad, &[]).expect("the call ends");
            assert!(!returned);
            session.instance().call(Export::ErrorKind, &[raised], &mut result).expect("gc_error_kind");
            assert_eq!(Fault::KINDS[result[0] as usize], "wrong-type");
            // A long run pauses inside the call and goes on.
            let count = procedure(session, 3);
            assert_eq!(call_inside(session, count, &[fixnum(300_000)]).map(|(_, value)| seen_bits(value)), Ok(Seen::Fixnum(45_000_150_000)));
            // A run that spends the allowance fails the export.
            Wasm::<Wasmtime>::set_fuel(session, 10);
            assert_eq!(call_inside(session, count, &[fixnum(300_000)]), Err(ragwort_wasm_host::layout::STATUS_OUT_OF_WORK));
            // The runtime still runs procedures after it.
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            assert_eq!(call_inside(session, next, &[fixnum(1)]).map(|(_, value)| seen_bits(value)), Ok(Seen::Fixnum(2)));
        })
        .expect("a step");
    // The step ended, so the arena is the runtime's alone again: it collects.
    runtime.collect().expect("a collection");
}

#[test]
fn a_mutable_import_sees_the_library_s_later_stores() {
    let library = "(provide counter bump) (define counter 1) (set! counter (rg/intr + counter 1))
                   (define (bump) (set! counter (rg/intr + counter 1)))";
    let main = "(require \"lib\") (lambda () counter)";
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    let Loaded::Ran { module: lib, .. } = runtime.load_source("lib", &[("lib", library)], &libraries, &[], LOAD_FUEL).expect("the load runs") else {
        panic!("the library does not load");
    };
    runtime.add_to_libraries(&libraries, "lib", &lib).expect("the library is added");
    // The library's forms store into its variables, and the program reads them.
    let read = load_main(&mut runtime, &libraries, main).1.expect("the reader");
    assert_eq!(run_thunk(&mut runtime, &read, FUEL).0, Ok(Seen::Fixnum(2)));
    // The library stores again; the program sees the store.
    let bump = runtime.module_get(&lib, "bump").expect("a read of the module").expect("bump");
    run_thunk(&mut runtime, &bump, FUEL).0.expect("bump runs");
    assert_eq!(run_thunk(&mut runtime, &read, FUEL).0, Ok(Seen::Fixnum(3)));

    // A program that requires a library the runtime does not know does not load.
    let mut fresh = test_runtime(32 << 20, HostDispatch::NONE);
    let empty = fresh.make_libraries().expect("a table of libraries");
    let loaded = fresh.load_source("main", &[("main", main)], &empty, &[], LOAD_FUEL).expect("the load runs");
    assert!(matches!(loaded, Loaded::Failed { .. }), "a program with an unknown library loaded");
}

#[test]
fn guards_dynamic_wind_continuations_and_coroutines_agree_with_the_vm() {
    // Dynamic-wind implemented exactly as in `prelude/dynamic-wind.rg`: winders run on raise and on call/cc escape + re-entry.
    let dynamic_wind = "
        (define (dynamic-wind before thunk after)
          (let* ((_ (before))
                 (outside (rg/intr winders))
                 (_ (rg/intr set-winders! (rg/intr cons (rg/intr make-winder before after) outside)))
                 (results (rg/intr collect thunk))
                 (_ (rg/intr set-winders! outside)))
            (after)
            (rg/intr/apply values results)))
    ";

    // Guard catches raise across dynamic-wind, running `after` before the handler runs.
    let seen = agree(&format!(
        "{dynamic_wind}
         (define log 0)
         (define (note n) (set! log (rg/intr + (rg/intr * log 10) n)))
         (let ((caught
                 (rg/guard e
                   (dynamic-wind
                     (lambda () (note 1))
                     (lambda () (note 2) (rg/intr raise 9))
                     (lambda () (note 3)))
                   (begin (note 4) e))))
           (rg/intr + (rg/intr * log 10) caught))"
    ));
    assert_eq!(seen, Seen::Fixnum(12349));

    // Multi-shot `call/cc` escaping and re-entering a `dynamic-wind` runs `after` then `before` then `after`.
    let seen = agree(&format!(
        "{dynamic_wind}
         (define log 0)
         (define saved #f)
         (define (note n) (set! log (rg/intr + (rg/intr * log 10) n)))
         (define (enter)
           (dynamic-wind
             (lambda () (note 1))
             (lambda ()
               (let ((v (rg/intr call/cc (lambda (k) (set! saved k) 2))))
                 (note v)))
             (lambda () (note 3))))
         ((lambda ()
            (enter)
            (let ((k saved))
              (if k (begin (set! saved #f) (k 5)) log))))"
    ));
    assert_eq!(seen, Seen::Fixnum(123153));

    // Escape continuation `call/ec` used after return raises `continuation-used`, caught by guard.
    let seen = agree(
        "(define saved #f)
         (rg/intr call/ec (lambda (k) (set! saved k) 1))
         (rg/guard e (saved 2) (rg/intr eq? (rg/intr error-object-kind e) 'continuation-used))",
    );
    assert_eq!(seen, Seen::Boolean(true));

    // Coroutine yielding multiple times, raising unhandled error -> state becomes error (3), re-raised in resumer.
    let seen = agree(
        "(define co
           (rg/intr make-coroutine
             (lambda (x)
               (let ((y (rg/intr co/yield (rg/intr + x 1))))
                 (rg/intr raise (rg/intr + x y))))))
         (define a (rg/intr co/resume co 10))
         (define b (rg/guard e (rg/intr co/resume co 20) e))
         (define st (rg/intr coroutine-state co))
         (rg/intr + (rg/intr * st 1000) (rg/intr + a b))",
    );
    assert_eq!(seen, Seen::Fixnum(3041));

    // `(co/running)` is a running coroutine both on the main stack and inside a coroutine.
    let seen = agree(
        "(define inner (rg/intr make-coroutine (lambda () (rg/intr eq? (rg/intr co/running) inner))))
         (let ((top (rg/intr co/running)))
           (if (rg/intr coroutine? top)
             (if (rg/intr eq? top (rg/intr co/running))
               (if (rg/intr = (rg/intr coroutine-state top) 1)
                 (rg/intr co/resume inner)
                 #f)
               #f)
             #f))",
    );
    assert_eq!(seen, Seen::Boolean(true));

    // Nested guards with `set!` on an outer variable + `set-winders!` validation.
    let seen = agree(
        "(let ((x 1))
           (rg/guard outer
             (begin
               (set! x 2)
               (rg/guard inner
                 (begin
                   (set! x 3)
                   (rg/intr set-winders! 99))
                 (begin
                   (set! x (rg/intr + x 10))
                   (rg/intr raise (rg/intr error-object-kind inner)))))
             (if (rg/intr eq? outer 'wrong-type) x 0)))",
    );
    assert_eq!(seen, Seen::Fixnum(13));

    // `set-winders!` inline push/pop fast paths and slow-path validation of invalid pairs. A load runs each top-level form
    // with the winders that it started with, so the pushes and pops are in one form, which the VM never ran.
    let seen = on_wasm(
        "(define w (rg/intr make-winder (lambda () 0) (lambda () 0)))
         (define a (rg/guard e (rg/intr set-winders! (rg/intr cons 1 '())) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))
         (define b (rg/guard e (rg/intr set-winders! (rg/intr cons w 5)) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))
         (let ()
           (rg/intr set-winders! (rg/intr cons w (rg/intr winders)))
           (rg/intr set-winders! (rg/intr cons w (rg/intr winders)))
           (rg/intr set-winders! (rg/intr cdr (rg/intr winders)))
           (rg/intr set-winders! '())
           (rg/intr + a b))",
    );
    assert_eq!(seen, Seen::Fixnum(2));

    // `error-object-irritants`, `error-object-who`, `error-object-traceback` on a condition and on a non-condition.
    let seen = agree(
        "(define err (rg/intr/apply make-error \"boom\" '(10 20)))
         (define a (rg/intr car (rg/intr error-object-irritants err)))
         (define b (if (rg/intr error-object-who err) 0 1))
         (define c (if (rg/intr null? (rg/intr error-object-traceback err)) 1 0))
         (define d (rg/guard e (rg/intr error-object-irritants 5) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))
         (rg/intr + a (rg/intr + b (rg/intr + c d)))",
    );
    assert_eq!(seen, Seen::Fixnum(13));
}

#[test]
fn optional_parameters_and_case_lambda_agree_with_the_vm() {
    // Optional parameters with dependent defaults, rest args, `apply`, and arity checks.
    let seen = agree(
        "(define f (lambda (a (b (rg/intr + a 10)) (c (rg/intr + b 100))) (rg/intr + a (rg/intr + b c))))
         (define g (lambda (a (b 5) . r) (rg/intr + a (rg/intr + b (rg/intr length r)))))
         (define err0 (rg/guard e (f) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (define err4 (rg/guard e (f 1 2 3 4) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (rg/intr +
           (rg/intr + (f 1) (f 1 2))
           (rg/intr + (f 1 2 3)
             (rg/intr + (rg/intr apply f '(1 2))
               (rg/intr + (g 10) (rg/intr + (g 10 20 1 2 3) (rg/intr + err0 err4))))))",
    );
    // f(1)=1+11+111=123, f(1,2)=1+2+102=105, f(1,2,3)=6, apply f '(1 2)=105, g(10)=15, g(10,20,1,2,3)=33, err0=1, err4=1
    assert_eq!(seen, Seen::Fixnum(123 + 105 + 6 + 105 + 15 + 33 + 1 + 1));

    // Optional parameters past `PARAMS_MAX` (7 positional parameters with 2 trailing optionals + rest).
    let seen = agree(
        "(define wide (lambda (a b c d e (f 10) (g 20) . r)
                        (rg/intr + a (rg/intr + b (rg/intr + c (rg/intr + d (rg/intr + e (rg/intr + f (rg/intr + g (rg/intr length r))))))))))
         (rg/intr + (wide 1 2 3 4 5)
           (rg/intr + (wide 1 2 3 4 5 6)
             (wide 1 2 3 4 5 6 7 8 9)))",
    );
    // (1+2+3+4+5+10+20+0)=45, (1+2+3+4+5+6+20+0)=41, (1+2+3+4+5+6+7+2)=30 => 116
    assert_eq!(seen, Seen::Fixnum(116));

    // `case-lambda` with shared captured upvalues, rest clause, `apply`, and empty `(case-lambda)`.
    let seen = agree(
        "(define (make-adder base)
           (case-lambda
             (() base)
             ((x) (rg/intr + base x))
             ((x y) (rg/intr + base (rg/intr + x y)))
             ((x y . r) (rg/intr + base (rg/intr + x (rg/intr + y (rg/intr length r)))))))
         (define add10 (make-adder 10))
         (define empty (case-lambda))
         (define e1 (rg/guard e (empty) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (define e2 (rg/guard e (empty 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (rg/intr +
           (rg/intr + (add10) (add10 5))
           (rg/intr + (add10 5 6)
             (rg/intr + (add10 5 6 1 2 3)
               (rg/intr + (rg/intr apply add10 '(5 6))
                 (rg/intr + e1 e2)))))",
    );
    // 10 + 15 + 21 + 24 + 21 + 1 + 1 = 93
    assert_eq!(seen, Seen::Fixnum(93));
}

/// Syntax objects, and the patterns and templates of `syntax-case`, are constants of compiled code, and the syntax operations run
/// on them as on the VM.
#[test]
fn syntax_at_run_time_agrees_with_the_vm() {
    // Quoted syntax keeps its datum and its scopes. A form's syntax of a list is read back as the list.
    let seen = agree(
        "(define s (quote-syntax (a b c)))
         (define d (rg/intr syntax->datum s))
         (if (rg/intr eq? (rg/intr car d) 'a) (rg/intr length d) 0)",
    );
    assert_eq!(seen, Seen::Fixnum(3));
    // `syntax-case` matches at run time: pattern variables, ellipses, a literal and a fender.
    let seen = agree(
        "(define (swap stx) (syntax-case stx () ((_ x y) (syntax (y x)))))
         (define (count stx) (syntax-case stx (to) ((_ to n ...) (rg/intr length (rg/intr syntax->datum (syntax (n ...))))) (_ 0)))
         (define (small stx) (syntax-case stx () ((_ n) (rg/intr < (rg/intr syntax->datum (syntax n)) 10) 1) (_ 2)))
         (define r (rg/intr syntax->datum (swap (quote-syntax (f 1 2)))))
         (rg/intr + (rg/intr car r)
           (rg/intr + (rg/intr * 10 (rg/intr car (rg/intr cdr r)))
             (rg/intr + (rg/intr * 100 (count (quote-syntax (g to 1 2 3))))
               (rg/intr + (rg/intr * 1000 (count (quote-syntax (g from 1))))
                 (rg/intr * 10000 (rg/intr + (small (quote-syntax (h 3))) (small (quote-syntax (h 30)))))))))",
    );
    assert_eq!(seen, Seen::Fixnum(2 + 10 + 300 + 30000));
    // Identifiers: their scopes, their bindings, and new syntax in their context. Forms of a module share their scopes.
    let seen = agree(
        "(define y 1)
         (define a (quote-syntax x))
         (define b (quote-syntax y))
         (define same-form (rg/intr bound-identifier=? a (quote-syntax x)))
         (define other-form (rg/intr bound-identifier=? a (quote-syntax x)))
         (define same-binding (rg/intr free-identifier=? b (quote-syntax y)))
         (define other-binding (rg/intr free-identifier=? a b))
         (define made (rg/intr datum->syntax a 'z))
         (define list-is-identifier (rg/intr identifier? (quote-syntax (x))))
         (and same-form other-form same-binding (if other-binding #f #t) (rg/intr identifier? made)
              (rg/intr eq? (rg/intr syntax->datum made) 'z) (if list-is-identifier #f #t))",
    );
    assert_eq!(seen, Seen::Boolean(true));
    // Input that no clause matches raises a syntax error.
    let seen = agree("(define (one stx) (syntax-case stx () ((_ x) 1))) (one (quote-syntax (f 1 2)))");
    assert_eq!(seen, Seen::Raised("syntax"));
}

#[test]
fn coroutine_resume_error_close_and_reset_agree_with_the_vm() {
    // `co/resume-error`: caught inside coroutine, uncaught failing coroutine + running winders, and unstarted coroutine.
    let seen = agree(
        "(define (dw before thunk after)
           (let ((outside (rg/intr winders))
                 (w (rg/intr make-winder before after)))
             (before)
             (rg/intr set-winders! (rg/intr cons w outside))
             (let ((res (thunk)))
               (rg/intr set-winders! outside)
               (after)
               res)))
         (define co1 (rg/intr make-coroutine
                       (lambda ()
                         (rg/guard e (rg/intr co/yield 10) (rg/intr + e 100)))))
         (define a (rg/intr co/resume co1))
         (define b (rg/intr co/resume-error co1 7))
         (define st1 (rg/intr coroutine-state co1))

         (define log 0)
         (define co2 (rg/intr make-coroutine
                       (lambda ()
                         (dw (lambda () (set! log (rg/intr + log 1)))
                             (lambda () (rg/intr co/yield 20))
                             (lambda () (set! log (rg/intr + log 10)))))))
         (define c (rg/intr co/resume co2))
         (define d (rg/guard e (rg/intr co/resume-error co2 9) e))
         (define st2 (rg/intr coroutine-state co2))

         (define co3 (rg/intr make-coroutine (lambda () (set! log (rg/intr + log 1000)))))
         (define e3 (rg/guard e (rg/intr co/resume-error co3 5) e))
         (define st3 (rg/intr coroutine-state co3))

         (rg/intr + a (rg/intr + b (rg/intr + (rg/intr * st1 1000)
           (rg/intr + c (rg/intr + d (rg/intr + (rg/intr * st2 10000)
             (rg/intr + e3 (rg/intr + (rg/intr * st3 100000) log))))))))",
    );
    // a=10, b=107, st1=2 (dead), c=20, d=9, st2=3 (error), e3=5, st3=3 (error), log=11
    assert_eq!(seen, Seen::Fixnum(10 + 107 + 2000 + 20 + 9 + 30000 + 5 + 300000 + 11));

    // `co/close` and `co/reset`: nested winders innermost-first, `co/yield` refused during close,
    // `after` raising uncaught still resets on `co/reset`, and invalid thunk leaves coroutine untouched.
    let seen = agree(
        "(define (dw before thunk after)
           (let ((outside (rg/intr winders))
                 (w (rg/intr make-winder before after)))
             (before)
             (rg/intr set-winders! (rg/intr cons w outside))
             (let ((res (thunk)))
               (rg/intr set-winders! outside)
               (after)
               res)))
         (define trace 0)
         (define (push-digit d) (set! trace (rg/intr + (rg/intr * trace 10) d)))
         (define co
           (rg/intr make-coroutine
             (lambda ()
               (dw (lambda () (push-digit 1))
                   (lambda ()
                     (dw (lambda () (push-digit 2))
                         (lambda () (rg/intr co/yield 99))
                         (lambda ()
                           (if (rg/intr = (rg/intr coroutine-state co) 4) (push-digit 3) 0)
                           (rg/guard e (rg/intr co/yield 0)
                             (if (rg/intr eq? (rg/intr error-object-kind e) 'not-pending) (push-digit 4) 0)))))
                   (lambda () (push-digit 5))))))
         (define y (rg/intr co/resume co))
         (define closed (rg/intr co/close co))
         (define st_dead (rg/intr coroutine-state co))
         (define e_resume (rg/guard e (rg/intr co/resume co) (if (rg/intr eq? (rg/intr error-object-kind e) 'not-pending) 1 0)))

         ;; Reset a dead coroutine and run it, then test failing `after` during `co/reset`.
         (define same (if (rg/intr eq? (rg/intr co/reset co (lambda (x) (rg/intr + x 1))) co) 1 0))
         (define r_val (rg/intr co/resume co 41))
         (define bad_reset (rg/guard e (rg/intr co/reset co 5) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))

         (define co_fail
           (rg/intr make-coroutine
             (lambda ()
               (dw (lambda () 0)
                   (lambda () (rg/intr co/yield 1))
                   (lambda () (rg/intr raise 77))))))
         (rg/intr co/resume co_fail)
         (define caught_reset (rg/guard e (rg/intr co/reset co_fail (lambda () 88)) e))
         (define after_reset (rg/intr co/resume co_fail))

         ;; Loop 100 resets to exercise segment reuse without leaks.
         (define loop_sum
           (let ((c (rg/intr make-coroutine (lambda () 0))))
             (rg/loop go ((i 0) (acc 0))
               (if (rg/intr = i 100)
                 (rg/break go acc)
                 (begin
                   (rg/intr co/reset c (lambda () i))
                   (rg/continue go (rg/intr + i 1) (rg/intr + acc (rg/intr co/resume c))))))))

         (rg/intr + trace
           (rg/intr + (rg/intr * y 1000000)
             (rg/intr + (rg/intr * st_dead 100)
               (rg/intr + e_resume
                 (rg/intr + same
                   (rg/intr + r_val
                     (rg/intr + bad_reset
                       (rg/intr + caught_reset
                         (rg/intr + after_reset loop_sum)))))))))",
    );
    // trace = 12345, y = 99, st_dead = 2, e_resume = 1, same = 1, r_val = 42, bad_reset = 1,
    // caught_reset = 77, after_reset = 88, loop_sum = 4950
    assert_eq!(seen, Seen::Fixnum(12345 + 99_000_000 + 200 + 1 + 1 + 42 + 1 + 77 + 88 + 4950));
}

// ---------------------------------------------------------------------------
// Phase 4d: Host calls, remaining constants, host yields, and scheme/base prelude
// ---------------------------------------------------------------------------

mod phase4d_hosts {
    use ragwort_embedding_host::{ExpectedArity, Fault, NumError};
    use ragwort_embedding_host::host::{HostCall, HostCx, HostDef, HostFlags, HostLibrary, Reply, TraceCall, host_call};

    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/shout", flags = DISCARD | REORDER)]
    fn shout(text: String) -> String {
        text.to_uppercase()
    }

    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/add2")]
    fn add2(a: i64, b: i64) -> i64 {
        a + b
    }

    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/call-with")]
    fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
        let args = cx.list(&[arg])?;
        Ok(Reply::Call(procedure, args))
    }

    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/raise-it")]
    fn raise_it<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> Reply<C::Value> {
        Reply::Raise(value)
    }

    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/checked-div")]
    fn checked_div(a: i64, b: i64) -> Result<i64, Fault> {
        if b == 0 {
            return Err(Fault::Num(NumError::DivideByZero));
        }
        Ok(a / b)
    }

    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/wait-host")]
    fn wait_host<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
        Ok(Reply::HostYield(cx.list(&[value])?))
    }

    pub struct SumAll;

    impl HostCall for SumAll {
        const DEF: HostDef = HostDef { name: "p4d/sum-all", arity: ExpectedArity::AtLeast(0), flags: HostFlags::empty() };

        fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
            let mut total = 0i64;
            for index in 0..cx.len() {
                let val = cx.arg(index).ok_or(Fault::Arity)?;
                let n = cx.as_integer(val).ok_or(Fault::WrongType)?;
                total = total.checked_add(n).ok_or(Fault::OutOfRange)?;
            }
            Ok(Reply::Value(cx.integer(total)?))
        }
    }

    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/sum9")]
    #[allow(clippy::too_many_arguments)]
    fn sum9(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64, i: i64) -> i64 {
        a + b + c + d + e + f + g + h + i
    }

    /// Makes an error object as a host written in another language would, with `count` calls of its own.
    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/foreign")]
    fn foreign<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value, count: i64) -> Result<C::Value, Fault> {
        let mut calls = vec![TraceCall { procedure: Some("query"), file: Some("db.js"), line: Some(12) }, TraceCall::default()];
        calls.resize(count as usize, TraceCall { procedure: Some("deep"), file: None, line: None });
        let kept = cx.string("held across the call")?;
        let made = cx.error_object(Fault::OutOfRange, Some("no such row"), &[value, value], &calls)?;
        if cx.str_text(kept)? != "held across the call" {
            return Err(Fault::Malformed);
        }
        Ok(made)
    }

    /// Asks for an error object that the runtime refuses, and goes on. Returns whether the fault was the expected one.
    #[host_call(crate = ragwort_embedding_host::host, name = "p4d/refused")]
    fn refused<'gc, C: HostCx<'gc>>(cx: &mut C) -> bool {
        let fatal = cx.error_object(Fault::OutOfMemory, None, &[], &[]);
        let long = "x".repeat(5000);
        let named = cx.error_object(Fault::Error, None, &[], &[TraceCall { file: Some(&long), ..TraceCall::default() }]);
        matches!(fatal, Err(Fault::OutOfRange)) && matches!(named, Err(Fault::OutOfRange))
    }

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_embedding_host::host)]
    pub enum Lib {
        #[host(Shout)]
        Shout,
        #[host(Add2)]
        Add2,
        #[host(CallWith)]
        CallWith,
        #[host(RaiseIt)]
        RaiseIt,
        #[host(CheckedDiv)]
        CheckedDiv,
        #[host(WaitHost)]
        WaitHost,
        #[host(SumAll)]
        SumAll,
        #[host(Sum9)]
        Sum9,
        #[host(Foreign)]
        Foreign,
        #[host(Refused)]
        Refused,
    }
}

/// The host calls of `phase4d_hosts::Lib`, as a runtime runs them.
const PHASE4D_HOSTS: HostDispatch = {
    use ragwort_wasm_host::WasmHostLib;
    static WASM_LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<phase4d_hosts::Lib>()];
    HostDispatch { libs: &WASM_LIBS }
};

/// Runs `source` with `phase4d_hosts::Lib` on wasmtime and checks that it gives what the VM gave.
fn agree_hosted(source: &str) -> Seen {
    let mut runtime = test_runtime(32 << 20, PHASE4D_HOSTS);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    let wasm_seen = load_main(&mut runtime, &libraries, source).0;
    assert_eq!(format!("{wasm_seen:?}"), vm_recorded::vm_recorded(&format!("hosts::{source}")), "{source}");
    wasm_seen
}

/// Loads `source` with `phase4d_hosts::Lib` and returns how its last form ended.
fn hosted(source: &str) -> Seen {
    let mut runtime = test_runtime(32 << 20, PHASE4D_HOSTS);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    load_main(&mut runtime, &libraries, source).0
}

/// Checks that `form` gives `wanted`, where `made` is the error object that `p4d/foreign` makes with two calls.
fn foreign_has(form: &str, wanted: &str) {
    let source = format!("(define made (rg/intr p4d/foreign 7 2)) (rg/intr equal? {form} {wanted})");
    assert_eq!(hosted(&source), Seen::Boolean(true), "{form}");
}

#[test]
fn a_host_makes_error_objects_with_calls_of_its_own() {
    foreign_has("(rg/intr error-object-kind made)", "'out-of-range");
    foreign_has("(rg/intr error-object-message made)", "\"no such row\"");
    foreign_has("(rg/intr error-object-irritants made)", "'(7 7)");
    // Before a raise it has the host's calls alone.
    foreign_has("(rg/intr error-object-traceback made)", "'((query \"db.js\" 12) (#f #f #f))");
    // The first raise adds the program's calls after them, and a second raise changes nothing.
    let raised = "(begin
        (define (fail) (rg/intr + 1 (rg/intr raise made)))
        (define trace (rg/guard e (rg/intr + 1 (fail)) (rg/intr error-object-traceback e)))
        (define again (rg/guard e (rg/intr raise made) (rg/intr error-object-traceback e))))";
    let source = format!(
        "(define made (rg/intr p4d/foreign 7 2)) {raised}
         (define rest (rg/intr cdr (rg/intr cdr trace)))
         (if (rg/intr equal? trace again)
             (if (rg/intr equal? (rg/intr car trace) '(query \"db.js\" 12))
                 (rg/intr eq? (rg/intr car (rg/intr car rest)) 'fail)
                 1)
             2)"
    );
    assert_eq!(hosted(&source), Seen::Boolean(true));
    // A guard that opts out of tracing adds no calls.
    foreign_has("(rg/guard e #:no-traceback (rg/intr raise made) (rg/intr error-object-traceback e))", "'((query \"db.js\" 12) (#f #f #f))");
    // The host's calls fill a trace: it holds 64, before a raise and after one.
    let full = format!(
        "(define made (rg/intr p4d/foreign 7 70)) (define before (rg/intr length (rg/intr error-object-traceback made)))
         {raised} (rg/intr + (rg/intr * 1000 before) (rg/intr length trace))"
    );
    assert_eq!(hosted(&full), Seen::Fixnum(64_064));
    assert_eq!(hosted("(rg/intr raise (rg/intr p4d/foreign 7 2))"), Seen::Raised("out-of-range"));
    // A fault that ends the program and a long file name are refused, and the call goes on.
    assert_eq!(hosted("(rg/intr p4d/refused)"), Seen::Boolean(true));
}

#[test]
fn compiled_host_calls_agree_with_the_vm() {
    // Fixed-arity typed imports (tail & non-tail), variadic `host_call`, >8-arg `host_call`, and spread `rg/intr/apply`.
    let seen = agree_hosted(
        "(define s (rg/intr p4d/shout \"hello\"))
         (define a (rg/intr p4d/add2 10 32))
         (define v (rg/intr p4d/sum-all 1 2 3 4 5))
         (define n9 (rg/intr p4d/sum9 1 2 3 4 5 6 7 8 9))
         (define sp1 (rg/intr/apply p4d/add2 '(20 22)))
         (define sp2 (rg/intr/apply p4d/sum-all 10 20 '(30 40)))
         (rg/intr + (if (rg/intr string=? s \"HELLO\") 1 0)
           (rg/intr + a (rg/intr + v (rg/intr + n9 (rg/intr + sp1 sp2)))))",
    );
    assert_eq!(seen, Seen::Fixnum(1 + 42 + 15 + 45 + 42 + 100));

    // Tail host call (`Reply::Value` and `Reply::Call`).
    assert_eq!(agree_hosted("(define (f x) (rg/intr p4d/add2 x 5)) (f 37)"), Seen::Fixnum(42));
    assert_eq!(
        agree_hosted(
            "(define (double x) (rg/intr * x 2))
             (define a (rg/intr p4d/call-with double 21))
             (define (tail-call x) (rg/intr p4d/call-with double x))
             (rg/intr + a (tail-call 10))",
        ),
        Seen::Fixnum(62),
    );

    // `Reply::Raise` and catchable host faults (`divide-by-zero`, `wrong-type`, `improper-list`, `no-coroutine`) caught by guards.
    let seen = agree_hosted(
        "(define r1 (rg/guard e (rg/intr p4d/raise-it 100) e))
         (define r2 (rg/guard e (rg/intr p4d/checked-div 10 0) (if (rg/intr eq? (rg/intr error-object-kind e) 'divide-by-zero) 20 0)))
         (define r3 (rg/guard e (rg/intr p4d/add2 #t 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 3 0)))
         (define r4 (rg/guard e (rg/intr/apply p4d/sum-all #t) (if (rg/intr eq? (rg/intr error-object-kind e) 'improper-list) 4 0)))
         (define r5 (rg/guard e (rg/intr p4d/wait-host 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'no-coroutine) 5 0)))
         (rg/intr + r1 (rg/intr + r2 (rg/intr + r3 (rg/intr + r4 r5))))",
    );
    assert_eq!(seen, Seen::Fixnum(132));

    // Uncaught host fault propagates with the same fault kind on both back ends.
    assert_eq!(agree_hosted("(rg/intr p4d/checked-div 10 0)"), Seen::Raised("divide-by-zero"));
    assert_eq!(agree_hosted("(rg/intr p4d/add2 #f 1)"), Seen::Raised("wrong-type"));
}

#[test]
fn remaining_constant_kinds_agree_with_the_vm() {
    // Bytevector literal, immutability check, exact bignum, exact rational, exact & inexact complex numbers.
    let seen = agree(
        "(define bv '#u8(10 20 255))
         (define imm (rg/guard e (rg/intr bytevector-int-set! bv 0 1 #f 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'immutable) 1 0)))
         (define big 1000000000000000000000000000000)
         (define big_ok (if (rg/intr = (rg/intr - (rg/intr + big 42) big) 42) 10 0))
         (define neg_big -1000000000000000000000000000000)
         (define neg_ok (if (rg/intr = (rg/intr + big neg_big) 0) 20 0))
         (define rat 3/7)
         (define rat_ok (if (rg/intr = (rg/intr * rat 14) 6) 30 0))
         (define c1 3+4i)
         (define c2 1-2i)
         (define c_ok (if (rg/intr = (rg/intr + c1 c2) 4+2i) 40 0))
         (define c3 1.5+2.5i)
         (define c3_ok (if (rg/intr = (rg/intr imag-part c3) 2.5) 50 0))
         (rg/intr + (rg/intr bytevector-int-ref bv 2 #f 1)
           (rg/intr + imm (rg/intr + big_ok (rg/intr + neg_ok (rg/intr + rat_ok (rg/intr + c_ok c3_ok))))))",
    );
    assert_eq!(seen, Seen::Fixnum(255 + 1 + 10 + 20 + 30 + 40 + 50));

    // Frozen table constant (produced by cp0 folding an immutable table / shape) and uninterned symbol constant.
    let seen = agree(
        "(define t (rg/intr table 'a 10 'b 32))
         (rg/intr + (rg/intr table-ref t 'a 0) (rg/intr table-ref t 'b 0))",
    );
    assert_eq!(seen, Seen::Fixnum(42));
}

#[test]
fn host_yields_and_backend_coroutines_work_end_to_end() {
    use ragwort_embedding_host::host::HostCx;

    // Program returns a vector of 4 coroutines exercising:
    //   0: `co/yield` to host + multi-value resume from host
    //   1: `Reply::HostYield` (`CORO_WAITING`) + resume with answer
    //   2: nested coroutine calling `Reply::HostYield` inside `outer`
    //   3: coroutine with `dynamic-wind` that yields (for `raise_in` and `close`)
    let source = "
        (define trace 0)
        (define (dw before thunk after)
          (let ((outside (rg/intr winders))
                (w (rg/intr make-winder before after)))
            (before)
            (rg/intr set-winders! (rg/intr cons w outside))
            (let ((res (thunk)))
              (rg/intr set-winders! outside)
              (after)
              res)))
        (define c0
          (rg/intr make-coroutine
            (lambda ()
              (let ((got (rg/intr collect (lambda () (rg/intr co/yield 11 22)))))
                (rg/intr + (rg/intr car got) (rg/intr car (rg/intr cdr got)))))))
        (define c1
          (rg/intr make-coroutine
            (lambda ()
              (let ((ans (rg/intr p4d/wait-host 99)))
                (rg/intr + ans 1)))))
        (define inner
          (rg/intr make-coroutine
            (lambda ()
              (let ((ans (rg/intr p4d/wait-host 77)))
                (rg/intr * ans 2)))))
        (define c2
          (rg/intr make-coroutine
            (lambda ()
              (rg/intr + 100 (rg/intr co/resume inner)))))
        (define c3
          (rg/intr make-coroutine
            (lambda ()
              (dw (lambda () (set! trace (rg/intr + trace 1)))
                  (lambda () (rg/guard e (rg/intr p4d/wait-host 55) (rg/intr + e 1000)))
                  (lambda () (set! trace (rg/intr + trace 10)))))))
        (define c4
          (rg/intr make-coroutine
            (lambda ()
              (dw (lambda () (set! trace (rg/intr + trace 100)))
                  (lambda () (rg/intr p4d/wait-host 66))
                  (lambda () (set! trace (rg/intr + trace 1000)))))))
        (define (get-trace) trace)
        (define (status-of co) (rg/intr coroutine-state co))
        (rg/intr vector c0 c1 c2 c3 c4 get-trace status-of inner)
    ";
    let mut runtime = test_runtime(32 << 20, PHASE4D_HOSTS);
    let libraries = runtime.make_libraries().expect("a table of libraries");
    let (_, vec_handle) = load_main(&mut runtime, &libraries, source);
    let vec_handle = vec_handle.expect("vector handle");

    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let vec_val = Wasm::<Wasmtime>::value(session, &vec_handle).expect("vec");
            let items = session
                .with_cx(|cx| {
                    let v = cx.as_vector(vec_val).ok_or(ragwort_embedding_host::Fault::WrongType)?;
                    cx.vector_items(v)
                })
                .expect("items");
            let (c0, c1, c2, c3, c4) = (items[0], items[1], items[2], items[3], items[4]);
            let inner = items[7];

            // 1. `co/yield` to host (`host == false`), then multi-value resume from host.
            let Ran::Yielded { values, host } = Wasm::<Wasmtime>::resume(session, c0, &[]).expect("resume c0") else {
                panic!("expected c0 yield");
            };
            assert!(!host);
            let yielded = session.with_cx(|cx| cx.list_items(values)).expect("list").expect("proper list");
            assert_eq!(yielded.iter().map(|v| seen_bits(v.bits())).collect::<Vec<_>>(), vec![Seen::Fixnum(11), Seen::Fixnum(22)]);
            let (a, b) = session.with_cx(|cx| (cx.integer(20).unwrap(), cx.integer(22).unwrap()));
            let Ran::Done(done) = Wasm::<Wasmtime>::resume(session, c0, &[a, b]).expect("resume c0 again") else {
                panic!("expected c0 done");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(42));

            // 2. `Reply::HostYield` (`host == true`), status is `CORO_WAITING` (6), then resume with answer.
            let Ran::Yielded { values, host } = Wasm::<Wasmtime>::resume(session, c1, &[]).expect("resume c1") else {
                panic!("expected c1 host yield");
            };
            assert!(host);
            let yielded = session.with_cx(|cx| cx.list_items(values)).expect("list").expect("proper list");
            assert_eq!(yielded.iter().map(|v| seen_bits(v.bits())).collect::<Vec<_>>(), vec![Seen::Fixnum(99)]);
            let mut st = [0];
            session.instance().call(Export::CoroutineCurrent, &[], &mut st).expect("current");
            assert_eq!(st[0], VALUE_FALSE);
            let ans = session.with_cx(|cx| cx.integer(41).unwrap());
            let Ran::Done(done) = Wasm::<Wasmtime>::resume(session, c1, &[ans]).expect("resume c1 with answer") else {
                panic!("expected c1 done");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(42));

            // 3. Nested coroutine host yield (`c2` -> `inner` -> `wait-host`).
            let Ran::Yielded { values, host } = Wasm::<Wasmtime>::resume(session, c2, &[]).expect("resume c2") else {
                panic!("expected c2 nested host yield");
            };
            assert!(host);
            let yielded = session.with_cx(|cx| cx.list_items(values)).expect("list").expect("proper list");
            assert_eq!(yielded.iter().map(|v| seen_bits(v.bits())).collect::<Vec<_>>(), vec![Seen::Fixnum(77)]);
            let ans = session.with_cx(|cx| cx.integer(21).unwrap());
            let Ran::Done(done) = Wasm::<Wasmtime>::resume(session, c2, &[ans]).expect("resume c2 with answer") else {
                panic!("expected c2 done");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(142));
            let _ = inner;

            // 4. `Wasm::raise_in` on a `CORO_WAITING` coroutine catches inside its `rg/guard` and runs its `after` winder.
            let Ran::Yielded { host, .. } = Wasm::<Wasmtime>::resume(session, c3, &[]).expect("resume c3") else {
                panic!("expected c3 host yield");
            };
            assert!(host);
            let err_val = session.with_cx(|cx| cx.integer(7).unwrap());
            let Ran::Done(done) = Wasm::<Wasmtime>::raise_in(session, c3, err_val).expect("raise_in c3") else {
                panic!("expected c3 caught raise");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(1007));

            // 5. `Wasm::close` on a `CORO_WAITING` coroutine runs its `after` winder and marks it dead.
            let Ran::Yielded { host, .. } = Wasm::<Wasmtime>::resume(session, c4, &[]).expect("resume c4") else {
                panic!("expected c4 host yield");
            };
            assert!(host);
            let Ran::Done(done) = Wasm::<Wasmtime>::close(session, c4).expect("close c4") else {
                panic!("expected c4 closed");
            };
            assert_eq!(done.bits(), VALUE_VOID);
            // Resuming a closed coroutine raises `not-pending`.
            let Ran::Raised(raised) = Wasm::<Wasmtime>::resume(session, c4, &[]).expect("resume dead c4") else {
                panic!("expected not-pending raise");
            };
            let mut kind = [0];
            session.instance().call(Export::ErrorKind, &[raised.bits()], &mut kind).expect("error kind");
            assert_eq!(Fault::KINDS[kind[0] as usize], "not-pending");

            // Verify `get-trace` recorded c3 before (1) + after (10) + c4 before (100) + after (1000) = 1111.
            let get_trace = items[5];
            let trace_co = Wasm::<Wasmtime>::make_coroutine(session, get_trace).expect("trace coro");
            let Ran::Done(traced) = Wasm::<Wasmtime>::resume(session, trace_co, &[]).expect("run get-trace") else {
                panic!("expected trace result");
            };
            assert_eq!(seen_bits(traced.bits()), Seen::Fixnum(1111));
        })
        .expect("step");
}

#[test]
fn scheme_base_prelude_compiles_and_runs_on_wasm_as_on_the_vm() {

    // Every runtime prelude library except `scheme/debug` (debug requests) and `scheme/syntax` / `scheme/datatype` (macro-only).
    const PRELUDE: &[&str] = &[
        "scheme/core",
        "scheme/list",
        "scheme/number",
        "scheme/string",
        "scheme/vector",
        "scheme/bytevector",
        "scheme/table",
        "scheme/error",
        "scheme/cont",
        "scheme/dynamic-wind",
        "scheme/coro",
        "scheme/weak",
    ];

    let program_src = r#"
        (require "scheme/core" "scheme/list" "scheme/number"
                 "scheme/string" "scheme/vector" "scheme/bytevector" "scheme/table"
                 "scheme/error" "scheme/cont" "scheme/dynamic-wind" "scheme/coro" "scheme/weak")

        ;; Higher-order list ops, foldl, map, filter
        (define xs (map (lambda (x) (* x x)) '(1 2 3 4 5)))
        (define sum-sq (foldl + 0 xs))

        ;; Dynamic-wind + call/cc + guard
        (define dw-log 0)
        (define caught
          (guard (e ((error-object? e) 100))
            (dynamic-wind
              (lambda () (set! dw-log (+ dw-log 1)))
              (lambda () (error "boom" 1 2))
              (lambda () (set! dw-log (+ dw-log 10))))))

        ;; Coroutines with co/status, co/resume, co/yield, co/close
        (define co (make-coroutine (lambda (x) (co/yield (+ x 1)) (+ x 2))))
        (define st0 (if (eq? (co/status co) 'pending) 1 0))
        (define y1 (co/resume co 10))
        (define st1 (if (eq? (co/status co) 'pending) 1 0))
        (define y2 (co/resume co))
        (define st2 (if (eq? (co/status co) 'dead) 1 0))

        ;; Structs & enums with match
        (struct point (x y))
        (enum Opt None (Some v))
        (define p (point 12 30))
        (define o (Opt:Some (+ (point-x p) (point-y p))))
        (define matched (match o [(Opt:None) 0] [(Opt:Some n) n]))

        ;; Optional parameters & case-lambda
        (define (opt-fn a [s 2] [off 0]) (+ (* a s) off))
        (define kv (+ (opt-fn 5) (opt-fn 5 3 1)))
        (define cl (case-lambda [(x) x] [(x y) (+ x y)]))
        (define clv (+ (cl 3) (cl 4 5)))

        ;; Exact rationals, bytevectors, tables, strings
        (define num-ok (if (= (+ 1/3 1/6) 1/2) 1 0))
        (define bv (make-bytevector 4 7))
        (define bv-sum (+ (bytevector-u8-ref bv 0) (bytevector-length bv)))
        (define t (table 'k 8))
        (define tv (table-ref t 'k 0))
        (define sv (string-length (string-append "rag" "wort")))

        (+ sum-sq dw-log caught st0 y1 st1 y2 st2 matched kv clv num-ok bv-sum tv sv)
    "#;

    // Compile & run the full 13-library prelude (including procedural `let/tbl` in `scheme/table`) and `main`
    // directly inside `ragwort_wasm_gc.wasm` via `gc_load_module` (zero VM involvement).
    let mut runtime = test_runtime(64 << 20, HostDispatch::NONE);
    let wasm_result = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 200_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once. Nothing moves inside the step, so its
            // bits stay right while the handle holds it.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            for &name in PRELUDE {
                let text = ragwort_embedding_modules::MODULES
                    .iter()
                    .find(|&&(n, _)| n == name)
                    .map(|&(_, s)| s)
                    .unwrap_or_else(|| panic!("missing prelude library {name}"));
                // The key is made before the load: from the load's result to the table write nothing else allocates.
                let key = kept_string(session, name);
                let (ok, pair) = load_module_in(session, name, text, libraries)
                    .unwrap_or_else(|status| panic!("Wasm gc_load_module failed on {name} with status {status}"));
                assert!(ok, "Wasm prelude {name} raised during init");
                session.instance().call(Export::VectorRef, &[pair, 0], &mut result).expect("gc_vector_ref");
                let module = result[0];
                session.instance().call(Export::TableSet, &[libraries, key, module], &mut result).expect("gc_table_set");
            }

            let (ok, pair) = load_module_in(session, "main", program_src, libraries).expect("Wasm compiles main");
            assert!(ok, "Wasm main raised");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            seen_bits(result[0])
        })
        .expect("a step");

    // sum-sq=55, dw-log=11, caught=100, st0=1, y1=11, st1=1, y2=12, st2=1,
    // matched=42, kv=10+16=26, clv=3+9=12, num-ok=1, bv-sum=11, tv=8, sv=7
    let expected = Seen::Fixnum(55 + 11 + 100 + 1 + 11 + 1 + 12 + 1 + 42 + 26 + 12 + 1 + 11 + 8 + 7);
    assert_eq!(wasm_result, expected);
}

/// Proves that `cp0` inlines cross-module calls to
/// Wasm-compiled prelude libraries (such as `+`, `-`, `*`, `<`, `car`, `cdr`, `cons`, `null?`, `map`), while still supporting
/// first-class use of those same imports. The libraries and programs compile inside the runtime
/// (`gc_load_module`), because `scheme/list` defines a procedural macro, which only the runtime runs. An inlined `cadr` shows as
/// an `[inlined]` frame of `scheme/list` in the traceback of its fault.
#[test]
fn wasm_inlines_cross_module_prelude_calls() {
    const LIBS: &[&str] = &["scheme/core", "scheme/number", "scheme/list"];

    // All calls to scheme/number and scheme/list here are direct and should inline completely.
    let direct_src = r#"
        (require "scheme/core")
        (require "scheme/number")
        (require "scheme/list")

        (define (build n acc)
          (if (= n 0) acc (build (- n 1) (cons (* n n) acc))))

        (define (sum-list xs acc)
          (if (null? xs) acc (sum-list (cdr xs) (+ acc (car xs)))))

        (sum-list (build 10 '()) 0)
    "#;

    // Passing `+` as a first-class value to `foldl` still works.
    let first_class_src = r#"
        (require "scheme/core")
        (require "scheme/number")
        (require "scheme/list")

        (define (apply-op op xs) (foldl op 0 xs))
        (apply-op + (list 1 2 3 4 5 6 7 8 9 10))
    "#;

    // A direct call of `cadr` on a non-pair: the fault's traceback names `cadr` of scheme/list as an inlined frame.
    let fault_src = r#"
        (require "scheme/list")

        (define (second x) (cadr x))
        (second 5)
    "#;

    let mut runtime = test_runtime(64 << 20, HostDispatch::NONE);
    let (direct, first_class, rendered) = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 50_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            for &name in LIBS {
                let text = ragwort_embedding_modules::MODULES.iter().find(|&&(n, _)| n == name).map(|&(_, s)| s).expect("prelude library");
                // The key is made before the load: from the load's result to the table write nothing else allocates.
                let key = kept_string(session, name);
                let (ok, pair) = load_module_in(session, name, text, libraries)
                    .unwrap_or_else(|status| panic!("Wasm gc_load_module failed on {name} with status {status}"));
                assert!(ok, "library {name} raised");
                session.instance().call(Export::VectorRef, &[pair, 0], &mut result).expect("gc_vector_ref");
                let module = result[0];
                session.instance().call(Export::TableSet, &[libraries, key, module], &mut result).expect("gc_table_set");
            }

            let (ok, pair) = load_module_in(session, "direct", direct_src, libraries).expect("Wasm compiles direct");
            assert!(ok, "direct raised");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            let direct = seen_bits(result[0]);

            let (ok, pair) = load_module_in(session, "first-class", first_class_src, libraries).expect("Wasm compiles first-class");
            assert!(ok, "first-class raised");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            let first_class = seen_bits(result[0]);

            let (ok, raised) = load_module_in(session, "fault", fault_src, libraries).expect("Wasm compiles fault");
            assert!(!ok, "fault did not raise");
            session.instance().call(Export::RenderError, &[raised, 1 << 16], &mut result).expect("gc_render_error");
            let rendered = session
                .with_cx(|cx| {
                    let value = cx.value_from_bits(result[0]);
                    ragwort_embedding_host::host::HostCx::as_string(cx, value)
                })
                .expect("the text reads")
                .expect("a string");
            (direct, first_class, rendered)
        })
        .expect("a step");

    assert_eq!(direct, Seen::Fixnum(385));
    assert_eq!(first_class, Seen::Fixnum(55));
    assert!(rendered.starts_with("error: cadr: wrong type of argument: 5"), "the fault names cadr: {rendered}");
    assert!(rendered.contains("in cadr [inlined] (scheme/list:"), "cadr is inlined from scheme/list: {rendered}");
}

/// Holds `bits` in a root slot until the handle drops.
fn rooted(session: &mut WasmSession<'_, '_, Wasmtime>, bits: u64) -> ragwort_wasm_host::WasmHandle {
    session.with_cx(|cx| ragwort_embedding_host::host::HostCx::root(cx, cx.value_from_bits(bits))).expect("a root slot")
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

fn load_module_in(
    session: &mut WasmSession<'_, '_, Wasmtime>,
    name: &str,
    source: &str,
    libraries: u64,
) -> Result<(bool, u64), i32> {
    // The scope keeps the strings until the step ends, so a collection inside it keeps them.
    let name_val = kept_string(session, name);
    let src_val = kept_string(session, source);
    let instance = session.instance();
    let mut result = [0];
    instance.call(Export::LastErrorAddr, &[], &mut result).expect("gc_last_error_addr");
    let error_word = result[0] as u32;
    instance.call(Export::LoadModule, &[name_val, src_val, libraries, VALUE_FALSE], &mut result).expect("gc_load_module");
    if result[0] == ragwort_wasm_host::layout::ERROR_SENTINEL {
        let mut status = [0; 4];
        instance.read(error_word, &mut status).expect("last_error");
        return Err(i32::from_le_bytes(status));
    }
    let pair = result[0];
    instance.call(Export::Car, &[pair], &mut result).expect("gc_car");
    let ok = result[0] == VALUE_TRUE;
    instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
    Ok((ok, result[0]))
}

#[test]
fn in_runtime_compilation_runs_procedural_macros_on_wasm() {
    let mut runtime = test_runtime(64 << 20, HostDispatch::NONE);

    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 50_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            // Load prelude libraries (including `scheme/table` which defines procedural `let/tbl` with `define-for-syntax`!)
            for &name in &["scheme/core", "scheme/number", "scheme/list", "scheme/table"] {
                let source = ragwort_embedding_modules::MODULES
                    .iter()
                    .find(|&&(n, _)| n == name)
                    .map(|&(_, s)| s)
                    .expect("prelude library");
                // The key is made before the load: from the load's result to the table write nothing else allocates.
                let key = kept_string(session, name);
                let (ok, pair) = load_module_in(session, name, source, libraries)
                    .unwrap_or_else(|status| panic!("gc_load_module failed on {name} with status {status}"));
                assert!(ok, "prelude {name} raised during init");
                session.instance().call(Export::VectorRef, &[pair, 0], &mut result).expect("gc_vector_ref");
                let module = result[0];
                session.instance().call(Export::TableSet, &[libraries, key, module], &mut result).expect("gc_table_set");
            }

            // Now compile & run a user module that uses BOTH:
            // 1. Cross-module procedural macro `let/tbl` from `scheme/table`
            // 2. Its own `define-for-syntax` helper + `define-syntax` (`syntax-case` + `quasisyntax` + `datum->syntax`)
            let user_src = r#"
                (require "scheme/core")
                (require "scheme/number")
                (require "scheme/list")
                (require "scheme/table")

                (define-for-syntax (double-datum stx)
                  (let ((n (rg/intr syntax->datum stx)))
                    (rg/intr datum->syntax stx (* n 2))))

                (define-syntax add-doubled
                  (lambda (stx)
                    (syntax-case stx ()
                      ((_ a b)
                       #`(+ #,(double-datum #'a) #,(double-datum #'b))))))

                (define opts {'width 6 'height 7})
                (let/tbl [(w 'width 1) (h 'height 1) (extra 'missing 10)] opts
                  (+ (* w h) extra (add-doubled 4 5)))
            "#;

            let (ok, pair) = load_module_in(session, "user", user_src, libraries).expect("user module compiles and runs");
            assert!(ok, "user module raised");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            // 6*7 + 10 + (4*2 + 5*2) = 42 + 10 + 18 = 70
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(70));

            // Macro infinite loop cleanly stops with `ERR_OUT_OF_WORK`.
            Wasm::<Wasmtime>::set_fuel(session, 50_000);
            let spin_src = r#"
                (define-syntax spin
                  (lambda (stx)
                    (let loop () (loop))))
                (spin)
            "#;
            let failed = load_module_in(session, "spin", spin_src, libraries);
            assert_eq!(failed, Err(ragwort_wasm_host::layout::STATUS_OUT_OF_WORK));
        })
        .expect("a step");
}

#[test]
fn wasmtime_fuel_and_epoch_limits_stop_compilation() {
    let engine = Wasmtime::with_limits(true, true).expect("engine with limits");
    let bytes = crate::runtime_asset();
    let module = engine.load(&bytes).expect("runtime compiles");

    // 1. Compilation succeeds with fuel and measurably consumes wasmtime fuel, then traps with `OutOfFuel` on a tight budget.
    let mut runtime = WasmRuntime::with_module(&engine, &module, 1 << 24, HostDispatch::NONE).expect("runtime starts");
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 50_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            let before = session.instance().fuel().expect("fuel before");
            let (ok, pair) = load_module_in(session, "ok", "(rg/intr + 10 32)", libraries).expect("compiles with fuel");
            assert!(ok);
            assert!(session.instance().fuel().expect("fuel after") < before, "compilation consumed wasmtime fuel");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(42));

            let name = kept_string(session, "limited");
            let source = kept_string(session, "(+ 1 2)");
            session.instance().set_fuel(1_000).expect("set fuel");
            let err = session.instance().call(Export::LoadModule, &[name, source, libraries, VALUE_FALSE], &mut result).unwrap_err();
            assert_eq!(err.kind, ragwort_wasm_host::TrapKind::OutOfFuel, "unexpected trap: {err}");
            assert_eq!(session.instance().fuel().expect("read fuel"), 0);
        })
        .expect("a step");

    // 2. A fresh instance from the same compiled module runs after `clear_epoch_deadline`, and traps with `Interrupted`
    //    once its epoch deadline is reached.
    let mut runtime = WasmRuntime::with_module(&engine, &module, 1 << 24, HostDispatch::NONE).expect("fresh runtime");
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 50_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            session.instance().set_epoch_deadline(1);
            session.instance().clear_epoch_deadline();
            engine.increment_epoch();
            let (ok, pair) = load_module_in(session, "ok2", "(rg/intr * 6 7)", libraries).expect("compiles with cleared epoch");
            assert!(ok);
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(42));

            let name = kept_string(session, "interrupted");
            let source = kept_string(session, "(+ 3 4)");
            session.instance().set_epoch_deadline(1);
            engine.increment_epoch();
            let err = session.instance().call(Export::LoadModule, &[name, source, libraries, VALUE_FALSE], &mut result).unwrap_err();
            assert_eq!(err.kind, ragwort_wasm_host::TrapKind::Interrupted, "unexpected trap: {err}");
        })
        .expect("a step");
}

