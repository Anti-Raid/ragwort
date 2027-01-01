//! Programs from source. Each source loads inside the runtime (`gch_load_module`), runs on wasmtime, and must give the result that
//! the VM gave. The VM's results are recorded in [`super::vm_recorded`], since the VM was deleted.

use ragwort_wasm_engine::layout::{VALUE_FALSE, VALUE_TRUE};

use super::support::{Loader, Outcome};
use super::vm_recorded;
use crate::host::base::Word;
use crate::host::{Fault, PrintMode, Root};
use crate::host::modules::MODULES;

/// The heap of the runtimes of these tests.
const HEAP: u32 = 32 << 20;

/// The fuel of a call that a test makes.
const FUEL: u64 = 10_000_000;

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

fn seen(word: Word) -> Seen {
    if let Some(number) = word.as_fixnum() {
        return Seen::Fixnum(number);
    }
    if word.bits() == VALUE_TRUE || word.bits() == VALUE_FALSE {
        return Seen::Boolean(word.bits() == VALUE_TRUE);
    }
    Seen::Other
}

/// Returns what the VM gave for every form of `source`: the `Debug` form of the last form's result, recorded before the VM
/// was deleted.
fn on_vm(source: &str) -> &'static str {
    vm_recorded::vm_recorded(&format!("programs::{source}"))
}

/// Runs every form of `source` and returns the last form's result.
fn on_wasm(source: &str) -> Seen {
    let mut loader = Loader::bare(HEAP);
    match loader.load("main", source) {
        Outcome::Ran { last, .. } => seen(loader.word(&last)),
        Outcome::Yielded(_) | Outcome::HostYielded(_) => panic!("a form yielded"),
        Outcome::Raised(raised) => Seen::Raised(loader.error_kind(&raised.value)),
        Outcome::Failed(error) => panic!("the source does not load: {}", loader.problem(&error)),
    }
}

/// Runs `source`, checks that it gives what the VM gave, and returns the result.
fn agree(source: &str) -> Seen {
    let seen = on_wasm(source);
    assert_eq!(format!("{seen:?}"), on_vm(source), "{source}");
    seen
}

/// Calls `procedure` with `args`. Returns whether it returned, and what it returned or raised.
fn call(loader: &mut Loader, procedure: &Root, args: &[i64], fuel: u64) -> Result<(bool, Seen), Fault> {
    let (returned, value) = loader.call(procedure, args, fuel)?;
    Ok((returned, seen(loader.word(&value))))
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
    // The same loop in a procedure that the host calls.
    let mut loader = Loader::bare(HEAP);
    let thunk = loader.last(&format!("(lambda () {source})"));
    assert_eq!(call(&mut loader, &thunk, &[], FUEL), Ok((true, Seen::Fixnum(45_000_150_000))));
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
    let mut loader = Loader::bare(HEAP);
    let forever = loader.last("(lambda () (rg/loop forever () 0))");
    let answer = loader.last("(lambda () (rg/intr + 40 2))");
    assert_eq!(call(&mut loader, &forever, &[], 1000), Err(Fault::OutOfFuel));
    assert_eq!(call(&mut loader, &answer, &[], 1000), Ok((true, Seen::Fixnum(42))));
}

/// Each procedure calls the one before it twice, so a call of the last one leads to 8,191 calls. Native code cannot pause, so only the first few procedures can be
/// native: the call must run out of its 1,000 units of fuel before the last one sets `ended`.
#[test]
fn procedures_that_call_each_other_stop_when_the_fuel_is_used_up() {
    // Code that is too long to be inlined. It gives `x + 1` for a small `x`.
    let big = "(let ((a (+ x 1))) (let ((b (if (< a 5) (* a 3) (- a 2)))) (let ((c (if (< b 9) (+ b a) (- b a)))) (let ((d (if (= c 7) (* c 2) (+ c 1)))) (let ((e (if (< d a) (+ d b) (- d c)))) (bitwise-and (if (< e 0) (- 0 e) (+ e x)) 1023))))))";
    for last in ["(+ (NEXT more) (NEXT x))", "(NEXT (NEXT more))"] {
        let mut bodies = vec![big.to_string()];
        for number in 1..13 {
            bodies.push(format!("(let ((more {big})) {})", last.replace("NEXT", &format!("p{}", number - 1))));
        }
        let (mut local, mut top_level) = (String::from("(require scheme) (define ended #f) (letrec* ("), String::from("(require scheme) (define ended #f) "));
        for (number, body) in bodies.iter().enumerate() {
            local.push_str(&format!("(p{number} (lambda (x) {body}))"));
            top_level.push_str(&format!("(define (p{number} x) {body})"));
        }
        // A negative number asks whether a call ended.
        let run = "(lambda (x) (if (< x 0) ended (let ((result (p12 x))) (set! ended #t) result)))";
        local.push_str(&format!(") {run})"));
        top_level.push_str(run);
        // The same with code between the procedures that fills a Wasm module after every fourth, so that some calls go to another one.
        let mut apart = String::from("(require scheme) (define ended #f) ");
        for (number, body) in bodies.iter().enumerate() {
            apart.push_str(&format!("(define (p{number} x) {body})"));
            for index in 0..if number % 4 == 3 { 100 } else { 0 } {
                apart.push_str(&format!("(define (between{number}-{index} x) (list (p{number} x) {big} {big} {big}))"));
            }
        }
        apart.push_str(run);
        for source in [local, top_level, apart] {
            let mut loader = Loader::scheme(HEAP);
            let procedure = loader.last(&source);
            assert_eq!(call(&mut loader, &procedure, &[1], 1_000), Err(Fault::OutOfFuel), "{source}");
            assert_eq!(call(&mut loader, &procedure, &[-1], 1_000), Ok((true, Seen::Boolean(false))), "{source}");
            assert!(matches!(call(&mut loader, &procedure, &[1], FUEL), Ok((true, Seen::Fixnum(_)))), "{source}");
            assert_eq!(call(&mut loader, &procedure, &[-1], 1_000), Ok((true, Seen::Boolean(true))), "{source}");
        }
    }
}

#[test]
fn an_export_of_the_runtime_runs_compiled_procedures_inside_it() {
    let mut loader = Loader::bare(HEAP);
    // Several arguments, and allocations of the procedure, which go through the runtime's exports.
    let sum_and_pair = loader.last("(lambda (x y) (rg/intr cons (rg/intr + x y) (rg/intr vector x y)))");
    let (returned, pair) = loader.call(&sum_and_pair, &[40, 2], FUEL).expect("the call ends");
    assert!(returned);
    assert_eq!(loader.print(&pair, PrintMode::Write), "(42 . #(40 2))");
    // One argument.
    let next = loader.last("(define (next x) (rg/intr + x 1)) next");
    assert_eq!(call(&mut loader, &next, &[41], FUEL), Ok((true, Seen::Fixnum(42))));
    // A raise comes back as the raised value.
    let bad = loader.last("(lambda () (rg/intr car 5))");
    let (returned, raised) = loader.call(&bad, &[], FUEL).expect("the call ends");
    assert!(!returned);
    assert_eq!(loader.error_kind(&raised), "wrong-type");
    // A long run pauses inside the call and goes on.
    let count = loader.last("(lambda (n) (rg/loop loop ((i n) (acc 0)) (if (rg/intr = i 0) (rg/break loop acc) (rg/continue loop (rg/intr - i 1) (rg/intr + acc i)))))");
    assert_eq!(call(&mut loader, &count, &[300_000], FUEL), Ok((true, Seen::Fixnum(45_000_150_000))));
    // A run that spends the allowance fails the export, and the runtime still runs procedures after it.
    assert_eq!(call(&mut loader, &count, &[300_000], 10), Err(Fault::OutOfFuel));
    assert_eq!(call(&mut loader, &next, &[1], FUEL), Ok((true, Seen::Fixnum(2))));
    loader.runtime.collect().expect("a collection");
}

#[test]
fn a_call_takes_any_list_of_arguments() {
    let mut loader = Loader::bare(HEAP);
    let gather = loader.last("(lambda xs xs)");
    for count in [0, 1, 2, 3, 40, 2_000] {
        let args: Vec<i64> = (0..count).collect();
        let (returned, list) = loader.call(&gather, &args, FUEL).expect("the call ends");
        let mut expected = Vec::new();
        for arg in args {
            expected.push(arg.to_string());
        }
        assert!(returned);
        assert_eq!(loader.print(&list, PrintMode::Write), format!("({})", expected.join(" ")));
    }
    // The caller gets the first of several values, and none of them stays on the stack.
    let several = loader.last("(lambda () (rg/intr values 7 8 9))");
    assert_eq!(call(&mut loader, &several, &[], FUEL), Ok((true, Seen::Fixnum(7))));

    let number = loader.last("5");
    assert_eq!(loader.call(&number, &[1], FUEL).err(), Some(Fault::WrongType));

    let mut host = loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let main = host.main_coroutine().expect("room");
    let top = host.base().stack_top().expect("the top");
    assert_eq!(host.run_in_coroutine(&main, top.index()).err(), Some(Fault::OutOfRange), "there is no room for a procedure");
    assert_eq!(host.base().stack_top(), Ok(top));
    let (returned, _) = loader.call(&gather, &[1], FUEL).expect("the runtime still runs calls");
    assert!(returned);
}

#[test]
fn a_mutable_import_sees_the_library_s_later_stores() {
    let mut loader = Loader::bare(HEAP);
    loader.add(
        "lib",
        "(provide counter bump) (define counter 1) (set! counter (rg/intr + counter 1))
         (define (bump) (set! counter (rg/intr + counter 1)))",
    );
    // The library's forms store into its variables, and the program reads them.
    let main = "(require \"lib\") (lambda () counter)";
    let read = loader.last(main);
    assert_eq!(call(&mut loader, &read, &[], FUEL), Ok((true, Seen::Fixnum(2))));
    // The library stores again; the program sees the store.
    let bump = loader.last("(require \"lib\") bump");
    call(&mut loader, &bump, &[], FUEL).expect("bump runs");
    assert_eq!(call(&mut loader, &read, &[], FUEL), Ok((true, Seen::Fixnum(3))));
    // A program that requires a library the runtime does not know does not load.
    let loaded = Loader::bare(HEAP).load("main", main);
    assert!(matches!(loaded, Outcome::Failed(_)), "a program with an unknown library loaded");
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

    // Coroutine yielding multiple times, raising unhandled error -> state becomes failed (4), re-raised in resumer.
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
    assert_eq!(seen, Seen::Fixnum(4041));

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
    // a=10, b=107, st1=3 (dead), c=20, d=9, st2=4 (failed), e3=5, st3=4 (failed), log=11
    assert_eq!(seen, Seen::Fixnum(10 + 107 + 3000 + 20 + 9 + 40000 + 5 + 400000 + 11));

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
                           (if (rg/intr = (rg/intr coroutine-state co) 5) (push-digit 3) 0)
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
    // trace = 12345, y = 99, st_dead = 3, e_resume = 1, same = 1, r_val = 42, bad_reset = 1,
    // caught_reset = 77, after_reset = 88, loop_sum = 4950
    assert_eq!(seen, Seen::Fixnum(12345 + 99_000_000 + 300 + 1 + 1 + 42 + 1 + 77 + 88 + 4950));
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

/// Starts a runtime with the libraries `names` of Scheme.
fn with_libraries(names: &[&str]) -> Loader {
    let mut loader = Loader::bare(64 << 20);
    for name in names {
        let (_, source) = MODULES.iter().find(|(library, _)| library == name).unwrap_or_else(|| panic!("no library {name}"));
        loader.add(name, source);
    }
    loader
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
        "scheme/parameter",
        "scheme/weak",
    ];

    let program_src = r#"
        (require "scheme/core" "scheme/list" "scheme/number"
                 "scheme/string" "scheme/vector" "scheme/bytevector" "scheme/table"
                 "scheme/error" "scheme/cont" "scheme/dynamic-wind" "scheme/coro" "scheme/parameter" "scheme/weak")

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
        (define st1 (if (eq? (co/status co) 'suspended) 1 0))
        (define y2 (co/resume co))
        (define st2 (if (eq? (co/status co) 'dead) 1 0))

        ;; Table types with match
        (define-table-type point (x y))
        (define-table-type some (v))
        (define p (point 12 30))
        (define o (some (+ p.x p.y)))
        (define matched (match o [(point x y) 0] [(some n) n]))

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

    // sum-sq=55, dw-log=11, caught=100, st0=1, y1=11, st1=1, y2=12, st2=1,
    // matched=42, kv=10+16=26, clv=3+9=12, num-ok=1, bv-sum=11, tv=8, sv=7
    let expected = 55 + 11 + 100 + 1 + 11 + 1 + 12 + 1 + 42 + 26 + 12 + 1 + 11 + 8 + 7;
    assert_eq!(with_libraries(PRELUDE).number(program_src), expected);
}

/// Proves that `cp0` inlines cross-module calls to
/// Wasm-compiled prelude libraries (such as `+`, `-`, `*`, `<`, `car`, `cdr`, `cons`, `null?`, `map`), while still supporting
/// first-class use of those same imports. The libraries and programs compile inside the runtime
/// (`gch_load_module`), because `scheme/list` defines a procedural macro, which only the runtime runs. An inlined `cadr` shows as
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

    let mut loader = with_libraries(LIBS);
    assert_eq!(loader.number(direct_src), 385);
    assert_eq!(loader.number(first_class_src), 55);
    let Outcome::Raised(raised) = loader.load("fault", fault_src) else { panic!("the fault does not raise") };
    let rendered = loader.report(&raised);
    assert!(rendered.starts_with("error: cadr: wrong type of argument: 5"), "the fault names cadr: {rendered}");
    assert!(rendered.contains("in cadr [inlined] (scheme/list:"), "cadr is inlined from scheme/list: {rendered}");
}

#[test]
fn in_runtime_compilation_runs_procedural_macros_on_wasm() {
    let mut loader = with_libraries(&["scheme/core", "scheme/number", "scheme/list", "scheme/table"]);
    // A user module that uses BOTH:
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

    // 6*7 + 10 + (4*2 + 5*2) = 42 + 10 + 18 = 70
    assert_eq!(loader.number(user_src), 70);

    // Macro infinite loop cleanly stops.
    let spin_src = r#"
        (define-syntax spin
          (lambda (stx)
            (let loop () (loop))))
        (spin)
    "#;
    assert_eq!(loader.load_with("spin", &[("spin", spin_src)], &[], 50).err(), Some(Fault::OutOfFuel));
}
