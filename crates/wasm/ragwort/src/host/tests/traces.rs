//! The calls that a run gives for a raised value that nothing caught.

use super::support::{FUEL, Loader, Outcome};
use crate::host::{PrintMode, Raised, Resumed, Root};

const HEAP: u32 = 48 << 20;

/// `(calls-first f)` raises what `f` gives, two calls down.
const RAISER: &str = "(require scheme)
(define (inner f) (raise (f)))
(define (calls-first f) (+ 1 (inner f)))
";

fn new_coroutine(loader: &mut Loader) -> Root {
    let mut step = loader.runtime.step().expect("a step");
    step.host().expect("memory").new_coroutine().expect("room")
}

/// Runs `body` after [`RAISER`] on a new coroutine, and returns what it raised.
fn raised(loader: &mut Loader, body: &str) -> Raised {
    let co = new_coroutine(loader);
    match loader.load_on("main", &[("main", &format!("{RAISER}{body}"))], &[], &co, FUEL).expect("the load runs") {
        Outcome::Raised(raised) => raised,
        other => panic!("{body} raises nothing: {other:?}"),
    }
}

/// Returns the first line of the report of `raised`, and the lines of its calls. They do not say what the compiler inlined, which
/// depends on the raised expression.
fn report(loader: &mut Loader, raised: &Raised) -> (String, Vec<String>) {
    let report = loader.report(raised);
    let mut lines = report.lines().map(|line| line.replace(" [inlined]", ""));
    let first = lines.next().expect("a line");
    (first, lines.collect())
}

/// Checks that `body` gives the same calls when `MADE` is a symbol as when it is an error object, and returns them. The first holds
/// no trace of its own.
fn calls_of(loader: &mut Loader, body: &str) -> Vec<String> {
    let plain = raised(loader, &body.replace("MADE", "'boom"));
    let object = raised(loader, &body.replace("MADE", "(rg/intr make-error \"boom\")"));
    assert!(plain.trace.is_some() && object.trace.is_none(), "{body}");
    let (first, calls) = report(loader, &plain);
    assert_eq!(first, "uncaught: boom");
    let (first, expected) = report(loader, &object);
    assert_eq!(first, "error: boom");
    assert_eq!(calls, expected, "{body}");
    calls
}

fn assert_calls(calls: &[String], expected: &[&str]) {
    let mut rest = calls.iter();
    for name in expected {
        assert!(rest.any(|call| call.contains(name)), "{name} is not in its place in {calls:?}");
    }
}

#[test]
fn a_value_that_nothing_catches_comes_with_its_calls() {
    let mut loader = Loader::scheme(HEAP);
    assert_calls(&calls_of(&mut loader, "(calls-first (lambda () MADE))"), &["in inner", "in calls-first", "at main:4"]);
}

#[test]
fn a_value_that_crosses_coroutines_keeps_the_calls_of_the_first() {
    let mut loader = Loader::scheme(HEAP);
    for finalizer in ["", "(co/finally co void)"] {
        let body = format!(
            "(define (start) (let ([co (make-coroutine (lambda () (calls-first (lambda () MADE))))]) {finalizer} (+ 1 (co/resume co))))
             (define (between) (+ 1 (co/resume (make-coroutine (lambda () (+ 1 (start)))))))
             (+ 1 (between))"
        );
        assert_calls(&calls_of(&mut loader, &body), &["in inner", "in calls-first", "in start", "in between"]);
    }
}

#[test]
fn what_runs_on_the_way_out_does_not_change_the_calls() {
    let mut loader = Loader::scheme(HEAP);
    // The `after` thunk and the finalizer raise and catch values of their own, one of them in a coroutine that ends with it.
    let body = "(define (noise) (guard (e (#t e)) (co/resume (make-coroutine (lambda () (raise 'other))))) (guard (e (#t e)) (raise 'another)))
         (define (work) (+ 1 (dynamic-wind void (lambda () (+ 1 (calls-first (lambda () MADE)))) noise)))
         (define co (make-coroutine (lambda () (+ 1 (work)))))
         (co/finally co (lambda got (noise)))
         (+ 1 (co/resume co))";
    let calls = calls_of(&mut loader, body);
    assert_calls(&calls, &["in inner", "in calls-first", "in work"]);
    assert!(!calls.iter().any(|call| call.contains("noise")), "{calls:?}");
}

#[test]
fn a_value_raised_on_the_way_out_has_its_own_calls() {
    let mut loader = Loader::scheme(HEAP);
    let body = "(define (leave) (+ 1 (raise 'late)))
         (define (work) (+ 1 (dynamic-wind void (lambda () (calls-first (lambda () 'boom))) leave)))
         (+ 1 (co/resume (make-coroutine work)))";
    let raised = raised(&mut loader, body);
    let (first, calls) = report(&mut loader, &raised);
    assert_eq!(first, "uncaught: late");
    assert_calls(&calls, &["in leave", "in work"]);
    assert!(!calls.iter().any(|call| call.contains("inner")), "{calls:?}");
}

#[test]
fn a_run_does_not_get_the_calls_of_an_earlier_raise() {
    let mut loader = Loader::scheme(HEAP);
    let caught = "(guard (e (#t e)) (calls-first (lambda () 'boom)))
         (guard (e (#t e)) (co/resume (make-coroutine (lambda () (calls-first (lambda () 'boom))))))
         (rg/intr car 5)";
    raised(&mut loader, "(calls-first (lambda () 'boom))");
    assert!(raised(&mut loader, caught).trace.is_none(), "an error object holds its own calls");
    let direct = raised(&mut loader, "(define (last) (+ 1 (raise 'last))) (+ 1 (last))");
    let (_, calls) = report(&mut loader, &direct);
    assert_calls(&calls, &["in last"]);
    assert!(!calls.iter().any(|call| call.contains("inner")), "{calls:?}");
}

#[test]
fn a_long_trace_is_cut() {
    let mut loader = Loader::scheme(HEAP);
    let calls = calls_of(&mut loader, "(define (deep n) (if (= n 0) (raise MADE) (+ 1 (deep (- n 1))))) (deep 500)");
    assert_eq!(calls.len(), 65);
    assert_eq!(calls.last().map(String::as_str), Some("  ..."));
}

#[test]
fn the_calls_outlive_collections_and_read_as_a_list() {
    let mut loader = Loader::scheme(HEAP);
    let raised = raised(&mut loader, "(calls-first (lambda () 'boom))");
    let before = loader.report(&raised);
    loader.last("(require scheme) (define (churn n) (if (= n 0) 0 (begin (make-vector 1000 n) (churn (- n 1))))) (churn 20000)");
    loader.runtime.collect().expect("a collection");
    assert_eq!(loader.report(&raised), before);
    let calls = {
        let mut step = loader.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let calls = host.traceback(&raised).expect("the calls").word();
        let slot = host.base_mut().push_args(&[calls]).expect("room");
        host.root_slot(slot).expect("room")
    };
    assert_eq!(loader.print(&calls, PrintMode::Write), "((inner \"main\" 2) (calls-first \"main\" 3) (#f \"main\" 4))");
}

#[test]
fn an_error_that_the_host_raises_has_the_calls_it_is_raised_in() {
    let mut loader = Loader::scheme(HEAP);
    let co = new_coroutine(&mut loader);
    let source = "(require scheme)\n(define (wait) (+ 1 (co/yield 1)))\n(+ 1 (wait))";
    for reset in [false, true] {
        let source = if reset {
            "(require scheme)\n(define (leave) (+ 1 (raise 'stop)))\n(dynamic-wind void (lambda () (co/yield 1)) leave)"
        } else {
            source
        };
        let loaded = loader.load_on("main", &[("main", source)], &[], &co, FUEL).expect("the load runs");
        assert!(matches!(loaded, Outcome::Yielded(_)));
        let stop = loader.last("'stop");
        let raised = {
            let mut step = loader.runtime.step().expect("a step");
            let mut host = step.host().expect("memory");
            host.set_fuel(FUEL).expect("a running runtime");
            if reset {
                host.reset(&co).expect("the coroutine resets").expect("the thunk raises")
            } else {
                let Resumed::Raised(raised) = host.resume_error(&co, &stop).expect("the coroutine runs") else { panic!("nothing catches it") };
                raised
            }
        };
        let (first, calls) = report(&mut loader, &raised);
        assert_eq!(first, "uncaught: stop");
        assert!(calls[0].contains("(main:2)"), "{calls:?}");
    }
}

#[test]
fn a_guard_that_raises_the_value_again_keeps_its_calls() {
    let mut loader = Loader::scheme(HEAP);
    let guards = [
        "(define (pass) (guard (e ((string? e) 'no)) (calls-first (lambda () MADE))))",
        // The clauses raise and catch values of their own before the guard raises again.
        "(define (other) (guard (e ((string? e) 'no) ((symbol? e) #f)) (raise 'other)))
         (define (pass) (guard (e ((other) 'no) ((other) 'no)) (calls-first (lambda () MADE))))",
        "(define (pass) (guard (e ((string? e) 'no)) (guard (e ((number? e) 'no)) (calls-first (lambda () MADE)))))",
        "(define (pass) (call-with-exception-handler (lambda (e) 'ignored) (lambda () (calls-first (lambda () MADE)))))",
        // The value reaches the guard from another coroutine, and leaves two.
        "(define (inside) (guard (e ((string? e) 'no)) (co/resume (make-coroutine (lambda () (calls-first (lambda () MADE)))))))
         (define (pass) (co/resume (make-coroutine (lambda () (+ 1 (inside))))))",
        // Collections run between the catch and the raise.
        "(define (churn n) (if (= n 0) #f (begin (make-vector 1000 n) (churn (- n 1)))))
         (define (pass) (guard (e ((churn 20000) 'no)) (calls-first (lambda () MADE))))",
    ];
    for guard in guards {
        let calls = calls_of(&mut loader, &format!("{guard}\n(+ 1 (pass))"));
        assert_calls(&calls, &["in inner", "in calls-first", "in pass"]);
    }
}

#[test]
fn a_guard_without_tracebacks_and_a_new_raise_start_over() {
    let mut loader = Loader::scheme(HEAP);
    for clauses in ["e #:no-traceback ((string? e) 'no)", "e ((symbol? e) (raise e))", "e (else (raise e))"] {
        let body = format!("(define (pass) (+ 1 (guard ({clauses}) (calls-first (lambda () 'boom)))))\n(+ 1 (pass))");
        let raised = raised(&mut loader, &body);
        let (first, calls) = report(&mut loader, &raised);
        assert_eq!(first, "uncaught: boom");
        assert_calls(&calls, &["in pass"]);
        assert!(!calls.iter().any(|call| call.contains("inner")), "{clauses}: {calls:?}");
    }
}

/// Returns the work left after a guard with `clauses` caught a value that was raised `depth` calls down.
fn work_after(loader: &mut Loader, clauses: &str, depth: usize) -> u64 {
    let source = format!(
        "(require scheme) (define (deep n) (if (= n 0) (raise 'boom) (+ 1 (deep (- n 1))))) (define (catch) (guard ({clauses}) (deep {depth}))) catch"
    );
    let catch = loader.last(&source);
    let co = new_coroutine(loader);
    let mut step = loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let procedure = host.push_root(&catch).expect("room");
    host.run_in_coroutine(&co, procedure, &[]).expect("the call runs");
    host.base().work_left().expect("the work left")
}

/// Returns how much more work a raise from 50 calls down takes than one from 10.
fn cost_of_depth(loader: &mut Loader, clauses: &str) -> u64 {
    work_after(loader, clauses, 10) - work_after(loader, clauses, 50)
}

#[test]
fn a_guard_that_cannot_raise_again_records_nothing() {
    let mut loader = Loader::scheme(HEAP);
    let quiet = cost_of_depth(&mut loader, "e #:no-traceback (else 1)");
    assert_eq!(cost_of_depth(&mut loader, "e (else 1)"), quiet);
    assert_eq!(cost_of_depth(&mut loader, "e ((string? e) 2) (#t 1)"), quiet);
    assert_eq!(cost_of_depth(&mut loader, "e ((string? e) 2) ((symbol? e) 1)"), quiet + 40, "one unit for each recorded call");
}
