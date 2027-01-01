//! Reads of a variable before its definition has run. They are errors, for local variables as for those of a module.

use ragwort::host::{CompilerOptions, Cp0Passes, Passes};

use super::lite::{LITE, lite_arena, written};
use super::*;

const UNDEFINED: &str = "error: undefined variable";

/// Checks what the last form of each program gives on both tiers, and without the passes that could drop a check.
#[track_caller]
fn gives(programs: &[(&str, &str)]) {
    let plain = CompilerOptions { passes: Passes::empty(), cp0: Cp0Passes::empty(), ..CompilerOptions::DEFAULT };
    let (mut full, mut lite) = (arena(), lite_arena(8 << 20));
    for (number, (program, expected)) in programs.iter().enumerate() {
        for (tier, options) in [("full", &CompilerOptions::DEFAULT), ("plain", &plain)] {
            assert_eq!(written(&mut full, &format!("{tier}{number}"), program, options), *expected, "{tier}: {program}");
        }
        assert_eq!(written(&mut lite, &format!("lite{number}"), program, &LITE), *expected, "lite: {program}");
    }
}

#[test]
fn a_local_variable_has_no_value_before_its_definition() {
    gives(&[
        ("(define (f) (define (early) q) (define x (early)) (define q 5) x) (f)", UNDEFINED),
        ("(define (f) (letrec ((x (list y)) (y 1)) x)) (f)", UNDEFINED),
        ("(define (f) (letrec* ((x (lambda () y)) (z (x)) (y 1)) z)) (f)", UNDEFINED),
        ("(define (f) (define x x) x) (f)", UNDEFINED),
        // A procedure is a value like any other.
        ("(define (f) (define (one) (two)) (define x (one)) (define (two) 2) x) (f)", UNDEFINED),
        ("(define (f) (define b (box 0)) (set-box! b (lambda () q)) (define x ((unbox b))) (define q 5) x) (f)", UNDEFINED),
        ("(define (f c) (define (early) q) (define x (if c (early) 1)) (define q 5) (list x q)) (list (f #f) (guard (e (#t (error-object-message e))) (f #t)))", "((1 5) \"undefined variable\")"),
        // An assignment that did not run gives the variable no value.
        ("(define (f) (define (g) (set! q 1)) (define x q) (define q 5) (list x g)) (f)", UNDEFINED),
        ("(define (f c) (define y (if c (set! q 1) 2)) (define x q) (define q 5) (list x y)) (f #f)", UNDEFINED),
        ("(define (f) (define y (call/cc (lambda (k) (k 1) (set! q 1)))) (define x q) (define q 5) (list x y)) (f)", UNDEFINED),
        ("(define (f) (define y (guard (e (#t 1)) (raise 2) (set! q 1))) (define x q) (define q 5) (list x y)) (f)", UNDEFINED),
        ("(define (f c) (define y (let () (define (g) q) (define z (if c (set! q 1) 2)) (define w (g)) (define last 1) (list z w last))) (define q 5) y) (f #f)", UNDEFINED),
        ("(let loop ((i 0)) (define (early) q) (define x (if (= i 3) (early) i)) (define q i) (if (< i 5) (loop (+ i 1)) x))", UNDEFINED),
    ]);
}

#[test]
fn a_variable_works_once_its_definition_has_run() {
    gives(&[
        ("(define (f) (define (later) q) (define x (list later)) (define q 5) (list (later) ((car x)))) (f)", "(5 5)"),
        ("(define (f n) (define (even n) (if (= n 0) #t (odd (- n 1)))) (define x (list even)) (define (odd n) (if (= n 0) #f (even (- n 1)))) ((car x) n)) (f 10)", "#t"),
        ("(define (f) (define (g) (if (null? xs) 0 (begin (set! xs (cdr xs)) (+ 1 (g))))) (define h (list g)) (define xs '(1 2 3)) ((car h))) (f)", "3"),
        // `#<void>` is a value, and a `set!` can come first.
        ("(define (f) (define (early) q) (define x (begin (set! q 1) (early))) (define q (void)) (list x q)) (f)", "(1 #<void>)"),
        ("(define (f) (define y (begin (set! q 1) 2)) (define x q) (define q 5) (list x y q)) (f)", "(1 2 5)"),
        // Going back to a place before the definition does not take the value away.
        ("(define (f) (define k #f) (define n 0) (define (read) q) (define x (begin (call/cc (lambda (c) (set! k c))) (if (= n 0) 0 (read)))) (define q 5) (set! n (+ n 1)) (if (= n 1) (k 1) x)) (f)", "5"),
    ]);
}

#[test]
fn the_variables_of_a_define_values_have_no_value_before() {
    gives(&[
        ("(define (f) (define (early) q) (define-values (q r) (values (early) 1)) q) (f)", UNDEFINED),
        ("(define (f) (define (early) q) (define-values (q . r) (values (early) 1)) q) (f)", UNDEFINED),
        ("(define (f) (define-values (q r) (values r 1)) q) (f)", UNDEFINED),
        ("(define (f) (define (later) (list q r)) (define-values (q . r) (values 1 2 3)) (set! q 5) (later)) (f)", "(5 (2 3))"),
        ("(define (early) q) (define-values (q r) (values (early) 1))", UNDEFINED),
        ("(define-values (q r) (values r 1))", UNDEFINED),
        ("(define (later) (list q r)) (define-values (q . r) (values 1 2 3)) (set! q 5) (later)", "(5 (2 3))"),
        ("(define-values (q r) (values 1 2)) (define-values (s) (values (+ q r))) (list q r s)", "(1 2 3)"),
    ]);
}

/// A variable that has no part in a forward reference is one of a `let`: a continuation that gives its definition another value makes a new variable, and a procedure keeps the one it has.
#[test]
fn only_forward_references_make_variables_that_change() {
    let body = "(define count 0) (define x (call/cc (lambda (k) (set! saved k) 1))) (define read (lambda () x)) (set! count (+ count 1))
        (if (= count 1) (begin (set! first read) (saved 2)) (list (first) (read))))";
    let program = |before: &str| format!("(define saved #f) (define first #f) (define (f) {before} {body} (f)");
    gives(&[
        (&program(""), "(1 2)"),
        (&program("(define (early) q) (define g (list early)) (define q 1)"), "(1 2)"),
        (&program("(define (early) (list q x)) (define-values (q r) (values 1 2))"), "(1 2)"),
        // `p` can need `b`, `r` and with them `s`, which come after it.
        ("(define (f c) (define (a) (if c (b) 1)) (define p (a)) (define (b) (r)) (define s (list 3)) (define (r) s) (list p (b) (r) s)) (f #f)", "(1 (3) (3) (3))"),
        ("(define (f c) (define (a) (if c (b) 1)) (define p (a)) (define (b) (r)) (define s (list 3)) (define (r) s) (list p (b) (r) s)) (f #t)", UNDEFINED),
        ("(define (f) (define (a) (list q)) (define (b) s) (define g (list a)) (define q 1) (define s (car ((car g)))) (list (a) (b) s)) (f)", "((1) 1 1)"),
    ]);
}

/// The mark of a variable without a value never reaches a program.
#[test]
fn the_error_does_not_show_the_mark() {
    gives(&[("(define (f) (define (early) q) (define x (early)) (define q 5) x) (guard (e (#t (error-object-irritants e))) (f))", "()")]);
}
