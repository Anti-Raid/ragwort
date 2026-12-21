//! Tests of `apply`, `debug/info` and `debug/traceback`, which the libraries write as `case-lambda`s whose clauses make their
//! requests with a fixed number of arguments.

use super::*;

/// Runs `text` and returns its value, or the kind, message and irritants of the error it raises.
fn caught(text: &str) -> String {
    eval(&format!(
        "(define hidden #f) (set! hidden apply)
         (guard (e (#t (list (error-object-kind e) (error-object-message e) (error-object-irritants e)))) {text})"
    ))
}

#[test]
fn apply_passes_leading_arguments_before_the_list() {
    // `hidden` is assigned, so cp0 does not inline its calls: they run the clauses of `apply` itself.
    for callee in ["apply", "hidden"] {
        for (text, want) in [
            ("(list (CALLEE list '()) (CALLEE list '(1 2)))", "(() (1 2))"),
            ("(CALLEE list 1 '(2 3))", "(1 2 3)"),
            ("(CALLEE list 1 2 '(3))", "(1 2 3)"),
            ("(CALLEE list 1 2 3 '())", "(1 2 3)"),
            ("(CALLEE list 1 2 3 4 '(5 6))", "(1 2 3 4 5 6)"),
            ("(CALLEE list 1 2 3 4 5 '())", "(1 2 3 4 5)"),
            ("(CALLEE list 1 2 3 4 5 6 7 '(8 9))", "(1 2 3 4 5 6 7 8 9)"),
            // An intrinsic, a closure with a rest parameter, and a `case-lambda`.
            ("(list (CALLEE car '((1 . 2))) (CALLEE + 1 2 3 4 5 '(6)))", "(1 21)"),
            ("(CALLEE (lambda (a b . r) (list a b r)) 1 '(2 3 4))", "(1 2 (3 4))"),
            ("(CALLEE (case-lambda ((a) 'one) ((a b) 'two) ((a . r) r)) 1 2 3 4 '(5))", "(2 3 4 5)"),
            ("(CALLEE (case-lambda ((a) 'one) ((a b) 'two) ((a . r) r)) 1 '(2))", "two"),
            ("(CALLEE CALLEE list 1 '(2 (3 4)))", "(1 2 3 4)"),
        ] {
            let text = text.replace("CALLEE", callee);
            assert_eq!(caught(&text), want, "{text}");
        }
    }
}

#[test]
fn apply_refuses_an_improper_last_argument() {
    let improper = "(improper-list \"argument list is not a proper list\" ())";
    for callee in ["apply", "hidden"] {
        for text in [
            "(CALLEE list 1 2 '(3 . 4))",
            "(CALLEE list 1 2 3 4 5 '(6 . 7))",
            // A last argument that is no list.
            "(CALLEE list 'x)",
            "(CALLEE list 1 2 3)",
            "(CALLEE list 1 2 3 4 5 6)",
        ] {
            let text = text.replace("CALLEE", callee);
            assert_eq!(caught(&text), improper, "{text}");
        }
        // With no list, the call is an arity error that names `apply`.
        for (text, given) in [("(CALLEE)", 0), ("(CALLEE list)", 1)] {
            let text = text.replace("CALLEE", callee);
            assert_eq!(caught(&text), format!("(arity \"wrong number of arguments\" (#<procedure apply> {given}))"), "{text}");
        }
    }
}

#[test]
fn apply_loops_over_a_long_argument_list() {
    // The inner `apply` gets 10002 arguments, so its last clause splices 9997 of them onto the final list.
    let text = "(define (ones n acc) (if (eqv? n 0) acc (ones (- n 1) (cons 1 acc))))
                (length (apply apply list (ones 10000 (list '(2 3)))))";
    assert_eq!(eval(text), "10002");
}

#[test]
fn debug_procedures_take_each_count_of_arguments() {
    let text = "(define co (make-coroutine (lambda () (define (inner) (co/yield 1)) (inner) 2)))
                (co/resume co)
                (define (g) (list (debug/info 1 \"n\") (debug/info co 0 \"l\") (debug/info car \"n\")
                                  (debug/traceback) (debug/traceback \"m\") (debug/traceback \"m\" 2) (debug/traceback co \"c\" 0)))
                (define (h) (list (g)))
                (h)";
    let want = "((\"g\" 1 \"car\" \"main:4 function g\\nmain:5 function h\\nmain:6\\n\" \"m\\nmain:4 function g\\nmain:5 function h\\nmain:6\\n\" \
                \"m\\nmain:5 function h\\nmain:6\\n\" \"c\\nmain:1 function inner\\nmain:1\\n\"))";
    assert_eq!(eval(text), want);
}

#[test]
fn debug_procedures_refuse_other_counts() {
    for (text, name, given) in [
        ("(debug/info)", "debug/info", 0),
        ("(debug/info 1)", "debug/info", 1),
        ("(debug/info 1 2 3 4)", "debug/info", 4),
        ("(debug/traceback 1 2 3 4)", "debug/traceback", 4),
        ("((car (list debug/info)) 1)", "debug/info", 1),
    ] {
        assert_eq!(caught(text), format!("(arity \"wrong number of arguments\" (#<procedure {name}> {given}))"), "{text}");
    }
    // Through `apply`, the clause makes the request in tail position, so the procedure's frame is gone, as for any tail call.
    assert_eq!(caught("(define (g) (list (apply debug/traceback '(\"m\" 1)))) (g)"), "(\"m\\n(...tail calls...)\\nmain:2 function g\\nmain:2\\n\")");
}
