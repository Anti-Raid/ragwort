//! Tests of the syntax of typed code. The types are left out, so each program gives what it would give without them.

use super::*;

#[test]
fn typed_code_runs_as_if_it_had_no_types() {
    for (text, result) in [
        ("(define: (f [n Int]) -> Int (if (< n 2) n (+ (f (- n 1)) (f (- n 2))))) (f 20)", "6765"),
        ("(define: [n Int] 5) (define: m Int 6) (define: k 7) (list n m k)", "(5 6 7)"),
        ("(define: [f (-> (Int) Int)] (lambda (x) (* x 2))) (f 4)", "8"),
        // The function of one parameter `f`, and a variable `f` with a type.
        ("(define: (f [x Int]) x) (define: [g (List Int)] '(1)) (list (f 1) g)", "(1 (1))"),
        ("(define: (f) -> Int 5) (f)", "5"),
        ("(define: ((add [a Int]) [b Int]) -> Int (+ a b)) ((add 1) 2)", "3"),
        // A default stays one, with a type or without.
        ("(define: (f [x Int] [y Int 10] [z 20]) -> Int (+ x y z)) (list (f 1) (f 1 2) (f 1 2 3))", "(31 23 6)"),
        ("(define: (f . xs) -> (List Int) xs) (f 1 2)", "(1 2)"),
        ("(struct: P ([x Int] [y P? #:mutable])) (define: (f [p P]) -> Int (set! p.y p) p.y.y.x) (list (f (P 3 #nil)) (P? (P 1 2)) (P? 1))", "(3 #t #f)"),
        ("(struct: Empty ()) (Empty? (Empty))", "#t"),
        ("(define: (f [n Int]) -> Int (let loop (([i Int] 0) (sum 0)) (if (< i n) (loop (+ i 1) (+ sum i)) sum))) (f 5)", "10"),
        ("(define: (f [n Int]) -> Int (let (([a Int] n) (b 2)) (let* (([c Int] (+ a b)) (d c)) (letrec (([g (-> (Int) Int)] (lambda ([x Int]) -> Int (+ x d)))) (g 1))))) (f 5)", "8"),
        ("(define: (f [n Int]) -> Int (define (g [k Int]) -> Int (+ k n)) (define: [m Int] 3) (g m)) (f 5)", "8"),
        ("(define (f n) (define: (g [k Int]) -> Int (+ k n)) (define h (lambda ([k 7]) k)) (+ (g 1) (h))) (f 5)", "13"),
        ("(map (typed-lambda ([x Int]) -> Int (* x x)) '(1 2 3))", "(1 4 9)"),
        ("(the Int (+ 1 2))", "3"),
        ("(define: f (case-lambda (([x Int]) -> Int 1) (([x Int] [y Int]) -> Int 2))) (list (f 0) (f 0 0))", "(1 2)"),
        ("(define-syntax-rule (def name value) (define: [name Int] value)) (def a 5) a", "5"),
        // Nothing checks the types.
        ("(define: (f [n Int]) -> String (cons n 1)) (f \"a\")", "(\"a\" . 1)"),
        ("(map (lambda (x) (list (int? x) (float? x))) (list 1 1.5 1/2 'a 4611686018427387903 4611686018427387904 1.0+2.0i))", "((#t #f) (#f #t) (#f #f) (#f #f) (#t #f) (#t #f) (#f #f))"),
    ] {
        assert_eq!(eval(text), result, "{text}");
    }
}

/// `[x value]` is a parameter with a default in all code that has no types, whatever the value looks like.
#[test]
fn code_without_types_is_not_changed() {
    assert_eq!(eval("(define Int 5) (define (f [x Int]) x) (define g (lambda ([x Int] [y (+ x 1)]) (list x y))) (list (f) (g))"), "(5 (5 6))");
    assert_eq!(eval("(define: (f [n Int]) -> Int n) (define N 5) (define h (lambda ([x N]) x)) (h)"), "5");
    // The type ends with the typed code.
    assert_eq!(eval("(define N 5) (define (f) (define: (g [x N]) x) (define h (lambda ([x N]) x)) (list (g 1) (h))) (f)"), "(1 5)");
    assert_eq!(eval("(define N 5) (define (f) (list ((typed-lambda ([x N]) x) 1) ((lambda ([x N]) x)))) (f)"), "(1 5)");
    assert_eq!(eval("(define (f the) (+ the 1)) (let ((typed-lambda 2)) (f typed-lambda))"), "3");
    for text in ["(define (f) (let (([x Int] 5)) x))", "(define (f) (let loop (([x Int] 5)) x))"] {
        assert_eq!(error(text).0, ExpandErrorKind::BadSyntax, "{text}");
    }
}

#[test]
fn malformed_typed_code() {
    for text in [
        "(define: x)", "(define: (f [x Int]))", "(define: (f [1 Int]) 1)", "(define: (f [x Int 1 2]) 1)", "(struct: P)", "(struct: P (x))", "(struct: P ([x Int 5]))",
        "(struct: P ([x Int]) #:mutable)", "(the Int)", "(the Int 1 2)", "(typed-lambda ([x Int]))", "the", "(define: (f) (let (([x 5] 5)) x))",
    ] {
        assert!(matches!(error(text).0, ExpandErrorKind::BadSyntax | ExpandErrorKind::NoExpression), "{text}");
    }
    for text in ["(list (define: (f) 1))", "(let () (struct: P ([x Int])) 1)", "(begin-for-syntax (define: (f) 1))"] {
        assert_eq!(error(text).0, ExpandErrorKind::Definition, "{text}");
    }
    assert_eq!(error("(define: (f [x Int] [x Int]) 1)").0, ExpandErrorKind::Duplicate);
}
