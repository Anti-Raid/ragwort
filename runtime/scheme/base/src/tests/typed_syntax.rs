//! Tests of the library `scheme/typed`. Its macros leave the types out, so each program gives what it would give without them.

use super::*;

/// Runs `text`, which requires the library.
fn typed(text: &str) -> String {
    eval(&format!("(require scheme/typed) {text}"))
}

#[test]
fn typed_code_runs_as_if_it_had_no_types() {
    for (text, result) in [
        ("(define: (f [n Int]) -> Int (if (< n 2) n (+ (f (- n 1)) (f (- n 2))))) (f 20)", "6765"),
        ("(define: [n Int] 5) (define: m Int 6) (define: k 7) (list n m k)", "(5 6 7)"),
        ("(define: [f (-> (Int) Int)] (lambda (x) (* x 2))) (f 4)", "8"),
        // The function of one parameter `f`, and a variable `f` with a type.
        ("(define: (f [x Int]) x) (define: [g (List Int)] '(1)) (list (f 1) g)", "(1 (1))"),
        ("(define: (f) -> Int 5) (f)", "5"),
        ("(define-values: ([a Int] b [c Int?]) (values 1 2 3)) (define-values: ([d Int] . #^(type Int) e) (values 1 2 3)) (define-values: all (values 4 5)) (list a b c d e all)", "(1 2 3 1 (2 3) (4 5))"),
        ("(define: (f) -> Int (define-values: ([a Int] [b Int]) (values 1 2)) (set! a 5) (- a b)) (f)", "3"),
        ("(define: ((add [a Int]) [b Int]) -> Int (+ a b)) ((add 1) 2)", "3"),
        // A default stays one, with a type or without.
        ("(define: (f [x Int] [y Int 10] [z 20]) -> Int (+ x y z)) (list (f 1) (f 1 2) (f 1 2 3))", "(31 23 6)"),
        ("(define: (f . xs) -> (List Int) xs) (f 1 2)", "(1 2)"),
        ("(struct: P ([x Int] [y P? #:mutable])) (define: (f [p P]) -> Int (set! p.y p) p.y.y.x) (list (f (P 3 #nil)) (P? (P 1 2)) (P? 1))", "(3 #t #f)"),
        ("(struct: Empty ()) (Empty? (Empty))", "#t"),
        ("(enum: T (Leaf [n Int]) (Node [l T] [r T]) None) (define: (sum [t T]) -> Int (match t [(T:Leaf n) n] [(T:Node l r) (+ (sum l) (sum r))] [T:None 0]))
          (list (sum (T:Node (T:Leaf 1) (T:Node (T:Leaf 2) T:None))) (T? T:None) (T:Leaf? T:None))", "(3 #t #f)"),
        // What comes after a keyword is an option, and no variant.
        ("(define (meta x) {'name x}) (enum: E (A [x Int]) B #:meta (meta 5)) (table-ref (table-meta (E:A 1)) 'name)", "5"),
        ("(define: (f [n Int]) -> Int (let loop (([i Int] 0) (sum 0)) (if (< i n) (loop (+ i 1) (+ sum i)) sum))) (f 5)", "10"),
        ("(define: (f [n Int]) -> Int (let (([a Int] n) (b 2)) (let* (([c Int] (+ a b)) (d c)) (letrec (([g (-> (Int) Int)] (lambda ([x Int]) -> Int (+ x d)))) (g 1))))) (f 5)", "8"),
        ("(define: (f [n Int]) -> Int (define: (g [k Int]) -> Int (+ k n)) (define: [m Int] 3) (g m)) (f 5)", "8"),
        ("(define (f n) (define: (g [k Int]) -> Int (+ k n)) (define h (lambda ([k 7]) k)) (+ (g 1) (h))) (f 5)", "13"),
        ("(map (typed-lambda ([x Int]) -> Int (* x x)) '(1 2 3))", "(1 4 9)"),
        ("(the Int (+ 1 2))", "3"),
        ("(define: f (case-lambda (([x Int]) -> Int 1) (([x Int] [y Int]) -> Int 2))) (list (f 0) (f 0 0))", "(1 2)"),
        ("(define-syntax-rule (def name value) (define: [name Int] value)) (def a 5) a", "5"),
        ("(define: (f [#^\"Text.\" x Int] [#^\"Text.\" y Int 2]) -> Int (+ x y)) (f 1)", "3"),
        ("(struct: #^\"Text.\" P ([#^\"Text.\" x Int] [#^\"Text.\" y Int? #:mutable])) (define: (f [p P]) (set! p.y 5) p) (f (P 1 2))", "#(struct:P 1 5)"),
        // The body of a procedure can start with definitions, also with those that a macro makes.
        ("(define-syntax-rule (two a b) (begin (define a 1) (define b 2))) (define: (f) -> Int (two a b) (+ a b)) (f)", "3"),
        ("(define: (f) -> Int (begin (define a 1) a)) (f)", "1"),
        // Code that runs during expansion can be typed code.
        ("(begin-for-syntax (define: (f [n Int]) -> Int (+ n 1))) (define-syntax m (lambda (stx) (datum->syntax stx (f 1)))) (m)", "2"),
        // Nothing checks the types.
        ("(define: (f [n Int]) -> String (cons n 1)) (f \"a\")", "(\"a\" . 1)"),
        ("(map (lambda (x) (list (int? x) (float? x))) (list 1 1.5 1/2 'a 4611686018427387903 4611686018427387904 1.0+2.0i))", "((#t #f) (#f #t) (#f #f) (#f #f) (#t #f) (#t #f) (#f #f))"),
    ] {
        assert_eq!(typed(text), result, "{text}");
    }
}

/// Only a module that requires the library has its syntax.
#[test]
fn code_that_does_not_require_the_library_is_not_changed() {
    assert_eq!(eval("(define Int 5) (define (f [x Int]) x) (define g (lambda ([x Int] [y (+ x 1)]) (list x y))) (list (f) (g))"), "(5 (5 6))");
    assert_eq!(eval("(define (f the) (+ the 1)) (let ((typed-lambda 2)) (f typed-lambda))"), "3");
    assert_eq!(error("(define: x 5)").0, ExpandErrorKind::Unbound);
    // `define` stays that of untyped code. The `lambda` of the library reads a name with a capital letter as a type.
    assert_eq!(typed("(define N 5) (define (f [x N]) x) (f)"), "5");
    assert_eq!(typed("(define N 5) (define f (lambda ([x N]) x)) (f 1)"), "1");
    assert_eq!(typed("(define n 5) (define f (lambda ([x n]) x)) (f)"), "5");
    // A module can leave out the forms that it does not want.
    assert_eq!(eval("(require (except-in scheme/typed lambda)) (define N 5) (define f (lambda ([x N]) x)) (define: g Int (f)) g"), "5");
}

#[test]
fn malformed_typed_code() {
    for text in [
        "(define: x)", "(define: (f [x Int]))", "(define: (f [1 Int]) 1)", "(define: (f [x Int 1 2]) 1)", "(struct: P)", "(struct: P (x))", "(struct: P ([x Int 5]))",
        "(struct: P ([x Int]) #:mutable)", "(the Int)", "(the Int 1 2)", "(typed-lambda ([x Int]))", "the", "(define: (f) (let (([x 5] 5)) x))",
        "(define: (f #^(a) [x Int]) 1)", "(struct: P (#^(a) [x Int]))", "(list (define: (f) 1))", "(let () (struct: P ([x Int])) 1)", "(define: (f [x Int] [x Int]) 1)",
    ] {
        let mut repl = arena();
        let expanded = repl.runtime.expand_source("main", &[("main.rg", &format!("(require scheme/typed) {text}"))], &repl.libraries, &repl.prelude.iter().collect::<Vec<_>>(), LOAD_FUEL);
        let problem = expanded.expect("no limit stops it").expect_err(text);
        println!("{text}: {problem}");
    }
}
