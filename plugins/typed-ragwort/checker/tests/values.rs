//! Procedures that return several values.

mod common;

use common::{accepts, confirm, rejects};

#[test]
fn several_values_are_taken_apart() {
    accepts(&[
        "(define: (two [a Int] [b String]) -> (Values String Int) (values b a)) (define: (f) -> Int (let-values (((s n) (two 1 \"a\"))) (+ n (string-length s))))",
        "(define: (f) -> Int (let-values (((a b) (values 1 2)) ((c) 3) (() (values))) (+ a b c)))",
        "(define: (none) -> (Values) (values)) (define: (f) -> Int (let-values ((() (none))) 1))",
        "(define: (f [n Int]) -> Int (let-values (((q r) (floor/ n 3)) ((s t) (exact-integer-sqrt 17))) (- (* q s) (* r t))))",
        // In each place that passes a result on
        "(define: (f [b Bool] [n Int]) -> (Values Int Int) (if b (values n 1) (let ((m (+ n 1))) (display m) (values m n))))",
        "(define: (f [n Int]) -> (Values Int Any) (rg/guard (e (values 0 e)) (if (< n 0) (error \"negative\") (values n #f))))",
        "(define: (f [n Int]) -> (Values Int Int) (let loop ((i 0) (s 0)) (if (< i n) (loop (+ i 1) (+ s i)) (values i s))))",
        "(enum: E (A [x Int]) B) (define: (f [e E]) -> (Values Int E) (match e ((E:A x) (values x e)) (E:B (values 0 (E:A 1)))))",
        // A type that is not written
        "(define: (f [n Int]) -> Int (let-values (((i s) (let loop ((i 0) (s 0)) (if (< i n) (loop (+ i 1) (+ s i)) (values i s))))) (- s i)))",
        "(define: (f [x Int]) -> Int (let ((g (lambda ([y Int]) (values y \"a\")))) (let-values (((a b) (g x))) (+ a (string-length b)))))",
        // A recursive call before the types are known
        "(define: (f [n Int]) -> Int (let-values (((a b) (let loop ((i n)) (if (= i 0) (values 0 1) (let-values (((a b) (loop (- i 1)))) (values b (+ a b))))))) a))",
        "(define: (split [xs (List Int)]) -> (Values (List Int) (List Int)) (if (null? xs) (values '() '()) (let-values (((a b) (split (cdr xs)))) (values (cons (car xs) b) a))))",
        "(define: (both [a b] [x a] [y b]) -> (Values b a) (values y x)) (define: (f) -> Int (let-values (((s n) (both 1 \"a\"))) (+ n (string-length s))))",
        "(define: (f) -> Int (let-values (((a b) (values 1 2))) (set! a (+ a b)) a))",
        "(define: (f) -> Int (let-values (((a b) (error \"never\"))) 1))",
        "(define: (f) -> Int (begin (values 1 2) 3))",
        "(define: (f) -> Int (values 1))",
        "(define: [g (-> (Int) (Values Int Int))] (lambda (x) (values x x)))",
        "(define: (f [g (-> (Int #:opt Int) (Values Int Int))]) -> (Values Int Int) (g 1))",
    ]);
}

#[test]
fn each_value_is_converted() {
    accepts(&[
        "(define: (f) -> (Values Number (Nullable Int) Any) (values 1 #nil \"a\"))",
        "(define: (g) -> (Values Int Int) (values 1 2)) (define: (f) -> (Values Number Any) (g))",
        "(define: (g [t (Table Symbol Int)]) -> (Values (Table Symbol Int) Int) (values t 1)) (define: (f [t (Table Symbol Int)]) -> (Values (ReadTable Symbol Int) Number) (g t))",
        "(struct: P ([x Int] [y Int])) (define: (g) -> (Values P Int) (values (P 1 2) 3)) (define: (f) -> (Values (Record [x Int]) Int) (g))",
        "(define: (g) -> (Values Int Int) (values 1 2)) (define: [h (-> () (Values Number Any))] g)",
        // The first procedure is known to end, and the second one need not.
        "(define: (f) -> Any (let ((h (lambda ([x Int]) (values x x)))) (let ((k (the (-> (Int) (Values Int Any)) h))) 1)))",
        "(define: (f) -> Any (let ((h (lambda ([x Int]) (cons x x)))) (let ((k (the (-> (Int) (Pair Int Any)) h))) 1)))",
    ]);
}

#[test]
fn call_with_values() {
    accepts(&[
        "(define: (two) -> (Values Int String) (values 1 \"a\")) (define: (f) -> Int (call-with-values two (lambda (a b) (+ a (string-length b)))))",
        "(define: (two) -> (Values Int Int) (values 1 2)) (define: (f) -> Int (call-with-values two -))",
        "(define: (two) -> (Values Int Int) (values 1 2)) (define: (f) -> (List Int) (call-with-values two list))",
        "(define: (f) -> Int (call-with-values (lambda () (values 1 2 3)) (lambda (a . rest) (length rest))))",
        "(define: (f) -> Int (call-with-values (lambda () (values 1 \"a\" 3)) (lambda (a . rest) (if (int? (cadr rest)) (+ a (length rest)) 0))))",
        "(define: (f) -> (List Int) (call-with-values (lambda () (values 1 2 3)) (lambda all all)))",
        "(define: (f) -> Int (call-with-values (lambda () 1) (lambda (a) (+ a 1))))",
        "(define: (f) -> (Values Int Int) (call-with-values (lambda () (values 1 2)) (lambda (a b) (values b a))))",
        "(define: (f) -> Int (- (call-with-values (lambda () (values 1 2)) (lambda (a . rest) (- a (car rest)))) 1))",
        "(define: (f) -> Int (call-with-values (lambda () (values)) (lambda () 1)))",
        "(define: (f [g (-> () (Values Int Int))] [h (-> (Int Int) Int)]) -> Int (call-with-values g h))",
        "(define (two) (values 1 2)) (define: (f) -> Any (call-with-values two (lambda (a b) (list b a))))",
        // A definition of the module shows what it takes.
        "(define (two) (values 1 2)) (define: (g [a Any] [b Any]) -> Int 1) (define: (f) -> Int (call-with-values two g))",
        "(define (two) (values 1 2)) (define: (f) -> Int (define (g [a Any] . r) -> Int (length r)) (let ((h (lambda ([a Any] [b Any]) 1))) (+ (call-with-values two g) (call-with-values two h))))",
        // All of it is untyped.
        "(define (two) (values 1 2)) (define (g a b) a) (define: (f) -> Any (call-with-values two g))",
        "(define (two) (values 1 2)) (define: (f [g (-> (Any Any) Int)] [p Any]) -> Any (list (call-with-values two g) (call-with-values p g)))",
    ]);
    rejects(&[
        ("(define: (f) -> Int (call-with-values (lambda () (values 1 \"a\")) (lambda (a b) (+ a b))))", "`+` takes numbers, got `String`"),
        ("(define: (f) -> Int (call-with-values (lambda () (values 1 2)) (lambda (a) a)))", "this procedure takes 1 arguments, but 2 are expected"),
        // The type of a parameter does not say that it takes two values only, so the result can be anything.
        ("(define (two) (values 1 2)) (define: (f [g (-> (Any Any) Int)]) -> Int (call-with-values two g))", "expected `Int`, got `Any`"),
        // With three values, this would return a `String`.
        ("(define (two) (values 1 2)) (define: g (case-lambda (([a Any] [b Any]) -> Int 1) (([a Any] [b Any] [c Any]) -> String \"a\"))) (define: (f) -> Int (call-with-values two g))", "expected `Int`, got `Any`"),
        ("(define (two) (values 1 2)) (define: (f [g (-> (Int Int) Int)]) -> Any (call-with-values two g))", "expected `Any`, got `(-> (Int Int) Int)`"),
        ("(define (two) (values 1 2)) (define: (g [a Any] [b Any]) -> Int 1) (set! g (lambda (a b) 2)) (define: (f) -> Int (call-with-values two g))", "expected `Int`, got `Any`"),
    ]);
}

/// The runtime checks how many values untyped code gives. Their types are not known.
#[test]
fn values_of_untyped_code() {
    accepts(&[
        "(define (two) (values 1 2)) (define: (f) -> Int (let-values (((a b) (two))) (if (and (int? a) (int? b)) (- a b) 0)))",
        "(define: (f [g Any]) -> Any (let-values (((a b c) (g 1))) (list c b a)))",
        // Untyped code can call a procedure that returns several values, if it can use each of them.
        "(define: (two [x Any]) -> (Values Int Int) (values 1 2)) (define (g) (two 5))",
        "(define: (two [x Any]) -> (Values Int Int) (values 1 2)) (define: [g Any] two)",
    ]);
    rejects(&[
        ("(define (two) (values 1 2)) (define: (f) -> Int (let-values (((a b) (two))) a))", "expected `Int`, got `Any`"),
        ("(define (two) (values 1 2)) (define: (f) -> (Values Any Any) (two))", "expected `(Values Any Any)`, got `Any`"),
        ("(define: (two) -> (Values Int (Vector Int)) (values 1 (vector 2))) (define (g) (two))", "untyped code cannot use `two`"),
    ]);
}

#[test]
fn several_values_are_no_value() {
    let message = "`(Values Int Int)` is several values, and only one can be here";
    rejects(&[
        ("(define: (f) -> Any (let ((x (values 1 2))) x))", message),
        ("(define: (f) -> Any (list (values 1 2)))", message),
        ("(define: (f) -> Any (values (values 1 2) 3))", message),
        ("(define: (f) -> Any (if (values 1 2) 1 2))", message),
        ("(define: (f [b Bool]) -> Any (let ((x (if b (values 1 2) #nil))) x))", "expected `(Values Int Int)`, got `Nil`"),
        ("(define: (f) -> Any (values 1 2))", "expected `Any`, got `(Values Int Int)`"),
        ("(define: (f) -> Int (values 1 2))", "expected `Int`, got `(Values Int Int)`"),
        ("(define: (f) -> (Values Int Int) 1)", "expected `(Values Int Int)`, got `Int`"),
        ("(define: (f) -> (Values Int Int) (values 1 2 3))", "expected `(Values Int Int)`, got `(Values Int Int Int)`"),
        ("(define: (f) -> (Values) (void))", "expected `(Values)`, got `Void`"),
        ("(define: [x Int] (values 1 2))", "expected `Int`, got `(Values Int Int)`"),
        ("(define: (f [x (Values Int Int)]) -> Int 1)", message),
        ("(define: (f) -> (List (Values Int Int)) '())", message),
        ("(struct: P ([x (Values Int Int)]))", message),
        ("(define: (f) -> Int (let-values (((a b) (values 1 2 3))) a))", "expected 2 values, got 3"),
        ("(define: (f) -> Int (let-values (((a b) 1)) a))", "expected 2 values, got 1"),
        ("(define: (f) -> Int (let-values (((a) (values 1 2))) a))", message),
        ("(define: (f) -> Int (let-values (((a b) (values \"a\" 2))) a))", "expected `Int`, got `String`"),
        ("(define: (f [b Bool]) -> Int (let-values (((x y) (if b (values 1 2) (values \"a\" 2)))) x))", "expected `(Values Int Int)`, got `(Values String Int)`"),
        ("(define: (f [b Bool]) -> Int (let-values (((x y) (if b (values 1 2) 3))) x))", "expected `(Values Int Int)`, got `Int`"),
    ]);
}

/// Nobody knows how many values untyped code returns, so the rest of them is a list.
#[test]
fn the_rest_of_the_values_of_untyped_code() {
    accepts(&[
        "(define (v) (values 1 2)) (define: (f) -> Int (call-with-values v (lambda (a . rest) (if (int? a) (+ a (length rest)) 0))))",
        "(define (v) (values 1 2)) (define: (f) -> (List Any) (call-with-values v (lambda all all)))",
        "(define (v) (values 1 2)) (define: (f) -> (List Any) (call-with-values v list))",
        "(define (v) (values 1 2)) (define: (f) -> Int (- (call-with-values v (lambda (a b . c) (length c))) 1))",
    ]);
    rejects(&[
        ("(define (v) (values 1 2)) (define: (f) -> Int (call-with-values v (lambda (a . rest) (car rest))))", "expected `Int`, got `Any`"),
        ("(define (v) (values 1 2)) (define: (f) -> Int (call-with-values v (lambda ([a Int] . rest) a)))", "expected `(-> (Any #:rest Any) Int)`"),
        ("(define (v) (values 1 2)) (define: (f) -> String (call-with-values v string-append))", "got `string-append`"),
    ]);
}

/// A type variable can be several values if its procedure only passes them on.
#[test]
fn generic_procedures_pass_several_values_on() {
    accepts(&[
        "(define: (f) -> (Values Int String) (dynamic-wind void (lambda () (values 1 \"a\")) void))",
        "(define: (f) -> Int (let-values (((a b) (call-with-exception-handler (lambda (e) 1) (lambda () (values 1 2))))) (- a b)))",
        "(define: (call [a] [f (-> () a)]) -> a (f)) (define: (f) -> (Values Int Int) (call (lambda () (values 1 2))))",
        "(define: (later [a] [f (-> () a)]) -> (-> () a) (lambda () (f))) (define: (f) -> (Values Int Int) ((later (lambda () (values 1 2)))))",
        "(define: (two) -> (Values Int Int) (values 1 2)) (define: (call [a] [f (-> () a)]) -> a (f)) (define: (f) -> (Values Int Int) (call two))",
    ]);
    rejects(&[
        ("(define: (f [xs (List Int)]) -> Any (map (lambda (x) (values x x)) xs))", "(Values Int Int)`"),
        ("(define: (f [xs (List Int)]) -> Any (for-each (lambda (x) (values x x)) xs))", "(Values Int Int)`"),
        ("(define: (call [a] [f (-> () a)] [x a]) -> a (f)) (define: (f) -> (Values Int Int) (call (lambda () (values 1 2)) 1))", "got `(=> () (Values Int Int))`"),
        ("(define: (call [a] [f (-> () a)]) -> a (f)) (define: (f) -> Any (let ((x (call (lambda () (values 1 2))))) x))", "is several values"),
    ]);
}

/// `values` and `call-with-values` have the type that is needed where they are used.
#[test]
fn as_procedures() {
    accepts(&[
        "(define: (two) -> (Values Int String) (values 1 \"a\")) (define: (f) -> (Values Int String) (call-with-values two values))",
        "(define: (f [xs (List Int)]) -> (List Int) (map values xs))",
        "(define: [g (-> (Int String) (Values Number Any))] values)",
        "(define: (ap [g (-> ((-> () (Values Int Int)) (-> (Int Int) Int)) Int)]) -> Int (g (lambda () (values 1 2)) -)) (define: (f) -> Int (ap call-with-values))",
        "(define: [g Any] values) (define: [h Any] call-with-values)",
        "(define: [g (-> ((-> () Any) (-> (Any Any) Any)) Any)] call-with-values)",
        "(define: (f [g (-> (#:rest Int) (List Int))]) -> (List Int) (g 1 2)) (define: (h) -> (List Int) (f list))",
        "(define: [g (-> (#:rest String) String)] string-append)",
    ]);
    rejects(&[
        ("(define: [g (-> (Int String) (Values String Int))] values)", "expected `(Values String Int)`, got `(Values Int String)`"),
        ("(define: [g (-> (Int Int) Int)] values)", "expected `Int`, got `(Values Int Int)`"),
        ("(define: [g (-> (#:rest Int) Int)] string-append)", "got `string-append`"),
    ]);
}

#[test]
fn types_are_shown_and_written_back() {
    let confirmed = confirm("(define: (f [x Int]) -> (Values Int (List Int)) (values x '())) (define: (g) -> (Values) (values))").expect("a right program");
    assert_eq!(confirmed.types, [Some("(-> (Int) (Values Int (List Int)))".to_string()), Some("(-> () (Values))".to_string())]);
    assert!(confirmed.written.iter().all(Option::is_some) && confirmed.open == [false, true]);
}
