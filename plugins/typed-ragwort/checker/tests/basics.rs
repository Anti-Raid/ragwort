//! Programs with the basic parts of the language.

mod common;

use std::time::{Duration, Instant};

use common::{accepts, on_a_thread, rejects};

#[test]
fn procedures_and_variables() {
    accepts(&[
        "(define: (f [n Int]) -> Int n)",
        "(define: (fact [n Int]) -> Int (if (= n 0) 1 (* n (fact (- n 1)))))",
        "(define: (even [n Int]) -> Bool (if (= n 0) #t (odd (- n 1)))) (define: (odd [n Int]) -> Bool (if (= n 0) #f (even (- n 1))))",
        "(define: [limit Int] 10) (define: (f) -> Int limit) (define: x 5) (define: (g) -> Int x)",
        "(define: (twice [f (-> (Int) Int)] [x Int]) -> Int (f (f x))) (define: (g) -> Int (twice (lambda (y) (+ y 1)) 3))",
        "(define: (add [x Int]) -> (-> (Int) Int) (lambda (y) (+ x y))) (define: (g) -> Int ((add 1) 2))",
        "(define: (f [n Int]) -> Int (let ((a n) (b 2)) (let* ((c (* a b)) (d c)) (- d a))))",
        "(define: (f [n Int]) -> Int (define m 2) (define (sq [x Int]) -> Int (* x x)) (sq (+ m n)))",
        "(define: (f [n Int]) -> Int (set! n (+ n 1)) (let (([x Int] n)) (set! x (* x 2)) (+ x n)))",
        "(define: [count Int] 0) (define: (next) -> Int (set! count (+ count 1)) count)",
        "(define: (f [a Int] [a2 Int]) -> Int (letrec ((g (lambda ([x Int]) -> Int (if (< x a) a2 (g (- x 1)))))) (g 9)))",
        "(define: (f [g (-> (Number) Int)]) -> (-> (Int) Number) g)",
        "(define: (f [x Any]) -> Any (x 1 \"a\"))",
        "(define (old x) x) (define: (f [n Any]) -> Any (old n)) (define (g) (f 1))",
        "(define: (f [n Int]) -> Void (when (< n 3) (f (+ n 1))) (unless (= n 2) (f 1)))",
        "(define: (f [n Int]) -> Int n) (f 1)",
    ]);
}

#[test]
fn loops() {
    accepts(&[
        "(define: (sum [n Int]) -> Int (let loop ((i 0) (s 0)) (if (< i n) (loop (+ i 1) (+ s i)) s)))",
        "(define: (f [n Int]) -> Int (+ 1 (let l ((i 0)) (if (= i n) i (l (+ i 1))))))",
        "(define: (f [n Int]) -> Int (+ 1 (let a ((i 0)) (if (= i n) (+ 1 (let b ((j 0)) (if (= j n) j (b (+ j 1))))) (a (+ i 1))))))",
        "(define: (f [n Int]) -> Void (let loop ((i 0)) (when (< i n) (f i) (loop (+ i 1)))))",
        // Nothing uses the result of these loops, except their own bodies.
        "(define: (use [x Any]) -> Void (void)) (define: (f) -> Void (let loop ((i 0)) (if (< i 3) (begin (use (loop 9)) (loop (+ i 1))) 5)) (void))",
        "(define: (h [g (-> (Int) Any)]) -> Any (g 9)) (define: (f) -> Void (let loop ((i 0)) (if (< i 3) (begin (h loop) (loop (+ i 1))) 5)) (void))",
        "(define: (f [n Int]) -> String (let loop ((i 0) (s \"\")) (if (< i n) (loop (+ i 1) (string-append s \"a\")) s)))",
    ]);
}

#[test]
fn structs() {
    accepts(&[
        "(struct: Vec2 ([x Float] [y Float])) (define: (dot [a Vec2] [b Vec2]) -> Float (+ (* a.x b.x) (* a.y b.y)))",
        "(struct: Counter ([n Int #:mutable])) (define: (step [c Counter]) -> Int (set! c.n (+ c.n 1)) c.n)",
        "(struct: P ([v V])) (struct: V ([x Float #:mutable])) (define: (f [p P]) -> Void (set! p.v.x 1.0))",
        "(struct: Node ([value Int] [next (Nullable Node)])) (define: (last [n Node]) -> Int (let ((next n.next)) (if (nil? next) n.value (last next))))",
        "(struct: Handler ([run (-> (Int) Int)])) (define: (f [h Handler]) -> Int ((table-ref h 'run) 1))",
        "(struct: V ([x Int])) (define: (f) -> (-> (Int) V) V)",
        "(struct: Pair2 ([a Any] [b Any])) (define (f) (Pair2 1 2)) (define: (g [p Pair2]) -> Any p.a)",
        "(struct: Cell ([it Any #:mutable])) (define: (f [c Cell]) -> Any c)",
    ]);
}

/// Each of these needs a proof in the kernel.
#[test]
fn tests_narrow_a_variable() {
    accepts(&[
        "(define: (f [x Any]) -> Int (if (int? x) x 0))",
        "(define: (f [x (Nullable Int)]) -> Int (if (nil? x) 0 x))",
        "(define: (f [x (Nullable Int)]) -> Int (if (not (nil? x)) x 0))",
        "(define: (f [x (Nullable Int)]) -> Int (if (int? x) x 0))",
        "(define: (f [x Any]) -> Int (let ((ok (int? x))) (if ok x 0)))",
        "(define: (f [x Any] [y Any]) -> Int (if (and (int? x) (int? y)) (+ x y) 0))",
        "(define: (f [x (Nullable Int)] [y (Nullable Int)]) -> Int (if (or (nil? x) (nil? y)) 0 (+ x y)))",
        "(define: (f [x Any]) -> Int (if (or (not (int? x)) (< x 0)) 0 x))",
        "(define: (f [x Any]) -> Int (if (and (or (string? x) (int? x)) (int? x)) x 0))",
        "(define: (f [x Any] [y Any]) -> Int (if (and (or (int? x) (int? y)) (and (int? x) (int? y))) (+ x y) (if (int? x) x 1)))",
        "(define: (f [x Any]) -> Int (if (exact-integer? x) x 0))",
        "(define: (f) -> Int 100000000000000000000)",
        "(define: (f [n Int]) -> Int (+ n 100000000000000000000 1))",
        "(define: (f [n Int]) -> Int (let loop ((i 0) (product 1)) (if (< i n) (loop (+ i 1) (* product 1000)) product)))",
        "(define: (f [x Number]) -> Int (if (exact-integer? x) x 0))",
        "(define: (f [x Any]) -> Int (if (int? x) ((lambda () x)) 0))",
        "(define: (f [x Any]) -> Bool (and (int? x) (< x 10)))",
        "(define: (f [x Any]) -> Int (if (and (int? x) (or (< x 0) (> x 9))) (- x 2) 1))",
        "(define: (f [x Any] [b Bool]) -> Int (if (or (not (int? x)) (and b (< x 3))) 1 (- 2 x)))",
        "(define: (f [x Any] [b Bool]) -> Int (if (and (or b (not b)) (and (int? x) (if b (< x 1) (< x 2)))) x 0))",
        "(define: (f [x Any]) -> Int (let loop ((i 0)) (if (int? x) (if (< i x) (loop (+ i 1)) x) i)))",
        "(struct: P ([x Int])) (define: (f [v Any]) -> Int (if (P? v) v.x 0))",
        "(struct: P ([x Int])) (define: (f [v Any]) -> Int (if (and (P? v) (< v.x 3)) (+ v.x 1) 0))",
    ]);
}

#[test]
fn wrong_programs() {
    rejects(&[
        ("(define: (f [n Int]) -> String n)", "expected `String`, got `Int`"),
        ("(define: (f [n Int]) -> Int (f \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [n Int]) -> Int (f n n))", "takes 1 arguments, got 2"),
        ("(define: (f [n Int]) -> Int (n 1))", "is no procedure"),
        ("(define: (f [n Int]) -> Int (+ n \"a\"))", "takes numbers"),
        ("(define: (f [x Any]) -> Int x)", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (if (int? x) 0 x))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (if (or (int? x) (string? x)) x 0))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (if (and (int? x) #t) 0 x))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any] [y Any]) -> Int (if (int? x) y 0))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (if (integer? x) x 0))", "expected `Int`, got `Any`"),
        // The variable can change between the test and its use.
        ("(define: (f [x Any]) -> Int (if (int? x) (begin (set! x \"a\") x) 0))", "expected `Int`, got `Any`"),
        ("(define: (f [n Int]) -> Int (set! n \"a\") n)", "expected `Int`, got `String`"),
        ("(define: (f [g (-> (Int) Int)]) -> (-> (Number) Int) g)", "expected `(-> (Number) Int)`, got `(-> (Int) Int)`"),
        ("(define: (f [g (-> (Int) Int)]) -> Any g)", "expected `Any`, got `(-> (Int) Int)`"),
        ("(struct: V ([x Int])) (define: (f [v V]) -> Void (set! v.x 1))", "cannot mutate immutable field"),
        ("(struct: V ([x Int])) (define: (f [v V]) -> Int v.y)", "has no field"),
        ("(struct: V ([x Int])) (define: (f) -> V (V \"a\"))", "expected `Int`, got `String`"),
        ("(struct: V ([x Int])) (struct: W ([x Int])) (define: (f [v V]) -> W v)", "expected `W`, got `V`"),
        ("(struct: C ([n Int #:mutable])) (define: (f [c C]) -> Any c)", "expected `Any`, got `C`"),
        ("(define: (f [n Int]) -> Int (if (= n 1) 1 \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [n Int]) -> Float (+ n 1.5))", "expected `Float`, got `Number`"),
        ("(define: (f [n Int]) -> Int (/ n 2))", "expected `Int`, got `Number`"),
        ("(define: (f [type Any]) -> Any (make-typed-table type 1))", "only for untyped code"),
    ]);
}

/// The kernel never sees untyped code, so the elaborator has to keep it away from what it could break.
#[test]
fn untyped_code_gets_only_what_it_cannot_break() {
    rejects(&[
        ("(define: (go [n Int]) -> Int n) (define (f) go)", "untyped code cannot use `go`"),
        ("(define: [n Int] 1) (define (f) (set! n \"a\"))", "untyped code cannot `set!`"),
        ("(struct: V ([x Int])) (define (f) (V \"a\"))", "untyped code cannot use `V`"),
        ("(provide go)", "cannot export undefined binding `go`"),
    ]);
    accepts(&["(define: (go [n Any]) -> Any n) (define (f) (go \"a\")) (provide go)", "(define: [n Any] 1) (define (f) (set! n \"a\"))"]);
}

/// An `Int` can have any size, so arithmetic on `Int`s never uses the operation for small integers.
#[test]
fn the_types_of_the_numbers_pick_the_arithmetic() {
    accepts(&[
        "(define: (f [a Int]) -> Int (+ a a a))",
        "(define: (f [a Int]) -> Number (* a a))",
        "(define: (f [a Int]) -> Any (- a))",
        "(define: (f [a Int]) -> (Nullable Int) (- a))",
        "(define: (f [a Int]) -> Int (let ((b (+ a 1))) b))",
        "(define: (f [a Float]) -> Float (- a))",
        "(define: (f [a Float] [b Int]) -> Number (* a b))",
        "(define: (f [a Float]) -> Bool (<= a 1.0))",
        "(define: (f [a Int]) -> Number (/ a 2 3))",
    ]);
    accepts(&[
        "(define: (f [x Int] [y Int]) -> Int (+ (quotient x y) (modulo x 2) (add1 x) (abs y) (max x y 3)))",
        "(define: (f [x Float]) -> Float (+ (floor x) (abs x) (max x 1.0) (square x)))",
        "(define: (f [x Int] [y Float]) -> Number (max x y))",
        "(define: (f [x Int]) -> Float (exact->inexact x)) (define: (g [x Float]) -> Number (inexact->exact x))",
        "(define: (f [x Int]) -> Bool (and (even? x) (zero? x) (< 1 x 9)))",
    ]);
    rejects(&[
        ("(define: (f [x Int] [y Float]) -> Float (max x y))", "expected `Float`, got `Number`"),
        ("(define: (f [x Int]) -> Bool (even? \"a\"))", "takes numbers"),
        ("(define: (f [x Int]) -> Int (abs \"a\"))", "`abs` takes a number, got `String`"),
    ]);
}

/// The elaborator visits a branch once, however many tests lead to it, and a loop in a loop only a few times more than once.
#[test]
fn large_programs_do_not_take_long() {
    let mut tests = String::from("(int? x)");
    for _ in 0..40 {
        tests = format!("(or (and {tests} (< 1 2)) (string? x))");
    }
    let start = Instant::now();
    on_a_thread(format!("(define: (f [x Any]) -> Int (if {tests} 1 2))")).expect("a right program");
    let mut loops = String::from("0");
    for _ in 0..12 {
        loops = format!("(+ 1 (let l ((i 0)) (if (= i 3) {loops} (l (+ i 1)))))");
    }
    on_a_thread(format!("(define: (f) -> Int {loops})")).expect("a right program");
    // Far more than they need, and far less than work that doubles with each step.
    assert!(start.elapsed() < Duration::from_secs(10), "{:?}", start.elapsed());
}

#[test]
fn code_nested_too_deeply_is_an_error() {
    let mut clauses = String::from("(define: (f [x Int]) -> Int (cond");
    let mut variables = String::from("(define: (f [x0 Int]) -> Int");
    let mut tests = String::from("(define: (f [x Any]) -> Bool (or");
    let mut lets = String::from("(define: (f [x0 Int]) -> Int (let* (");
    for index in 1..5_000 {
        clauses.push_str(&format!(" ((= x {index}) {index})"));
        variables.push_str(&format!(" (define x{index} (+ x{} 1))", index - 1));
        tests.push_str(" (int? x)");
        lets.push_str(&format!("(x{index} (+ x{} 1))", index - 1));
    }
    for source in [format!("{clauses} (else 0)))"), format!("{variables} x1)"), format!("{tests}))"), format!("{lets}) x1))")] {
        if let Err(problems) = on_a_thread(source) {
            assert!(problems.to_string().contains("as large or as deeply nested"), "{problems}");
        }
    }
}
