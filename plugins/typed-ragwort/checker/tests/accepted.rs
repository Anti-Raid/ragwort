//! Correct programs that the checker has to accept. Many were rejected once.

mod common;

use common::{accepts, confirm, rejects};

#[test]
fn lists() {
    accepts(&[
        "(define: (f [xs (List Int)]) -> Int (car xs))",
        "(define: (sum [xs (List Int)]) -> Int (if (null? xs) 0 (+ (car xs) (sum (cdr xs)))))",
        "(define: (sum [xs (List Int)]) -> Int (if (pair? xs) (+ (car xs) (sum (cdr xs))) 0))",
        "(define: (second [xs (List Int)]) -> Int (cadr xs))",
        "(define: (f) -> (List Int) (list 1 2 3))",
        "(define: (f) -> (List Number) (list 1 2.5))",
        "(define: (f) -> (Pair Int String) (cons 1 \"a\"))",
        "(define: (f) -> (Pair Int (Pair String Null)) (cons 1 (cons \"a\" '())))",
        "(define: (f [xs (List Int)]) -> (List Int) (cons 1 (append xs '(2 3) xs)))",
        "(define: (f [xs (List (Pair Int String))]) -> Int (foldl (lambda (p n) (+ (car p) n)) 0 xs))",
        "(define: (f [xs (List Int)]) -> Float (foldl (lambda (x acc) (+ acc (inexact x))) 0.0 xs))",
        "(define: (f [xs (List Int)]) -> (List Int) (foldl (lambda (x acc) (cons x acc)) '() xs))",
        "(define: (f [xs (List Int)]) -> (List String) (map number->string xs))",
        "(define: (f [xs (List Int)] [ys (List String)]) -> (List (Pair Int String)) (map cons xs ys))",
        "(define: (f [xs (List (List Int))]) -> (List Int) (map car xs))",
    ]);
}

#[test]
fn procedures_as_values() {
    accepts(&[
        "(define: (f [xs (List Int)]) -> Int (foldl + 0 xs))",
        "(define: (f [xs (List Float)]) -> Float (foldl max 0.0 xs))",
        "(define: (f) -> (-> (Int Int) Int) +)",
        "(define: (last [a] [x a] [n Int]) -> a (if (= n 0) x (last x (- n 1))))",
        "(define: (twice [a] [f (-> (a) a)] [x a]) -> a (f (f x))) (define: (g) -> Int (twice add1 1))",
        "(define: (id [a] [x a]) -> a x) (define: (f [xs (List Int)]) -> (List Int) (map id xs))",
        "(define: (f [g (case-> ((Int) -> Int) ((Int Int) -> String))]) -> String (g (g 1) 2))",
        "(define: [g (case-> ((Int) -> Int) ((Int Int) -> Int))] (case-lambda ((x) x) ((x y) (+ x y))))",
        "(define: (f [g (-> (Int #:opt String #:rest Int) Int)]) -> Int (+ (g 1) (g 1 \"a\") (g 1 \"a\" 2 3)))",
        "(define: (f [x Int] [y Int 2] . [rest Int]) -> Int (foldl + (+ x y) rest)) (define: (g) -> Int (+ (f 1) (f 1 2) (f 1 2 3 4)))",
    ]);
}

/// These are right, and the message says that only the checker cannot do them yet.
#[test]
fn what_is_missing() {
    rejects(&[
        ("(define: (f [xs (List Any)]) -> Int (let ((x (assq 'a (list (cons 'a 1))))) (if (pair? x) (assert-type Int (cdr x)) 0)))", "not supported yet"),
        ("(define: (id [a] [x a]) -> a x) (define: [int-id (-> (Int) Int)] (inst id Int))", "not supported yet"),
        ("(define: (f [xs (List Any)]) -> Any (apply + 1 xs))", "not supported yet"),
        ("(define: (f [xs (List String)]) -> String (apply string-append \"a\" xs))", "not supported yet"),
        ("(define: (f [x Any]) -> Int (let-values (((a) 1) ((b c) (values 2 \"s\"))) (+ a b (string-length c))))", "not supported yet"),
    ]);
}

#[test]
fn typed_definitions_at_the_top_level() {
    accepts(&[
        "(define: (fast [n Int]) -> Int (+ n 1)) (display (fast 3))",
        "(struct: Vec2 ([x Float] [y Float])) (define (inspect v) (table-ref v 'x)) (inspect (Vec2 3.0 4.0))",
        "(define: (fast [n Int]) -> Int (+ n 1)) (let loop ((i 0)) (when (< i 3) (display (fast i)) (loop (+ i 1))))",
    ]);
}

#[test]
fn forms_of_the_language() {
    accepts(&[
        "(struct: V ([x Float])) (define: (f [v V]) -> Float v.x)",
        "(struct: P ([v V])) (struct: V ([x Float #:mutable])) (define: (f [p P]) -> Void (set! p.v.x 1.0))",
        "(define: (f [n Int]) -> Int (define m 2) (* n m))",
        "(define: (f [n Int]) -> Int (define (sq [x Int]) (* x x)) (display n) (define: (cube [x Int]) -> Int (* x (sq x))) (cube n))",
        "(define: (f [n Int]) -> Int (define (down [x Int]) -> Int (if (= x 0) 0 (up (- x 1)))) (define (up [x Int]) -> Int (down x)) (down n))",
        "(define: (f [n Int]) -> Void (unless (= n 0) (display n)))",
        "(define: (f [n Int]) -> Int (case n ((1 2 3) 1) ((4) 2) (else 3)))",
        "(define: (f [x (Nullable Int)]) -> Int (cond ((nil? x) 0) ((= x 1) 1) (else x)))",
        "(define: (f [n Int]) -> (List Int) `(1 ,n ,@(list n n)))",
        "(define: (f [n Int]) -> String #~\"n = {n}\")",
        "(define: (f) -> (Table Symbol Int) {'a 1 'b 2})",
        "(define: (f [s String]) -> String (string-append s \"a\" \"b\"))",
        "(define: (f [x Any]) -> Any (guard (e ((string? e) (string-length e))) (raise \"s\")))",
        "(define: (f [s String]) -> String (substring s 1 (- (string-length s) 1)))",
        "(define: (f [n Int]) -> Int (let ((x n)) (set! x \"s\") (if (int? x) 1 2)))",
        "(define: (f [n Int]) -> Int (let (([x Int] n)) (set! x (+ x 1)) x))",
        "(define: (f [xs (Vector Int)]) -> Int (+ (vector-ref xs 0) (vector-length xs)))",
    ]);
}

#[test]
fn untyped_code_can_use_any_form() {
    accepts(&[
        "(define: (go [n Int]) -> Int n) (define (f) (define (go x) x) (go 1))",
        "(define: (go [n Int]) -> Int n) (define (f) (let* ((go car) (x (go '(1)))) x))",
        "(define: (go [n Int]) -> Int n) (define (f) (letrec ((go (lambda (x) (go x)))) (go 1)))",
        "(define: (go [n Int]) -> Int n) (define (f) '(go 1))",
        "(define (f x) `(a ,x))",
        "(define (f . xs) xs)",
        "(define (f x) (cond ((assq 'a x) => cdr) (else 1)))",
        "(define (f x) (cond (x) (else 1)))",
        "(define (f) {'a 1})",
        "(struct point (x y))",
        "(define (f x) (match x ((list a b) a) (_ 0)))",
        "(define (f) (let-values (((a) 1) ((b) 2)) b))",
        "(require scheme/list) (provide f) (define (f) 1)",
        "(define (f) 1) (define (g) (set! f 2))",
        "(provide m n f) (define-syntax-rule (m x) x) (define-syntax n (syntax-rules () ((_ x) x))) (define (f) 1)",
    ]);
}

#[test]
fn narrowing() {
    accepts(&[
        "(define: (f [x Any]) -> Int (if (and (pair? x) (int? 1)) 1 0))",
        "(define: (f [x Any]) -> Int (if (or (not (int? x)) (< x 0)) 0 x))",
        "(define: (f [x Any] [y Any]) -> Int (if (and (int? x) (int? y)) (+ x y) 0))",
        "(define: (f [x Any]) -> Int (let ((ok (int? x))) (if ok x 0)))",
        "(define: (f [x Any]) -> Int (if (int? x) ((lambda () x)) 0))",
        "(define: (f [x Any]) -> Int (cond ((not (int? x)) 0) (else x)))",
        "(define: (f [x (Nullable (List Int))]) -> Int (if (pair? x) (car x) 0))",
        "(define: (f [x Any]) -> Bool (if (procedure? x) (begin (x 1) #t) #f))",
        "(enum: E (A [x Int]) B) (define: (f [e E]) -> Int (if (E:B? e) 0 (table-ref e 'x)))",
        "(enum: E (A [x Int]) B) (define: (f [e E]) -> Int (match e ((E:A _) e.x) (E:B 0)))",
        "(struct: P ([x Int])) (define: (f [v Any]) -> Int (if (P? v) v.x 0))",
        "(struct: P ([x Int])) (define: (f [v Any]) -> Int (match v ((P x) x) (_ 0)))",
        "(define: (f [t (Table Symbol Int)]) -> Int (let ((v (table-ref t 'a))) (if (nil? v) 0 v)))",
        "(define: (f [t (Table Symbol Int)]) -> Int (table-ref t 'a 0))",
    ]);
}

#[test]
fn expected_types_reach_the_arguments() {
    accepts(&[
        "(enum: Color #:symbols red green) (define: (f) -> (List Color) (cons 'red (list 'green)))",
        "(enum: Color #:symbols red green) (define: (f [xs (List Int)]) -> (List Color) (map (lambda (x) 'red) xs))",
        "(define: (f) -> (Box Number) (box 1))",
        "(define: (f [b (Box Number)]) -> Void (set-box! b 1))",
        "(define: (f) -> (Box (List Int)) (box '()))",
        "(define: (f) -> (Table Symbol (List Int)) (let (([t (Table Symbol (List Int))] (make-table))) (table-set! t 'a '()) t))",
        "(define: (f) -> (Nullable (-> (Int) Int)) (lambda (x) x))",
    ]);
}

/// Each of these is close to a program that must be refused.
#[test]
fn close_to_wrong() {
    accepts(&[
        "(define: (f [g (-> (Int #:opt Int) Int)]) -> Int ((the (-> (Int) Int) g) 1))",
        "(define: (f [g (-> (#:rest Number) Int)]) -> Int ((the (-> (Int Float) Int) g) 1 1.5))",
        "(define: (f) -> Int (call/cc (lambda (k) (k 1) 2)))",
        "(define: (f) -> Int (call/ec (lambda ([k (-> (Int) Never)]) (k 1))))",
        "(enum: E (A [x Int]) (B [s String])) (define: (f [e E]) -> Int (if (E:A? e) e.x (string-length e.s)))",
        "(enum: Color #:symbols red green) (define: (f [s Symbol]) -> Color (if (Color? s) s 'red))",
        "(enum: Color #:symbols red green) (define: (f [c Color]) -> Symbol c)",
        "(define: (f [x Any]) -> (List Any) (if (list? x) x '()))",
        "(define: (f [x (Nullable Int)] [y (Nullable Int)]) -> Int (if (or (nil? x) (nil? y)) 0 (+ x y)))",
        "(define: (put [a] [v (Vector a)] [x a]) -> Void (vector-set! v 0 x)) (define: (f [v (Vector Number)]) -> Void (put v 1))",
        "(define: (compose [a b c] [f (-> (b) c)] [g (-> (a) b)]) -> (-> (a) c) (lambda (x) (f (g x)))) (define: (h) -> (-> (Int) String) (compose number->string add1))",
        "(define: [x Int] 5) (define (show) (display x))",
        "(define: (f [xs (List Int)]) -> Int (for-each (lambda (x) (display x)) xs) 1)",
        "(define: (f [n Int]) -> Int (define (g [x Int]) x) (g n))",
        "(struct: N ([next (Nullable N)] [v Int])) (define: (f [n N]) -> Any n)",
        "(struct: P ([x Any])) (define (f) (P 1))",
        "(define: (f [a] [x (Nullable a)] [d a]) -> a (if (nil? x) d x))",
        "(define: (f [x Int]) -> Int (rg/guard (e 0) (raise 'a)))",
        "(define: (f [xs (List Int)]) -> (List Int) (let l (([acc (List Int)] '()) (ys xs)) (if (null? ys) acc (l (cons (car ys) acc) (cdr ys)))))",
        "(define: (f [n Int]) -> Void (let l ((i 0)) (if (< i n) (begin (display i) (l (+ i 1))) (void))))",
        "(define: (f [n Int]) -> Int (define x (let l ((i 0)) (if (< i n) (l (+ i 1)) i))) x)",
        "(define: (f [xs (List Int)]) -> (List Int) (filter (lambda (x) (< x 3)) xs))",
        "(define: (f [xs (List Int)]) -> (List Any) (map (lambda (x) (if (< x 3) x \"a\")) xs))",
    ]);
}

#[test]
fn loops() {
    accepts(&[
        "(define: (f [n Int]) -> Int (+ 1 (let l ((i 0)) (if (= i n) i (l (+ i 1))))))",
        "(define: (f [xs (List Int)]) -> Int (+ 1 (let l ((ys xs)) (if (null? ys) 0 (+ (car ys) (l (cdr ys)))))))",
        "(define: (f [n Int]) -> Int (+ 1 (let a ((i 0)) (let b ((j 0)) (cond ((= i n) j) ((= j n) (a (+ i 1))) (else (b (+ j 1))))))))",
        "(define: (f [n Int]) -> Void (let l ((i 0)) (when (< i n) (vector 1) (l (+ i 1)))))",
    ]);
}

#[test]
fn a_type_that_is_not_written_is_found() {
    // `=>` is the type of a procedure that always ends. A plain `define` is an `Any`.
    let checked = confirm("(define: (f [x Int]) (* x x)) (define: g (f 2)) (define (h x . xs) x) (define: (id [a] [x a]) x)").expect("no type errors");
    let types: Vec<Option<&str>> = checked.types.iter().map(Option::as_deref).collect();
    assert_eq!(types, [Some("(=> (Int) Int)"), Some("Int"), Some("Any"), Some("(forall (t0) (=> (t0) t0))")]);
}

#[test]
fn all_problems_are_reported_once_and_in_order() {
    let problems = confirm("(define: (f) -> Int \"a\") (define: (g [x Wrong]) -> Int 1)").expect_err("two errors");
    assert_eq!(problems.0.len(), 1, "{problems}");
    let problems = confirm("(define: (f) -> Int \"a\") (define: (g) -> Int (+ 1 (let l ((i 0)) (if (= i 3) (string-length 5) (l (+ i 1))))))").expect_err("two errors");
    assert_eq!(problems.0.len(), 2, "{problems}");
    assert!(problems.0[0].span.start < problems.0[1].span.start);
}
