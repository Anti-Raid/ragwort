//! Lists and pairs.

mod common;

use common::{accepts, on_a_thread, rejects};

#[test]
fn lists_are_made_and_taken_apart() {
    accepts(&[
        "(define: (total [xs (List Int)]) -> Int (if (null? xs) 0 (+ (car xs) (total (cdr xs)))))",
        "(define: (down [n Int]) -> (List Int) (if (= n 0) '() (cons n (down (- n 1)))))",
        "(define: (f [n Int]) -> (List Int) (let loop ((i 0) ([acc (List Int)] '())) (if (= i n) acc (loop (+ i 1) (cons i acc)))))",
        "(define: (f) -> (List (List Int)) '((1 2) () (3)))",
        "(define: (f) -> Any '(a (b . 2) \"c\" ()))",
        "(define: (f) -> (Pair Int String) '(1 . \"a\"))",
        "(define: (f [xs (List Int)]) -> Int (let ((ys (cons 1 (cons 2 xs)))) (+ (cadr ys) (caddr ys))))",
        "(define: (f [p (Pair Int (Pair String Null))]) -> String (cadr p))",
        "(define: (f [fs (List (-> (Int) Int))]) -> Int ((car fs) 1))",
        "(define: (f) -> (List Int)? '(1)) (define: (g) -> (List Int)? #nil)".replace("(List Int)?", "(Nullable (List Int))").as_str(),
        "(struct: Tree ([value Int] [children (List Tree)])) (define: (leaf [n Int]) -> Tree (Tree n '())) (define: (f) -> Tree (Tree 1 (list (leaf 2) (leaf 3))))",
    ]);
}

/// A list of `Int`s is a list of `Number`s. `()` and a pair that ends in a list are lists, which takes a step in the kernel.
#[test]
fn lists_get_wider() {
    accepts(&[
        "(define: (f [xs (List Int)]) -> (List Number) xs)",
        "(define: (f [xs (List Int)]) -> Any xs)",
        "(define: (f [p (Pair Int (Pair Int Null))]) -> (List Number) p)",
        "(define: (f [p (Pair Int (List Int))]) -> (Nullable (List Any)) p)",
        "(define: (f [p (Pair Int (Pair Int Null))]) -> (Pair Number (List Any)) p)",
        "(define: (f [g (-> ((List Number)) (List Int))]) -> (-> ((List Int)) (List Any)) g)",
        "(define: (f [b Bool] [xs (List Int)]) -> (List Any) (let ((ys (if b xs '(\"a\")))) ys))",
        "(define: (f [b Bool]) -> Any (let ((x (if b 1 \"a\"))) x))",
    ]);
    rejects(&[
        ("(define: (f [xs (List Number)]) -> (List Int) xs)", "expected `(List Int)`, got `(List Number)`"),
        ("(define: (f [xs (List (-> (Int) Int))]) -> Any xs)", "expected `Any`, got `(List (-> (Int) Int))`"),
        ("(define: (f [p (Pair Int Int)]) -> (List Int) p)", "expected `(List Int)`, got `(Pair Int Int)`"),
        ("(define: (f [xs (List Int)]) -> (Pair Int (List Int)) xs)", "got `(List Int)`"),
        ("(define: (f [xs (List Int)]) -> String (car xs))", "expected `String`, got `Int`"),
        ("(define: (f [xs (List Int)]) -> (List Int) (cons \"a\" xs))", "expected `(List Int)`, got `(List Any)`"),
        ("(define: (f) -> (List Int) '(1 \"a\"))", "expected `(List Int)`, got `(List Any)`"),
        ("(define: (f [x Int]) -> Int (car x))", "`car` takes a pair or a list, got `Int`"),
        ("(define: (f [x Any]) -> Any (car x))", "`car` takes a pair or a list, got `Any`"),
        ("(define: (f [xs (List)]) -> Int 1)", "`List` takes 1 types, got 0"),
    ]);
}

/// The branches know whether the list is empty, and the kernel gets the proof.
#[test]
fn tests_tell_whether_a_list_is_empty() {
    accepts(&[
        "(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (if (null? xs) (cons 1 '()) xs))",
        "(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (if (pair? xs) xs (cons 1 '())))",
        "(define: (f [xs (List Int)]) -> Null (if (null? xs) xs '()))",
        "(define: (f [xs (List Int)]) -> (List String) (if (pair? xs) '(\"a\") xs))",
        "(define: (f [xs (List Int)] [ys (List Int)]) -> (Pair Int (List Int)) (if (or (null? xs) (null? ys)) '(0) (cons (car xs) ys)))",
        "(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (if (not (null? xs)) xs '(1)))",
        "(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (let ((empty (null? xs))) (if empty '(1) xs)))",
        "(define: (f [xs (Nullable (List Int))]) -> (Pair Int (List Int)) (if (or (nil? xs) (null? xs)) '(1) xs))",
        "(define: (f [v Any]) -> Any (if (pair? v) (car v) 0))",
        "(define: (f [v Any]) -> Int (if (list? v) (length v) 0))",
        "(define: (f [v Any]) -> Null (if (null? v) v '()))",
    ]);
    rejects(&[
        ("(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (if (null? xs) xs (cons 1 '())))", "got `Null`"),
        ("(define: (f [xs (List Int)]) -> Null (if (null? xs) '() xs))", "expected `Null`, got `(Pair Int (List Int))`"),
        // The variable can change between the test and its use.
        ("(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (if (null? xs) '(1) (begin (set! xs '()) xs)))", "got `(List Int)`"),
        ("(define: (f [xs (List Int)] [ys (List Int)]) -> (Pair Int (List Int)) (if (null? xs) '(1) ys))", "got `(List Int)`"),
        ("(define: (f [v Any]) -> (List Int) (if (list? v) v '()))", "expected `(List Int)`, got `(List Any)`"),
    ]);
}

#[test]
fn library_procedures_on_lists() {
    accepts(&[
        "(define: (f [xs (List Int)]) -> (List String) (map (lambda (x) (number->string x)) xs))",
        "(define: (f [xs (List Int)] [ys (List String)]) -> (List Int) (map (lambda (x y) (+ x (string-length y))) xs ys))",
        "(define: (f [xs (List Int)]) -> (List Int) (reverse (append xs '(1) (filter (lambda (x) (< x 3)) xs))))",
        "(define: (f [xs (List Int)]) -> Int (+ (length xs) (list-ref xs 2) (foldl (lambda (x [sum Int]) (+ x sum)) 0 xs)))",
        "(define: (f [xs (List Int)]) -> Void (for-each (lambda (x) (f '())) xs))",
        "(define: (f [xs (List Char)]) -> (List String) (string-split (list->string xs)))",
        "(define: (f [xs (List Int)]) -> Any (or (memv 1 xs) (any (lambda (x) (< x 3)) xs)))",
        "(struct: P ([x Int #:mutable])) (define: (f [ps (List P)]) -> (List Int) (map (lambda (p) p.x) ps))",
        "(define: (f [k Int]) -> Int (call/cc (lambda (exit) (+ 1 (exit k)))))",
        // Procedures of the library as values
        "(define: (f [xs (List Int)]) -> Int (foldl + 0 xs))",
        "(define: (f [xs (List Int)]) -> (List Int) (map add1 xs))",
        "(define: (f [xs (List (List Int))]) -> (List Int) (map car xs))",
        "(define: (f [xs (List Int)]) -> (List Int) (foldr cons '() xs))",
        "(define: (f) -> (-> (Int Int) Int) max)",
        "(define: (f [xs (List (List Int))]) -> (List Int) (map length xs))",
    ]);
    rejects(&[
        ("(define: (f [xs (List Int)]) -> (List String) (map (lambda (x) (+ x 1)) xs))", "expected `(List String)`, got `(List Int)`"),
        ("(define: (f [xs (List String)]) -> Int (foldl + 0 xs))", "expected `(-> (String Int) Int)`, got `+`"),
        ("(define: (f [xs (List Int)]) -> Int (length xs xs))", "takes 1 arguments, got 2"),
        ("(define: (f [xs (List Int)]) -> (List Int) (map string-length xs))", "expected `(List String)`, got `(List Int)`"),
        ("(define: (f [x Int]) -> Int (length x))", "`Int`"),
    ]);
}

#[test]
fn long_lists() {
    // The kernel has a limit on nesting, so a long list is made of parts.
    for count in [100, 300, 20_000] {
        let numbers = "1 ".repeat(count);
        on_a_thread(format!("(define: (f) -> (List Int) '({numbers})) (define: (g) -> Any '({numbers}))")).expect("a right program");
    }
}
