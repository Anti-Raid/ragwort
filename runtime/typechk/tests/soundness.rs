//! Programs that would break a type at run time. Each one was accepted at some time, or is close to one that was.

mod common;

use common::{accepts, rejects};

#[test]
fn an_absent_key_gives_nil() {
    rejects(&[("(define: (f [t (Table Symbol Int)]) -> Int (table-ref t 'missing))", "expected `Int`, got `Int?`")]);
}

#[test]
fn integers_can_be_floats_and_exact_numbers_can_be_ratios() {
    rejects(&[
        ("(define: (f [x Any]) -> Int (if (integer? x) x 0))", "expected `Int`, got `Number`"),
        ("(define: (f [x Any]) -> Int (if (exact-integer? x) x 0))", "expected `Int`, got `BigInt`"),
        ("(define: (f) -> Int (exact 0.5))", "expected `Int`, got `Number`"),
        ("(define: (f [x Number]) -> Float (inexact x))", "expected `Float`, got `Number`"),
        ("(define: (f [a Int] [b Int]) -> Int (/ a b))", "expected `Int`, got `Number`"),
        ("(define: (f [x Float]) -> Float (sqrt x))", "expected `Float`, got `Number`"),
        ("(define: (f [x Float]) -> Float (* 0 x))", "expected `Float`, got `Number`"),
        // Arithmetic on large integers can give a small one, so a test for a small one says something.
        ("(define: (f [x BigInt]) -> Int (if (int? x) (string-length x) 0))", "expected `String`, got `Int`"),
        // The sum of no numbers is an exact 0.
        ("(define: (f [xs (List Float)]) -> Float (apply + xs))", "expected `Float`, got `Any`"),
    ]);
}

#[test]
fn only_the_real_predicate_narrows() {
    rejects(&[
        ("(define (int? x) #t) (define: (f [x Any]) -> Int (if (int? x) x 0))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (let ((int? (lambda (y) #t))) (if (int? x) x 0)))", "expected `Int`, got `Any`"),
        ("(define: (f [int? (-> (Any) Bool)] [x Any]) -> Int (if (int? x) x 0))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (define (int? y) #t) (if (int? x) x 0))", "expected `Int`, got `Any`"),
        (
            "(struct: P ([x Int])) (define (mess) (set! P? (lambda (y) #t))) (define: (f [v Any]) -> Int (if (P? v) (table-ref v 'x) 0))",
            "cannot `set!` typed binding `P?`",
        ),
    ]);
}

#[test]
fn what_other_code_can_set_is_never_narrowed() {
    rejects(&[
        (
            "(define x 1) (define (mess) (set! x \"s\")) (define: (f) -> Int (if (int? x) (begin (mess) x) 0))",
            "expected `Int`, got `Any`",
        ),
        (
            "(define: (f) -> Int (rg/guard (e (let ((mess (lambda () (set! e \"s\")))) (if (int? e) (begin (mess) e) 0))) 1))",
            "expected `Int`, got `Any`",
        ),
        (
            "(define: (f [e Any]) -> Int (let ((mess (lambda () (set! e \"s\")))) (if (int? e) (begin (mess) e) 0)))",
            "expected `Int`, got `Any`",
        ),
        (
            "(define: (f [e Any]) -> Int (let ((ok (int? e))) (set! e \"s\") (if ok e 0)))",
            "expected `Int`, got `Any`",
        ),
    ]);
}

#[test]
fn a_test_does_not_rule_out_a_type_with_values_that_pass() {
    rejects(&[
        ("(define: (f [xs (List Int)]) -> Int (if (pair? xs) (string-length xs) 0))", "expected `String`, got `(Pair Int (List Int))`"),
        ("(struct: V ([x Float])) (define: (f [v V]) -> Int (if (table? v) (string-length v) 0))", "expected `String`, got `V`"),
        ("(define: (f [v (Vector Int)]) -> Int (if (vector? v) (string-length v) 0))", "expected `String`, got `(Vector Int)`"),
        ("(define: (f [g (-> (Int) Int)]) -> Int (if (procedure? g) (string-length g) 0))", "expected `String`"),
        ("(define: (f [n Number]) -> Int (if (int? n) (string-length n) 0))", "expected `String`, got `Int`"),
        ("(define: (f [n Number]) -> Int (if (int? n) 0 (string-length n)))", "expected `String`, got `Number`"),
        ("(define: (f [e (Effect Int Int)]) -> Int (if (table? e) (string-length e) 0))", "expected `String`, got `(Effect Int Int)`"),
        ("(define: (f [a] [x a]) -> Int (if (int? x) (string-length x) 0))", "expected `String`, got `a`"),
    ]);
}

#[test]
fn a_recursive_call_does_not_mix_up_type_variables() {
    rejects(&[
        (
            "(define: (evil [a b] [bx (Box a)] [v a] [w b] [n Int]) -> Void (if (= n 0) (set-box! bx v) (evil bx w w 0)))",
            "expected `a`, got `b`",
        ),
        ("(define: (swap [a b] [x a] [y b]) -> a (swap y x))", "expected `a`, got `b`"),
    ]);
}

#[test]
fn untyped_code_cannot_write_typed_fields_or_call_typed_procedures() {
    rejects(&[
        ("(struct: C ([n Int #:mutable])) (define: [c C] (C 0)) (define (bad) (set! c.n \"s\"))", "cannot use `c` of type `C`"),
        ("(struct: C ([n Int #:mutable])) (define: [c C] (C 0)) (define (bad) (display c.n))", "cannot use `c` of type `C`"),
        ("(define: (length [n Int]) -> Int (+ n 1)) (define (bad) (length \"x\"))", "cannot use `length`"),
        ("(define: (go [n Int]) -> Int n) (define (bad) `(a ,(go 1)))", "cannot use `go`"),
        ("(define: (go [n Int]) -> Int n) (define (bad) (let ((x 1)) (lambda (y) (map go (list x y)))))", "cannot use `go`"),
        ("(define: (go [n Int]) -> Int n) (bad go) (define (bad g) (g \"s\"))", "expected `Any`, got `(-> (Int) Int)`"),
    ]);
}

#[test]
fn a_declared_type_is_checked() {
    rejects(&[
        ("(define (g) \"s\") (declare g (-> () Int)) (define: (f) -> Int (g))", "expected `Int`, got `String`"),
        ("(declare g (-> () Int)) (define: (f) -> Int 1)", "`g` is declared but not defined"),
    ]);
}

#[test]
fn a_resumed_body_returns_what_the_handler_returns() {
    let two = "(define: [A (Effect Void Int)] (make-effect)) (define: [B (Effect Void Int)] (make-effect)) ";
    let body = "(handle (+ (perform A (void)) (perform B (void))) [(A v k) (+ 1 (k 1))] [(B v k) \"stop\"])";
    rejects(&[
        (&format!("{two} (define: (f) -> Any (let ((r {body})) r))"), "expected `Int`, got `String`"),
        (&format!("{two} (define: (f) -> Int {body})"), "expected `Int`, got `String`"),
    ]);
}

#[test]
fn only_procedures_are_generic() {
    rejects(&[
        ("(define: [b (forall (a) (Box (Nullable a)))] (box #nil))", "only a `lambda` can have a `forall` type"),
        ("(define: [f (forall (a) (-> (a) a))] (lambda (x) 1))", "expected `a`, got `Int`"),
    ]);
}

#[test]
fn assert_type_does_not_hide_a_typed_container() {
    rejects(&[(
        "(define: (f [v (Vector Int)]) -> Void (let ((w (assert-type (Vector Any) v))) (vector-set! w 0 \"s\")))",
        "cannot check a value of type `(Vector Int)`",
    )]);
}

#[test]
fn no_typed_procedure_leaves_as_any() {
    rejects(&[
        ("(define: (f [g (-> (Int) Int)]) -> Any (make-coroutine (lambda () g)))", "not AnySafe"),
        ("(define: (f [g (-> (Int) Int)]) -> Any (assq 'a (list (cons 'a g))))", "not AnySafe"),
        ("(define: (f [g (-> (Int) Int)]) -> Any (car (list g)))", "not AnySafe"),
        ("(define: (f [g (-> (Int) Int)]) -> Void (raise g))", "not AnySafe"),
        ("(define: (f [g (-> (Int) Int)]) -> Any (co/yield g))", "not AnySafe"),
        ("(define: (f [g (-> (Int) Int)]) -> Any (vector g))", "not AnySafe"),
        ("(define: (launder [a] [x a]) -> Any (identity x))", "not AnySafe"),
    ]);
}

#[test]
fn a_loop_returns_what_all_its_ends_return() {
    rejects(&[
        (
            "(define: (f [n Int]) (+ 1 (let l ((i 0)) (if (= i n) \"s\" (l (+ i 1))))))",
            "`+` takes numbers, got `String`",
        ),
        (
            "(define: (f [n Int]) -> Any (let ((r (let l ((i 0)) (cond ((= i n) 1) ((= i 9) (+ 1 (l (+ i 1)))) (else \"s\"))))) r))",
            "loop `l` returns `Any` after it returned `Int`",
        ),
        (
            "(define: (f [n Int]) -> Any (let ((r (let l ((i 0)) (if (< i n) (+ 1 (l (+ i 1))) 0)))) r))",
            "the result type of loop `l` is not known here",
        ),
        (
            "(define: (f [xs (List Int)]) -> (List Int) (let l ((acc '()) (ys xs)) (if (null? ys) acc (l (cons (car ys) acc) (cdr ys)))))",
            "loop variable `acc` starts as `Null`, then gets `(Pair Int (List Int))`: write `[acc T]`",
        ),
        // The counter of the next round has to have the type of the first.
        ("(define: (f) -> Int (let l ((i 0)) (if (= i 3) i (l \"s\"))))", "expected `Int`, got `String`"),
    ]);
}

#[test]
fn a_type_variable_is_one_type_in_all_arguments() {
    rejects(&[
        ("(define: (f [b (Box Int)]) -> Void (set-box! b \"s\"))", "expected `Int`, got `String`"),
        ("(define: (f [b (Box Int)]) -> Void (set-box! b 1.5))", "expected `Int`, got `Float`"),
        ("(define: (f [g (-> (Int) Int)] [xs (List Any)]) -> (List Int) (map g xs))", "type mismatch"),
        ("(define: (f [xs (List Number)] [g (-> (Int) Int)]) -> (List Int) (map g xs))", "type mismatch"),
        (
            "(define: (f [xs (List Int)]) -> Int (foldl (lambda (x acc) \"s\") 0 xs))",
            "expected `Int`, got `String`",
        ),
        // The second procedure must not widen what the first one was checked with.
        (
            "(define: (both [a] [use (-> (a) Int)] [make (-> () a)]) -> Int (use (make)))
             (define: (f) -> Int (both (lambda (x) (string-length x)) (lambda () 1)))",
            "cannot infer the type of parameter 1",
        ),
    ]);
}

#[test]
fn several_values_are_no_value() {
    rejects(&[
        ("(define: (f) -> Any (let ((x (values 1 2))) x))", "expected one value, got 2"),
        ("(define: (f) -> Any (list (values 1 2)))", "expected one value, got 2"),
        ("(define: (f) -> Any (values 1 2))", "expected `Any`, got `(Values Int Int)`"),
        ("(define: (f) -> Int (let-values (((a b) (values 1 2 3))) a))", "expected 2 values, got 3"),
    ]);
}

#[test]
fn a_letrec_variable_of_unknown_type_is_any_to_earlier_values() {
    rejects(&[(
        "(define: (f) -> Int (define (g) (h 1)) (define (h x) (lambda ([y Int]) y)) (g) 1)",
        "expected `(-> (Any) Any)`, got `(-> (Any) (-> (Int) Int))`",
    )]);
}

#[test]
fn a_procedure_takes_all_calls_that_its_type_allows() {
    rejects(&[
        (
            "(define: (f [g (-> (Int #:opt String) Int)]) -> Int ((the (-> (Int Int) Int) g) 1 2))",
            "expected `(-> (Int Int) Int)`, got `(-> (Int #:opt String) Int)`",
        ),
        (
            "(define: (f [g (-> (Int) Int)]) -> Int ((the (-> (Int #:opt Int) Int) g) 1 2))",
            "expected `(-> (Int #:opt Int) Int)`, got `(-> (Int) Int)`",
        ),
        (
            "(define: (f [g (-> (Int #:rest String) Int)]) -> Int ((the (-> (Int Int) Int) g) 1 2))",
            "expected `(-> (Int Int) Int)`, got `(-> (Int #:rest String) Int)`",
        ),
        (
            "(define: (f [g (-> (Int Int) Int)]) -> Int ((the (-> (#:rest Int) Int) g) 1))",
            "expected `(-> (#:rest Int) Int)`, got `(-> (Int Int) Int)`",
        ),
        (
            "(define: (f [g (case-> ((Int) -> Int) ((Int Int) -> String))]) -> Int ((the (-> (Int Int) Int) g) 1 2))",
            "expected `(-> (Int Int) Int)`, got `(case-> ((Int) -> Int) ((Int Int) -> String))`",
        ),
    ]);
}

#[test]
fn several_values_never_mix_with_one() {
    rejects(&[
        ("(define: (f [b Bool]) -> Any (let ((x (if b (values 1 2) #nil))) x))", "expected `Any`, got `(Nullable (Values Int Int))`"),
        (
            "(define: (f [b Bool]) -> Int (let-values (((x y) (if b (values 1 2) (values \"a\" 2)))) x))",
            "cannot join `(Values Int Int)` and `(Values String Int)`: say which type is meant with `(the T ...)`",
        ),
        (
            "(define: (f [b Bool]) -> Int (let-values (((x y) (if b (values 1 2) 3))) x))",
            "cannot join `(Values Int Int)` and `Int`: say which type is meant with `(the T ...)`",
        ),
    ]);
}

#[test]
fn library_procedures_do_not_open_typed_tables_and_vectors() {
    rejects(&[
        ("(struct: C ([n Int #:mutable])) (define: (f [c C]) -> Void (table-set! (table-copy c) 'n \"s\"))", "expected `(Table k v)`, got `C`"),
        ("(struct: C ([n Int #:mutable])) (define: (f [c C]) -> Any (table-freeze! c))", "expected `Any`, got `C`"),
        ("(struct: C ([n Int #:mutable])) (define: (f [c C]) -> Any (table->vector c))", "expected `Any`, got `C`"),
        ("(struct: C ([n Int #:mutable])) (define: (f [c C]) -> Any (let ((t (if (table? c) c c))) (the Any t)))", "expected `Any`, got `C`"),
        ("(define: (f [t (Table Symbol Int)]) -> Any (table-freeze! t))", "expected `Any`, got `(Table Symbol Int)`"),
        (
            "(define: (f [v (Vector Int)] [w (Vector Any)]) -> Void (vector-for-each (lambda (x) (vector-set! v 0 x)) w))",
            "expected `Int`, got `Any`",
        ),
        ("(define: (f [x (FrozenTable Symbol Int)]) -> Void (table-set! x 'a 1))", "`table-set!` expected a table, got `(FrozenTable Symbol Int)`"),
        ("(define: (f [t (Table Any Any)]) -> (Table Symbol Any) t)", "expected `(Table Symbol Any)`, got `(Table Any Any)`"),
        ("(define: (f [c (Coro Int)]) -> Int (co/resume c))", "expected `Int`, got `Any`"),
        ("(struct: N ([next N?] [v (Vector Int)])) (define: (f [n N]) -> Any n)", "expected `Any`, got `N`"),
    ]);
}

#[test]
fn continuations_take_the_type_of_their_call() {
    rejects(&[
        ("(define: (f [k (-> (Int) Never)]) -> Any k)", "expected `Any`, got `(-> (Int) Never)`"),
        ("(define: (f) -> Int (call/cc (lambda (k) (k \"s\") 1)))", "expected `Int`, got `String`"),
        (
            "(define: (f) -> Int (let ((k2 (the (Box Any) (box 1)))) (call/cc (lambda (k) (set-box! k2 k) 1))))",
            "expected `Any`, got `(-> (Int) Never)`",
        ),
    ]);
}

#[test]
fn a_test_tells_no_more_than_it_checked() {
    rejects(&[
        (
            "(enum: E (A [x Int]) (B [s String]) C) (define: (f [e E]) -> Int (cond ((E:A? e) 1) ((E:B? e) (string-length e.x)) (else 0)))",
            "struct `E:B` has no field `'x`",
        ),
        (
            "(enum: E (A [x Int]) (B [s String]) C) (define: (f [e E]) -> Int (if (E:A? e) e.x (string-length e.s)))",
            "`table-ref` expected a table, got `E`",
        ),
        (
            "(enum: E (A [x Int]) (B [x String])) (define: (f [e E]) -> Int (match e ((E:A x) x) ((E:A x) x)))",
            "non-exhaustive `match`: missing `E:B`",
        ),
        ("(enum: Color #:symbols red green) (define: (f [s Symbol]) -> Color s)", "expected `Color`, got `Symbol`"),
        ("(enum: Color #:symbols red green) (define: (f [c Color]) -> Int (match c ('red 1)))", "non-exhaustive `match`: missing `Color:green`"),
        ("(define: (f [xs (List Any)]) -> (List Int) (if (list? xs) xs '()))", "expected `(List Int)`, got `(List Any)`"),
        ("(define: (f [x Any]) -> (List Any) (if (pair? x) x '()))", "expected `(List Any)`, got `(Pair Any Any)`"),
        ("(define: (f [x Any]) -> Int (if (or (int? x) (string? x)) x 0))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (if (and (int? x) #f) 0 x))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (if (not (and (int? x) (string? \"a\"))) 0 (string-length x)))", "expected `String`, got `Int`"),
        ("(define: (f [x Int?] [y Int?]) -> Int (if (and (nil? x) (nil? y)) 0 x))", "expected `Int`, got `Int?`"),
        ("(define: (f [x Any]) -> Int (let ((ok (int? x)) (x \"s\")) (if ok x 0)))", "expected `Int`, got `String`"),
        ("(define: (f [x Any]) -> Int (match x (_ x)))", "expected `Int`, got `Any`"),
        ("(define: (f [a] [x a?]) -> a (if (nil? x) x x))", "expected `a`, got `a?`"),
    ]);
}

#[test]
fn generic_calls_keep_the_types_of_their_arguments() {
    rejects(&[
        ("(define: (id [a] [x a]) -> a x) (define: (f) -> String (id 1))", "expected `String`, got `Int`"),
        ("(define: (pick [a] [x a] [y a]) -> a x) (define: (f [g (-> (Int) Int)]) -> Any (pick g 1))", "expected `Any`, got `(-> (Int) Int)`"),
        (
            "(define: (put [a] [v (Vector a)] [x a]) -> Void (vector-set! v 0 x)) (define: (f [v (Vector Int)]) -> Void (put v \"s\"))",
            "expected `Int`, got `String`",
        ),
        ("(define: (ap [a b] [f (-> (a) b)] [x a]) -> b (f x)) (define: (g [h (-> (Int) String)]) -> Int (ap h 1))", "expected `Int`, got `String`"),
        (
            "(define: (ap [a b] [f (-> (a) b)] [x a]) -> b (f x)) (define: (g [h (-> (Int) String)]) -> String (ap h \"x\"))",
            "expected `(-> (Any) String)`, got `(-> (Int) String)`",
        ),
        (
            "(define: (mk [a]) -> (Box (List a)) (box '())) (define: (f) -> Any (let ((b (mk))) (set-box! b '(1)) (string-length (car (unbox b)))))",
            "cannot infer the type `a` of `mk`: write `(inst mk T ...)`",
        ),
        (
            "(define: (f) -> Any (let ((m (make-table))) (table-set! m 'a (lambda ([x Int]) x)) 1))",
            "cannot infer the type `k` of `make-table`: write `(inst make-table T ...)`",
        ),
    ]);
}

#[test]
fn variables_keep_their_types() {
    rejects(&[
        ("(define: [x Int] 5) (define (mess) (set! x \"s\"))", "untyped code cannot `set!` typed binding `x` of type `Int`"),
        ("(define: [x Int] 5) (set! x \"s\")", "expected `Int`, got `String`"),
        ("(define: (f [x Int]) -> Int (set! x \"s\") x)", "expected `Int`, got `String`"),
        ("(define: (f [xs (List Int)]) -> Int (for-each (lambda (x) (+ x 1)) xs))", "expected `Int`, got `Void`"),
        ("(define: (f) -> Int (apply (lambda ([x Int]) x) (list \"a\")))", "expected `Int`, got `String`"),
        ("(define: (f [n Int]) -> Int (define g (lambda (x) (h x))) (define h (lambda ([x Int]) x)) (g \"s\"))", "expected `Int`, got `Any`"),
        ("(define: (f [n Int]) -> Int (define (g x) x) (g n))", "expected `Int`, got `Any`"),
        ("(struct: P ([x Int])) (define: (f) -> P (P \"s\"))", "expected `Int`, got `String`"),
        ("(struct: P ([x Int])) (define (f) (P 1))", "untyped code cannot use `P` of type `(-> (Int) P)` (type is not AnySafe)"),
        ("(define: (f [x Int]) -> Int (rg/guard (e e) x))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (string->number x))", "expected `Int`, got `Any`"),
        ("(define: (f) -> Int (string->number \"1\"))", "expected `Int`, got `Any`"),
    ]);
}

#[test]
fn a_computed_key_can_name_any_field() {
    rejects(&[
        ("(struct: C ([n Int #:mutable])) (define: (f [c C] [k Any]) -> Any (table-ref c k))", "expected `Any`, got `C`"),
        ("(struct: C ([n Int #:mutable])) (define: (f [c C] [k Any]) -> Void (table-set! c k \"s\"))", "expected `Any`, got `C`"),
    ]);
}

#[test]
fn a_lambda_with_types_agrees_with_the_expected_type() {
    rejects(&[
        ("(define: (f) -> (-> (Any) Int) (lambda ([x Int]) x))", "expected `Int`, got `Any`"),
        ("(define: (f) -> (-> (Any) Int) (lambda (x) -> String \"a\"))", "expected `Int`, got `String`"),
    ]);
}

#[test]
fn what_an_argument_was_checked_with_stays() {
    rejects(&[(
        "(define: (both [a b] [x a] [use (-> (a) Int)] [make (-> () (Pair a b))]) -> Int (use (car (make))))
         (define: (f) -> Int (both 1 (lambda (x) (+ x 1)) (lambda () (cons \"s\" 2))))",
        "expected `(Pair Int Int)`, got `(Pair String Int)`",
    )]);
}

#[test]
fn typed_code_cannot_use_make_typed_table() {
    let message = "`make-typed-table` is only for untyped code";
    rejects(&[
        ("(define: (f [type Any]) -> Any (make-typed-table type 1))", message),
        ("(define: (f [type Any]) -> Any (let ((make make-typed-table)) (make type 1)))", message),
        ("(define: (f [use (-> (Any) Any)]) -> Any (use make-typed-table))", message),
        ("(define: (f [type Any]) -> Any (apply make-typed-table type '(1)))", message),
        ("(define: (f) -> Any (list make-typed-table))", message),
        ("(define: f Any make-typed-table)", message),
        ("(define: (f) -> Any (inst make-typed-table Int))", "`make-typed-table` has 0 type variables"),
        ("(define: (f [type Any]) -> Any (lambda () (make-typed-table type 1)))", message),
        ("(define: (g) -> Any (typed-lambda ([type Any]) -> Any (make-typed-table type 1)))", message),
        ("(rg/typed) (define (f type) (make-typed-table type 1))", message),
    ]);
}

#[test]
fn untyped_code_can_use_make_typed_table() {
    accepts(&[
        "(define (f type) (make-typed-table type 1))",
        "(define: (g) -> Int 1) (define (f type) (make-typed-table type (g)))",
        "(define (f type) (make-typed-table type 1)) (define: (g [type Any]) -> Any (f type))",
        "(define make make-typed-table)",
    ]);
}
