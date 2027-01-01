//! The rules of `plugins/typed-ragwort/docs/SPEC.md`, by example.

mod common;

use ragwort_typechk::{Config, check_source_with};

#[track_caller]
fn assert_ok(source: &str) {
    common::accepts(&[source]);
}

#[track_caller]
fn assert_err_contains(source: &str, message: &str) {
    common::rejects(&[(source, message)]);
}

#[test]
fn untyped_scheme_works_unchanged_alongside_define_colon() {
    assert_ok(
        r#"
        (define (first xs) (car xs))
        (define (build-list n)
          (let ((acc '()))
            (let loop ((i 0))
              (when (< i n)
                (set! acc (cons i acc))
                (loop (+ i 1))))
            (display (vector 1 2))
            acc))
        (define (test-type-error)
          (rg/guard (e 'caught) (+ 1 "not-a-number")))

        (define: (debug-vec [v (Vector Int)]) -> Void
          (display v)
          (display (vector-length v)))
        "#,
    );
}

#[test]
fn typed_loop_narrowing_and_host_calls() {
    assert_ok(
        r#"
        (host-declare host/get-scale 0)

        (define: (sum-scaled [n Int] [scale Float]) -> Float
          (let loop (([i Int] 0) ([acc Float] 0.0))
            (if (< i n)
                (loop (+ i 1) (+ acc (* scale (inexact i))))
                acc)))

        (define: (sum-from-dynamic [raw-n Any] [raw-scale Any]) -> Float
          (if (and (int? raw-n) (float? raw-scale))
              (sum-scaled raw-n raw-scale)
              0.0))

        (define (legacy-caller a b)
          (sum-from-dynamic a b))

        (define: (scale-from-host) -> Float
          (let ((raw (host/get-scale)))
            (sum-scaled 100 (assert-type Float raw))))
        "#,
    );
}

#[test]
fn any_never_implicitly_downcasts_to_concrete_type() {
    assert_err_contains(
        r#"
        (define: (inc [n Int]) -> Int (+ n 1))
        (define: (bad [x Any]) -> Int (inc x))
        "#,
        "expected `Int`, got `Any`",
    );
}

#[test]
fn untyped_define_cannot_reference_non_anysafe_bindings_or_set_typed_vars() {
    assert_err_contains(
        r#"
        (define: (fast [n Int]) -> Int (+ n 1))
        (define (bad x) (fast x))
        "#,
        "not AnySafe",
    );

    assert_err_contains(
        r#"
        (define: [counter Int] 0)
        (define (bad) (set! counter "oops"))
        "#,
        "cannot `set!` typed binding `counter`",
    );
}

#[test]
fn sealed_shaped_tables_immutable_vs_mutable_anysafe() {
    assert_ok(
        r#"
        (struct: Vec2 ([x Float] [y Float]))

        (define: (dot [a Vec2] [b Vec2]) -> Float
          (+ (* (table-ref a 'x) (table-ref b 'x))
             (* (table-ref a 'y) (table-ref b 'y))))

        (define: (inspect [v Any]) -> Any (table-ref v 'x))
        (define: (use-vec) -> Any (inspect (Vec2 3.0 4.0)))
        "#,
    );

    // Mutable typed field => AnySafe(Counter) = false
    assert_err_contains(
        r#"
        (struct: Counter ([count Int #:mutable]))
        (define: (inspect [v Any]) -> Any (table-ref v 'count))
        (define: (bad) -> Any (inspect (Counter 0)))
        "#,
        "not AnySafe",
    );

    // Deleting from a sealed struct is rejected
    assert_err_contains(
        r#"
        (struct: Counter ([count Int #:mutable]))
        (define: (bad [c Counter]) -> Void (table-delete! c 'count))
        "#,
        "sealed struct",
    );

    // Writing to an immutable field is rejected
    assert_err_contains(
        r#"
        (struct: Vec2 ([x Float] [y Float]))
        (define: (bad [v Vec2]) -> Void (table-set! v 'x 1.0))
        "#,
        "immutable field",
    );

    // Missing field key is rejected
    assert_err_contains(
        r#"
        (struct: Vec2 ([x Float] [y Float]))
        (define: (bad [v Vec2]) -> Float (table-ref v 'z))
        "#,
        "has no field `'z`",
    );
}

#[test]
fn recursive_structs_terminate_in_coinductive_anysafe() {
    assert_ok(
        r#"
        (struct: Node ([val Int] [next (Nullable Node)]))
        (define: (take-any [x Any]) -> Any x)
        (define: (ok [n Node]) -> Any (take-any n))
        "#,
    );

    assert_err_contains(
        r#"
        (struct: MutNode ([val Int #:mutable] [next (Nullable MutNode)]))
        (define: (take-any [x Any]) -> Any x)
        (define: (bad [n MutNode]) -> Any (take-any n))
        "#,
        "not AnySafe",
    );
}

#[test]
fn enums_exhaustive_match_and_symbol_enums() {
    assert_ok(
        r#"
        (enum: Shape
          (Circle [r Float])
          (Rect [w Float] [h Float])
          Empty)

        (define: (area [s Shape]) -> Float
          (match s
            [(Shape:Circle r) (* 3.141592653589793 (* r r))]
            [(Shape:Rect w h) (* w h)]
            [Shape:Empty      0.0]))

        (enum: Color #:symbols red green blue)
        (define: (color-code [c Color]) -> Int
          (match c
            ['red 1]
            ['green 2]
            ['blue 3]))
        (define: [fav Color] 'green)
        "#,
    );

    // Non-exhaustive match rejected
    assert_err_contains(
        r#"
        (enum: Shape
          (Circle [r Float])
          Empty)

        (define: (bad [s Shape]) -> Float
          (match s
            [(Shape:Circle r) r]))
        "#,
        "non-exhaustive `match`",
    );

    // #:tag plain mutable table enums rejected
    assert_err_contains(
        r#"
        (enum: Bad #:tag 'kind A B)
        "#,
        "unsupported enum modifier `#:tag`",
    );
}

#[test]
fn explicit_nil_narrowing_and_no_bare_truthiness_narrowing() {
    assert_ok(
        r#"
        (define: (or-zero [x (Nullable Int)]) -> Int
          (if (nil? x)
              0
              x))
        "#,
    );

    // Bare `(if x ...)` MUST NOT narrow `(Nullable Int)` to `Int` (Hole 6)
    assert_err_contains(
        r#"
        (define: (bad [x (Nullable Int)]) -> Int
          (if x
              x
              0))
        "#,
        "expected `Int`, got `(Nullable Int)`",
    );

    // Mutated local binding MUST NOT be narrowed
    assert_err_contains(
        r#"
        (define: (bad [x Any]) -> Int
          (set! x "oops")
          (if (int? x)
              x
              0))
        "#,
        "expected `Int`, got `Any`",
    );
}

#[test]
fn generics_two_phase_lambda_inference_and_anysafe_type_var_false() {
    assert_ok(
        r#"
        (define: [doubled (List Int)]
          (map (lambda (x) (* x 2)) '(1 2 3)))

        (define: [nums (Vector Int)] (vector 1 2 3))

        (define: (double [x Int]) -> Int (* x 2))
        (define: [dyn-cb Any]
          (lambda (x) (double (assert-type Int x))))
        "#,
    );

    // Hole 5: AnySafe(a) = false prevents laundering typed functions via generics
    assert_err_contains(
        r#"
        (define: (launder [a] [x a]) -> Any x)
        "#,
        "not AnySafe",
    );

    // Option A: cannot erase (-> (Int) Int) into Any
    assert_err_contains(
        r#"
        (define: (double [x Int]) -> Int (* x 2))
        (define: [dyn-cb Any] double)
        "#,
        "not AnySafe",
    );

    // Typed function is not runtime-checkable in assert-type
    assert_err_contains(
        r#"
        (define: (bad [f Any]) -> (-> (Int) Int)
          (assert-type (-> (Int) Int) f))
        "#,
        "not runtime-checkable",
    );
}

#[test]
fn first_class_typed_payload_algebraic_effects_with_generics() {
    assert_ok(
        r#"
        (define: [Ask (Effect Void Int)] (make-effect))

        (define: (add-config [x Int]) -> Int
          (+ x (perform Ask (void))))

        (define: (run-with-config [cfg Int]) -> Int
          (handle (add-config 10)
            [(Ask _ k) (k cfg)]))

        (define: (collect [a] [body (-> ((Effect a Void)) Void)]) -> (List a)
          (let (([yield (Effect a Void)] (make-effect))
                ([acc   (Box (List a))]  (box '())))
            (handle (body yield)
              [(yield v k)
               (set-box! acc (cons v (unbox acc)))
               (k (void))])
            (reverse (unbox acc))))

        (define: [evens (List Int)]
          (collect (lambda (y)
            (map (lambda (x) (perform y (* x 2))) '(1 2 3))
            (void))))
        "#,
    );

    // Effect handle with non-Any payload/resume is NOT AnySafe
    assert_err_contains(
        r#"
        (define: [Ask (Effect Void Int)] (make-effect))
        (define (bad) (perform Ask (void)))
        "#,
        "not AnySafe",
    );

    // Wrong payload type to perform rejected
    assert_err_contains(
        r#"
        (define: [YieldInt (Effect Int Void)] (make-effect))
        (define: (bad) -> Void (perform YieldInt "not-an-int"))
        "#,
        "expected `Int`, got `String`",
    );
}

#[test]
fn multi_values_and_anysafe_values_false() {
    assert_ok(
        r#"
        (define: (swap [a Int] [b String]) -> (Values String Int)
          (values b a))

        (define: (use-swap) -> Int
          (let-values ([(s n) (swap 42 "hi")])
            (+ n (string-length s))))
        "#,
    );

    // Multi-value return is NOT AnySafe (cannot upcast 2 values into 1 Any)
    assert_err_contains(
        r#"
        (define: (pair-vals [x Any]) -> (Values Int Int) (values 1 2))
        (define (bad y) (pair-vals y))
        "#,
        "not AnySafe",
    );
}

#[test]
fn rg_typed_directive_checks_plain_defines() {
    assert_err_contains(
        r#"
        (rg/typed)
        (define (first xs) (car xs))
        "#,
        "expected `(Pair A B)` or `(List T)`, got `Any`",
    );

    assert_ok(
        r#"
        (rg/typed)
        (define (add [a Int] [b Int]) -> Int (+ a b))
        "#,
    );
}

#[test]
fn export_anysafe_gate_and_type_arena_fuel_budget() {
    let src = r#"
        (define: (fast [n Int]) -> Int (+ n 1))
        (export fast)
    "#;
    let config = Config { require_any_safe_exports: true, ..Config::default() };
    let problems = check_source_with(src, config).expect_err("`fast` is not safe for untyped modules");
    assert!(problems.to_string().contains("cannot export `fast`"), "{problems}");

    // Each step makes a new type.
    let mut chain = String::from("(define: (many) -> Any (let* ((x0 (cons 1 2))");
    for index in 1..=40 {
        chain.push_str(&format!(" (x{index} (cons x{} x{}))", index - 1, index - 1));
    }
    chain.push_str(") 1))");
    let problems = check_source_with(&chain, Config { max_types: 30, ..Config::default() }).expect_err("too many types");
    assert!(problems.to_string().contains("too many types"), "{problems}");
    let problems = check_source_with(&chain, Config { max_work: 50, ..Config::default() }).expect_err("too much work");
    assert!(problems.to_string().contains("out of fuel"), "{problems}");
}

#[test]
fn deep_nested_generic_calls_run_in_linear_time() {
    // 30 nested polymorphic calls would take 2^30 steps with naive synth+recheck.
    let mut expr = String::from("'(1 2 3)");
    for _ in 0..30 {
        expr = format!("(reverse {expr})");
    }
    let src = format!("(define: [xs (List Int)] {expr})");
    assert_ok(&src);
}
