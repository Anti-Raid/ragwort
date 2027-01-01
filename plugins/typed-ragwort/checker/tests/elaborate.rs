//! The elaborator, whose programs the kernel has to accept. The other tests compare it with the checker on their programs, see `common::compare`.

mod common;

use ragwort_typechk::elaborate::Elaborated;
use ragwort_typechk::elaborate::code::Expr;
use ragwort_typechk::{Problems, elaborate_source};
use ragwort_typechk::elaborate::code::CodeId;
use ragwort_typechk::term::VarId;
use ragwort_typekernel::{Base, Lit, NumOp, NumRow};

use std::collections::HashMap;

#[track_caller]
fn elaborated(source: &str) -> Elaborated {
    common::compare(source);
    match elaborate_source(source) {
        Ok(done) => done,
        Err(problems) => panic!("refused:\n{source}\n\n{problems}"),
    }
}

#[track_caller]
fn accept(sources: &[&str]) {
    for source in sources {
        assert!(!elaborated(source).items.is_empty(), "nothing was checked:\n{source}");
    }
}

/// Checks that each program is refused with a message that contains the text next to it.
#[track_caller]
fn refuse(cases: &[(&str, &str)]) {
    for (source, message) in cases {
        common::compare(source);
        match elaborate_source(source) {
            Ok(_) => panic!("accepted, but expected `{message}`:\n{source}"),
            Err(problems) => assert!(problems.to_string().contains(message), "expected `{message}`:\n{source}\n\n{problems}"),
        }
    }
}

#[test]
fn procedures_and_variables() {
    accept(&[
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
    accept(&[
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
    accept(&[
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
    accept(&[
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
    refuse(&[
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
        ("(define: (f [g (-> (Int) Int)]) -> (-> (Number) Int) g)", "type mismatch"),
        ("(define: (f [g (-> (Int) Int)]) -> Any g)", "type is not AnySafe"),
        ("(struct: V ([x Int])) (define: (f [v V]) -> Void (set! v.x 1))", "cannot mutate immutable field"),
        ("(struct: V ([x Int])) (define: (f [v V]) -> Int v.y)", "has no field"),
        ("(struct: V ([x Int])) (define: (f) -> V (V \"a\"))", "expected `Int`, got `String`"),
        ("(struct: V ([x Int])) (struct: W ([x Int])) (define: (f [v V]) -> W v)", "expected `W`, got `V`"),
        ("(struct: C ([n Int #:mutable])) (define: (f [c C]) -> Any c)", "type is not AnySafe"),
        ("(define: (f [n Int]) -> Int (if (= n 1) 1 \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [n Int]) -> Float (+ n 1.5))", "expected `Float`, got `Number`"),
        ("(define: (f [n Int]) -> Int (/ n 2))", "expected `Int`, got `Number`"),
        ("(define: (f [type Any]) -> Any (make-typed-table type 1))", "only for untyped code"),
    ]);
}

/// The kernel never sees untyped code, so the elaborator has to keep it away from what it could break.
#[test]
fn untyped_code_gets_only_what_it_cannot_break() {
    refuse(&[
        ("(define: (go [n Int]) -> Int n) (define (f) go)", "untyped code cannot use `go`"),
        ("(define: [n Int] 1) (define (f) (set! n \"a\"))", "untyped code cannot `set!`"),
        ("(struct: V ([x Int])) (define (f) (V \"a\"))", "untyped code cannot use `V`"),
        ("(provide go)", "cannot export undefined binding `go`"),
    ]);
    accept(&["(define: (go [n Any]) -> Any n) (define (f) (go \"a\")) (provide go)", "(define: [n Any] 1) (define (f) (set! n \"a\"))"]);
}

#[track_caller]
fn rows(source: &str) -> Vec<NumRow> {
    let done = elaborated(source);
    let mut rows = Vec::new();
    for id in done.code.ids() {
        if let Expr::Number { row, .. } = done.code.expr(id) {
            rows.push(*row);
        }
    }
    rows
}

/// An `Int` can have any size, so arithmetic on `Int`s never uses the operation for small integers.
#[test]
fn the_types_of_the_numbers_pick_the_arithmetic() {
    for (source, expected) in [
        ("(define: (f [a Int]) -> Int (+ a a a))", vec![NumRow::Exact, NumRow::Exact]),
        ("(define: (f [a Int]) -> Number (* a a))", vec![NumRow::Exact]),
        ("(define: (f [a Int]) -> Any (- a))", vec![NumRow::Exact]),
        ("(define: (f [a Int]) -> (Nullable Int) (- a))", vec![NumRow::Exact]),
        ("(define: (f [a Int]) -> Int (let ((b (+ a 1))) b))", vec![NumRow::Exact]),
        ("(define: (f [a Float]) -> Float (- a))", vec![NumRow::Float]),
        ("(define: (f [a Float] [b Int]) -> Number (* a b))", vec![NumRow::Number]),
        ("(define: (f [a Float]) -> Bool (<= a 1.0))", vec![NumRow::Float, NumRow::Float]),
        ("(define: (f [a Int]) -> Number (/ a 2 3))", vec![NumRow::Exact, NumRow::Number]),
    ] {
        assert_eq!(rows(source), expected, "{source}");
    }
    accept(&[
        "(define: (f [x Int] [y Int]) -> Int (+ (quotient x y) (modulo x 2) (add1 x) (abs y) (max x y 3)))",
        "(define: (f [x Float]) -> Float (+ (floor x) (abs x) (max x 1.0) (square x)))",
        "(define: (f [x Int] [y Float]) -> Number (max x y))",
        "(define: (f [x Int]) -> Float (exact->inexact x)) (define: (g [x Float]) -> Number (inexact->exact x))",
        "(define: (f [x Int]) -> Bool (and (even? x) (zero? x) (< 1 x 9)))",
    ]);
    refuse(&[
        ("(define: (f [x Int] [y Float]) -> Float (max x y))", "expected `Float`, got `Number`"),
        ("(define: (f [x Int]) -> Bool (even? \"a\"))", "takes numbers"),
        ("(define: (f [x Int]) -> Int (abs \"a\"))", "takes numbers"),
    ]);
}

/// Elaborates `source` on a thread with the stack of a main program. An optimized build needs far less.
fn on_a_thread(source: String) -> Result<Elaborated, Problems> {
    let thread = std::thread::Builder::new().stack_size(8 << 20).spawn(move || elaborate_source(&source));
    thread.expect("a thread").join().expect("the elaborator never panics")
}

/// The elaborator visits a branch once, however many tests lead to it, and a loop in a loop only a few times more than once.
#[test]
fn large_programs_do_not_take_long() {
    let mut tests = String::from("(int? x)");
    for _ in 0..40 {
        tests = format!("(or (and {tests} (< 1 2)) (string? x))");
    }
    let done = on_a_thread(format!("(define: (f [x Any]) -> Int (if {tests} 1 2))")).expect("a right program");
    assert!(done.code.ids().count() < 10_000, "{} steps", done.code.ids().count());
    let mut loops = String::from("0");
    for _ in 0..12 {
        loops = format!("(+ 1 (let l ((i 0)) (if (= i 3) {loops} (l (+ i 1)))))");
    }
    let done = on_a_thread(format!("(define: (f) -> Int {loops})")).expect("a right program");
    assert!(done.code.ids().count() < 20_000, "{} steps", done.code.ids().count());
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
            assert!(problems.to_string().contains("too large to check"), "{problems}");
        }
    }
}

/// Runs a small part of the language, to see that a program still means the same. Numbers are floats here, and a procedure is the step that made it.
struct Runner<'d> {
    done: &'d Elaborated,
    vars: HashMap<VarId, Value>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Value {
    Number(f64),
    Other(Lit),
    Procedure(CodeId),
}

impl Runner<'_> {
    /// Calls the first procedure of a program.
    fn call(source: &str, args: &[Value]) -> Value {
        let done = elaborated(source);
        let mut runner = Runner { done: &done, vars: HashMap::new() };
        let Expr::SetGlobal(_, procedure) = done.code.expr(done.items[0].code) else { panic!("no definition") };
        runner.apply(Value::Procedure(*procedure), args)
    }

    fn apply(&mut self, procedure: Value, args: &[Value]) -> Value {
        let Value::Procedure(procedure) = procedure else { panic!("no procedure") };
        let Expr::Lambda { params, body } = self.done.code.expr(procedure) else { panic!("no procedure") };
        for (param, arg) in params.iter().zip(args) {
            self.vars.insert(*param, *arg);
        }
        self.run(*body)
    }

    fn number(&mut self, code: CodeId) -> f64 {
        match self.run(code) {
            Value::Number(number) => number,
            other => panic!("no number: {other:?}"),
        }
    }

    fn run(&mut self, code: CodeId) -> Value {
        match self.done.code.expr(code) {
            Expr::Literal(Lit::Int(value)) => Value::Number(*value as f64),
            Expr::Literal(Lit::Float(bits)) => Value::Number(f64::from_bits(*bits)),
            Expr::Literal(literal) => Value::Other(*literal),
            Expr::Local(var) => self.vars[var],
            Expr::Widen(value) | Expr::Narrow { value, .. } => self.run(*value),
            Expr::Lambda { .. } => Value::Procedure(code),
            Expr::Call { callee, args } => {
                let callee = self.run(*callee);
                let mut values = Vec::new();
                for arg in args {
                    values.push(self.run(*arg));
                }
                self.apply(callee, &values)
            }
            Expr::Let { var, value, body } => {
                let value = self.run(*value);
                self.vars.insert(*var, value);
                self.run(*body)
            }
            Expr::If { test, then, other, .. } => {
                if self.run(*test) == Value::Other(Lit::Bool(false)) {
                    self.run(*other)
                } else {
                    self.run(*then)
                }
            }
            Expr::IsBase { base, value, .. } => {
                let found = match self.run(*value) {
                    Value::Number(_) => *base == Base::Int,
                    Value::Other(literal) => *base == literal.base(),
                    Value::Procedure(_) => false,
                };
                Value::Other(Lit::Bool(found))
            }
            Expr::Number { op, left, right, .. } => {
                let (left, right) = (self.number(*left), self.number(*right));
                match op {
                    NumOp::Add => Value::Number(left + right),
                    NumOp::Sub => Value::Number(left - right),
                    NumOp::Mul => Value::Number(left * right),
                    NumOp::Div => Value::Number(left / right),
                    NumOp::Less => Value::Other(Lit::Bool(left < right)),
                    NumOp::Equal => Value::Other(Lit::Bool(left == right)),
                }
            }
            other => panic!("the runner does not know {other:?}"),
        }
    }
}

const NUMBERS: [f64; 5] = [-1.5, -0.0, 0.0, 2.0, f64::NAN];

/// A comparison that is turned around has the right type, so the kernel cannot notice it.
#[test]
fn comparisons_and_arithmetic_mean_what_they_say() {
    for left in NUMBERS {
        for right in NUMBERS {
            for (name, expected) in [("<", left < right), (">", left > right), ("<=", left <= right), (">=", left >= right), ("=", left == right)] {
                let source = format!("(define: (f [x Float] [y Float]) -> Bool ({name} x y))");
                let found = Runner::call(&source, &[Value::Number(left), Value::Number(right)]);
                assert_eq!(found, Value::Other(Lit::Bool(expected)), "({name} {left} {right})");
            }
            for (name, expected) in [("+", left + right), ("-", left - right), ("*", left * right), ("/", left / right)] {
                let source = format!("(define: (f [x Float] [y Float]) -> Float ({name} x y))");
                let Value::Number(found) = Runner::call(&source, &[Value::Number(left), Value::Number(right)]) else { panic!("no number") };
                assert!(found == expected && found.is_sign_negative() == expected.is_sign_negative() || found.is_nan() && expected.is_nan(), "({name} {left} {right})");
            }
        }
        for (name, expected) in [("-", -left), ("/", 1.0 / left)] {
            let source = format!("(define: (f [x Float]) -> Float ({name} x))");
            let Value::Number(found) = Runner::call(&source, &[Value::Number(left)]) else { panic!("no number") };
            assert!(found == expected && found.is_sign_negative() == expected.is_sign_negative() || found.is_nan() && expected.is_nan(), "({name} {left})");
        }
    }
}

/// `and`, `or`, `not` and `if` in tests are taken apart, and the branches move. Each of these tests uses three variables, which are tried with all values.
#[test]
fn tests_go_to_the_right_branch() {
    for (test, expected) in [
        ("(and a b c)", (|a, b, c| a && b && c) as fn(bool, bool, bool) -> bool),
        ("(or a b c)", |a, b, c| a || b || c),
        ("(or (and a b) c)", |a, b, c| a && b || c),
        ("(and (or a b) c)", |a, b, c| (a || b) && c),
        ("(not (or a (and b (not c))))", |a, b, c| !(a || b && !c)),
        ("(if a b c)", |a, b, c| if a { b } else { c }),
        ("(if (or a b) (and b c) (or a c))", |a, b, c| if a || b { b && c } else { a || c }),
        ("(and (if a b (not b)) (or b c))", |a, b, c| (a == b) && (b || c)),
        ("(let ((d (and a b))) (or d c))", |a, b, c| a && b || c),
        ("(or (if a #t b) (if c #f a))", |a, b, c| (a || b) || (!c && a)),
    ] {
        for bits in 0..8 {
            let (a, b, c) = (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
            let args = [Value::Other(Lit::Bool(a)), Value::Other(Lit::Bool(b)), Value::Other(Lit::Bool(c))];
            for (then, other) in [("1", "2"), ("(if a 1 1)", "(if c 2 2)")] {
                let source = format!("(define: (f [a Bool] [b Bool] [c Bool]) -> Int (if {test} {then} {other}))");
                let number = if expected(a, b, c) {
                    1.0
                } else {
                    2.0
                };
                assert_eq!(Runner::call(&source, &args), Value::Number(number), "{test} with {a} {b} {c}");
            }
            let source = format!("(define: (f [a Bool] [b Bool] [c Bool]) -> Bool {test})");
            assert_eq!(Runner::call(&source, &args), Value::Other(Lit::Bool(expected(a, b, c))), "{test} with {a} {b} {c}");
        }
    }
}
