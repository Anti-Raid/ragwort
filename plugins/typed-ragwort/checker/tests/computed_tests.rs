//! What a branch learns from a test that is computed from other tests.

mod common;

use common::{accepts, confirm, on_a_thread, rejects};

#[test]
fn a_stored_test_says_what_its_parts_say() {
    accepts(&[
        "(define: (f [x Any]) -> Int (let ((ok (int? x))) (if ok x 0)))",
        "(define: (f [x Any] [y Any]) -> Int (let ((ok (and (int? x) (int? y)))) (if ok (+ x y) 0)))",
        "(define: (f [x Any]) -> Int (let ((no (not (int? x)))) (if no 0 x)))",
        "(define: (f [x Any]) -> Int (let ((ok (not (not (int? x))))) (if ok x 0)))",
        "(define: (f [x Any] [y Any]) -> Int (let ((bad (or (not (int? x)) (not (int? y))))) (if bad 0 (+ x y))))",
        // All ways to the outcome have the answer.
        "(define: (f [x Any] [b Bool]) -> Int (let ((ok (if b (int? x) (and (int? x) #t)))) (if ok x 0)))",
        // A later part needs what an earlier one says.
        "(define: (f [x Any]) -> Int (let ((ok (and (int? x) (< x 5)))) (if ok x 0)))",
        "(define: (f [x Any]) -> Int (let ((ok (and (number? x) (int? x)))) (if ok x 0)))",
        // Tests that use stored tests
        "(define: (f [x Any] [y Any]) -> Int (let* ((a (int? x)) (b (and a (int? y)))) (if b (+ x y) 0)))",
        "(define: (f [x Any] [y Any]) -> Int (let* ((a (and (int? x) (int? y))) (ok (and a (< x y)))) (if ok (+ x y) 0)))",
        "(define: (f [x Any] [y Any]) -> Int (let* ((a (and (int? x) (int? y))) (bad (or (not a) (< x y)))) (if bad 0 (+ x y))))",
        // The same question again
        "(define: (f [x Any] [b Bool]) -> Int (let ((ok (if (int? x) (or b (int? x)) (and b (int? x))))) (if ok x 0)))",
        "(define: (f [x Any] [b Bool]) -> Int (let* ((t (int? x)) (u (int? x)) (ok (if (or b t) u (and b t)))) (if ok x 0)))",
        // Other kinds of tests
        "(define: (f [xs (List Int)] [b Bool]) -> (Pair Int (List Int)) (let ((ok (and b (pair? xs)))) (if ok xs (cons 1 '()))))",
        "(define: (f [x (Nullable Int)] [b Bool]) -> Int (let ((no (or (nil? x) b))) (if no 0 x)))",
        "(struct: P ([a Int])) (define: (f [x Any] [b Bool]) -> Int (let ((ok (and b (P? x)))) (if ok x.a 0)))",
        "(enum: S (A [a Int]) (B [b String])) (define: (f [x S] [b Bool]) -> Int (let ((no (or b (S:A? x)))) (if no 0 (string-length x.b))))",
    ]);
}

#[test]
fn a_stored_test_says_no_more_than_that() {
    rejects(&[
        ("(define: (f [x Any] [y Any]) -> Int (let ((ok (or (int? x) (int? y)))) (if ok (+ x y) 0)))", "got `Any`"),
        ("(define: (f [x Any] [y Any]) -> Int (let ((ok (and (int? x) (int? y)))) (if ok 0 x)))", "got `Any`"),
        ("(define: (f [x Any] [b Bool]) -> Int (let ((ok (if b (int? x) (string? x)))) (if ok x 0)))", "got `Any`"),
        ("(define: (f [x Any] [y Any]) -> Int (let ((ok (and (int? y) #t))) (if ok x 0)))", "got `Any`"),
        ("(define: (f [xs (List Int)] [b Bool]) -> (Pair Int (List Int)) (let ((ok (or b (pair? xs)))) (if ok xs (cons 1 '()))))", "got `(List Int)`"),
        // The variable, or the stored answer, changes after the test.
        ("(define: (f [x Any]) -> Int (let ((ok (int? x))) (set! x \"a\") (if ok x 0)))", "got `Any`"),
        ("(define: (f [x Any]) -> Int (let ((ok (and (int? x) #t))) (set! ok #t) (if ok x 0)))", "got `Any`"),
    ]);
}

/// A test from a list of random numbers, with its value for each of the 8 ways in which `(int? x)`, `(int? y)` and `b` can turn out.
struct Random {
    state: u32,
    bindings: String,
    stored: Vec<u8>,
}

impl Random {
    const X: u8 = 0b1010_1010;
    const Y: u8 = 0b1100_1100;
    const B: u8 = 0b1111_0000;

    fn next(&mut self, limit: u32) -> u32 {
        self.state = self.state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (self.state >> 16) % limit
    }

    fn test(&mut self, depth: u32) -> (String, u8) {
        let kind = if depth == 0 {
            self.next(6)
        } else {
            self.next(11)
        };
        match kind {
            0 | 1 => ("(int? x)".to_string(), Self::X),
            2 => ("(int? y)".to_string(), Self::Y),
            3 => ("b".to_string(), Self::B),
            4 if !self.stored.is_empty() => {
                let number = self.next(self.stored.len() as u32) as usize;
                (format!("t{number}"), self.stored[number])
            }
            4 => ("#t".to_string(), 0xff),
            5 => ("#f".to_string(), 0),
            6 => {
                let (test, value) = self.test(depth - 1);
                (format!("(not {test})"), !value)
            }
            7 | 8 => {
                let ((first, left), (second, right)) = (self.test(depth - 1), self.test(depth - 1));
                (format!("(and {first} {second})"), left & right)
            }
            9 => {
                let ((first, left), (second, right)) = (self.test(depth - 1), self.test(depth - 1));
                (format!("(or {first} {second})"), left | right)
            }
            _ => {
                let ((test, chosen), (then, left), (other, right)) = (self.test(depth - 1), self.test(depth - 1), self.test(depth - 1));
                (format!("(if {test} {then} {other})"), chosen & left | !chosen & right)
            }
        }
    }

    fn store(&mut self, depth: u32) -> u8 {
        let (test, value) = self.test(depth);
        self.bindings += &format!("(t{} {test}) ", self.stored.len());
        self.stored.push(value);
        value
    }
}

/// Compares what the checker finds out with all ways in which the parts of a test can turn out.
#[test]
fn random_tests_say_what_must_hold() {
    let (mut learned, mut missed, mut nothing) = (0, 0, 0);
    for seed in 0..400 {
        let mut random = Random { state: seed * 7919 + 1, bindings: String::new(), stored: Vec::new() };
        random.store(1);
        random.store(2);
        let value = random.store(2);
        for (outcome, value) in [(true, value), (false, !value)] {
            let branches = if outcome {
                "x 0"
            } else {
                "0 x"
            };
            let source = format!("(define: (f [x Any] [y Any] [b Bool]) -> Int (let* ({}) (if t2 {branches})))", random.bindings);
            let holds = value & !Random::X == 0;
            match confirm(&source) {
                Ok(_) => {
                    assert!(holds, "accepted, but `x` can be anything:\n{source}");
                    learned += 1;
                }
                Err(problems) => {
                    assert!(problems.to_string().contains("expected `Int`, got `Any`"), "{source}\n{problems}");
                    // The code of such a branch never runs, which teaches nothing.
                    if holds && value != 0 {
                        missed += 1;
                        if missed <= 5 {
                            println!("missed: {source}");
                        }
                    } else {
                        nothing += 1;
                    }
                }
            }
        }
    }
    println!("{learned} learned, {missed} missed, {nothing} with nothing to learn");
    assert!(learned > 100 && missed * 50 < learned, "{learned} learned, {missed} missed");
}

/// The proofs of a long test, and of tests that are made of each other, must not get large.
#[test]
fn long_tests_are_accepted() {
    for (count, body) in [(1, "x0"), (20, "(+ x0 x19)"), (150, "(+ x0 x149)"), (150, "1")] {
        let params: String = (0..count).map(|number| format!("[x{number} Any] ")).collect();
        let tests: String = (0..count).map(|number| format!("(int? x{number}) ")).collect();
        let source = format!("(define: (f {params}) -> Int (let ((ok (and {tests}))) (if ok {body} 0)))");
        on_a_thread(source).unwrap_or_else(|problems| panic!("{count} tests: {problems}"));
    }
    let (mut params, mut tests) = ("[x0 Any]".to_string(), "(t0 (int? x0))".to_string());
    for number in 1..40 {
        params += &format!(" [x{number} Any]");
        tests += &format!(" (t{number} (and t{0} (int? x{number}) (< x{0} x{number})))", number - 1);
    }
    on_a_thread(format!("(define: (f {params}) -> Int (let* ({tests}) (if t39 (+ x0 x39) 0)))")).unwrap_or_else(|problems| panic!("{problems}"));
}
