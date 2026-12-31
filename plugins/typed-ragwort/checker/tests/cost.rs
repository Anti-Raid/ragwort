//! Checking takes time in proportion to the size of the program, and no program makes it overflow the stack.

mod common;

use std::time::{Duration, Instant};

use ragwort_typechk::{Checked, Problems};

fn nested(open: &str, close: &str, inner: &str, count: usize) -> String {
    format!("{}{inner}{}", open.repeat(count), close.repeat(count))
}

/// Checks `source` on a thread with the stack of a main program. An optimized build needs less than 400 KB, one without
/// optimizations up to ten times as much.
fn check_source(source: &str) -> Result<Checked, Problems> {
    let source = source.to_string();
    let thread = std::thread::Builder::new().stack_size(8 << 20).spawn(move || ragwort_typechk::check_source(&source));
    thread.expect("a thread").join().expect("the checker never panics")
}

/// Far more than any of these programs needs, and far less than one whose cost doubles with each step.
#[track_caller]
fn checks_quickly(source: &str) {
    let start = Instant::now();
    let checked = check_source(source);
    assert!(start.elapsed() < Duration::from_secs(5), "{:?} for {} bytes", start.elapsed(), source.len());
    if let Err(problems) = checked {
        panic!("{problems}");
    }
}

#[test]
fn nesting_does_not_double_the_cost() {
    let mut pairs = String::from("(define: (f) -> Any (let* ((x0 (cons 1 2))");
    for index in 1..=50 {
        pairs.push_str(&format!(" (x{index} (cons x{} x{}))", index - 1, index - 1));
    }
    checks_quickly(&format!("{pairs}) x50))"));
    checks_quickly(&format!("(define: (f) -> Any {})", nested("(cons 1 ", ")", "1", 150)));
    checks_quickly(&format!("(define: x {})", nested("(cons 1 ", ")", "1", 60)));
    checks_quickly(&format!("(define: (f) -> Int {})", nested("(let l ((i 0)) ", ")", "1", 90)));
    checks_quickly(&format!("(define: x {})", nested("(+ 1 (let l ((i 0)) ", "))", "1", 60)));
    checks_quickly(&format!("(define: [xs (List Int)] {})", nested("(reverse ", ")", "'(1 2 3)", 150)));
    checks_quickly(&format!("(define: (f [x Any]) -> Int (if {} x 0))", nested("(and (int? x) ", ")", "#t", 90)));
    let mut tests = String::from("(define: (f [x Any]) -> Int (let* ((t0 (int? x))");
    for index in 1..=90 {
        tests.push_str(&format!(" (t{index} (or t{} t{}))", index - 1, index - 1));
    }
    checks_quickly(&format!("{tests}) (if t90 1 0)))"));
}

#[test]
fn many_definitions_and_clauses() {
    let mut functions = String::new();
    for index in 0..5_000 {
        functions.push_str(&format!("(define: (f{index} [x Int]) -> Int (if (< x 1) (let ((y (+ x 1))) y) (f{} x)))\n", index / 2));
    }
    checks_quickly(&functions);
    let mut clauses = String::from("(define: (f [x Int]) -> Int (cond");
    for index in 0..2_000 {
        clauses.push_str(&format!(" ((= x {index}) {index})"));
    }
    checks_quickly(&format!("{clauses} (else 0)))"));
    let mut variables = String::from("(define: (f [x0 Int]) -> Int");
    for index in 1..2_000 {
        variables.push_str(&format!(" (define x{index} (+ x{} 1))", index - 1));
    }
    checks_quickly(&format!("{variables} x1999)"));
}

#[test]
fn code_nested_too_deeply_is_an_error() {
    for source in [
        nested("(f ", ")", "1", 100_000),
        format!("(define: (f [x Int]) -> Int {})", nested("(+ 1 ", ")", "x", 100_000)),
        nested("'", "", "a", 100_000),
        nested("#;", "", "a", 100_000),
        format!("(define: (f [x {}]) -> Int 1)", nested("(List ", ")", "Int", 199)),
    ] {
        let problems = check_source(&source).expect_err("nested too deeply");
        assert!(problems.to_string().contains("nested too deeply"), "{problems}");
    }
}

#[test]
fn ordinary_depth_is_fine() {
    checks_quickly(&format!("(define: (f [x Int]) -> Int {})", nested("(+ 1 ", ")", "x", 150)));
}
