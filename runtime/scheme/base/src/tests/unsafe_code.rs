//! Tests of `rg/unsafe` and `rg/danger`.

use ragwort::host::{CompilerOptions, Tier};

use super::lite::written;
use super::modules::module_in;
use super::*;

/// The options of a host that runs no unsafe code.
const STRICT: CompilerOptions = CompilerOptions { no_unsafe: true, ..CompilerOptions::DEFAULT };

/// Returns what the error of `text` says.
fn refused(repl: &mut Repl, text: &str, options: &CompilerOptions) -> String {
    match order::load_own(repl, text, *options) {
        Outcome::Failed(error) => repl.runtime.problem(&error).message,
        _ => panic!("{text} loads"),
    }
}

#[test]
fn the_host_chooses_the_version() {
    let mut repl = arena();
    for (text, fast, safe) in [
        ("(rg/unsafe 'fast 'safe)", "fast", "safe"),
        ("(rg/unsafe (rg/intr dummy-unsafe 'fast) 'safe)", "fast", "safe"),
        ("(rg/unsafe (rg/intr/apply dummy-unsafe (list 'fast)) 'safe)", "fast", "safe"),
        // Only the version that is used runs.
        ("(define x 0) (rg/unsafe (set! x (+ x 1)) (set! x (+ x 10))) x", "1", "10"),
        ("(define (f n) (rg/unsafe (if (= n 0) 'fast (f (- n 1))) (if (= n 0) 'safe (f (- n 1))))) (f 100000)", "fast", "safe"),
        // The code of a macro is in the block too, and a procedure in the block stays allowed.
        ("(define-syntax-rule (raw x) (rg/intr dummy-unsafe x)) (rg/unsafe (raw 'fast) 'safe)", "fast", "safe"),
        ("(define f (rg/unsafe (lambda (x) (let ((y (rg/intr dummy-unsafe x))) y)) (lambda (x) 'safe))) (f 'fast)", "fast", "safe"),
        ("(rg/unsafe (list (rg/unsafe (rg/intr dummy-unsafe 1) 2) (rg/intr dummy-unsafe 3)) 'safe)", "(1 3)", "safe"),
        ("(rg/danger (+ 1 2))", "3", "3"),
    ] {
        for (options, expected) in [(CompilerOptions::DEFAULT, fast), (STRICT, safe)] {
            for tier in [Tier::Compiled, Tier::Bytecode] {
                assert_eq!(written(&mut repl, "main", text, &CompilerOptions { tier, ..options }), expected, "{text} with {options:?}");
            }
        }
    }
}

#[test]
fn unsafe_code_has_its_place() {
    let mut repl = arena();
    let (outside, nested) = ("unsafe intrinsic outside of rg/unsafe", "the safe version in rg/unsafe cannot contain rg/unsafe");
    let missing = "rg/unsafe needs a safe version: (rg/unsafe fast safe)";
    for (text, message) in [
        ("(rg/intr dummy-unsafe 1)", outside),
        ("(rg/intr/apply dummy-unsafe '(1))", outside),
        ("(rg/danger (rg/intr dummy-unsafe 1))", outside),
        ("(rg/unsafe 1 (rg/intr dummy-unsafe 1))", outside),
        // The block ends, also an inner one.
        ("(list (rg/unsafe (rg/intr dummy-unsafe 1) 1) (rg/intr dummy-unsafe 2))", outside),
        ("(rg/unsafe 1 2) (rg/intr dummy-unsafe 2)", outside),
        ("(rg/unsafe 1 (rg/unsafe 2 3))", nested),
        ("(rg/unsafe 1)", missing),
        ("(define-syntax-rule (raw x) (rg/unsafe x)) (raw 1)", missing),
        ("(rg/unsafe)", "bad syntax"),
        ("(rg/unsafe 1 2 3)", "bad syntax"),
        ("(rg/danger)", "bad syntax"),
        ("(rg/unsafe (define x 1) 1)", "definition not allowed in expression context"),
        // The version that is not used is checked too.
        ("(rg/unsafe 1 missing)", "undefined identifier"),
    ] {
        assert_eq!(refused(&mut repl, text, &CompilerOptions::DEFAULT), message, "{text}");
    }
    assert_eq!(refused(&mut repl, "(rg/unsafe missing 1)", &STRICT), "undefined identifier");
}

/// A procedure or macro of another module keeps its own blocks, and gives its caller no rights.
#[test]
fn modules_keep_their_blocks() {
    let mut repl = arena();
    let lib = "(provide raw read) (define-syntax-rule (raw x) (rg/unsafe (rg/intr dummy-unsafe x) x)) (define (read x) (rg/unsafe (rg/intr dummy-unsafe x) x))";
    assert!(module_in(&mut repl, "lib", lib).expect("it loads").is_ok());
    assert_eq!(module_in(&mut repl, "main", "(require lib) (list (raw 1) (read 2))"), Ok(Ok("(1 2)".into())));
    assert_eq!(refused(&mut repl, "(require lib) (list (raw 1) (rg/intr dummy-unsafe 2))", &CompilerOptions::DEFAULT), "unsafe intrinsic outside of rg/unsafe");
}
