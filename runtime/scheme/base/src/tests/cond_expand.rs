//! Tests of `cond-expand` and `(features)`.

use super::modules::module_in;
use super::*;
use crate::cond_expand::FEATURES;

#[test]
fn cond_expand_picks_the_first_clause_that_holds() {
    assert_eq!(eval("(cond-expand (ragwort 'here) (else 'elsewhere))"), "here");
    assert_eq!(eval("(cond-expand (nowhere 1) (ragwort 2) (ratios 3))"), "2");
    assert_eq!(eval("(cond-expand (nowhere 1) (else 2 3))"), "3");
    // `r7rs` would promise the whole standard.
    assert_eq!(eval("(cond-expand (r7rs 1) (else 2))"), "2");
}

/// Returns `#t` or `#f`: whether `requirement` holds.
fn holds(requirement: &str) -> String {
    eval(&format!("(cond-expand ({requirement} #t) (else #f))"))
}

#[test]
fn requirements_combine() {
    for requirement in [
        "(and)", "(and ragwort ratios)", "(or nowhere ragwort)", "(not nowhere)", "(not (or))", "(and ragwort (not (and ragwort nowhere)))",
        "(library scheme/table)", "(library \"scheme/table\")", "(or (library nowhere) (library scheme/list))",
    ] {
        assert_eq!(holds(requirement), "#t", "{requirement}");
    }
    // `else` is a word of its own only at the start of a clause. The name of a library in R7RS can be a list.
    for requirement in ["(or)", "(and ragwort nowhere)", "(or nowhere elsewhere)", "(not ragwort)", "(library nowhere)", "(library (scheme base))", "(and else)"] {
        assert_eq!(holds(requirement), "#f", "{requirement}");
    }
}

#[test]
fn a_clause_holds_definitions_and_requires() {
    assert_eq!(eval("(cond-expand (ragwort (define x 1) (define (f) (+ x 1))) (else (define x 10))) (list x (f))"), "(1 2)");
    assert_eq!(eval("(cond-expand (ragwort (define-syntax two (syntax-rules () ((_) 2))))) (two)"), "2");
    assert_eq!(eval("(define (f) (cond-expand (ragwort (define x 1) (define y 2))) (+ x y)) (f)"), "3");
    let mut arena = arena();
    module_in(&mut arena, "lib", "(provide twice) (define (twice x) (* 2 x))").unwrap().unwrap();
    let text = "(cond-expand ((library lib) (require lib)) (else (define (twice x) 'none))) (twice 4)";
    assert_eq!(module_in(&mut arena, "main", text).unwrap().unwrap(), "8");
}

/// A program can ask for a library inside a procedure too, where `require` is not allowed.
#[test]
fn a_library_requirement_works_in_an_expression() {
    assert_eq!(eval("(define (f) (cond-expand ((library scheme/table) 'tables) (else 'none))) (f)"), "tables");
}

#[test]
fn the_other_clauses_are_not_expanded() {
    assert_eq!(eval("(cond-expand (nowhere (rg/intr no-such-intrinsic) (lambda) (require nowhere)) (ragwort 1) (else (if)))"), "1");
}

#[test]
fn without_a_clause_that_holds_nothing_is_left() {
    assert_eq!(eval("(cond-expand (nowhere (define x 1))) (cond-expand) (define x 2) x"), "2");
    assert_eq!(eval("(define (f) (cond-expand (nowhere (define x 1))) 3) (f)"), "3");
    // Where a value is needed, that is an error.
    assert_eq!(error("(define x (cond-expand (nowhere 1)))"), (BadSyntax, "(cond-expand (nowhere 1))"));
}

/// The words of a requirement are compared by name, so neither a definition nor a missing library changes them.
#[test]
fn requirements_do_not_depend_on_bindings() {
    assert_eq!(eval("(define (not x) x) (define ragwort #f) (define library 1) (cond-expand ((and (not nowhere) (library scheme/core) ragwort) 1) (else 2))"), "1");
    let mut repl = arena();
    let bare = "(cond-expand ((and (not nowhere) (library scheme/core)) 4) (else 5))";
    let Outcome::Ran { last, .. } = repl.runtime.load_source("bare", &[("bare", bare)], &repl.libraries, &[], LOAD_FUEL).expect("a load") else {
        panic!("the module does not load");
    };
    assert_eq!(repl.runtime.print(&last, true), "4");
}

#[test]
fn a_macro_can_make_a_cond_expand() {
    let text = "(define-syntax when-here (syntax-rules () ((_ feature form ...) (cond-expand (feature form ...) (else 'no)))))
                (list (when-here ragwort 1 2) (when-here nowhere 1 2))";
    assert_eq!(eval(text), "(2 no)");
}

#[test]
fn wrong_requirements_are_errors() {
    for (text, place) in [
        ("(cond-expand ())", "()"),
        ("(cond-expand ragwort)", "ragwort"),
        ("(cond-expand (else 1) (ragwort 2))", "(else 1)"),
        ("(cond-expand ((not) 1))", "(not)"),
        ("(cond-expand ((not ragwort ratios) 1))", "(not ragwort ratios)"),
        ("(cond-expand ((library) 1))", "(library)"),
        ("(cond-expand ((library 5) 1))", "5"),
        ("(cond-expand ((version 3) 1))", "(version 3)"),
        ("(cond-expand (5 1))", "5"),
        ("(rg/features 1)", "(rg/features 1)"),
    ] {
        assert_eq!(error(text), (BadSyntax, place), "{text}");
    }
}

/// An untrusted program can nest requirements as deeply as it likes.
#[test]
fn requirements_nest_to_any_depth() {
    let depth = 20_000;
    let text = format!("(cond-expand ({}ragwort{} 1) (else 2))", "(not ".repeat(depth), ")".repeat(depth));
    assert_eq!(eval(&text), "1");
}

#[test]
fn features_lists_what_cond_expand_finds() {
    assert_eq!(eval("(features)"), format!("({})", FEATURES.join(" ")));
    let tests: String = FEATURES.iter().map(|feature| format!("(cond-expand ({feature} #t) (else '{feature})) ")).collect();
    assert_eq!(eval(&format!("(list {tests})")), format!("({})", ["#t"; FEATURES.len()].join(" ")));
}

/// What appendix B of R7RS promises for each standard name in the list.
#[test]
fn the_features_are_true() {
    // `exact-closed`: exact operations but `/` give exact results, however large.
    assert_eq!(eval("(list (exact? (* (expt 10 30) (expt 10 30))) (exact? (- 0 (expt 2 100))))"), "(#t #t)");
    // `exact-complex`
    assert_eq!(eval("(let ((z (make-rectangular 1 2))) (list (exact? z) (* z z)))"), "(#t -3+4i)");
    // `ratios`
    assert_eq!(eval("(list (/ 1 3) (exact? (/ 1 3)) (+ (/ 1 3) (/ 2 3)))"), "(1/3 #t 1)");
    // `ieee-float`
    assert_eq!(eval("(list (+ 0.1 0.2) (/ 1.0 0.0) (/ -1.0 0.0) (nan? (- (/ 1.0 0.0) (/ 1.0 0.0))))"), "(0.30000000000000004 +inf.0 -inf.0 #t)");
    // `full-unicode`: every character but the surrogates, with the case mappings of Unicode.
    assert_eq!(eval("(list (char->integer (integer->char #x10FFFF)) (string-length (string (integer->char #x1F600))) (string-upcase \"straße\"))"), "(1114111 1 \"STRASSE\")");
}
