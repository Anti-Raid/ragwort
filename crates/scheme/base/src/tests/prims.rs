//! Tests of the forms that call primitives: `rg/intr`, `rg/intr/apply`, `rg/req` and `rg/req/apply`.

use super::*;

#[test]
fn rg_intr_calls_intrinsics() {
    assert_eq!(eval("(list (rg/intr car (cons 1 2)) (rg/intr + 1 2 3) (rg/intr/apply + 1 '(2 3)))"), "(1 6 6)");
    assert_eq!(eval("(define (first p) (rg/intr car p)) (first '(4 5))"), "4");
}

#[test]
fn rg_req_makes_requests() {
    assert_eq!(eval("(list (rg/req apply + '(1 2)) (rg/req call/cc (lambda (k) (k 5))) (rg/req/apply apply + (list '(3 4))))"), "(3 5 7)");
}

#[test]
fn each_form_names_only_its_own_kind() {
    assert_eq!(error("(rg/intr apply + '(1))"), (ExpandErrorKind::UnknownIntrinsic, "apply"));
    assert_eq!(error("(rg/intr/apply call/cc '())"), (ExpandErrorKind::UnknownIntrinsic, "call/cc"));
    assert_eq!(error("(rg/req car '(1))"), (ExpandErrorKind::UnknownRequest, "car"));
    assert_eq!(error("(rg/req/apply car '((1)))"), (ExpandErrorKind::UnknownRequest, "car"));
    assert_eq!(error("(rg/intr nope 1)"), (ExpandErrorKind::UnknownIntrinsic, "nope"));
    // A compiler-only intrinsic is unknown, as are names that are not identifiers.
    assert_eq!(error("(rg/intr struct-ref 1 2 3)"), (ExpandErrorKind::UnknownIntrinsic, "struct-ref"));
    assert_eq!(error("(rg/intr 5)"), (ExpandErrorKind::BadSyntax, "5"));
    assert!(matches!(error("(rg/intr car 1 2)").0, ExpandErrorKind::Arity { got: 2, .. }));
    // A host function needs the module to be loaded with it.
    assert_eq!(error("(rg/host nope)"), (ExpandErrorKind::UnknownHost, "nope"));
}
