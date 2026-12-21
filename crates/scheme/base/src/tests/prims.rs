//! Tests of the forms that call primitives: `rg/intr`, `rg/intr/apply`, `rg/req` and `rg/req/apply`.

use super::*;

#[test]
fn rg_intr_calls_intrinsics() {
    assert_eq!(eval("(list (rg/intr car (cons 1 2)) (rg/intr + 1 2 3) (rg/intr/apply + 1 '(2 3)))"), "(1 6 6)");
    assert_eq!(eval("(define (first p) (rg/intr car p)) (first '(4 5))"), "4");
}

#[test]
fn rg_req_makes_requests() {
    assert_eq!(eval("(list (rg/req apply + '(1 2)) (rg/req call/cc (lambda (k) (k 5))) (rg/req apply + 3 '(4)))"), "(3 5 7)");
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
}

#[test]
fn rg_req_apply_spreads_only_rest_list_requests() {
    for name in [
        "raise", "call/cc", "call/ec", "call/1cc", "with-mark", "receive", "collect", "co/resume-error", "co/close", "co/reset", "apply", "debug-info",
        "debug-traceback",
    ] {
        let text = format!("(rg/req/apply {name} '(1))");
        assert_eq!(error(&text), (ExpandErrorKind::NoSpread, name));
    }
    // Their procedures spread them with `apply` instead.
    assert_eq!(eval("(rg/guard e (apply raise '(5)) e)"), "5");
    assert_eq!(eval("(rg/req with-mark 'k 1 apply list '(2 3))"), "(2 3)");
    assert_eq!(eval("(rg/req collect apply values '(1 2))"), "(1 2)");
    assert_eq!(eval("(let ((co (make-coroutine (lambda xs (co/yield xs))))) (rg/req/apply co/resume co 1 '(2)))"), "(1 2)");
}
