//! Tests of the forms that call primitives: `rg/intr` and `rg/intr/apply`.

use super::*;

#[test]
fn rg_intr_calls_intrinsics() {
    assert_eq!(eval("(list (rg/intr car (cons 1 2)) (rg/intr + 1 2 3) (rg/intr/apply + 1 '(2 3)))"), "(1 6 6)");
    assert_eq!(eval("(define (first p) (rg/intr car p)) (first '(4 5))"), "4");
}

#[test]
fn rg_intr_makes_requests() {
    assert_eq!(eval("(list (rg/intr apply + '(1 2)) (rg/intr call/cc (lambda (k) (k 5))) (rg/intr apply + 3 '(4)))"), "(3 5 7)");
}

#[test]
fn rg_intr_rejects_unknown_names() {
    assert_eq!(error("(rg/intr nope 1)"), (ExpandErrorKind::UnknownIntrinsic, "nope"));
    // A compiler-only intrinsic or request is unknown, as are names that are not identifiers.
    assert_eq!(error("(rg/intr struct-ref 1 2 3)"), (ExpandErrorKind::UnknownIntrinsic, "struct-ref"));
    assert_eq!(error("(rg/intr take-values 1 (lambda () 1))"), (ExpandErrorKind::UnknownIntrinsic, "take-values"));
    assert_eq!(error("(rg/intr/apply take-values 1 (lambda () 1) '())"), (ExpandErrorKind::UnknownIntrinsic, "take-values"));
    // A program cannot make up the calls of a raise.
    assert_eq!(error("(rg/intr raise-again 1 '())"), (ExpandErrorKind::UnknownIntrinsic, "raise-again"));
    assert_eq!(error("(rg/intr caught-trace)"), (ExpandErrorKind::UnknownIntrinsic, "caught-trace"));
    assert_eq!(error("(rg/intr 5)"), (ExpandErrorKind::BadSyntax, "5"));
    assert!(matches!(error("(rg/intr car 1 2)").0, ExpandErrorKind::Arity { got: 2, .. }));
    assert!(matches!(error("(rg/intr call/cc 1 2)").0, ExpandErrorKind::Arity { got: 2, .. }));
    // `rg/req` and `rg/req/apply` are gone: `rg/intr` names requests too.
    assert_eq!(error("(rg/req apply + '(1))"), (ExpandErrorKind::Unbound, "rg/req"));
    assert_eq!(error("(rg/req/apply co/yield '(1))"), (ExpandErrorKind::Unbound, "rg/req/apply"));
}

/// `rg/intr` looks a name up among intrinsics, machine operations and requests, so a request cannot share a name with the others.
#[test]
fn request_names_are_not_intrinsic_or_machine_op_names() {
    for &request in ragwort_compiler::front::Request::ALL {
        for intrinsic in ragwort_common_intrinsics::Intrinsic::ALL {
            assert_ne!(request.name(), intrinsic.name(), "a request and an intrinsic share a name");
        }
        for &op in ragwort_compiler::front::MachineOp::ALL {
            assert_ne!(request.name(), op.name(), "a request and a machine operation share a name");
        }
    }
}

#[test]
fn rg_intr_apply_spreads_only_rest_list_requests() {
    for name in [
        "raise", "call/cc", "call/ec", "with-mark", "receive", "collect", "co/resume-error", "co/close", "co/reset", "apply", "debug-info",
        "debug-traceback",
    ] {
        let text = format!("(rg/intr/apply {name} '(1))");
        assert_eq!(error(&text), (ExpandErrorKind::NoSpread, name));
    }
    // Their procedures spread them with `apply` instead.
    assert_eq!(eval("(rg/guard e (apply raise '(5)) e)"), "5");
    assert_eq!(eval("(rg/intr with-mark 'k 1 apply list '(2 3))"), "(2 3)");
    assert_eq!(eval("(rg/intr collect apply values '(1 2))"), "(1 2)");
    assert_eq!(eval("(let ((co (make-coroutine (lambda xs (co/yield xs))))) (rg/intr/apply co/resume co 1 '(2)))"), "(1 2)");
}
