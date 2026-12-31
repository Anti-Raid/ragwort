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

/// Nothing checks the values of `make-checked-table`, so only the compiler may write a call of it.
#[test]
fn no_source_can_name_a_compiler_only_intrinsic() {
    for intrinsic in ragwort_common_intrinsics::Intrinsic::ALL {
        if !intrinsic.is_compiler_only() {
            continue;
        }
        let name = intrinsic.name();
        assert_eq!(error(&format!("(rg/intr {name} 1 2)")), (ExpandErrorKind::UnknownIntrinsic, name));
        assert_eq!(error(&format!("(rg/intr/apply {name} '(1 2))")), (ExpandErrorKind::UnknownIntrinsic, name));
    }
    assert!(ragwort_common_intrinsics::Intrinsic::MakeCheckedTable.is_compiler_only());
}

/// Typed code raises an error where an `Int` needs more than 63 bits. It needs no operation of its own for that: `fixnum?` tells whether the result still is one.
#[test]
fn an_overflow_is_an_error_where_the_result_is_tested() {
    let text = "(define-syntax int (syntax-rules () [(_ op a b) (let ((x a) (y b)) (let ((r (op x y))) (if (rg/intr fixnum? r) r (rg/intr out-of-range 'op x y))))]))
        (define max 4611686018427387903) (define min (- -1 max))
        (define-syntax try (syntax-rules () [(_ e) (guard (x [#t (list (error-object-kind x) (error-object-irritants x))]) e)]))
        (define (add a b) (int + a b)) (define (sub a b) (int - a b)) (define (mul a b) (int * a b)) (define (div a b) (int quotient a b))
        (list (try (add max 1)) (add max min) (add (sub max 1) 1) (try (sub min 1)) (sub 0 max) (try (sub 0 min)) (try (mul min -1)) (mul 2305843009213693952 -2)
          (try (mul max max)) (try (div min -1)) (div min 1))";
    let (max, min) = ("4611686018427387903", "-4611686018427387904");
    assert_eq!(
        lite::on_both(text),
        format!(
            "((out-of-range ({max} 1)) -1 {max} (out-of-range ({min} 1)) -{max} (out-of-range (0 {min})) (out-of-range ({min} -1)) {min} \
             (out-of-range ({max} {max})) (out-of-range ({min} -1)) {min})"
        )
    );
}
