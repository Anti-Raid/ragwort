use ragwort_types::gc::Value;

use crate::abi::*;
use crate::{ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS, ERR_TYPE, ERROR_SENTINEL, OK};

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

#[test]
fn uninitialized_calls_report_not_initialized() {
    gc_reset();
    assert_eq!(gc_collect(), -ERR_NOT_INITIALIZED);
    assert_eq!(gc_last_error(), ERR_NOT_INITIALIZED as u32);
    assert_eq!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_NOT_INITIALIZED as u32);
}

#[test]
fn pairs_vectors_bytevectors_flonums_and_gc_cycle() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_limit_bytes(), 2 << 20);
    assert_eq!(gc_begin_step(), OK);

    // Pairs
    let p = gc_cons(fix(10), fix(20));
    assert_ne!(p, ERROR_SENTINEL);
    assert_eq!(gc_car(p), fix(10));
    assert_eq!(gc_cdr(p), fix(20));
    assert_eq!(gc_set_root(0, p), OK);

    // Vectors
    let v = gc_make_vector(3, fix(7));
    assert_ne!(v, ERROR_SENTINEL);
    assert_eq!(gc_vector_len(v), 3);
    assert_eq!(gc_vector_ref(v, 1), fix(7));
    assert_eq!(gc_vector_set(v, 1, fix(99)), OK);
    assert_eq!(gc_vector_ref(v, 1), fix(99));
    assert_eq!(gc_vector_ref(v, 3), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_OUT_OF_BOUNDS as u32);
    assert_eq!(gc_set_root(1, v), OK);

    // Bytevectors
    let bv = gc_make_bytevector(4, 0xaa);
    assert_ne!(bv, ERROR_SENTINEL);
    assert_eq!(gc_bytevector_len(bv), 4);
    assert_eq!(gc_bytevector_ref(bv, 2), 0xaa);
    assert_eq!(gc_bytevector_set(bv, 2, 0x42), OK);
    assert_eq!(gc_bytevector_ref(bv, 2), 0x42);
    assert_eq!(gc_bytevector_set(bv, 0, 256), -ERR_INVALID_ARG);
    assert_eq!(gc_set_root(2, bv), OK);

    // Flonums (inline + boxed special 0.0)
    let f1 = gc_flonum(3.5);
    assert_ne!(f1, ERROR_SENTINEL);
    assert_eq!(gc_as_flonum(f1), 3.5);
    let f0 = gc_flonum(0.0);
    assert_ne!(f0, ERROR_SENTINEL);
    assert_eq!(gc_as_flonum(f0), 0.0);
    assert_eq!(gc_set_root(3, f0), OK);

    // Type errors
    assert_eq!(gc_car(fix(5)), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_TYPE as u32);

    // Root bounds
    assert_eq!(gc_get_root(4), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_OUT_OF_BOUNDS as u32);

    assert_eq!(gc_end_step(), OK);

    // Full GC + trim preserve all rooted objects
    let majors_before = gc_majors();
    assert_eq!(gc_collect(), OK);
    assert!(gc_majors() > majors_before);
    assert_eq!(gc_trim(), OK);

    let p2 = gc_get_root(0);
    assert_eq!(gc_car(p2), fix(10));
    assert_eq!(gc_cdr(p2), fix(20));

    let v2 = gc_get_root(1);
    assert_eq!(gc_vector_ref(v2, 1), fix(99));

    let bv2 = gc_get_root(2);
    assert_eq!(gc_bytevector_ref(bv2, 2), 0x42);

    let f0_after = gc_get_root(3);
    assert_eq!(gc_as_flonum(f0_after), 0.0);

    gc_reset();
}
