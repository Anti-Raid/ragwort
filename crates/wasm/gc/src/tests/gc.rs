use ragwort_types::gc::Value;

use crate::abi::*;
use crate::{
    CORO_NEW, CORO_SUSPENDED, ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_NOT_FOUND, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS,
    ERR_OUT_OF_WORK, ERR_TYPE, ERROR_SENTINEL, OK,
};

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

#[test]
fn heap_base_shadow_stack_tables_strings_and_nums() {
    assert_eq!(gc_init(4 << 20, 2), OK);
    assert_ne!(gc_heap_base(), 0);
    assert_eq!(gc_begin_step(), OK);

    // Shadow stack: push > 64 items to exercise growth, collect, and verify survival.
    for i in 0..80i64 {
        let p = gc_cons(fix(i), fix(i * 2));
        assert_eq!(gc_shadow_push(p), i as i32);
    }
    assert_eq!(gc_shadow_depth(), 80);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);

    let p79 = gc_shadow_get(79);
    assert_eq!(gc_car(p79), fix(79));
    assert_eq!(gc_cdr(p79), fix(158));
    assert_eq!(gc_shadow_pop(80), OK);
    assert_eq!(gc_shadow_depth(), 0);

    // Strings & symbols
    let bv = gc_make_bytevector(5, 0);
    for (i, b) in b"hello".iter().enumerate() {
        assert_eq!(gc_bytevector_set(bv, i as u32, u32::from(*b)), OK);
    }
    let s1 = gc_string_from_bv(bv, 0, 5);
    assert_ne!(s1, ERROR_SENTINEL);
    assert_eq!(gc_string_len(s1), 5);
    assert_eq!(gc_string_byte_len(s1), 5);
    let s2 = gc_string_concat(s1, s1);
    assert_eq!(gc_string_len(s2), 10);
    assert_eq!(gc_string_equal(s1, s1), 1);
    assert_eq!(gc_string_equal(s1, s2), 0);

    let sym1 = gc_intern_symbol(s1);
    let sym2 = gc_intern_symbol(s1);
    assert_ne!(sym1, ERROR_SENTINEL);
    assert_eq!(sym1, sym2);

    // Tables
    let tbl = gc_make_table();
    assert_ne!(tbl, ERROR_SENTINEL);
    assert_eq!(gc_table_len(tbl), 0);
    assert_eq!(gc_table_set(tbl, sym1, fix(42)), OK);
    assert_eq!(gc_table_len(tbl), 1);
    assert_eq!(gc_table_has(tbl, sym1), 1);
    assert_eq!(gc_table_get(tbl, sym1), fix(42));
    assert_eq!(gc_table_delete(tbl, sym1), 1);
    assert_eq!(gc_table_get(tbl, sym1), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_NOT_FOUND as u32);

    // Numbers (bignum promotion + rational division + div-by-zero)
    let big = gc_num_from_i64(i64::MAX);
    let doubled = gc_num_add(big, big);
    assert_ne!(doubled, ERROR_SENTINEL);
    assert_eq!(gc_num_compare(big, doubled), 0); // Less
    let back = gc_num_sub(doubled, big);
    assert_eq!(gc_num_equal(back, big), 1);
    let half = gc_num_div(fix(1), fix(2));
    let one = gc_num_mul(half, fix(2));
    assert_eq!(gc_num_equal(one, fix(1)), 1);
    assert_eq!(gc_num_div(fix(1), fix(0)), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_INVALID_ARG as u32);

    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn boxes_closures_scratch_equality_and_write_barrier() {
    assert_eq!(gc_init(4 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);

    // Boxes
    let b = gc_make_box(fix(1));
    assert_ne!(b, ERROR_SENTINEL);
    assert_eq!(gc_box_get(b), fix(1));
    assert_eq!(gc_box_set(b, fix(99)), OK);
    assert_eq!(gc_box_get(b), fix(99));
    assert_eq!(gc_set_root(0, b), OK);

    // Closures (with upvalue surviving GC)
    let cl = gc_make_closure(7, 2, 2);
    assert_ne!(cl, ERROR_SENTINEL);
    assert_eq!(gc_closure_func(cl), 7);
    assert_eq!(gc_closure_arity(cl), 2);
    assert_eq!(gc_closure_len(cl), 2);
    assert_eq!(gc_closure_set(cl, 0, b), OK);
    assert_eq!(gc_closure_set(cl, 1, fix(42)), OK);
    assert_eq!(gc_closure_get(cl, 1), fix(42));
    assert_eq!(gc_set_root(1, cl), OK);

    // Write barrier smoke test
    assert_eq!(gc_write_barrier(cl, 3, b), OK);

    // Scratch reserve
    assert_ne!(gc_scratch_reserve(32), 0);
    // Out-of-bounds scratch read rejected cleanly
    assert_eq!(gc_string_from_scratch(1024), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_OUT_OF_BOUNDS as u32);

    // eqv? & equal?
    let f0_a = gc_flonum(0.0);
    let f0_b = gc_flonum(0.0);
    assert_eq!(gc_eqv(f0_a, f0_b), 1);
    assert_eq!(gc_eqv(fix(1), gc_flonum(1.0)), 0);
    let p1 = gc_cons(fix(1), gc_cons(fix(2), Value::NULL.to_bits()));
    let p2 = gc_cons(fix(1), gc_cons(fix(2), Value::NULL.to_bits()));
    let p3 = gc_cons(fix(1), gc_cons(fix(3), Value::NULL.to_bits()));
    assert_eq!(gc_eqv(p1, p2), 0);
    assert_eq!(gc_equal(p1, p2), 1);
    assert_eq!(gc_equal(p1, p3), 0);

    let v1 = gc_make_vector(2, p1);
    let v2 = gc_make_vector(2, p2);
    assert_eq!(gc_equal(v1, v2), 1);

    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);

    // Verify closure + boxed upvalue survived collection
    let cl_after = gc_get_root(1);
    let b_after = gc_closure_get(cl_after, 0);
    assert_eq!(gc_box_get(b_after), fix(99));
    assert_eq!(gc_closure_get(cl_after, 1), fix(42));

    gc_reset();
}

#[test]
fn structs_control_objects_externals_tags_and_extended_ops() {
    assert_eq!(gc_init(4 << 20, 6), OK);
    assert_eq!(gc_begin_step(), OK);

    let f_val = Value::FALSE.to_bits();
    let null_val = Value::NULL.to_bits();

    // Structs & subtypes (with sealed + mutable field mask)
    let parent_ty = gc_make_struct_type(fix(1), f_val, fix(100), 2, 0, 0b10); // field 0 immut, field 1 mut
    assert_ne!(parent_ty, ERROR_SENTINEL);
    assert_eq!(gc_struct_type_meta(parent_ty), fix(100));

    let child_ty = gc_make_struct_type(fix(2), parent_ty, f_val, 1, 1, 0b1); // field 2 mut, sealed
    assert_ne!(child_ty, ERROR_SENTINEL);
    // Cannot subtype a sealed struct
    assert_eq!(gc_make_struct_type(fix(3), child_ty, f_val, 0, 0, 0), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_IMMUTABLE as u32);

    let inst = gc_make_struct(child_ty);
    assert_ne!(inst, ERROR_SENTINEL);
    assert_eq!(gc_struct_is(inst, child_ty), 1);
    assert_eq!(gc_struct_is(inst, parent_ty), 1);
    assert_eq!(gc_struct_type(inst), child_ty);
    assert_eq!(gc_struct_init_field(inst, 0, fix(10)), OK);
    assert_eq!(gc_struct_init_field(inst, 1, fix(20)), OK);
    assert_eq!(gc_struct_init_field(inst, 2, fix(30)), OK);
    assert_eq!(gc_struct_ref(inst, 0), fix(10));
    assert_eq!(gc_struct_set(inst, 0, fix(99)), -ERR_IMMUTABLE);
    assert_eq!(gc_struct_set(inst, 1, fix(21)), OK);
    assert_eq!(gc_struct_set(inst, 2, fix(31)), OK);
    assert_eq!(gc_struct_ref(inst, 1), fix(21));
    assert_eq!(gc_struct_ref(inst, 2), fix(31));
    assert_eq!(gc_object_tag(inst), gc_tag_struct());
    assert_eq!(gc_set_root(0, inst), OK);

    // Direct+Resume control objects: Frame, Winder, Continuation, Coroutine, Error
    let frame = gc_make_frame(5, 12, f_val, null_val, 2);
    assert_eq!(gc_frame_func(frame), 5);
    assert_eq!(gc_frame_pc(frame), 12);
    assert_eq!(gc_frame_set(frame, 0, inst), OK);
    assert_eq!(gc_frame_get(frame, 0), inst);
    assert_eq!(gc_object_tag(frame), gc_tag_frame());

    let winder = gc_make_winder(fix(1), fix(2), f_val);
    assert_eq!(gc_winder_before(winder), fix(1));
    assert_eq!(gc_winder_after(winder), fix(2));
    assert_eq!(gc_winder_parent(winder), f_val);

    let k = gc_make_continuation(frame, winder, 1);
    assert_eq!(gc_continuation_frame(k), frame);
    assert_eq!(gc_continuation_winders(k), winder);
    assert_eq!(gc_continuation_consume(k), OK);
    assert_eq!(gc_continuation_consume(k), -ERR_INVALID_ARG); // one-shot already used
    assert_eq!(gc_object_tag(k), gc_tag_continuation());

    let cl = gc_make_closure(9, 0, 0);
    let co = gc_make_coroutine(cl);
    assert_eq!(gc_coroutine_state(co), CORO_NEW as i32);
    assert_eq!(gc_coroutine_set_state(co, CORO_SUSPENDED), OK);
    assert_eq!(gc_coroutine_set_frame(co, frame), OK);
    assert_eq!(gc_coroutine_set_winders(co, winder), OK);
    assert_eq!(gc_coroutine_entry(co), cl);
    assert_eq!(gc_coroutine_frame(co), frame);
    assert_eq!(gc_coroutine_winders(co), winder);
    assert_eq!(gc_object_tag(co), gc_tag_coroutine());
    assert_eq!(gc_set_root(1, co), OK);

    let err = gc_make_error(fix(7), fix(8), null_val, null_val);
    assert_eq!(gc_error_kind(err), fix(7));
    assert_eq!(gc_error_message(err), fix(8));
    assert_eq!(gc_error_irritants(err), null_val);
    assert_eq!(gc_error_traceback(err), null_val);
    assert_eq!(gc_object_tag(err), gc_tag_error());

    // Host external handle
    let ext = gc_make_external(42, 0x1234_5678_9abc_def0);
    assert_eq!(gc_external_kind(ext), 42);
    assert_eq!(gc_external_handle(ext), 0x1234_5678_9abc_def0);
    assert_eq!(gc_object_tag(ext), gc_tag_external());
    assert_eq!(gc_set_root(2, ext), OK);

    // Extended collection, string, and numeric ops
    let v = gc_make_vector(2, fix(5));
    let fv = gc_vector_freeze(v);
    assert_eq!(gc_vector_set(fv, 0, fix(6)), -ERR_IMMUTABLE);

    let tbl = gc_make_table();
    assert_eq!(gc_table_set(tbl, fix(1), fix(10)), OK);
    assert_eq!(gc_table_set(tbl, fix(2), fix(20)), OK);
    let keys = gc_table_keys(tbl);
    assert_eq!(gc_vector_len(keys), 2);
    assert_eq!(gc_table_freeze(tbl), OK);
    assert_eq!(gc_table_set(tbl, fix(3), fix(30)), -ERR_IMMUTABLE);

    let bv = gc_make_bytevector(6, 0);
    for (i, b) in b"abcdef".iter().enumerate() {
        assert_eq!(gc_bytevector_set(bv, i as u32, u32::from(*b)), OK);
    }
    let s = gc_string_from_bv(bv, 0, 6);
    assert_eq!(gc_string_char_at(s, 2), 'c' as i32);
    let sub = gc_string_slice(s, 1, 4);
    assert_eq!(gc_string_len(sub), 3);
    assert_eq!(gc_string_compare(s, sub), 0); // "abcdef" < "bcd"

    assert_eq!(gc_num_quotient(fix(17), fix(5)), fix(3));
    assert_eq!(gc_num_remainder(fix(17), fix(5)), fix(2));
    assert_eq!(gc_num_modulo(fix(-1), fix(5)), fix(4));
    assert_eq!(gc_num_expt(fix(2), fix(10)), fix(1024));
    assert_eq!(gc_num_sqrt(fix(9)), fix(3));
    assert_eq!(gc_num_floor(gc_num_div(fix(7), fix(2))), fix(3));
    assert_eq!(gc_num_ceiling(gc_num_div(fix(7), fix(2))), fix(4));
    assert_eq!(gc_num_truncate(gc_num_div(fix(-7), fix(2))), fix(-3));
    assert_eq!(gc_num_round(gc_num_div(fix(5), fix(2))), fix(2)); // ties to even
    let inexact = gc_num_inexact(fix(5));
    assert_eq!(gc_as_flonum(inexact), 5.0);
    assert_eq!(gc_num_exact(inexact), fix(5));

    // Collect and verify rooted struct, coroutine->frame->struct, and external survive
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);

    let co2 = gc_get_root(1);
    let frame2 = gc_coroutine_frame(co2);
    let inst2 = gc_frame_get(frame2, 0);
    assert_eq!(gc_struct_ref(inst2, 1), fix(21));
    let ext2 = gc_get_root(2);
    assert_eq!(gc_external_handle(ext2), 0x1234_5678_9abc_def0);

    gc_reset();
}

#[test]
fn equal_on_a_cycle_runs_out_of_work() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let first = gc_make_vector(1, Value::NULL.to_bits());
    let second = gc_make_vector(1, Value::NULL.to_bits());
    assert_eq!(gc_vector_set(first, 0, first), OK);
    assert_eq!(gc_vector_set(second, 0, second), OK);
    assert_eq!(gc_set_work(10_000), OK);
    assert_eq!(gc_equal(first, second), -ERR_OUT_OF_WORK);
    assert_eq!(gc_last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(gc_work_left(), 0);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn struct_types_past_the_mask_are_refused() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let no_parent = Value::FALSE.to_bits();
    let parent = gc_make_struct_type(fix(1), no_parent, no_parent, 60, 0, 0);
    assert_ne!(parent, ERROR_SENTINEL);
    assert_ne!(gc_make_struct_type(fix(2), parent, no_parent, 4, 0, 0), ERROR_SENTINEL);
    assert_eq!(gc_make_struct_type(fix(3), parent, no_parent, 5, 0, 0), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_OUT_OF_BOUNDS as u32);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_mask_bit_past_the_own_fields_does_not_reach_a_subtype() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let no_parent = Value::FALSE.to_bits();
    let parent = gc_make_struct_type(fix(1), no_parent, no_parent, 1, 0, 0b10);
    let child = gc_make_struct_type(fix(2), parent, no_parent, 1, 0, 0);
    let instance = gc_make_struct(child);
    assert_eq!(gc_struct_set(instance, 1, fix(5)), -ERR_IMMUTABLE);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}
