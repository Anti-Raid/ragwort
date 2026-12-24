use ragwort_common_types::gc::{Object, Value};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::layout::kind_of_type_in;
use ragwort_common_core::objects::{self, HELD, WeakRef, WeakRefFields};

use crate::test_ops::*;
use crate::abi::*;
use crate::{
    CORO_NEW, ERR_BUSY, ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_NOT_FOUND, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS,
    ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, ERROR_SENTINEL, OK, with_arena_mut,
};

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

/// Interns `name` as a symbol, through a bytevector and a string.
fn sym(name: &str) -> u64 {
    let bytes = make_bytevector(name.len() as u32, 0);
    for (index, byte) in name.bytes().enumerate() {
        assert_eq!(bytevector_set(bytes, index as u32, u32::from(byte)), OK);
    }
    intern_symbol(string_from_bv(bytes, 0, name.len() as u32))
}

/// Makes a list of `items`.
fn list(items: &[u64]) -> u64 {
    let mut made = Value::NULL.to_bits();
    for item in items.iter().rev() {
        made = gc_cons(*item, made);
    }
    made
}

/// Returns whether the kinds of the runtime give an object of type `T` the kind `kind`.
fn has_kind<T: Object>(kind: Kind) -> bool {
    let Some(number) = T::DESC.number else { return false };
    kind_of_type_in(number, &crate::KINDS) == kind
}

#[test]
fn the_runtime_objects_have_their_kinds() {
    assert!(has_kind::<crate::WasmClosure>(Kind::Procedure));
    assert!(has_kind::<crate::WasmContinuation>(Kind::Procedure));
    assert!(has_kind::<crate::WasmCoroutine>(Kind::Coroutine));
    assert!(has_kind::<crate::WasmWinder>(Kind::Object));
    // The common objects have their own kinds.
    assert!(has_kind::<objects::Box>(Kind::Box));
}

#[test]
fn uninitialized_calls_report_not_initialized() {
    gc_reset();
    assert_eq!(gc_collect(), -ERR_NOT_INITIALIZED);
    assert_eq!(crate::last_error(), ERR_NOT_INITIALIZED as u32);
    assert_eq!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_NOT_INITIALIZED as u32);
}

#[test]
fn an_export_that_calls_the_host_shares_the_arena_until_it_returns() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    // A call makes a coroutine, which needs the support module's place in the table.
    assert_eq!(gc_set_support(0), OK);
    assert_eq!(gc_begin_step(), OK);
    let kept = crate::calls::released(|mc| {
        // Exports run nested in the released mutation, as those that a called procedure makes do.
        let pair = gc_cons(fix(1), fix(2));
        assert_ne!(pair, ERROR_SENTINEL);
        // What needs the arena alone waits.
        assert_eq!(gc_collect(), -ERR_BUSY);
        assert_eq!(gc_collect_minor(), -ERR_BUSY);
        assert_eq!(gc_collect_slice(100), -ERR_BUSY);
        assert_eq!(gc_trim(), -ERR_BUSY);
        assert_eq!(gc_end_step(), -ERR_BUSY);
        assert_eq!(gc_begin_step(), -ERR_BUSY);
        assert_eq!(gc_init(2 << 20, 4), -ERR_BUSY);
        gc_reset();
        assert_eq!(crate::last_error(), ERR_BUSY as u32);
        // A native build has no host to run a procedure.
        assert_eq!(crate::calls::call(mc, Value::fixnum(0).expect("a fixnum"), Value::NULL), Err(ERR_NOT_INITIALIZED));
        Ok(pair)
    });
    let Ok(pair) = kept else { panic!("the released mutation failed") };
    assert_eq!(gc_car(pair), fix(1));
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    gc_reset();
    assert_eq!(crate::calls::released(|_| Ok(())), Err(ERR_NOT_INITIALIZED));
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
    set_root(0, p);

    // Vectors
    let v = gc_make_vector(3, fix(7));
    assert_ne!(v, ERROR_SENTINEL);
    assert_eq!(gc_vector_len(v), 3);
    assert_eq!(gc_vector_ref(v, 1), fix(7));
    assert_eq!(gc_vector_set(v, 1, fix(99)), OK);
    assert_eq!(gc_vector_ref(v, 1), fix(99));
    assert_eq!(gc_vector_ref(v, 3), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_BOUNDS as u32);
    set_root(1, v);

    // Bytevectors
    let bv = make_bytevector(4, 0xaa);
    assert_ne!(bv, ERROR_SENTINEL);
    assert_eq!(bytevector_len(bv), 4);
    assert_eq!(bytevector_ref(bv, 2), 0xaa);
    assert_eq!(bytevector_set(bv, 2, 0x42), OK);
    assert_eq!(bytevector_ref(bv, 2), 0x42);
    assert_eq!(bytevector_set(bv, 0, 256), -ERR_OUT_OF_BOUNDS);
    set_root(2, bv);

    // Flonums (inline + boxed special 0.0)
    let f1 = gc_flonum(3.5);
    assert_ne!(f1, ERROR_SENTINEL);
    assert_eq!(gc_as_flonum(f1), 3.5);
    let f0 = gc_flonum(0.0);
    assert_ne!(f0, ERROR_SENTINEL);
    assert_eq!(gc_as_flonum(f0), 0.0);
    set_root(3, f0);

    // Type errors
    assert_eq!(gc_car(fix(5)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_TYPE as u32);

    assert_eq!(gc_end_step(), OK);

    // Full GC + trim preserve all rooted objects
    let majors_before = gc_majors();
    assert_eq!(gc_collect(), OK);
    assert!(gc_majors() > majors_before);
    assert_eq!(gc_trim(), OK);

    let p2 = root(0);
    assert_eq!(gc_car(p2), fix(10));
    assert_eq!(gc_cdr(p2), fix(20));

    let v2 = root(1);
    assert_eq!(gc_vector_ref(v2, 1), fix(99));

    let bv2 = root(2);
    assert_eq!(bytevector_ref(bv2, 2), 0x42);

    let f0_after = root(3);
    assert_eq!(gc_as_flonum(f0_after), 0.0);

    gc_reset();
}

#[test]
fn heap_base_stack_tables_strings_and_nums() {
    assert_eq!(gc_init(4 << 20, 2), OK);
    // `gc_heap_base` returns the low half of a native address, which can be 0, so this checks the whole address.
    assert_ne!(crate::with_arena_mut(0, |rt| rt.arena.words_addr()), 0);
    assert_eq!(gc_begin_step(), OK);

    // The stack: push more items than the main segment holds to exercise growth, collect, and verify survival.
    let count = crate::coroutines::MAIN_SLOTS as i64 + 80;
    for i in 0..count {
        let p = gc_cons(fix(i), fix(i * 2));
        assert_eq!(crate::coroutines::push(p), i as i32);
    }
    assert_eq!(crate::coroutines::depth(), count as usize);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);

    let last = crate::coroutines::slot(count as usize - 1);
    assert_eq!(gc_car(last), fix(count - 1));
    assert_eq!(gc_cdr(last), fix((count - 1) * 2));
    crate::coroutines::pop(count as usize);
    assert_eq!(crate::coroutines::depth(), 0);

    // Strings & symbols
    let bv = make_bytevector(5, 0);
    for (i, b) in b"hello".iter().enumerate() {
        assert_eq!(bytevector_set(bv, i as u32, u32::from(*b)), OK);
    }
    let s1 = string_from_bv(bv, 0, 5);
    assert_ne!(s1, ERROR_SENTINEL);
    assert_eq!(gc_string_len(s1), 5);
    assert_eq!(gc_string_byte_len(s1), 5);
    let s2 = string_concat(s1, s1);
    assert_eq!(gc_string_len(s2), 10);
    assert_eq!(string_equal(s1, s1), 1);
    assert_eq!(string_equal(s1, s2), 0);

    let sym1 = intern_symbol(s1);
    let sym2 = intern_symbol(s1);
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
    assert_eq!(crate::last_error(), ERR_NOT_FOUND as u32);

    // Numbers (bignum promotion + rational division + div-by-zero)
    let big = gc_num_from_i64(i64::MAX);
    let doubled = num_add(big, big);
    assert_ne!(doubled, ERROR_SENTINEL);
    assert_eq!(num_compare(big, doubled), 0); // Less
    let back = num_sub(doubled, big);
    assert_eq!(num_equal(back, big), 1);
    let half = num_div(fix(1), fix(2));
    let one = num_mul(half, fix(2));
    assert_eq!(num_equal(one, fix(1)), 1);
    assert_eq!(num_div(fix(1), fix(0)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_INVALID_ARG as u32);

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
    set_root(0, b);

    // Closures (with upvalue surviving GC)
    let cl = gc_make_closure(7, 2, 2);
    assert_ne!(cl, ERROR_SENTINEL);
    assert_eq!(closure_parts(cl), (7, 2, 2));
    let rest_arity = ragwort_wasm_layout::ARITY_REST | 1;
    let rest_cl = gc_make_closure(8, rest_arity, 0);
    assert_eq!(closure_parts(rest_cl), (8, rest_arity, 0));
    assert_eq!(gc_closure_set(cl, 0, b), OK);
    assert_eq!(gc_closure_set(cl, 1, fix(42)), OK);
    assert_eq!(upvalue(cl, 1), fix(42));
    set_root(1, cl);

    // Write barrier smoke test
    assert_eq!(gc_write_barrier(cl, 3, b), OK);

    // Scratch reserve
    assert_ne!(gc_scratch_reserve(32), 0);
    // Out-of-bounds scratch read rejected cleanly
    assert_eq!(gc_string_from_scratch(1024), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_BOUNDS as u32);

    // eqv? & equal?
    let f0_a = gc_flonum(0.0);
    let f0_b = gc_flonum(0.0);
    assert_eq!(eqv(f0_a, f0_b), 1);
    assert_eq!(eqv(fix(1), gc_flonum(1.0)), 0);
    let p1 = gc_cons(fix(1), gc_cons(fix(2), Value::NULL.to_bits()));
    let p2 = gc_cons(fix(1), gc_cons(fix(2), Value::NULL.to_bits()));
    let p3 = gc_cons(fix(1), gc_cons(fix(3), Value::NULL.to_bits()));
    assert_eq!(eqv(p1, p2), 0);
    assert_eq!(equal(p1, p2), 1);
    assert_eq!(equal(p1, p3), 0);

    let v1 = gc_make_vector(2, p1);
    let v2 = gc_make_vector(2, p2);
    assert_eq!(equal(v1, v2), 1);

    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);

    // Verify closure + boxed upvalue survived collection
    let cl_after = root(1);
    let b_after = upvalue(cl_after, 0);
    assert_eq!(gc_box_get(b_after), fix(99));
    assert_eq!(upvalue(cl_after, 1), fix(42));

    gc_reset();
}

#[test]
fn structs_control_objects_externals_tags_and_extended_ops() {
    assert_eq!(gc_init(4 << 20, 6), OK);
    assert_eq!(gc_begin_step(), OK);

    let f_val = Value::FALSE.to_bits();
    let null_val = Value::NULL.to_bits();

    // Structs & subtypes: the VM's struct types. Field flag 1 is mutable; type flag 2 is sealed.
    let parent_ty = make_struct_type(sym("parent"), f_val, list(&[sym("a"), sym("b")]), list(&[fix(0), fix(1)]), fix(0));
    assert_ne!(parent_ty, ERROR_SENTINEL);
    let meta = gc_make_table();
    assert_eq!(struct_set_meta(parent_ty, meta), OK);

    let child_ty = make_struct_type(sym("child"), parent_ty, list(&[sym("c")]), list(&[fix(1)]), fix(2));
    assert_ne!(child_ty, ERROR_SENTINEL);
    assert_eq!(struct_meta(child_ty), meta);
    // Cannot subtype a sealed struct
    assert_eq!(make_struct_type(sym("grandchild"), child_ty, null_val, null_val, fix(0)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_TYPE as u32);

    let inst = make_struct(child_ty, &[fix(10), fix(20), fix(30)]);
    assert_ne!(inst, ERROR_SENTINEL);
    assert_eq!(gc_struct_is(inst, child_ty), 1);
    assert_eq!(gc_struct_is(inst, parent_ty), 1);
    assert_eq!(struct_type(inst), child_ty);
    assert_eq!(gc_struct_ref(inst, 0), fix(10));
    assert_eq!(struct_set(inst, 0, fix(99)), -ERR_IMMUTABLE);
    assert_eq!(struct_set(inst, 1, fix(21)), OK);
    assert_eq!(struct_set(inst, 2, fix(31)), OK);
    assert_eq!(gc_struct_ref(inst, 1), fix(21));
    assert_eq!(gc_struct_ref(inst, 2), fix(31));
    assert!(is_object::<objects::Struct>(inst));
    set_root(0, inst);

    // Control objects: Winder, Coroutine, Error
    let winder = gc_make_winder(fix(1), fix(2), f_val);
    assert_eq!(winder_parts(winder), (fix(1), fix(2), f_val));
    let holder = gc_make_winder(inst, fix(2), f_val);

    assert_eq!(gc_set_support(0), OK);
    let cl = gc_make_closure(9, 0, 0);
    let co = gc_make_coroutine(cl, 0);
    assert_eq!(coroutine_state(co), CORO_NEW);
    assert_eq!(coroutine_parts(co), (cl, null_val));
    assert!(is_object::<crate::WasmCoroutine>(co));
    set_root(1, holder);

    let irritants = list(&[fix(8)]);
    let err = make_error(fix(7), irritants);
    assert_eq!(gc_error_kind(err), 10);
    assert_eq!(gc_error_message(err), fix(7));
    // `make-error` takes the irritants as arguments and makes a list of its own.
    assert_eq!(equal(gc_error_irritants(err), irritants), 1);
    assert_eq!(error_trace(err), f_val);
    assert!(is_object::<objects::Condition>(err));

    // Host external handle
    let ext = gc_make_external(42, 0x9abc_def0);
    assert_eq!(external_parts(ext), (42, 0x9abc_def0));
    set_root(2, ext);

    // Extended collection, string, and numeric ops
    let v = gc_make_vector(2, fix(5));
    let fv = gc_vector_freeze(v);
    assert_eq!(gc_vector_set(fv, 0, fix(6)), -ERR_IMMUTABLE);

    let tbl = gc_make_table();
    assert_eq!(gc_table_set(tbl, fix(1), fix(10)), OK);
    assert_eq!(gc_table_set(tbl, fix(2), fix(20)), OK);
    let keys = gc_table_keys(tbl);
    assert_eq!(gc_vector_len(keys), 2);
    assert_eq!(table_freeze(tbl), OK);
    assert_eq!(gc_table_set(tbl, fix(3), fix(30)), -ERR_IMMUTABLE);

    // The export for hosts freezes one table of a shape, and leaves the others and the shape as they are.
    let shape = shape_of(&[fix(1), fix(2)]);
    let [frozen, other] = [shaped_table(shape, &[fix(5); 2]), shaped_table(shape, &[fix(5); 2])];
    assert_eq!(gch_table_freeze(frozen), OK);
    assert_eq!(gch_table_freeze(frozen), OK);
    assert_eq!(gc_table_set(frozen, fix(1), fix(30)), -ERR_IMMUTABLE);
    assert_eq!(gc_table_get(frozen, fix(1)), fix(5));
    assert_eq!(gc_table_set(other, fix(1), fix(30)), OK);
    assert_eq!(gc_table_set(shaped_table(shape, &[fix(5); 2]), fix(1), fix(30)), OK);
    let unshaped = gc_make_table();
    assert_eq!(gch_table_freeze(unshaped), OK);
    assert_eq!(gc_table_set(unshaped, fix(1), fix(30)), -ERR_IMMUTABLE);
    assert_eq!(gch_table_freeze(v), -ERR_TYPE);

    let bv = make_bytevector(6, 0);
    for (i, b) in b"abcdef".iter().enumerate() {
        assert_eq!(bytevector_set(bv, i as u32, u32::from(*b)), OK);
    }
    let s = string_from_bv(bv, 0, 6);
    assert_eq!(string_char_at(s, 2), 'c' as i32);
    let sub = string_slice(s, 1, 4);
    assert_eq!(gc_string_len(sub), 3);
    assert_eq!(string_compare(s, sub), 0); // "abcdef" < "bcd"

    assert_eq!(num_quotient(fix(17), fix(5)), fix(3));
    assert_eq!(num_remainder(fix(17), fix(5)), fix(2));
    assert_eq!(num_modulo(fix(-1), fix(5)), fix(4));
    assert_eq!(num_expt(fix(2), fix(10)), fix(1024));
    assert_eq!(num_sqrt(fix(9)), fix(3));
    assert_eq!(num_floor(num_div(fix(7), fix(2))), fix(3));
    assert_eq!(num_ceiling(num_div(fix(7), fix(2))), fix(4));
    assert_eq!(num_truncate(num_div(fix(-7), fix(2))), fix(-3));
    assert_eq!(num_round(num_div(fix(5), fix(2))), fix(2)); // ties to even
    let inexact = num_inexact(fix(5));
    assert_eq!(gc_as_flonum(inexact), 5.0);
    assert_eq!(num_exact(inexact), fix(5));

    // Collect and verify rooted struct, winder->struct, and external survive
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);

    let holder2 = root(1);
    let (inst2, _, _) = winder_parts(holder2);
    assert_eq!(gc_struct_ref(inst2, 1), fix(21));
    let ext2 = root(2);
    assert_eq!(external_parts(ext2), (42, 0x9abc_def0));

    gc_reset();
}

#[test]
fn equal_finds_cycles_and_spends_work() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let first = gc_make_vector(1, Value::NULL.to_bits());
    let second = gc_make_vector(1, Value::NULL.to_bits());
    assert_eq!(gc_vector_set(first, 0, first), OK);
    assert_eq!(gc_vector_set(second, 0, second), OK);
    assert_eq!(gc_set_work(10_000), OK);
    assert_eq!(equal(first, second), 1);
    assert!(gc_work_left() < 10_000);

    let mut long = Value::NULL.to_bits();
    let mut other = Value::NULL.to_bits();
    for number in 0..100 {
        long = gc_cons(fix(number), long);
        other = gc_cons(fix(number), other);
    }
    assert_eq!(gc_set_work(50), OK);
    assert_eq!(equal(long, other), -ERR_OUT_OF_WORK);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(gc_work_left(), 0);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_copy_to_the_scratch_buffer_spends_work_for_each_byte() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let mut long = string_from_bv(make_bytevector(16, u32::from(b'x')), 0, 16);
    while gc_string_byte_len(long) < 2048 {
        long = string_concat(long, long);
    }
    let name = sym("a name");
    assert_eq!(gc_set_work(3000), OK);
    assert_eq!(gc_string_to_scratch(long), 2048);
    assert!(with_arena_mut(false, |rt| rt.scratch.bytes[..2048].iter().all(|&byte| byte == b'x')));
    assert_eq!(gc_work_left(), 3000 - 2048);
    assert_eq!(gc_string_to_scratch(long), -ERR_OUT_OF_WORK);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);

    assert_eq!(gc_set_work(10), OK);
    assert_eq!(gc_symbol_to_scratch(name), 6);
    assert!(with_arena_mut(false, |rt| rt.scratch.bytes.starts_with(b"a name")));
    assert_eq!(gc_work_left(), 4);
    assert_eq!(gc_symbol_to_scratch(name), -ERR_OUT_OF_WORK);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn struct_types_take_more_than_64_fields() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let no = Value::FALSE.to_bits();
    let mut names = Vec::new();
    let mut flags = Vec::new();
    for index in 0..70 {
        names.push(sym(&format!("f{index}")));
        flags.push(fix(i64::from(index == 69)));
    }
    let ty = make_struct_type(sym("wide"), no, list(&names), list(&flags), fix(0));
    let instance = make_struct(ty, &[no; 70]);
    assert_eq!(struct_set(instance, 68, fix(5)), -ERR_IMMUTABLE);
    assert_eq!(struct_set(instance, 69, fix(5)), OK);
    assert_eq!(gc_struct_ref(instance, 69), fix(5));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}
#[test]
fn long_operations_spend_the_shared_allowance() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_ne!(gc_work_addr(), 0);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_set_work(100), OK);
    assert_ne!(gc_make_vector(60, fix(0)), ERROR_SENTINEL);
    assert_eq!(gc_work_left(), 40);
    assert_eq!(gc_make_vector(60, fix(0)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn structs_compare_by_fields_unless_their_type_is_an_identity_type() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let no = Value::FALSE.to_bits();
    let one = list(&[sym("x")]);
    let plain = make_struct_type(sym("plain"), no, one, list(&[fix(0)]), fix(0));
    // Type flag 1 is identity.
    let identity = make_struct_type(sym("identity"), no, one, list(&[fix(0)]), fix(1));
    let below_identity = make_struct_type(sym("below"), identity, Value::NULL.to_bits(), Value::NULL.to_bits(), fix(0));
    for (ty, expected) in [(plain, 1), (identity, 0), (below_identity, 0)] {
        let first = make_struct(ty, &[fix(7)]);
        let second = make_struct(ty, &[fix(7)]);
        assert_eq!(equal(first, second), expected);
    }
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_collection_finds_the_indexes_that_externals_name() {
    const INDEXED: u32 = ragwort_wasm_layout::EXTERNAL_INDEXED;
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_make_external(INDEXED, 0), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_BOUNDS as u32);
    assert_eq!(gc_grow_external_marks(1), OK);
    assert_eq!(indexes(), (vec![], 0));
    set_root(0, gc_make_external(INDEXED, 11));
    assert_ne!(gc_make_external(INDEXED | 3, 22), ERROR_SENTINEL);
    // The number of this one is no index.
    assert_ne!(gc_make_external(3, 33), ERROR_SENTINEL);
    // The header has no room for a larger kind.
    assert_ne!(gc_make_external(INDEXED - 1, 33), ERROR_SENTINEL);
    assert_eq!(gc_make_external(2 * INDEXED, 33), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_BOUNDS as u32);
    assert_eq!(indexes(), (vec![11, 22], 0));
    assert_eq!(gc_grow_external_marks(65), OK);
    assert_eq!(indexes(), (vec![11, 22], 0));
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    let (marked, collections) = indexes();
    assert_eq!(marked, [11]);
    assert!(collections > 0);
    assert_eq!(external_parts(root(0)), (INDEXED, 11));
    gc_reset();
}

/// An external keeps the bit of its index while it is in use, however often making one collects first.
#[test]
fn an_external_keeps_its_index_through_a_second_try() {
    const INDEXED: u32 = ragwort_wasm_layout::EXTERNAL_INDEXED;
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_grow_external_marks(128), OK);
    for number in 0..200_000 {
        let made = gc_make_external(INDEXED, number % 128);
        assert_ne!(made, ERROR_SENTINEL, "external {number}");
        set_root(0, made);
        assert!(crate::with_arena_mut(false, |rt| rt.arena.is_index_marked(u64::from(number % 128))), "external {number}");
    }
    assert!(gc_majors() > 0, "a full collection ran");
    assert_eq!(gc_end_step(), OK);
    crate::reset();
}

/// The arguments of a run are a proper list, or nothing runs.
#[test]
fn a_run_takes_its_arguments_as_a_list() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let one = Value::fixnum(1).unwrap().to_bits();
    for arguments in [one, gc_cons(one, one)] {
        assert_eq!(gc_run_procedure(one, arguments), ERROR_SENTINEL);
        assert_eq!(crate::last_error(), ERR_TYPE as u32);
    }
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// Bytes against the heap fail once they pass its limit, and fit again when the host gives some back. Others never fail.
#[test]
fn a_host_charges_for_what_its_externals_keep() {
    assert_eq!(gc_init(8 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gch_charge(5 << 20, 1), OK);
    assert_eq!(gch_charge(5 << 20, 1), -ERR_OUT_OF_MEMORY);
    assert_eq!(gch_charge(i64::MAX, 1), -ERR_OUT_OF_MEMORY);
    assert_eq!(gch_charge(1 << 40, 0), OK);
    assert_eq!(gch_charge(-(1 << 40), 0), OK);
    assert_eq!(gch_charge(-(5 << 20), 1), OK);
    assert_eq!(gch_charge(5 << 20, 1), OK);
    assert_eq!(gch_charge(i64::MIN, 1), OK);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// The kind and the number of an external.
fn external_parts(external: u64) -> (u32, u32) {
    let parts = with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| {
            let external = ragwort_common_types::external::ExternalRef::of(Value::from_bits(external))?;
            Some((external.kind(mc), external.number(mc)))
        })
    });
    parts.expect("an external")
}

/// The indexes whose bit is set, and the number of collections that have marked.
fn indexes() -> (Vec<u64>, usize) {
    with_arena_mut((Vec::new(), 0), |rt| {
        let len = rt.arena.mark_window().len.get() as u64;
        let mut marked = Vec::new();
        for index in 0..len {
            if rt.arena.is_index_marked(index) {
                marked.push(index);
            }
        }
        (marked, rt.arena.mark_window().cycles.get())
    })
}

#[test]
fn collections_inside_a_long_step_free_its_garbage_and_keep_the_arguments() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    // Nothing else reaches the pair: only each call's own arguments keep it.
    let head = gc_cons(fix(7), fix(8));
    let majors = gc_majors();
    // About eight times the limit, all garbage.
    for _ in 0..(1 << 18) {
        assert_ne!(gc_cons(head, Value::NULL.to_bits()), ERROR_SENTINEL);
    }
    assert!(gc_majors() > majors, "no collection ran inside the step");
    // Had the pair been freed, a newer pair would have reused its memory.
    assert_eq!(gc_car(head), fix(7));
    assert_eq!(gc_cdr(head), fix(8));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn live_data_that_fills_the_arena_runs_out_of_memory_inside_a_step() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    // Live pairs fill memory, so the collections free nothing.
    let mut list = Value::NULL.to_bits();
    loop {
        let made = gc_cons(fix(1), list);
        if made == ERROR_SENTINEL {
            assert_eq!(crate::last_error(), ERR_OUT_OF_MEMORY as u32);
            break;
        }
        list = made;
        set_root(0, list);
    }
    assert_eq!(gc_car(list), fix(1));
    // The step failed an allocation, and the collection at its end freed nothing either, so no step starts.
    assert_eq!(gc_end_step(), -ERR_OUT_OF_MEMORY);
    assert_eq!(gc_begin_step(), -ERR_OUT_OF_MEMORY);
    gc_reset();
}

/// Holds `bits` in root `index` (1 to 7) until [`let_go`], so that the collections of later calls keep it.
fn hold(index: u32, bits: u64) -> u64 {
    assert_ne!(bits, ERROR_SENTINEL);
    set_root(index, bits);
    bits
}

/// Clears roots 0 to 7, so that only the next call's own arguments keep what they held.
fn let_go() {
    for index in 0..8 {
        set_root(index, Value::NULL.to_bits());
    }
}

/// Watches each object in `arguments` with a weak reference in roots 9 to 15, for [`survived`].
fn watch(arguments: &[u64]) {
    for (index, bits) in arguments.iter().enumerate() {
        with_arena_mut((), |rt| {
            rt.arena.mutate(|mc| {
                let value = Value::from_bits(*bits);
                let watcher = match value.object_parts() {
                    Some(_) => Value::object(mc, WeakRef::new(mc, (Some(value), HELD), Value::FALSE).expect("room for a weak reference")),
                    None => Value::NULL,
                };
                assert!(mc.set_host_root(index + 9, watcher));
            });
        });
    }
}

/// A number operation of two numbers, as the tests of [`crate::test_ops`] run it.
type Binary = fn(u64, u64) -> u64;
/// A number operation of one number.
type Unary = fn(u64) -> u64;

/// Asserts that every object that [`watch`] watched is still alive, then stops watching them.
fn survived(name: &str) {
    for index in 9..16 {
        let alive = with_arena_mut(false, |rt| {
            rt.arena.mutate(|mc| match mc.host_root(index).and_then(|watcher| watcher.downcast::<WeakRef>(mc)) {
                Some(weak) => weak.target(mc).0.is_some(),
                None => true,
            })
        });
        assert!(alive, "{name}: argument {} died", index - 8);
        set_root(index as u32, Value::NULL.to_bits());
    }
}

/// Keeps `bits` in root 0 and makes garbage, so that memory which a collection freed is used again.
fn churn(bits: u64) -> u64 {
    assert_ne!(bits, ERROR_SENTINEL);
    set_root(0, bits);
    for _ in 0..32 {
        assert_ne!(gc_cons(fix(0), fix(0)), ERROR_SENTINEL);
    }
    bits
}

/// Returns whether `bits` is an object rather than an immediate value.
fn boxed(bits: u64) -> bool {
    Value::from_bits(bits).object_parts().is_some()
}

/// Makes the pair `(n . n+1)`.
fn numbered(n: i64) -> u64 {
    gc_cons(fix(n), fix(n + 1))
}

fn is_numbered(bits: u64, n: i64) -> bool {
    gc_car(bits) == fix(n) && gc_cdr(bits) == fix(n + 1)
}

/// Makes a string of `len` copies of `byte`.
fn repeated(byte: u32, len: u32) -> u64 {
    string_from_bv(make_bytevector(len, byte), 0, len)
}

/// Every allocating call collects first, and its arguments are held by nothing else. A call that does not keep one of
/// them frees it: its weak reference is cleared, and the garbage made after the call may reuse its memory.
#[test]
fn every_allocating_call_keeps_its_arguments_through_a_collection() {
    assert_eq!(gc_init(1 << 20, 16), OK);
    assert_eq!(gc_begin_step(), OK);
    crate::stress_collections(true);
    let majors = gc_majors();
    let no = Value::FALSE.to_bits();

    let (head, tail) = (hold(1, numbered(10)), hold(2, numbered(20)));
    let_go();
    watch(&[head, tail]);
    let made = gc_cons(head, tail);
    survived("cons");
    churn(made);
    assert!(is_numbered(gc_car(made), 10) && is_numbered(gc_cdr(made), 20), "cons");

    let fill = hold(1, numbered(30));
    let_go();
    watch(&[fill]);
    let made = gc_make_vector(3, fill);
    survived("make_vector");
    churn(made);
    assert!(is_numbered(gc_vector_ref(made, 2), 30), "make_vector");

    let vector = hold(1, gc_make_vector(2, hold(2, numbered(40))));
    let_go();
    watch(&[vector]);
    let made = gc_vector_freeze(vector);
    survived("vector_freeze");
    churn(made);
    assert!(is_numbered(gc_vector_ref(made, 1), 40), "vector_freeze");

    let (table, key, val) = (hold(1, gc_make_table()), hold(2, numbered(50)), hold(3, numbered(60)));
    let_go();
    watch(&[table, key, val]);
    assert_eq!(gc_table_set(table, key, val), OK);
    survived("table_set");
    churn(table);
    assert!(is_numbered(key, 50) && is_numbered(gc_table_get(table, key), 60), "table_set");

    let table = hold(1, gc_make_table());
    assert_eq!(gc_table_set(table, hold(2, numbered(70)), fix(1)), OK);
    let_go();
    watch(&[table]);
    let made = gc_table_keys(table);
    survived("table_keys");
    churn(made);
    assert!(is_numbered(gc_vector_ref(made, 0), 70), "table_keys");

    let bytes = hold(1, make_bytevector(3, 65));
    let_go();
    watch(&[bytes]);
    let made = string_from_bv(bytes, 0, 3);
    survived("string_from_bv");
    churn(made);
    assert!(gc_string_len(made) == 3 && string_char_at(made, 2) == 65, "string_from_bv");

    let (left, right) = (hold(1, repeated(65, 300)), hold(2, repeated(66, 200)));
    let_go();
    watch(&[left, right]);
    let made = string_concat(left, right);
    survived("string_concat");
    churn(made);
    assert!(gc_string_len(made) == 500 && string_char_at(made, 0) == 65 && string_char_at(made, 499) == 66, "string_concat");

    let text = hold(1, string_concat(hold(2, repeated(65, 100)), hold(3, repeated(66, 100))));
    let_go();
    watch(&[text]);
    let made = string_slice(text, 90, 110);
    survived("string_slice");
    churn(made);
    assert!(gc_string_len(made) == 20 && string_char_at(made, 0) == 65 && string_char_at(made, 19) == 66, "string_slice");

    let text = hold(1, repeated(67, 50));
    let_go();
    watch(&[text]);
    let made = intern_symbol(text);
    survived("intern_symbol");
    churn(made);
    assert_eq!(eqv(made, intern_symbol(repeated(67, 50))), 1, "intern_symbol");

    let held = hold(1, numbered(80));
    let_go();
    watch(&[held]);
    let made = gc_make_box(held);
    survived("make_box");
    churn(made);
    assert!(is_numbered(gc_box_get(made), 80), "make_box");

    let parent = hold(1, make_struct_type(hold(2, sym("parent")), no, hold(3, list(&[sym("a")])), hold(4, list(&[fix(1)])), fix(0)));
    let names = hold(2, list(&[hold(3, sym("b")), hold(4, sym("c"))]));
    let (flags, name) = (hold(3, list(&[fix(1), fix(1)])), hold(4, sym("child")));
    let_go();
    watch(&[name, parent, names, flags]);
    let made = make_struct_type(name, parent, names, flags, fix(0));
    survived("make_struct_type");
    churn(made);
    let inst = hold(1, make_struct(made, &[fix(0), fix(1), fix(2)]));
    assert_eq!(gc_struct_is(inst, parent), 1, "make_struct_type");
    assert_eq!(struct_set(inst, 2, fix(9)), OK, "make_struct_type");
    let field = hold(2, numbered(90));
    let_go();
    watch(&[made, field]);
    let made = make_struct(made, &[fix(3), fix(4), field]);
    survived("make_struct");
    churn(made);
    assert!(is_numbered(gc_struct_ref(made, 2), 90), "make_struct");

    let (before, after, parent) = (hold(1, numbered(100)), hold(2, numbered(110)), hold(3, gc_make_winder(fix(1), fix(2), no)));
    let_go();
    watch(&[before, after, parent]);
    let winder = gc_make_winder(before, after, parent);
    survived("make_winder");
    churn(winder);
    let (before, after, parent) = winder_parts(winder);
    assert!(is_numbered(before, 100) && is_numbered(after, 110), "make_winder");
    assert_eq!(winder_parts(parent).0, fix(1), "make_winder");

    let (message, irritants) = (hold(1, repeated(68, 40)), hold(2, list(&[hold(3, numbered(120))])));
    let_go();
    // `make-error` copies the irritants into a list of its own, so only the message must stay alive.
    watch(&[message]);
    let made = make_error(message, irritants);
    survived("make_error");
    churn(made);
    assert_eq!(string_char_at(gc_error_message(made), 39), 68, "make_error");
    assert!(is_numbered(gc_car(gc_error_irritants(made)), 120), "make_error");

    let (message, irritants) = (hold(1, repeated(68, 40)), hold(2, list(&[hold(3, numbered(120))])));
    let calls = hold(4, list(&[list(&[no, hold(5, repeated(69, 40)), fix(3)])]));
    let_go();
    watch(&[message, irritants, calls]);
    let made = gc_make_error_object(2, message, irritants, calls);
    survived("make_error_object");
    churn(made);
    assert_eq!(string_char_at(gc_error_message(made), 39), 68, "make_error_object");
    assert!(is_numbered(gc_car(gc_error_irritants(made)), 120), "make_error_object");
    let call = gc_car(gc_error_traceback(made));
    assert_eq!(string_char_at(gc_car(gc_cdr(call)), 39), 69, "make_error_object");

    let target = hold(1, numbered(130));
    let_go();
    watch(&[target]);
    let made = make_weak(target);
    survived("make_weak");
    // The weak reference alone does not keep the pair, so root 1 holds it during the garbage.
    hold(1, target);
    churn(made);
    assert!(is_numbered(weak_get(made), 130), "make_weak");

    let (table, key, val) = (hold(1, make_ephemeron_table()), hold(2, numbered(140)), hold(3, numbered(150)));
    let_go();
    watch(&[table, key, val]);
    assert_eq!(ephemeron_set(table, key, val), OK, "ephemeron_set");
    survived("ephemeron_set");
    hold(1, key);
    churn(table);
    assert!(is_numbered(ephemeron_get(table, key), 150), "ephemeron_set");
    let_go();
    // The entry lives only while its key does.
    hold(2, key);
    watch(&[table]);
    let made = ephemeron_entries(table);
    survived("ephemeron_entries");
    churn(made);
    assert!(is_numbered(gc_vector_ref(made, 0), 140) && is_numbered(gc_vector_ref(made, 1), 150), "ephemeron_entries");

    let (builder, added) = (hold(1, make_string_builder(4)), hold(2, repeated(69, 30)));
    let_go();
    watch(&[builder, added]);
    let made = string_builder_add(builder, 0, added);
    survived("string_builder_add");
    churn(made);
    assert_eq!(string_char_at(string_builder_to_string(made, 30), 29), 69, "string_builder_add");

    let builder = hold(1, string_builder_add(hold(1, make_string_builder(8)), 0, hold(2, repeated(70, 8))));
    let_go();
    watch(&[builder]);
    let made = string_builder_to_string(builder, 8);
    survived("string_builder_to_string");
    churn(made);
    assert_eq!(string_char_at(made, 7), 70, "string_builder_to_string");

    let (buffer, added) = (hold(1, make_string_buffer(2)), hold(2, repeated(71, 20)));
    let_go();
    watch(&[buffer, added]);
    assert_eq!(string_buffer_add(buffer, added), OK, "string_buffer_add");
    survived("string_buffer_add");
    churn(buffer);
    assert_eq!(string_buffer_len(buffer), 20, "string_buffer_add");
    let_go();
    watch(&[buffer]);
    let made = string_buffer_to_string(buffer);
    survived("string_buffer_to_string");
    churn(made);
    assert_eq!(string_char_at(made, 19), 71, "string_buffer_to_string");

    assert_eq!(gc_set_support(0), OK);
    let entry = hold(1, gc_make_closure(9, 0, 0));
    let_go();
    watch(&[entry]);
    let made = gc_make_coroutine(entry, 0);
    survived("make_coroutine");
    churn(made);
    assert_eq!(closure_parts(coroutine_parts(made).0).0, 9, "make_coroutine");

    // Large flonums and bignums are objects, so the number operations keep theirs too.
    let scale = 2f64.powi(900);
    let cases: [(Binary, f64, f64, f64, &str); 4] = [
        (num_add, 1.5 * scale, 2.25 * scale, 3.75 * scale, "num_add"),
        (num_sub, 1.5 * scale, 2.25 * scale, -0.75 * scale, "num_sub"),
        (num_mul, 1.5 * scale, 2.0 * scale, 3.0 * scale * scale, "num_mul"),
        (num_div, 3.0 * scale, 2.0 * scale, 1.5, "num_div"),
    ];
    for (operation, left, right, expected, name) in cases {
        let (left, right) = (hold(1, gc_flonum(left)), hold(2, gc_flonum(right)));
        assert!(boxed(left) && boxed(right), "{name}");
        let_go();
        watch(&[left, right]);
        let made = operation(left, right);
        survived(name);
        churn(made);
        assert_eq!(num_equal(made, gc_flonum(expected)), 1, "{name}");
    }
    let cases: [(Binary, i64, &str); 4] = [
        (num_quotient, 7, "num_quotient"),
        (num_remainder, 7, "num_remainder"),
        (num_modulo, 7, "num_modulo"),
        (num_expt, 2, "num_expt"),
    ];
    for (operation, right, name) in cases {
        let left = hold(1, gc_num_from_i64(i64::MAX));
        assert!(boxed(left), "{name}");
        // Made last, so no collection runs before root 0 holds it.
        let expected = match name {
            "num_quotient" => gc_num_from_i64(i64::MAX / 7),
            "num_expt" => num_mul(left, left),
            _ => fix(i64::MAX % 7),
        };
        let_go();
        // Root 0 holds the expected number until the result replaces it there, after the comparison.
        set_root(0, expected);
        watch(&[left]);
        let made = operation(left, fix(right));
        survived(name);
        assert_eq!(num_equal(made, expected), 1, "{name}");
        churn(made);
    }
    let cases: [(Unary, f64, f64, &str); 6] = [
        (num_sqrt, 16.0 * scale, 4.0 * 2f64.powi(450), "num_sqrt"),
        (num_floor, scale, scale, "num_floor"),
        (num_ceiling, scale, scale, "num_ceiling"),
        (num_truncate, -scale, -scale, "num_truncate"),
        (num_round, scale, scale, "num_round"),
        (num_exact, scale, scale, "num_exact"),
    ];
    for (operation, value, expected, name) in cases {
        let value = hold(1, gc_flonum(value));
        assert!(boxed(value), "{name}");
        let_go();
        watch(&[value]);
        let made = operation(value);
        survived(name);
        churn(made);
        assert_eq!(num_equal(made, gc_flonum(expected)), 1, "{name}");
    }
    let value = hold(1, gc_num_from_i64(i64::MAX));
    let_go();
    watch(&[value]);
    let made = num_inexact(value);
    survived("num_inexact");
    churn(made);
    assert_eq!(gc_as_flonum(made), i64::MAX as f64, "num_inexact");

    // The stack grows while it holds values that nothing else reaches.
    let count = crate::coroutines::MAIN_SLOTS + 8;
    for index in 0..count {
        let held = hold(1, numbered(index as i64));
        let_go();
        watch(&[held]);
        assert_eq!(crate::coroutines::push(held), index as i32, "stack push");
        survived("stack push");
    }
    churn(Value::NULL.to_bits());
    for index in 0..count {
        assert!(is_numbered(crate::coroutines::slot(index), index as i64), "stack push");
    }
    crate::coroutines::pop(count);

    assert!(gc_majors() > majors + 100, "the calls did not collect");
    crate::stress_collections(false);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_weak_reference_lets_its_target_die() {
    assert_eq!(gc_init(1 << 20, 2), OK);
    assert_eq!(gc_begin_step(), OK);
    let (held, dropped) = (gc_cons(fix(1), fix(2)), gc_cons(fix(3), fix(4)));
    set_root(0, held);
    let (strong, weak) = (make_weak(held), make_weak(dropped));
    let plain = make_weak(fix(5));
    set_root(1, list(&[strong, weak, plain]));
    assert!(is_object::<WeakRef>(weak));
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    let weaks = root(1);
    let (strong, weak, plain) = (gc_car(weaks), gc_car(gc_cdr(weaks)), gc_car(gc_cdr(gc_cdr(weaks))));
    assert_eq!(gc_car(weak_get(strong)), fix(1));
    assert_eq!(weak_get(weak), Value::NIL.to_bits());
    // A fixnum never dies.
    assert_eq!(weak_get(plain), fix(5));
    assert_eq!(weak_get(fix(5)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_TYPE as u32);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn an_ephemeron_entry_lives_only_while_its_key_does() {
    assert_eq!(gc_init(1 << 20, 2), OK);
    assert_eq!(gc_begin_step(), OK);
    let table = make_ephemeron_table();
    set_root(0, table);
    assert!(is_object::<objects::EphemeronTable>(table));
    let (kept, dropped) = (gc_cons(fix(1), fix(2)), gc_cons(fix(3), fix(4)));
    set_root(1, kept);
    // Each value refers to its own key, which must not keep the key alive.
    assert_eq!(ephemeron_set(table, kept, gc_cons(kept, fix(10))), OK);
    assert_eq!(ephemeron_set(table, dropped, gc_cons(dropped, fix(20))), OK);
    assert_eq!(ephemeron_len(table), 2);
    assert_eq!(ephemeron_has(table, dropped), 1);
    assert_eq!(ephemeron_get(table, fix(9)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_NOT_FOUND as u32);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    let (table, kept) = (root(0), root(1));
    assert_eq!(ephemeron_len(table), 1);
    assert_eq!(gc_cdr(ephemeron_get(table, kept)), fix(10));
    let entries = ephemeron_entries(table);
    assert_eq!(gc_vector_len(entries), 2);
    assert_eq!(gc_vector_ref(entries, 0), kept);
    assert_eq!(ephemeron_delete(table, kept), 1);
    assert_eq!(ephemeron_delete(table, kept), 0);
    assert_eq!(ephemeron_has(table, kept), 0);
    assert_eq!(ephemeron_len(gc_make_table()), -ERR_TYPE);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn string_builders_keep_their_first_bytes_and_buffers_append_in_place() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let (accent, ex) = (Value::char('\u{e9}').to_bits(), Value::char('x').to_bits());
    let text = repeated(65, 3);
    let builder = make_string_builder(8);
    assert!(is_object::<objects::StringBuilder>(builder));
    assert_eq!(string_builder_length_after(0, text), 3);
    assert_eq!(string_builder_length_after(3, accent), 5);
    assert_eq!(string_builder_add(builder, 0, text), builder);
    // Appending at the end writes in place.
    assert_eq!(string_builder_add(builder, 3, accent), builder);
    // Appending at an earlier length copies, so the first builder keeps its bytes.
    let other = string_builder_add(builder, 3, ex);
    assert_ne!(other, builder);
    let (first, second) = (string_builder_to_string(builder, 5), string_builder_to_string(other, 4));
    assert_eq!((gc_string_len(first), string_char_at(first, 3)), (4, 0xe9));
    assert_eq!((gc_string_len(second), string_char_at(second, 3)), (4, i32::from(b'x')));
    // A length inside a character would cut it in two.
    assert_eq!(string_builder_to_string(builder, 4), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_BOUNDS as u32);

    let buffer = make_string_buffer(0);
    assert!(is_object::<objects::StringBuffer>(buffer));
    assert_eq!(string_buffer_add(buffer, text), OK);
    assert_eq!(string_buffer_add(buffer, accent), OK);
    assert_eq!(string_buffer_len(buffer), 4);
    let made = string_buffer_to_string(buffer);
    assert_eq!(string_buffer_add(buffer, ex), OK);
    // Adding to the buffer did not change the string made before.
    assert_eq!((gc_string_len(made), string_buffer_len(buffer)), (4, 5));
    assert_eq!(string_buffer_len(builder), -ERR_TYPE);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// The host stores young values into a root table that is older than they are, with no barrier: during a step, while a
/// major collection marks, and before an evacuation. The collector scans and fixes the table every time, so each value
/// survives, and the slot follows it when it moves.
#[test]
fn values_stored_directly_in_the_root_table_survive_minors_majors_and_evacuation() {
    // Room for a copy of every page, which evacuating them all needs.
    assert_eq!(gc_init(8 << 20, 2), OK);
    assert_eq!(gc_grow_roots(40), OK);
    // The table is now older than anything made below.
    assert_eq!(gc_collect(), OK);
    let slot = 32;

    // A young value, then a minor collection.
    assert_eq!(gc_begin_step(), OK);
    let young = numbered(1);
    set_root(slot as u32, young);
    watch(&[young]);
    assert_eq!(gc_end_step(), OK);
    let minors = gc_minors();
    assert_eq!(gc_collect_minor(), OK);
    assert!(gc_minors() > minors, "no minor collection ran");
    assert_eq!(gc_begin_step(), OK);
    survived("minor");
    churn(Value::NULL.to_bits());
    assert!(is_numbered(root(slot as u32), 1), "minor");
    assert_eq!(gc_end_step(), OK);

    // A value stored while a major collection marks, after the table was scanned once.
    let majors = gc_majors();
    assert_eq!(gc_collect_slice(64), OK);
    assert!(with_arena_mut(false, |rt| rt.arena.phase() != ragwort_common_types::gc::Phase::Idle), "no major is marking");
    assert_eq!(gc_begin_step(), OK);
    let marked = numbered(2);
    set_root(slot as u32, marked);
    watch(&[marked]);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert!(gc_majors() > majors, "no major collection ran");
    assert_eq!(gc_begin_step(), OK);
    survived("major");
    churn(Value::NULL.to_bits());
    assert!(is_numbered(root(slot as u32), 2), "major");
    assert_eq!(gc_end_step(), OK);

    // An evacuation moves the value, and the slot follows it.
    assert_eq!(gc_begin_step(), OK);
    // Garbage first, so the value lands on lines claimed since the last sweep, which an evacuation takes.
    for _ in 0..4096 {
        assert_ne!(gc_cons(fix(0), fix(0)), ERROR_SENTINEL);
    }
    let moved = numbered(3);
    set_root(slot as u32, moved);
    assert_eq!(gc_end_step(), OK);
    let before = root(slot as u32);
    with_arena_mut(None, |rt| rt.alone().map(|arena| arena.set_evacuate_all(true)));
    assert_eq!(gc_collect(), OK);
    with_arena_mut(None, |rt| rt.alone().map(|arena| arena.set_evacuate_all(false)));
    assert_eq!(gc_begin_step(), OK);
    churn(Value::NULL.to_bits());
    let after = root(slot as u32);
    assert_ne!(after, before, "the evacuation moved nothing");
    assert!(is_numbered(after, 3), "evacuation");
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn every_export_clears_the_last_error_word_and_a_failure_sets_it() {
    let address = gc_last_error_addr();
    assert_eq!(gc_init(1 << 20, 4), OK);
    assert_eq!(gc_last_error_addr(), address, "the word stays where it is");
    let pair = gc_cons(fix(1), fix(2));
    // A failure, then a call whose answer is NaN: the NaN is the answer, so the word is 0.
    assert_eq!(gc_car(fix(1)), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_TYPE as u32);
    let nan = gc_flonum(f64::NAN);
    assert_eq!(crate::last_error(), OK as u32);
    assert_eq!(gc_car(fix(1)), ERROR_SENTINEL);
    assert!(gc_as_flonum(nan).is_nan());
    assert_eq!(crate::last_error(), OK as u32);
    // A failure, then a call that returns a value.
    assert!(gc_as_flonum(pair).is_nan());
    assert_eq!(crate::last_error(), ERR_TYPE as u32);
    assert_eq!(gc_car(pair), fix(1));
    assert_eq!(crate::last_error(), OK as u32);
    // A failure, then an export that cannot fail.
    assert_eq!(gc_car(fix(1)), ERROR_SENTINEL);
    gc_heap_base();
    assert_eq!(crate::last_error(), OK as u32);
    gc_reset();
}

/// Makes a value of the kind `case` from the first `len` bytes of the scratch buffer.
fn from_scratch(case: &str, len: u32) -> u64 {
    match case {
        "string" => gc_string_from_scratch(len),
        "symbol" => gc_intern_from_scratch(len),
        "shape" | "strings" => {
            // One text that takes the rest of the bytes.
            with_arena_mut((), |rt| rt.scratch.bytes[..4].copy_from_slice(&(len - 4).to_le_bytes()));
            if case == "shape" {
                return gch_shape_from_scratch(1, len);
            }
            let first = gch_strings_from_scratch(1, len);
            if first < 0 {
                return ERROR_SENTINEL;
            }
            with_arena_mut((), |rt| rt.stacks.pop(1));
            first as u64
        }
        _ => gc_bytevector_from_scratch(len, 0),
    }
}

#[test]
fn large_texts_from_the_scratch_buffer_fit_once_garbage_is_freed() {
    const LARGE: u32 = 7000 << 10;
    for case in ["string", "symbol", "bytevector", "shape", "strings"] {
        assert_eq!(gc_init(8 << 20, 1), OK);
        assert_eq!(gc_begin_step(), OK);
        assert_ne!(gc_scratch_reserve(LARGE), 0);
        with_arena_mut((), |rt| rt.scratch.bytes.fill(b'a'));
        // Nothing holds what a round makes. The small text is too little garbage for a call to ask for a collection first.
        for round in 0..6 {
            assert_ne!(from_scratch(case, 900_000), ERROR_SENTINEL, "{case}, round {round}");
            assert_ne!(from_scratch(case, LARGE), ERROR_SENTINEL, "{case}, round {round}");
        }
        assert_eq!(gc_end_step(), OK);
        gc_reset();
    }
}

#[test]
fn pages_full_of_garbage_make_room_for_a_large_string() {
    assert_eq!(gc_init(8 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_ne!(gc_scratch_reserve(4 << 20), 0);
    with_arena_mut((), |rt| rt.scratch.bytes.fill(b'a'));
    // The characters of a large string are kept outside the pages, so it needs the budget of the pages that are free again.
    for _ in 0..200_000 {
        assert_ne!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
    }
    for round in 0..3 {
        assert_ne!(gc_string_from_scratch(4 << 20), ERROR_SENTINEL, "round {round}");
    }
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}
