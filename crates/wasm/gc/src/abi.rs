//! Exported `extern "C"` Wasm ABI shims for `ragwort_wasm_gc.wasm`.
//!
//! Contains no `unsafe` blocks — `#![allow(unsafe_code)]` is only needed for Rust 2024's
//! `#[unsafe(no_mangle)]` export attribute.

#![allow(unsafe_code)]

// ---------------------------------------------------------------------------
// Lifecycle, steps, roots, shadow stack, scratch, write barrier, tags
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub extern "C" fn gc_init(limit_bytes: u32, roots: u32) -> i32 {
    crate::init(limit_bytes, roots)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_heap_base() -> u32 {
    crate::heap_base()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_reset() {
    crate::reset();
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_last_error() -> u32 {
    crate::last_error()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_used_bytes() -> u32 {
    crate::used_bytes()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_limit_bytes() -> u32 {
    crate::limit_bytes()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_majors() -> u64 {
    crate::majors()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_minors() -> u64 {
    crate::minors()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_begin_step() -> i32 {
    crate::begin_step()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_end_step() -> i32 {
    crate::end_step()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_collect() -> i32 {
    crate::collect()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_collect_minor() -> i32 {
    crate::collect_minor()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_collect_slice(work: u32) -> i32 {
    crate::collect_slice(work)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_set_work(limit: u64) -> i32 {
    crate::set_work(limit)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_work_left() -> u64 {
    crate::work_left()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_trim() -> i32 {
    crate::trim()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_get_root(index: u32) -> u64 {
    crate::get_root(index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_set_root(index: u32, bits: u64) -> i32 {
    crate::set_root(index, bits)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_shadow_push(bits: u64) -> i32 {
    crate::shadow_push(bits)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_shadow_pop(count: u32) -> i32 {
    crate::shadow_pop(count)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_shadow_get(index: u32) -> u64 {
    crate::shadow_get(index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_shadow_set(index: u32, bits: u64) -> i32 {
    crate::shadow_set(index, bits)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_shadow_depth() -> u32 {
    crate::shadow_depth()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_scratch_reserve(len: u32) -> u32 {
    crate::scratch_reserve(len)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_from_scratch(len: u32) -> u64 {
    crate::string_from_scratch(len)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_intern_from_scratch(len: u32) -> u64 {
    crate::intern_from_scratch(len)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_write_barrier(owner: u64, slot_offset: u32, value: u64) -> i32 {
    crate::write_barrier(owner, slot_offset, value)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_object_tag(bits: u64) -> i32 {
    crate::object_tag(bits)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_box() -> i32 {
    crate::control::tag_box()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_closure() -> i32 {
    crate::control::tag_closure()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_struct() -> i32 {
    crate::control::tag_struct()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_frame() -> i32 {
    crate::control::tag_frame()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_continuation() -> i32 {
    crate::control::tag_continuation()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_coroutine() -> i32 {
    crate::control::tag_coroutine()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_error() -> i32 {
    crate::control::tag_error()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_tag_external() -> i32 {
    crate::control::tag_external()
}

// ---------------------------------------------------------------------------
// Collections, strings, symbols, equality
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub extern "C" fn gc_cons(head: u64, tail: u64) -> u64 {
    crate::collections::cons(head, tail)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_car(pair: u64) -> u64 {
    crate::collections::car(pair)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_cdr(pair: u64) -> u64 {
    crate::collections::cdr(pair)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_vector(len: u32, fill: u64) -> u64 {
    crate::collections::make_vector(len, fill)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_vector_len(vec: u64) -> i32 {
    crate::collections::vector_len(vec)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_vector_ref(vec: u64, index: u32) -> u64 {
    crate::collections::vector_ref(vec, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_vector_set(vec: u64, index: u32, val: u64) -> i32 {
    crate::collections::vector_set(vec, index, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_vector_freeze(vec: u64) -> u64 {
    crate::collections::vector_freeze(vec)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_bytevector(len: u32, fill: u32) -> u64 {
    crate::collections::make_bytevector(len, fill)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_bytevector_len(bv: u64) -> i32 {
    crate::collections::bytevector_len(bv)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_bytevector_ref(bv: u64, index: u32) -> i32 {
    crate::collections::bytevector_ref(bv, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_bytevector_set(bv: u64, index: u32, byte: u32) -> i32 {
    crate::collections::bytevector_set(bv, index, byte)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_table() -> u64 {
    crate::collections::make_table()
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_table_len(table: u64) -> i32 {
    crate::collections::table_len(table)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_table_get(table: u64, key: u64) -> u64 {
    crate::collections::table_get(table, key)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_table_has(table: u64, key: u64) -> i32 {
    crate::collections::table_has(table, key)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_table_set(table: u64, key: u64, val: u64) -> i32 {
    crate::collections::table_set(table, key, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_table_delete(table: u64, key: u64) -> i32 {
    crate::collections::table_delete(table, key)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_table_freeze(table: u64) -> i32 {
    crate::collections::table_freeze(table)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_table_keys(table: u64) -> u64 {
    crate::collections::table_keys(table)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_from_bv(bv: u64, start: u32, end: u32) -> u64 {
    crate::collections::string_from_bv(bv, start, end)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_len(s: u64) -> i32 {
    crate::collections::string_len(s)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_byte_len(s: u64) -> i32 {
    crate::collections::string_byte_len(s)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_equal(a: u64, b: u64) -> i32 {
    crate::collections::string_equal(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_compare(a: u64, b: u64) -> i32 {
    crate::collections::string_compare(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_concat(a: u64, b: u64) -> u64 {
    crate::collections::string_concat(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_char_at(s: u64, index: u32) -> i32 {
    crate::collections::string_char_at(s, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_string_slice(s: u64, start: u32, end: u32) -> u64 {
    crate::collections::string_slice(s, start, end)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_intern_symbol(s: u64) -> u64 {
    crate::collections::intern_symbol(s)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_eqv(a: u64, b: u64) -> i32 {
    crate::collections::eqv(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_equal(a: u64, b: u64) -> i32 {
    crate::collections::equal(a, b)
}

// ---------------------------------------------------------------------------
// Numbers
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub extern "C" fn gc_flonum(val: f64) -> u64 {
    crate::nums::flonum(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_as_flonum(val: u64) -> f64 {
    crate::nums::as_flonum(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_from_i64(n: i64) -> u64 {
    crate::nums::num_from_i64(n)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_add(a: u64, b: u64) -> u64 {
    crate::nums::num_add(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_sub(a: u64, b: u64) -> u64 {
    crate::nums::num_sub(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_mul(a: u64, b: u64) -> u64 {
    crate::nums::num_mul(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_div(a: u64, b: u64) -> u64 {
    crate::nums::num_div(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_equal(a: u64, b: u64) -> i32 {
    crate::nums::num_equal(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_compare(a: u64, b: u64) -> i32 {
    crate::nums::num_compare(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_quotient(a: u64, b: u64) -> u64 {
    crate::nums::num_quotient(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_remainder(a: u64, b: u64) -> u64 {
    crate::nums::num_remainder(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_modulo(a: u64, b: u64) -> u64 {
    crate::nums::num_modulo(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_expt(a: u64, b: u64) -> u64 {
    crate::nums::num_expt(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_sqrt(a: u64) -> u64 {
    crate::nums::num_sqrt(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_floor(a: u64) -> u64 {
    crate::nums::num_floor(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_ceiling(a: u64) -> u64 {
    crate::nums::num_ceiling(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_truncate(a: u64) -> u64 {
    crate::nums::num_truncate(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_round(a: u64) -> u64 {
    crate::nums::num_round(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_inexact(a: u64) -> u64 {
    crate::nums::num_inexact(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_num_exact(a: u64) -> u64 {
    crate::nums::num_exact(a)
}

// ---------------------------------------------------------------------------
// Boxes, closures, structs/subtypes, Direct+Resume control objects, externals
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_box(val: u64) -> u64 {
    crate::control::make_box(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_box_get(b: u64) -> u64 {
    crate::control::box_get(b)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_box_set(b: u64, val: u64) -> i32 {
    crate::control::box_set(b, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_closure(func_idx: u32, arity: u32, upvalues: u32) -> u64 {
    crate::control::make_closure(func_idx, arity, upvalues)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_closure_func(cl: u64) -> i32 {
    crate::control::closure_func(cl)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_closure_arity(cl: u64) -> i32 {
    crate::control::closure_arity(cl)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_closure_len(cl: u64) -> i32 {
    crate::control::closure_len(cl)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_closure_get(cl: u64, index: u32) -> u64 {
    crate::control::closure_get(cl, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_closure_set(cl: u64, index: u32, val: u64) -> i32 {
    crate::control::closure_set(cl, index, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_struct_type(name: u64, parent: u64, meta: u64, field_count: u32, sealed: u32, mutable_mask: u64) -> u64 {
    crate::control::make_struct_type(name, parent, meta, field_count, sealed, mutable_mask)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_struct(ty: u64) -> u64 {
    crate::control::make_struct(ty)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_struct_type(inst: u64) -> u64 {
    crate::control::struct_type(inst)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_struct_type_meta(ty: u64) -> u64 {
    crate::control::struct_type_meta(ty)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_struct_is(inst: u64, ty: u64) -> i32 {
    crate::control::struct_is(inst, ty)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_struct_ref(inst: u64, index: u32) -> u64 {
    crate::control::struct_ref(inst, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_struct_set(inst: u64, index: u32, val: u64) -> i32 {
    crate::control::struct_set(inst, index, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_struct_init_field(inst: u64, index: u32, val: u64) -> i32 {
    crate::control::struct_init_field(inst, index, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_frame(func_idx: u32, resume_pc: u32, parent: u64, marks: u64, locals: u32) -> u64 {
    crate::control::make_frame(func_idx, resume_pc, parent, marks, locals)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_frame_func(frame: u64) -> i32 {
    crate::control::frame_func(frame)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_frame_pc(frame: u64) -> i32 {
    crate::control::frame_pc(frame)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_frame_parent(frame: u64) -> u64 {
    crate::control::frame_parent(frame)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_frame_marks(frame: u64) -> u64 {
    crate::control::frame_marks(frame)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_frame_get(frame: u64, index: u32) -> u64 {
    crate::control::frame_get(frame, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_frame_set(frame: u64, index: u32, val: u64) -> i32 {
    crate::control::frame_set(frame, index, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_winder(before: u64, after: u64, parent: u64) -> u64 {
    crate::control::make_winder(before, after, parent)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_winder_before(w: u64) -> u64 {
    crate::control::winder_before(w)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_winder_after(w: u64) -> u64 {
    crate::control::winder_after(w)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_winder_parent(w: u64) -> u64 {
    crate::control::winder_parent(w)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_continuation(frame: u64, winders: u64, one_shot: u32) -> u64 {
    crate::control::make_continuation(frame, winders, one_shot)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_continuation_frame(k: u64) -> u64 {
    crate::control::continuation_frame(k)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_continuation_winders(k: u64) -> u64 {
    crate::control::continuation_winders(k)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_continuation_consume(k: u64) -> i32 {
    crate::control::continuation_consume(k)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_coroutine(entry: u64) -> u64 {
    crate::control::make_coroutine(entry)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_coroutine_state(co: u64) -> i32 {
    crate::control::coroutine_state(co)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_coroutine_set_state(co: u64, state: u32) -> i32 {
    crate::control::coroutine_set_state(co, state)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_coroutine_entry(co: u64) -> u64 {
    crate::control::coroutine_entry(co)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_coroutine_frame(co: u64) -> u64 {
    crate::control::coroutine_frame(co)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_coroutine_set_frame(co: u64, frame: u64) -> i32 {
    crate::control::coroutine_set_frame(co, frame)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_coroutine_winders(co: u64) -> u64 {
    crate::control::coroutine_winders(co)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_coroutine_set_winders(co: u64, winders: u64) -> i32 {
    crate::control::coroutine_set_winders(co, winders)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_error(kind: u64, message: u64, irritants: u64, traceback: u64) -> u64 {
    crate::control::make_error(kind, message, irritants, traceback)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_error_kind(err: u64) -> u64 {
    crate::control::error_kind(err)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_error_message(err: u64) -> u64 {
    crate::control::error_message(err)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_error_irritants(err: u64) -> u64 {
    crate::control::error_irritants(err)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_error_traceback(err: u64) -> u64 {
    crate::control::error_traceback(err)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_external(kind_id: u32, handle: u64) -> u64 {
    crate::control::make_external(kind_id, handle)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_external_kind(ext: u64) -> i32 {
    crate::control::external_kind(ext)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_external_handle(ext: u64) -> u64 {
    crate::control::external_handle(ext)
}
