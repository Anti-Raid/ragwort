//! Exported `extern "C"` Wasm ABI shims for `ragwort_wasm_gc.wasm`.
//!
//! Contains no `unsafe` blocks — `#![allow(unsafe_code)]` is only needed for Rust 2024's
//! `#[unsafe(no_mangle)]` export attribute.

#![allow(unsafe_code)]

#[unsafe(no_mangle)]
pub extern "C" fn gc_init(limit_bytes: u32, roots: u32) -> i32 {
    crate::init(limit_bytes, roots)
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
pub extern "C" fn gc_cons(head: u64, tail: u64) -> u64 {
    crate::cons(head, tail)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_car(pair: u64) -> u64 {
    crate::car(pair)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_cdr(pair: u64) -> u64 {
    crate::cdr(pair)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_vector(len: u32, fill: u64) -> u64 {
    crate::make_vector(len, fill)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_vector_len(vec: u64) -> i32 {
    crate::vector_len(vec)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_vector_ref(vec: u64, index: u32) -> u64 {
    crate::vector_ref(vec, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_vector_set(vec: u64, index: u32, val: u64) -> i32 {
    crate::vector_set(vec, index, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_make_bytevector(len: u32, fill: u32) -> u64 {
    crate::make_bytevector(len, fill)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_bytevector_len(bv: u64) -> i32 {
    crate::bytevector_len(bv)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_bytevector_ref(bv: u64, index: u32) -> i32 {
    crate::bytevector_ref(bv, index)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_bytevector_set(bv: u64, index: u32, byte: u32) -> i32 {
    crate::bytevector_set(bv, index, byte)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_flonum(val: f64) -> u64 {
    crate::flonum(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn gc_as_flonum(val: u64) -> f64 {
    crate::as_flonum(val)
}
