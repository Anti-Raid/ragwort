//! Exported `extern "C"` Wasm ABI shims for `ragwort_wasm_gc.wasm`.
//!
//! Contains no `unsafe` blocks — `#![allow(unsafe_code)]` is only needed for Rust 2024's
//! `#[unsafe(no_mangle)]` export attribute and the `unsafe extern "C"` block of the host's import, whose functions are declared
//! `safe`: the engine sandboxes the host's access to the module's memory.

#![allow(unsafe_code)]

/// Declares exported functions, one per line: `fn gc_name(param: kind, ...) -> ret = crate::target;`.
///
/// A parameter of kind `value` is a Ragwort value passed as `u64`. The shim records it, so that a collection inside the
/// call keeps it (see [`crate::hold_argument`]). Every other kind is a plain number that the collector never reads.
macro_rules! exports {
    ($(fn $export:ident($($param:ident: $kind:ident),*) $(-> $ret:ty)? = $target:path;)*) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $export($($param: abi_type!($kind)),*) $(-> $ret)? {
                crate::start_call();
                $(hold!($param, $kind);)*
                $target($($param),*)
            }
        )*
    };
}

/// The Wasm type of a parameter kind: `u64` for a value, the kind itself otherwise.
macro_rules! abi_type {
    (value) => {
        u64
    };
    ($kind:ident) => {
        $kind
    };
}

/// Records parameter `param` if it is a value.
macro_rules! hold {
    ($param:ident, value) => {
        crate::hold_argument($param)
    };
    ($param:ident, $kind:ident) => {};
}

// ---------------------------------------------------------------------------
// Imports
// ---------------------------------------------------------------------------

#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "ragwort")]
unsafe extern "C" {
    /// Runs operation `op` of the host's table or vector `handle`, with the exchange record at `exchange`. See `ABI.md`,
    /// section 4.10, and [`crate::hosted`].
    pub(crate) safe fn host_object(op: u32, handle: u64, exchange: u32) -> i64;
}

/// A native build has no host: every host object is unknown to it.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn host_object(_op: u32, _handle: u64, _exchange: u32) -> i64 {
    -i64::from(crate::ERR_TYPE)
}

// ---------------------------------------------------------------------------
// Lifecycle, steps, roots, scratch, write barrier, tags
// ---------------------------------------------------------------------------

exports! {
    fn gc_init(limit_bytes: u32, roots: u32) -> i32 = crate::init;
    fn gc_heap_base() -> u32 = crate::heap_base;
    fn gc_records_base() -> u32 = crate::records_base;
    fn gc_marking_addr() -> u32 = crate::marking_addr;
    fn gc_layout_stamp() -> u64 = crate::layout_stamp;
    fn gc_layout_descriptor() -> u32 = crate::layout_descriptor;
    fn gc_layout_descriptor_len() -> u32 = crate::layout_descriptor_len;
    fn gc_intrinsic_index() -> u32 = crate::intrinsic_index;
    fn gc_intrinsic_index_len() -> u32 = crate::intrinsic_index_len;
    fn gc_reset() = crate::reset;
    fn gc_last_error() -> u32 = crate::last_error;
    fn gc_used_bytes() -> u32 = crate::used_bytes;
    fn gc_limit_bytes() -> u32 = crate::limit_bytes;
    fn gc_majors() -> u64 = crate::majors;
    fn gc_minors() -> u64 = crate::minors;
    fn gc_begin_step() -> i32 = crate::begin_step;
    fn gc_end_step() -> i32 = crate::end_step;
    fn gc_collect() -> i32 = crate::collect;
    fn gc_collect_minor() -> i32 = crate::collect_minor;
    fn gc_collect_slice(work: u32) -> i32 = crate::collect_slice;
    fn gc_set_work(limit: u64) -> i32 = crate::set_work;
    fn gc_work_left() -> u64 = crate::work_left;
    fn gc_collect_inside_steps(on: u32) -> i32 = crate::collect_inside_steps;
    fn gc_work_addr() -> u32 = crate::work_addr;
    fn gc_trim() -> i32 = crate::trim;
    fn gc_get_root(index: u32) -> u64 = crate::get_root;
    fn gc_set_root(index: u32, bits: value) -> i32 = crate::set_root;
    fn gc_root_window() -> u32 = crate::root_window;
    fn gc_grow_roots(len: u32) -> i32 = crate::grow_roots;
    fn gc_scratch_reserve(len: u32) -> u32 = crate::scratch_reserve;
    fn gc_string_from_scratch(len: u32) -> u64 = crate::string_from_scratch;
    fn gc_string_to_scratch(s: value) -> i32 = crate::string_to_scratch;
    fn gc_intern_from_scratch(len: u32) -> u64 = crate::intern_from_scratch;
    fn gc_symbol_to_scratch(sym: value) -> i32 = crate::symbol_to_scratch;
    fn gc_write_barrier(owner: value, slot_offset: u32, value: value) -> i32 = crate::write_barrier;
    fn gc_object_tag(bits: value) -> i32 = crate::object_tag;
    fn gc_kind_of(bits: u64) -> i32 = crate::kind_of;
    fn gc_intrinsic(op: u32, count: u32) -> u64 = crate::intrinsics::intrinsic;
    fn gc_last_fault() -> i32 = crate::intrinsics::last_fault;
    fn gc_tag_box() -> i32 = crate::control::tag_box;
    fn gc_tag_closure() -> i32 = crate::control::tag_closure;
    fn gc_tag_struct() -> i32 = crate::control::tag_struct;
    fn gc_tag_frame() -> i32 = crate::control::tag_frame;
    fn gc_tag_continuation() -> i32 = crate::control::tag_continuation;
    fn gc_tag_coroutine() -> i32 = crate::control::tag_coroutine;
    fn gc_tag_error() -> i32 = crate::control::tag_error;
}

// ---------------------------------------------------------------------------
// Collections, strings, symbols, equality
// ---------------------------------------------------------------------------

exports! {
    fn gc_cons(head: value, tail: value) -> u64 = crate::collections::cons;
    fn gc_car(pair: value) -> u64 = crate::collections::car;
    fn gc_cdr(pair: value) -> u64 = crate::collections::cdr;
    fn gc_make_vector(len: u32, fill: value) -> u64 = crate::collections::make_vector;
    fn gc_vector_len(vec: value) -> i32 = crate::collections::vector_len;
    fn gc_vector_ref(vec: value, index: u32) -> u64 = crate::collections::vector_ref;
    fn gc_vector_set(vec: value, index: u32, val: value) -> i32 = crate::collections::vector_set;
    fn gc_vector_freeze(vec: value) -> u64 = crate::collections::vector_freeze;
    fn gc_make_bytevector(len: u32, fill: u32) -> u64 = crate::collections::make_bytevector;
    fn gc_bytevector_len(bv: value) -> i32 = crate::collections::bytevector_len;
    fn gc_bytevector_ref(bv: value, index: u32) -> i32 = crate::collections::bytevector_ref;
    fn gc_bytevector_set(bv: value, index: u32, byte: u32) -> i32 = crate::collections::bytevector_set;
    fn gc_make_table() -> u64 = crate::collections::make_table;
    fn gc_table_len(table: value) -> i32 = crate::collections::table_len;
    fn gc_table_get(table: value, key: value) -> u64 = crate::collections::table_get;
    fn gc_table_has(table: value, key: value) -> i32 = crate::collections::table_has;
    fn gc_table_set(table: value, key: value, val: value) -> i32 = crate::collections::table_set;
    fn gc_table_delete(table: value, key: value) -> i32 = crate::collections::table_delete;
    fn gc_table_freeze(table: value) -> i32 = crate::collections::table_freeze;
    fn gc_table_keys(table: value) -> u64 = crate::collections::table_keys;
    fn gc_make_shape(keys: value) -> u64 = crate::collections::make_shape;
    fn gc_is_shape(value: value) -> i32 = crate::collections::is_shape;
    fn gc_make_shaped_table(shape: value, values: value) -> u64 = crate::collections::make_shaped_table;
    fn gc_string_from_bv(bv: value, start: u32, end: u32) -> u64 = crate::collections::string_from_bv;
    fn gc_string_len(s: value) -> i32 = crate::collections::string_len;
    fn gc_string_byte_len(s: value) -> i32 = crate::collections::string_byte_len;
    fn gc_string_equal(a: value, b: value) -> i32 = crate::collections::string_equal;
    fn gc_string_compare(a: value, b: value) -> i32 = crate::collections::string_compare;
    fn gc_string_concat(a: value, b: value) -> u64 = crate::collections::string_concat;
    fn gc_string_char_at(s: value, index: u32) -> i32 = crate::collections::string_char_at;
    fn gc_string_slice(s: value, start: u32, end: u32) -> u64 = crate::collections::string_slice;
    fn gc_intern_symbol(s: value) -> u64 = crate::collections::intern_symbol;
    fn gc_eqv(a: value, b: value) -> i32 = crate::collections::eqv;
    fn gc_equal(a: value, b: value) -> i32 = crate::collections::equal;
}

// ---------------------------------------------------------------------------
// Numbers
// ---------------------------------------------------------------------------

exports! {
    fn gc_flonum(val: f64) -> u64 = crate::nums::flonum;
    fn gc_as_flonum(val: value) -> f64 = crate::nums::as_flonum;
    fn gc_num_from_i64(n: i64) -> u64 = crate::nums::num_from_i64;
    fn gc_num_add(a: value, b: value) -> u64 = crate::nums::num_add;
    fn gc_num_sub(a: value, b: value) -> u64 = crate::nums::num_sub;
    fn gc_num_mul(a: value, b: value) -> u64 = crate::nums::num_mul;
    fn gc_num_div(a: value, b: value) -> u64 = crate::nums::num_div;
    fn gc_num_equal(a: value, b: value) -> i32 = crate::nums::num_equal;
    fn gc_num_compare(a: value, b: value) -> i32 = crate::nums::num_compare;
    fn gc_num_quotient(a: value, b: value) -> u64 = crate::nums::num_quotient;
    fn gc_num_remainder(a: value, b: value) -> u64 = crate::nums::num_remainder;
    fn gc_num_modulo(a: value, b: value) -> u64 = crate::nums::num_modulo;
    fn gc_num_expt(a: value, b: value) -> u64 = crate::nums::num_expt;
    fn gc_num_sqrt(a: value) -> u64 = crate::nums::num_sqrt;
    fn gc_num_floor(a: value) -> u64 = crate::nums::num_floor;
    fn gc_num_ceiling(a: value) -> u64 = crate::nums::num_ceiling;
    fn gc_num_truncate(a: value) -> u64 = crate::nums::num_truncate;
    fn gc_num_round(a: value) -> u64 = crate::nums::num_round;
    fn gc_num_inexact(a: value) -> u64 = crate::nums::num_inexact;
    fn gc_num_exact(a: value) -> u64 = crate::nums::num_exact;
}

// ---------------------------------------------------------------------------
// Boxes, closures, structs/subtypes, Direct+Resume control objects, externals
// ---------------------------------------------------------------------------

exports! {
    fn gc_make_box(val: value) -> u64 = crate::control::make_box;
    fn gc_box_get(b: value) -> u64 = crate::control::box_get;
    fn gc_box_set(b: value, val: value) -> i32 = crate::control::box_set;
    fn gc_make_closure(func_idx: u32, arity: u32, upvalues: u32) -> u64 = crate::control::make_closure;
    fn gc_closure_func(cl: value) -> i32 = crate::control::closure_func;
    fn gc_closure_arity(cl: value) -> i32 = crate::control::closure_arity;
    fn gc_closure_len(cl: value) -> i32 = crate::control::closure_len;
    fn gc_closure_get(cl: value, index: u32) -> u64 = crate::control::closure_get;
    fn gc_closure_set(cl: value, index: u32, val: value) -> i32 = crate::control::closure_set;
    fn gc_make_struct_type(name: value, parent: value, fields: value, field_flags: value, flags: value, owner: value) -> u64 = crate::control::make_struct_type;
    fn gc_struct_set_meta(ty: value, meta: value) -> i32 = crate::control::struct_set_meta;
    fn gc_make_struct(ty: value) -> u64 = crate::control::make_struct;
    fn gc_struct_type(inst: value) -> u64 = crate::control::struct_type;
    fn gc_struct_type_meta(ty: value) -> u64 = crate::control::struct_type_meta;
    fn gc_struct_is(inst: value, ty: value) -> i32 = crate::control::struct_is;
    fn gc_struct_ref(inst: value, index: u32) -> u64 = crate::control::struct_ref;
    fn gc_struct_set(inst: value, index: u32, val: value) -> i32 = crate::control::struct_set;
    fn gc_struct_init_field(inst: value, index: u32, val: value) -> i32 = crate::control::struct_init_field;
    fn gc_make_frame(func_idx: u32, resume_pc: u32, parent: value, marks: value, locals: u32) -> u64 = crate::control::make_frame;
    fn gc_frame_func(frame: value) -> i32 = crate::control::frame_func;
    fn gc_frame_pc(frame: value) -> i32 = crate::control::frame_pc;
    fn gc_frame_parent(frame: value) -> u64 = crate::control::frame_parent;
    fn gc_frame_marks(frame: value) -> u64 = crate::control::frame_marks;
    fn gc_frame_get(frame: value, index: u32) -> u64 = crate::control::frame_get;
    fn gc_frame_set(frame: value, index: u32, val: value) -> i32 = crate::control::frame_set;
    fn gc_make_winder(before: value, after: value, parent: value) -> u64 = crate::control::make_winder;
    fn gc_winder_before(w: value) -> u64 = crate::control::winder_before;
    fn gc_winder_after(w: value) -> u64 = crate::control::winder_after;
    fn gc_winder_parent(w: value) -> u64 = crate::control::winder_parent;
    fn gc_make_continuation(frame: value, winders: value, one_shot: u32) -> u64 = crate::control::make_continuation;
    fn gc_continuation_frame(k: value) -> u64 = crate::control::continuation_frame;
    fn gc_continuation_winders(k: value) -> u64 = crate::control::continuation_winders;
    fn gc_continuation_consume(k: value) -> i32 = crate::control::continuation_consume;
    fn gc_make_coroutine(entry: value, slots: u32) -> u64 = crate::coroutines::make_coroutine;
    fn gc_coroutine_state(co: value) -> i32 = crate::control::coroutine_state;
    fn gc_coroutine_entry(co: value) -> u64 = crate::control::coroutine_entry;
    fn gc_stack_window() -> u32 = crate::coroutines::stack_window;
    fn gc_coroutine_resume(co: value) -> i32 = crate::coroutines::resume;
    fn gc_coroutine_suspend(frame: u32) -> i32 = crate::coroutines::suspend;
    fn gc_coroutine_finish() -> i32 = crate::coroutines::finish;
    fn gc_coroutine_current() -> u64 = crate::coroutines::current;
    fn gc_stack_grow(slots: u32) -> i32 = crate::coroutines::grow;
    fn gc_coroutine_winders(co: value) -> u64 = crate::control::coroutine_winders;
    fn gc_coroutine_set_winders(co: value, winders: value) -> i32 = crate::control::coroutine_set_winders;
    fn gc_make_error(message: value, irritants: value) -> u64 = crate::control::make_error;
    fn gc_error_kind(err: value) -> i32 = crate::control::error_kind;
    fn gc_error_message(err: value) -> u64 = crate::control::error_message;
    fn gc_error_irritants(err: value) -> u64 = crate::control::error_irritants;
    fn gc_error_trace(err: value) -> u64 = crate::control::error_trace;
    fn gc_error_set_trace(err: value, trace: value) -> i32 = crate::control::error_set_trace;
    fn gc_make_external(kind_id: u32, handle: u64) -> u64 = crate::control::make_external;
    fn gc_external_kind(ext: value) -> i32 = crate::control::external_kind;
    fn gc_external_handle(ext: value) -> u64 = crate::control::external_handle;
    fn gc_dead_handle() -> u64 = crate::control::dead_handle;
    fn gc_make_host_table(handle: u64, shape: value, writable: u32, bytes: u32, limit: u32) -> u64 = crate::hosted::make_host_table;
    fn gc_make_host_vector(handle: u64, len: u32, writable: u32, bytes: u32, limit: u32) -> u64 = crate::hosted::make_host_vector;
    fn gc_tag_weak() -> i32 = crate::weak::tag_weak;
    fn gc_tag_ephemeron_table() -> i32 = crate::weak::tag_ephemeron_table;
    fn gc_make_weak(target: value) -> u64 = crate::weak::make_weak;
    fn gc_weak_get(weak: value) -> u64 = crate::weak::weak_get;
    fn gc_make_ephemeron_table() -> u64 = crate::weak::make_ephemeron_table;
    fn gc_ephemeron_get(table: value, key: value) -> u64 = crate::weak::ephemeron_get;
    fn gc_ephemeron_has(table: value, key: value) -> i32 = crate::weak::ephemeron_has;
    fn gc_ephemeron_set(table: value, key: value, val: value) -> i32 = crate::weak::ephemeron_set;
    fn gc_ephemeron_delete(table: value, key: value) -> i32 = crate::weak::ephemeron_delete;
    fn gc_ephemeron_len(table: value) -> i32 = crate::weak::ephemeron_len;
    fn gc_ephemeron_entries(table: value) -> u64 = crate::weak::ephemeron_entries;
    fn gc_tag_string_builder() -> i32 = crate::builders::tag_string_builder;
    fn gc_tag_string_buffer() -> i32 = crate::builders::tag_string_buffer;
    fn gc_make_string_builder(bytes: u32) -> u64 = crate::builders::make_string_builder;
    fn gc_string_builder_add(builder: value, length: u32, added: value) -> u64 = crate::builders::string_builder_add;
    fn gc_string_builder_length_after(length: u32, added: value) -> i32 = crate::builders::string_builder_length_after;
    fn gc_string_builder_to_string(builder: value, length: u32) -> u64 = crate::builders::string_builder_to_string;
    fn gc_make_string_buffer(bytes: u32) -> u64 = crate::builders::make_string_buffer;
    fn gc_string_buffer_add(buffer: value, added: value) -> i32 = crate::builders::string_buffer_add;
    fn gc_string_buffer_len(buffer: value) -> i32 = crate::builders::string_buffer_len;
    fn gc_string_buffer_to_string(buffer: value) -> u64 = crate::builders::string_buffer_to_string;
}
