//! Exported `extern "C"` Wasm ABI shims for `ragwort_wasm_gc.wasm`.
//!
//! Contains no `unsafe` blocks — `#![allow(unsafe_code)]` is only needed for Rust 2024's
//! `#[unsafe(no_mangle)]` export attribute and the `unsafe extern "C"` block of the host's import, whose functions are declared
//! `safe`: the engine sandboxes the host's access to the module's memory.

#![allow(unsafe_code)]

/// Declares exported functions, one per line: `fn gc_name(param: kind, ...) -> ret = crate::target;`, and lists them in
/// the constant `GROUP` of `exports! { GROUP; ... }`.
///
/// A parameter of kind `value` is a Ragwort value passed as `u64`. The shim records it, so that a collection inside the
/// call keeps it (see [`crate::hold_argument`]). Every other kind is a plain number that the collector never reads.
///
/// A result of kind `value`, `number` or `real` is a `u64` or `f64`; a failure leaves its status in the last-error word
/// (see [`Returns`]).
macro_rules! exports {
    ($group:ident; $(fn $export:ident($($param:ident: $kind:ident),*) $(-> $ret:ident)? = $target:path;)*) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $export($($param: abi_type!($kind)),*) $(-> abi_type!($ret))? {
                crate::start_call();
                $(hold!($param, $kind);)*
                $target($($param),*)
            }
        )*

        /// The exports of this group, in order.
        pub const $group: &[Signature] = &[$(Signature { name: stringify!($export), returns: returns!($($ret)?) }),*];
    };
}

/// The Wasm type of a parameter or result kind: `u64` for a value or a number, `f64` for a real, the kind itself
/// otherwise.
macro_rules! abi_type {
    (value) => {
        u64
    };
    (number) => {
        u64
    };
    (real) => {
        f64
    };
    ($kind:ident) => {
        $kind
    };
}

/// How an export of result kind `ret` reports a failure.
macro_rules! returns {
    (value) => {
        Returns::Value
    };
    (number) => {
        Returns::Number
    };
    (real) => {
        Returns::Real
    };
    ($($ret:ident)?) => {
        Returns::Plain
    };
}

/// How an export returns a failure. Every export sets the last-error word, the `i32` at `gc_last_error_addr()`, to `0`
/// when it starts, and a failure leaves its status there. A caller reads the word only after a result that says the call
/// failed. See `ABI.md`, section 2.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Returns {
    /// Nothing, a status, an address, or a number that cannot fail.
    Plain,
    /// A value, or `ERROR_SENTINEL` on failure.
    Value,
    /// A plain number. It sets the last-error word on every call, success or not.
    Number,
    /// A float, or NaN on failure. A NaN that is the result has the status `0`.
    Real,
}

/// An export of the runtime: its name and how it returns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Signature {
    pub name: &'static str,
    pub returns: Returns,
}

/// Every export that `exports!` declares, by group.
pub const EXPORTS: [&[Signature]; 5] = [LIFECYCLE, COLLECTIONS, NUMBERS, CONTROL, SYNTAX];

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

    /// Runs operation `op` of compiled code with `a` and `b`, writing its value to the `u64` at `exchange`. See `ABI.md`,
    /// section 4.19, and [`crate::calls`].
    pub(crate) safe fn host_code(op: u32, a: u64, b: u64, exchange: u32) -> i32;
}

/// A native build has no host: every host object is unknown to it.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn host_object(_op: u32, _handle: u64, _exchange: u32) -> i64 {
    -i64::from(crate::ERR_TYPE)
}

/// A native build has no host to run compiled code.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn host_code(_op: u32, _a: u64, _b: u64, _exchange: u32) -> i32 {
    -crate::ERR_NOT_INITIALIZED
}

// ---------------------------------------------------------------------------
// Lifecycle, steps, roots, scratch, write barrier, tags
// ---------------------------------------------------------------------------

exports! {
    LIFECYCLE;
    fn gc_init(limit_bytes: u32, roots: u32) -> i32 = crate::init;
    fn gc_heap_base() -> u32 = crate::heap_base;
    fn gc_records_base() -> u32 = crate::records_base;
    fn gc_marking_addr() -> u32 = crate::marking_addr;
    fn gc_alloc_window() -> u32 = crate::alloc_window;
    fn gc_layout_stamp() -> u64 = crate::layout_stamp;
    fn gc_intrinsic_index() -> u32 = crate::intrinsic_index;
    fn gc_intrinsic_index_len() -> u32 = crate::intrinsic_index_len;
    fn gc_reset() = crate::reset;
    fn gc_last_error_addr() -> u32 = crate::last_error_addr;
    fn gc_hint_epoch_addr() -> u32 = crate::hints::hint_epoch_addr;
    fn gc_hint_cells(count: u32) -> u32 = crate::hints::hint_cells;
    fn gc_used_bytes() -> u32 = crate::used_bytes;
    fn gc_limit_bytes() -> u32 = crate::limit_bytes;
    fn gc_majors() -> u64 = crate::majors;
    fn gc_minors() -> u64 = crate::minors;
    fn gc_begin_step() -> i32 = crate::begin_step;
    fn gc_end_step() -> i32 = crate::end_step;
    fn gc_collect() -> i32 = crate::collect;
    fn gc_collect_evacuating() -> i32 = crate::collect_evacuating;
    fn gc_collect_minor() -> i32 = crate::collect_minor;
    fn gc_collect_slice(work: u32) -> i32 = crate::collect_slice;
    fn gc_collect_in_step() -> i32 = crate::collect_in_step;
    fn gc_set_work(limit: u64) -> i32 = crate::set_work;
    fn gc_work_left() -> u64 = crate::work_left;
    fn gc_collect_inside_steps(on: u32) -> i32 = crate::collect_inside_steps;
    fn gc_work_addr() -> u32 = crate::work_addr;
    fn gc_trim() -> i32 = crate::trim;
    fn gc_get_root(index: u32) -> value = crate::get_root;
    fn gc_set_root(index: u32, bits: value) -> i32 = crate::set_root;
    fn gc_root_window() -> u32 = crate::root_window;
    fn gc_grow_roots(len: u32) -> i32 = crate::grow_roots;
    fn gc_scope_window() -> u32 = crate::scope::scope_window;
    fn gc_grow_scope(len: u32) -> i32 = crate::scope::grow_scope;
    fn gc_scratch_reserve(len: u32) -> u32 = crate::scratch_reserve;
    fn gc_string_from_scratch(len: u32) -> value = crate::string_from_scratch;
    fn gc_string_to_scratch(s: value) -> i32 = crate::string_to_scratch;
    fn gc_intern_from_scratch(len: u32) -> value = crate::intern_from_scratch;
    fn gc_keyword_from_scratch(len: u32) -> value = crate::keyword_from_scratch;
    fn gc_uninterned_from_scratch(len: u32) -> value = crate::uninterned_from_scratch;
    fn gc_bytevector_from_scratch(len: u32, immutable: u32) -> value = crate::bytevector_from_scratch;
    fn gc_big_from_scratch(limbs: u32, negative: u32) -> value = crate::big_from_scratch;
    fn gc_symbol_to_scratch(sym: value) -> i32 = crate::symbol_to_scratch;
    fn gc_write_barrier(owner: value, slot_offset: u32, value: value) -> i32 = crate::write_barrier;
    fn gc_object_tag(bits: value) -> i32 = crate::object_tag;
    fn gc_kind_of(bits: u64) -> i32 = crate::kind_of;
    fn gc_intrinsic(op: u32, count: u32) -> value = crate::intrinsics::intrinsic;
    fn gc_intrinsic_apply(op: u32, count: u32) -> value = crate::intrinsics::intrinsic_apply;
    fn gc_last_fault() -> i32 = crate::intrinsics::last_fault;
    fn gc_tag_box() -> i32 = crate::control::tag_box;
    fn gc_tag_closure() -> i32 = crate::control::tag_closure;
    fn gc_tag_struct() -> i32 = crate::control::tag_struct;
    fn gc_tag_continuation() -> i32 = crate::control::tag_continuation;
    fn gc_tag_coroutine() -> i32 = crate::control::tag_coroutine;
    fn gc_tag_error() -> i32 = crate::control::tag_error;
}

// ---------------------------------------------------------------------------
// Collections, strings, symbols, equality
// ---------------------------------------------------------------------------

exports! {
    COLLECTIONS;
    fn gc_cons(head: value, tail: value) -> value = crate::collections::cons;
    fn gc_car(pair: value) -> value = crate::collections::car;
    fn gc_cdr(pair: value) -> value = crate::collections::cdr;
    fn gc_make_vector(len: u32, fill: value) -> value = crate::collections::make_vector;
    fn gc_make_module(name: value, items: value) -> value = crate::modules::make_module;
    fn gc_program(program: value, module: value) -> value = crate::modules::program;
    fn gc_program_code(program: value) -> i32 = crate::modules::program_code;
    fn gc_vector_len(vec: value) -> i32 = crate::collections::vector_len;
    fn gc_vector_ref(vec: value, index: u32) -> value = crate::collections::vector_ref;
    fn gc_vector_set(vec: value, index: u32, val: value) -> i32 = crate::collections::vector_set;
    fn gc_vector_freeze(vec: value) -> value = crate::collections::vector_freeze;
    fn gc_make_bytevector(len: u32, fill: u32) -> value = crate::collections::make_bytevector;
    fn gc_bytevector_len(bv: value) -> i32 = crate::collections::bytevector_len;
    fn gc_bytevector_ref(bv: value, index: u32) -> i32 = crate::collections::bytevector_ref;
    fn gc_bytevector_set(bv: value, index: u32, byte: u32) -> i32 = crate::collections::bytevector_set;
    fn gc_make_table() -> value = crate::collections::make_table;
    fn gc_table_len(table: value) -> i32 = crate::collections::table_len;
    fn gc_table_get(table: value, key: value) -> value = crate::collections::table_get;
    fn gc_table_get_hinted(table: value, key: value, cell: u32) -> value = crate::hints::table_get_hinted;
    fn gc_table_has(table: value, key: value) -> i32 = crate::collections::table_has;
    fn gc_table_set(table: value, key: value, val: value) -> i32 = crate::collections::table_set;
    fn gc_table_delete(table: value, key: value) -> i32 = crate::collections::table_delete;
    fn gc_table_freeze(table: value) -> i32 = crate::collections::table_freeze;
    fn gc_table_keys(table: value) -> value = crate::collections::table_keys;
    fn gc_make_shape(keys: value) -> value = crate::collections::make_shape;
    fn gc_is_shape(value: value) -> i32 = crate::collections::is_shape;
    fn gc_make_shaped_table(shape: value, values: value) -> value = crate::collections::make_shaped_table;
    fn gc_string_from_bv(bv: value, start: u32, end: u32) -> value = crate::collections::string_from_bv;
    fn gc_string_len(s: value) -> i32 = crate::collections::string_len;
    fn gc_string_byte_len(s: value) -> i32 = crate::collections::string_byte_len;
    fn gc_string_equal(a: value, b: value) -> i32 = crate::collections::string_equal;
    fn gc_string_compare(a: value, b: value) -> i32 = crate::collections::string_compare;
    fn gc_string_concat(a: value, b: value) -> value = crate::collections::string_concat;
    fn gc_string_char_at(s: value, index: u32) -> i32 = crate::collections::string_char_at;
    fn gc_string_slice(s: value, start: u32, end: u32) -> value = crate::collections::string_slice;
    fn gc_intern_symbol(s: value) -> value = crate::collections::intern_symbol;
    fn gc_eqv(a: value, b: value) -> i32 = crate::collections::eqv;
    fn gc_equal(a: value, b: value) -> i32 = crate::collections::equal;
}

// ---------------------------------------------------------------------------
// Syntax objects, as constants of compiled code
// ---------------------------------------------------------------------------

exports! {
    SYNTAX;
    fn gc_make_syntax_scope() -> value = crate::syntax::make_syntax_scope;
    fn gc_make_syntax_source(name_len: u32, size: u32, lines: u32) -> value = crate::syntax::make_syntax_source;
    fn gc_make_syntax_context(scopes: value) -> value = crate::syntax::make_syntax_context;
    fn gc_make_syntax_origin(source: value, span: number, parent: value) -> value = crate::syntax::make_syntax_origin;
    fn gc_make_syntax_meta(kind: u32, context: value, origin: value) -> value = crate::syntax::make_syntax_meta;
    fn gc_make_syntax(datum: value, source: value, span: number, meta: value, binding: value) -> value = crate::syntax::make_syntax;
    fn gc_make_syntax_pattern(shape_len: u32, items: value) -> value = crate::syntax::make_syntax_pattern;
    fn gc_make_syntax_template(shape_len: u32, items: value) -> value = crate::syntax::make_syntax_template;
}

// ---------------------------------------------------------------------------
// Numbers
// ---------------------------------------------------------------------------

exports! {
    NUMBERS;
    fn gc_flonum(val: f64) -> value = crate::nums::flonum;
    fn gc_as_flonum(val: value) -> real = crate::nums::as_flonum;
    fn gc_num_from_i64(n: i64) -> value = crate::nums::num_from_i64;
    fn gc_make_ratio(num: value, den: value) -> value = crate::nums::make_ratio;
    fn gc_make_complex(re: value, im: value) -> value = crate::nums::make_complex;
    fn gc_num_add(a: value, b: value) -> value = crate::nums::num_add;
    fn gc_num_sub(a: value, b: value) -> value = crate::nums::num_sub;
    fn gc_num_mul(a: value, b: value) -> value = crate::nums::num_mul;
    fn gc_num_div(a: value, b: value) -> value = crate::nums::num_div;
    fn gc_num_equal(a: value, b: value) -> i32 = crate::nums::num_equal;
    fn gc_num_compare(a: value, b: value) -> i32 = crate::nums::num_compare;
    fn gc_num_quotient(a: value, b: value) -> value = crate::nums::num_quotient;
    fn gc_num_remainder(a: value, b: value) -> value = crate::nums::num_remainder;
    fn gc_num_modulo(a: value, b: value) -> value = crate::nums::num_modulo;
    fn gc_num_expt(a: value, b: value) -> value = crate::nums::num_expt;
    fn gc_num_sqrt(a: value) -> value = crate::nums::num_sqrt;
    fn gc_num_floor(a: value) -> value = crate::nums::num_floor;
    fn gc_num_ceiling(a: value) -> value = crate::nums::num_ceiling;
    fn gc_num_truncate(a: value) -> value = crate::nums::num_truncate;
    fn gc_num_round(a: value) -> value = crate::nums::num_round;
    fn gc_num_inexact(a: value) -> value = crate::nums::num_inexact;
    fn gc_num_exact(a: value) -> value = crate::nums::num_exact;
}

// ---------------------------------------------------------------------------
// Boxes, closures, structs/subtypes, control objects, externals
// ---------------------------------------------------------------------------

exports! {
    CONTROL;
    fn gc_make_box(val: value) -> value = crate::control::make_box;
    fn gc_box_get(b: value) -> value = crate::control::box_get;
    fn gc_box_set(b: value, val: value) -> i32 = crate::control::box_set;
    fn gc_make_closure(func_idx: u32, arity: u32, upvalues: u32) -> value = crate::control::make_closure;
    fn gc_make_clauses(count: u32) -> value = crate::control::make_clauses;
    fn gc_clauses_set(clauses: value, index: u32, rel_func: u32, arity: u32) -> i32 = crate::control::clauses_set;
    fn gc_make_case_closure(table_base: u32, clauses: value, upvalues: u32) -> value = crate::control::make_case_closure;
    fn gc_closure_func(cl: value) -> i32 = crate::control::closure_func;
    fn gc_closure_arity(cl: value) -> i64 = crate::control::closure_arity;
    fn gc_closure_len(cl: value) -> i32 = crate::control::closure_len;
    fn gc_closure_get(cl: value, index: u32) -> value = crate::control::closure_get;
    fn gc_closure_set(cl: value, index: u32, val: value) -> i32 = crate::control::closure_set;
    fn gc_make_struct_type(name: value, parent: value, fields: value, field_flags: value, flags: value, owner: value) -> value = crate::control::make_struct_type;
    fn gc_make_enum(name: value, variants: value, fold: u32) -> value = crate::control::make_enum;
    fn gc_enum_variant(base: value, index: u32) -> value = crate::control::enum_variant;
    fn gc_struct_set_meta(ty: value, meta: value) -> i32 = crate::control::struct_set_meta;
    fn gc_make_struct(ty: value) -> value = crate::control::make_struct;
    fn gc_struct_type(inst: value) -> value = crate::control::struct_type;
    fn gc_struct_type_meta(ty: value) -> value = crate::control::struct_type_meta;
    fn gc_struct_is(inst: value, ty: value) -> i32 = crate::control::struct_is;
    fn gc_struct_ref(inst: value, index: u32) -> value = crate::control::struct_ref;
    fn gc_struct_set(inst: value, index: u32, val: value) -> i32 = crate::control::struct_set;
    fn gc_struct_init_field(inst: value, index: u32, val: value) -> i32 = crate::control::struct_init_field;
    fn gc_make_winder(before: value, after: value, parent: value) -> value = crate::control::make_winder;
    fn gc_winder_before(w: value) -> value = crate::control::winder_before;
    fn gc_winder_after(w: value) -> value = crate::control::winder_after;
    fn gc_winder_parent(w: value) -> value = crate::control::winder_parent;
    fn gc_set_support(base: u32) -> i32 = crate::coroutines::records::set_support;
    fn gc_add_guard(resume: u32, handler: u32, winders: u32) -> i32 = crate::coroutines::records::add_guard;
    fn gc_capture(kind: u32) -> value = crate::coroutines::records::capture;
    fn gc_throw(k: value, val: value) -> i32 = crate::coroutines::records::throw;
    fn gc_raise(val: value) -> i32 = crate::coroutines::records::raise;
    fn gc_raise_fault(code: i32) -> i32 = crate::coroutines::records::raise_fault;
    fn gc_jump(jump: value) -> i32 = crate::coroutines::records::jump;
    fn gc_escape_done(k: value, record: u32) -> i32 = crate::coroutines::records::escape_done;
    fn gc_unwind_run() -> i32 = crate::coroutines::records::unwind_run;
    fn gc_set_mark(key: value, val: value) -> i32 = crate::coroutines::records::set_mark;
    fn gc_set_winders(winders: value) -> i32 = crate::coroutines::records::set_winders;
    fn gc_mark_value(key: value, default: value) -> value = crate::coroutines::records::mark_value;
    fn gc_values_list(val: value) -> value = crate::coroutines::records::values_list;
    fn gc_call_target(procedure: value, count: u32) -> i32 = crate::coroutines::records::call_target;
    fn gc_apply_target(procedure: value, arguments: value) -> i64 = crate::coroutines::records::apply_target;
    fn gc_apply(procedure: value, arguments: value) -> i32 = crate::coroutines::records::apply;
    fn gc_apply_spread(procedure: value, args_list: value) -> i32 = crate::coroutines::records::apply_spread;
    fn gc_continuation_winders(k: value) -> value = crate::control::continuation_winders;
    fn gc_make_coroutine(entry: value, slots: u32) -> value = crate::coroutines::make_coroutine;
    fn gc_coroutine_state(co: value) -> i32 = crate::control::coroutine_state;
    fn gc_coroutine_entry(co: value) -> value = crate::control::coroutine_entry;
    fn gc_stack_window() -> u32 = crate::coroutines::stack_window;
    fn gc_coroutine_resume(co: value, val: value) -> i32 = crate::coroutines::resume;
    fn gc_coroutine_resume_error(co: value, err: value) -> i32 = crate::coroutines::records::coroutine_resume_error;
    fn gc_coroutine_close(co: value, renew: value) -> i32 = crate::coroutines::records::coroutine_close;
    fn gc_coroutine_host_resume(co: value, val: value) -> i32 = crate::coroutines::records::coroutine_host_resume;
    fn gc_coroutine_host_resume_error(co: value, err: value) -> i32 = crate::coroutines::records::coroutine_host_resume_error;
    fn gc_coroutine_host_yield(values: value) -> i32 = crate::coroutines::records::coroutine_host_yield;
    fn gc_coroutine_suspend(val: value) -> i32 = crate::coroutines::suspend;
    fn gc_coroutine_finish(val: value) -> i32 = crate::coroutines::finish;
    fn gc_coroutine_current() -> value = crate::coroutines::current;
    fn gc_running() -> value = crate::coroutines::running;
    fn gc_stack_grow(slots: u32) -> i32 = crate::coroutines::grow;
    fn gc_stack_spread(count: u32) -> i32 = crate::coroutines::stack_spread;
    fn gc_set_pause(at: u64) -> i32 = crate::coroutines::set_pause;
    fn gc_coroutine_winders(co: value) -> value = crate::control::coroutine_winders;
    fn gc_coroutine_set_winders(co: value, winders: value) -> i32 = crate::control::coroutine_set_winders;
    fn gc_make_error(message: value, irritants: value) -> value = crate::control::make_error;
    fn gc_error_kind(err: value) -> i32 = crate::control::error_kind;
    fn gc_error_message(err: value) -> value = crate::control::error_message;
    fn gc_error_irritants(err: value) -> value = crate::control::error_irritants;
    fn gc_error_trace(err: value) -> value = crate::control::error_trace;
    fn gc_error_set_trace(err: value, trace: value) -> i32 = crate::control::error_set_trace;
    fn gc_make_external(kind_id: u32, handle: u64) -> value = crate::control::make_external;
    fn gc_external_kind(ext: value) -> i32 = crate::control::external_kind;
    fn gc_external_handle(ext: value) -> number = crate::control::external_handle;
    fn gc_dead_handle() -> u64 = crate::control::dead_handle;
    fn gc_make_host_table(handle: u64, shape: value, writable: u32, bytes: u32, limit: u32) -> value = crate::hosted::make_host_table;
    fn gc_make_host_vector(handle: u64, len: u32, writable: u32, bytes: u32, limit: u32) -> value = crate::hosted::make_host_vector;
    fn gc_make_host_string(handle: u64, bytes: u32, chars: u32) -> value = crate::hosted::make_host_string;
    fn gc_string_host_text(s: value) -> number = crate::hosted::string_host_text;
    fn gc_host_text_addr() -> u32 = crate::hosted::host_text_addr;
    fn gc_tag_weak() -> i32 = crate::weak::tag_weak;
    fn gc_tag_ephemeron_table() -> i32 = crate::weak::tag_ephemeron_table;
    fn gc_make_weak(target: value) -> value = crate::weak::make_weak;
    fn gc_weak_get(weak: value) -> value = crate::weak::weak_get;
    fn gc_make_ephemeron_table() -> value = crate::weak::make_ephemeron_table;
    fn gc_ephemeron_get(table: value, key: value) -> value = crate::weak::ephemeron_get;
    fn gc_ephemeron_has(table: value, key: value) -> i32 = crate::weak::ephemeron_has;
    fn gc_ephemeron_set(table: value, key: value, val: value) -> i32 = crate::weak::ephemeron_set;
    fn gc_ephemeron_delete(table: value, key: value) -> i32 = crate::weak::ephemeron_delete;
    fn gc_ephemeron_len(table: value) -> i32 = crate::weak::ephemeron_len;
    fn gc_ephemeron_entries(table: value) -> value = crate::weak::ephemeron_entries;
    fn gc_tag_string_builder() -> i32 = crate::builders::tag_string_builder;
    fn gc_tag_string_buffer() -> i32 = crate::builders::tag_string_buffer;
    fn gc_make_string_builder(bytes: u32) -> value = crate::builders::make_string_builder;
    fn gc_string_builder_add(builder: value, length: u32, added: value) -> value = crate::builders::string_builder_add;
    fn gc_string_builder_length_after(length: u32, added: value) -> i32 = crate::builders::string_builder_length_after;
    fn gc_string_builder_to_string(builder: value, length: u32) -> value = crate::builders::string_builder_to_string;
    fn gc_make_string_buffer(bytes: u32) -> value = crate::builders::make_string_buffer;
    fn gc_string_buffer_add(buffer: value, added: value) -> i32 = crate::builders::string_buffer_add;
    fn gc_string_buffer_len(buffer: value) -> i32 = crate::builders::string_buffer_len;
    fn gc_string_buffer_to_string(buffer: value) -> value = crate::builders::string_buffer_to_string;
    fn gc_call(procedure: value, args: value) -> value = crate::calls::call_procedure;
    fn gc_load_module(name: value, source: value, libraries: value) -> value = crate::compile::load_module;
}
