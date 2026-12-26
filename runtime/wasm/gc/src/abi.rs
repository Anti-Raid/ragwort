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
/// failed. See `docs/wasm-abi/values-and-errors.md`, section 2.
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

/// Every export, by group.
pub const EXPORTS: [&[Signature]; 5] = [LIFECYCLE, intrinsics::INTRINSICS, COLLECTIONS, NUMBERS, CONTROL];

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
    /// Links the form `program` with the module `module`, and returns the table slot of the form's body, or a status negated. See
    /// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19, and [`crate::calls`].
    pub(crate) safe fn host_link(program: u64, module: u64) -> i32;
    /// Runs host function `index` on the `count` arguments from slot `base` up, and returns how it replied. Compiled code imports the
    /// same function. The lite tier calls it through the runtime. See `docs/split/host/host-functions-and-externals.md`.
    pub(crate) safe fn host_call(index: i32, base: i32, count: i32) -> i32;
}

/// A native build has no host to link compiled code.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn host_link(_program: u64, _module: u64) -> i32 {
    -crate::ERR_NOT_INITIALIZED
}

/// A native build has no host functions.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn host_call(_index: i32, _base: i32, _count: i32) -> i32 {
    ragwort_wasm_layout::HOST_FAULT
}

// ---------------------------------------------------------------------------
// Lifecycle, steps, roots, scratch, write barrier
// ---------------------------------------------------------------------------

exports! {
    LIFECYCLE;
    fn gc_init(limit_bytes: u32, roots: u32) -> i32 = crate::init;
    fn gc_heap_base() -> u32 = crate::heap_base;
    fn gc_records_base() -> u32 = crate::records_base;
    fn gch_unused_memory() -> u32 = crate::unused_memory;
    fn gc_marking_addr() -> u32 = crate::marking_addr;
    fn gc_alloc_window() -> u32 = crate::alloc_window;
    fn gc_layout_stamp() -> u64 = crate::layout_stamp;
    fn gc_support_module() -> u32 = crate::support_module;
    fn gc_support_module_len() -> u32 = crate::support_module_len;
    fn gc_reset() = crate::reset;
    fn gc_last_error_addr() -> u32 = crate::last_error_addr;
    fn gc_hint_epoch_addr() -> u32 = crate::hints::hint_epoch_addr;
    fn gc_hint_cells(count: u32) -> u32 = crate::hints::hint_cells;
    fn gc_used_bytes() -> u32 = crate::used_bytes;
    fn gc_limit_bytes() -> u32 = crate::limit_bytes;
    fn gc_majors() -> u64 = crate::majors;
    fn gc_minors() -> u64 = crate::minors;
    fn gc_collect() -> i32 = crate::collect;
    fn gc_collect_evacuating() -> i32 = crate::collect_evacuating;
    fn gc_collect_minor() -> i32 = crate::collect_minor;
    fn gc_collect_slice(work: u32) -> i32 = crate::collect_slice;
    fn gc_maybe_collect() -> i32 = crate::maybe_collect;
    fn gc_set_work(limit: u64) -> i32 = crate::set_work;
    fn gc_work_left() -> u64 = crate::work_left;
    fn gc_work_addr() -> u32 = crate::work_addr;
    fn gc_trim() -> i32 = crate::trim;
    fn gc_root_window() -> u32 = crate::root_window;
    fn gc_grow_roots(len: u32) -> i32 = crate::grow_roots;
    fn gc_scratch_reserve(len: u32) -> u32 = crate::scratch_reserve;
    fn gc_scratch_window() -> u32 = crate::scratch_window;
    fn gc_string_from_scratch(len: u32) -> value = crate::string_from_scratch;
    fn gc_string_to_scratch(s: value) -> i32 = crate::string_to_scratch;
    fn gch_strings_from_scratch(count: u32, len: u32) -> i32 = crate::strings_from_scratch;
    fn gc_intern_from_scratch(len: u32) -> value = crate::intern_from_scratch;
    fn gc_bytevector_from_scratch(len: u32, immutable: u32) -> value = crate::bytevector_from_scratch;
    fn gc_symbol_to_scratch(sym: value) -> i32 = crate::symbol_to_scratch;
    fn gc_write_barrier(owner: value, slot_offset: u32, value: value) -> i32 = crate::write_barrier;
    fn gc_last_fault() -> i32 = crate::intrinsics::last_fault;
}

// ---------------------------------------------------------------------------
// Intrinsics
// ---------------------------------------------------------------------------

/// Declares an export for each intrinsic, `gc_i_<name>(count: u32) -> value`, which runs it on the top `count` slots. See
/// [`crate::intrinsics::call`].
macro_rules! intrinsic_exports {
    ($($variant:ident $export:literal;)*) => {
        $(
            #[unsafe(export_name = $export)]
            pub extern "C" fn $variant(count: u32) -> u64 {
                crate::start_call();
                crate::intrinsics::call::<Operation<{ Intrinsic::$variant.to_u16() }>>(count)
            }
        )*

        /// The exports of the intrinsics, in the order of the intrinsics' numbers.
        pub const INTRINSICS: &[Signature] = &[$(Signature { name: $export, returns: Returns::Value }),*];

        /// The functions of [`INTRINSICS`], for tests that name an intrinsic at run time.
        #[cfg(test)]
        pub const FUNCTIONS: &[extern "C" fn(u32) -> u64] = &[$($variant),*];
    };
}

/// The exports of the intrinsics. Each function has the name of its [`Intrinsic`].
#[allow(non_snake_case)]
pub mod intrinsics {
    use ragwort_common_intrinsics::{Intrinsic, Operation};

    use super::{Returns, Signature};

    ragwort_common_intrinsics::each_intrinsic!(intrinsic_exports);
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
    fn gch_vector(count: u32) -> value = crate::intrinsics::vector;
    fn gc_program(program: value, module: value) -> value = crate::modules::program;
    fn gc_program_code(program: value) -> i32 = crate::modules::program_code;
    fn gc_program_linked(program: value, link: u32) -> i32 = crate::modules::program_linked;
    fn gc_vector_len(vec: value) -> i32 = crate::collections::vector_len;
    fn gc_vector_ref(vec: value, index: u32) -> value = crate::collections::vector_ref;
    fn gc_vector_set(vec: value, index: u32, val: value) -> i32 = crate::collections::vector_set;
    fn gc_vector_freeze(vec: value) -> value = crate::collections::vector_freeze;
    fn gc_make_table() -> value = crate::collections::make_table;
    fn gc_table_len(table: value) -> i32 = crate::collections::table_len;
    fn gc_table_get(table: value, key: value) -> value = crate::collections::table_get;
    fn gc_table_get_hinted(table: value, key: value, cell: u32) -> value = crate::hints::table_get_hinted;
    fn gc_table_set_hinted(cell: u32) -> value = crate::hints::table_set_hinted;
    fn gc_table_has(table: value, key: value) -> i32 = crate::collections::table_has;
    fn gc_table_set(table: value, key: value, val: value) -> i32 = crate::collections::table_set;
    fn gc_table_delete(table: value, key: value) -> i32 = crate::collections::table_delete;
    fn gc_table_keys(table: value) -> value = crate::collections::table_keys;
    fn gch_table_freeze(table: value) -> i32 = crate::collections::table_freeze;
    fn gch_shape_from_scratch(count: u32, len: u32) -> value = crate::collections::shape_from_scratch;
    fn gch_shaped_table(shape: value, count: u32) -> value = crate::collections::shaped_table;
    fn gc_string_len(s: value) -> i32 = crate::collections::string_len;
    fn gc_string_byte_len(s: value) -> i32 = crate::collections::string_byte_len;
}

// ---------------------------------------------------------------------------
// Numbers
// ---------------------------------------------------------------------------

exports! {
    NUMBERS;
    fn gc_flonum(val: f64) -> value = crate::nums::flonum;
    fn gc_as_flonum(val: value) -> real = crate::nums::as_flonum;
    fn gc_num_from_i64(n: i64) -> value = crate::nums::num_from_i64;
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
    fn gc_make_case_closure(table_base: u32, clauses: value, upvalues: u32) -> value = crate::control::make_case_closure;
    fn gc_closure_set(cl: value, index: u32, val: value) -> i32 = crate::control::closure_set;
    fn gc_struct_is(inst: value, ty: value) -> i32 = crate::control::struct_is;
    fn gc_struct_ref(inst: value, index: u32) -> value = crate::control::struct_ref;
    fn gc_make_winder(before: value, after: value, parent: value) -> value = crate::control::make_winder;
    fn gc_set_support(base: u32) -> i32 = crate::coroutines::records::set_support;
    fn gc_add_guard(resume: u32, handler: u32, winders: u32) -> i32 = crate::coroutines::records::add_guard;
    fn gc_capture(kind: u32) -> value = crate::coroutines::records::capture;
    fn gc_throw(k: value, val: value) -> i32 = crate::coroutines::records::throw;
    fn gc_raise(val: value) -> i32 = crate::coroutines::records::raise;
    fn gc_raise_again(val: value, trace: value) -> i32 = crate::coroutines::records::raise_again;
    fn gc_caught_trace() -> value = crate::coroutines::records::take_trace;
    fn gc_raise_fault(code: i32) -> i32 = crate::coroutines::records::raise_fault;
    fn gc_raise_site(program: value, item: u32) -> i32 = crate::coroutines::records::debug::raise_site;
    fn gc_add_sites(start: u32, len: u32, root: u32, item: u32, cells: u32) -> i32 = crate::coroutines::records::debug::add_sites;
    fn gc_debug(kind: u32, count: u32, site: value) -> value = crate::coroutines::records::debug::debug;
    fn gc_jump(jump: value) -> i32 = crate::coroutines::records::jump;
    fn gc_escape_done(k: value) -> i32 = crate::coroutines::records::escape_done;
    fn gc_underflow(record: u32) -> i32 = crate::coroutines::records::underflow;
    fn gc_set_mark(key: value, val: value) -> i32 = crate::coroutines::records::set_mark;
    fn gc_set_winders(winders: value) -> i32 = crate::coroutines::records::set_winders;
    fn gc_mark_value(key: value, default: value) -> value = crate::coroutines::records::mark_value;
    fn gc_values_list(val: value) -> value = crate::coroutines::records::values_list;
    fn gc_call_target(procedure: value, count: u32) -> i32 = crate::coroutines::records::call_target;
    fn gc_apply_target(procedure: value, arguments: value) -> i64 = crate::coroutines::records::apply_target;
    fn gc_apply(procedure: value, arguments: value) -> i32 = crate::coroutines::records::apply;
    fn gc_make_coroutine(entry: value, slots: u32) -> value = crate::coroutines::make_coroutine;
    fn gc_stack_window() -> u32 = crate::coroutines::stack_window;
    fn gc_coroutine_resume(co: value, val: value) -> i32 = crate::coroutines::resume;
    fn gc_coroutine_resume_error(co: value, err: value) -> i32 = crate::coroutines::records::coroutine_resume_error;
    fn gc_coroutine_close(co: value, renew: value) -> i32 = crate::coroutines::records::coroutine_close;
    fn gc_coroutine_finally(co: value, finalizer: value) -> i32 = crate::coroutines::records::finalizers::coroutine_finally;
    fn gc_coroutine_host_resume(co: value, val: value) -> i32 = crate::coroutines::records::coroutine_host_resume;
    fn gc_coroutine_host_resume_error(co: value, err: value) -> i32 = crate::coroutines::records::coroutine_host_resume_error;
    fn gc_coroutine_host_yield(status: i32) -> i32 = crate::coroutines::records::coroutine_host_yield;
    fn gc_coroutine_suspend(val: value) -> i32 = crate::coroutines::suspend;
    fn gc_coroutine_finish(val: value) -> i32 = crate::coroutines::finish;
    fn gc_coroutine_current() -> value = crate::coroutines::current;
    fn gc_running() -> value = crate::coroutines::running;
    fn gc_main_coroutine() -> value = crate::coroutines::main_coroutine;
    fn gc_stack_grow(slots: u32) -> i32 = crate::coroutines::grow;
    fn gc_stack_spread(count: u32) -> i32 = crate::coroutines::stack_spread;
    fn gc_host_spread(host: u32, count: u32) -> i32 = crate::coroutines::host_spread;
    fn gch_host_fault(host: u32, kind: u32) -> value = crate::control::host_fault;
    fn gc_make_error_object(kind: u32, message: value, irritants: value, calls: value) -> value = crate::control::make_error_object;
    fn gc_error_kind(err: value) -> i32 = crate::control::error_kind;
    fn gc_error_message(err: value) -> value = crate::control::error_message;
    fn gc_error_irritants(err: value) -> value = crate::coroutines::records::debug::error_irritants;
    fn gc_error_who(err: value) -> value = crate::coroutines::records::debug::error_who;
    fn gc_error_traceback(err: value) -> value = crate::coroutines::records::debug::error_traceback;
    fn gch_traceback(raised: value, trace: value) -> value = crate::coroutines::records::debug::traceback;
    fn gc_make_external(kind: u32, number: u32) -> value = crate::control::make_external;
    fn gch_charge(bytes: i64, against_heap: u32) -> i32 = crate::control::charge;
    fn gc_external_marks() -> u32 = crate::control::external_marks;
    fn gc_grow_external_marks(len: u32) -> i32 = crate::control::grow_external_marks;
    fn gc_call(procedure: value, args: value) -> value = crate::calls::call_procedure;
    fn gc_run_procedure(procedure: value, arguments: value) -> value = crate::calls::run_procedure;
    fn gc_run_coroutine(co: value, values: value) -> value = crate::calls::run_coroutine;
    fn gc_run_coroutine_error(co: value, error: value) -> value = crate::calls::run_coroutine_error;
    fn gc_run_close(co: value, renew: value) -> value = crate::calls::run_close;
    fn gc_load_module(name: value, sources: value, libraries: value, implicit: value) -> value = crate::compile::load_module;
    fn gc_set_hosts(decls: value) -> i32 = crate::compile::set_hosts;
    fn gc_host_clash() -> i32 = crate::compile::host_clash;
    fn gc_compiler_options_addr() -> u32 = crate::compile::compiler_options_addr;
    fn gc_module_get(module: value, name: value) -> value = crate::compile::module_get;
    fn gc_print(value: value, mode: u32) -> value = crate::print::print_value;
    fn gc_render_error(raised: value, trace: value, limit: u32) -> value = crate::print::render_error;
}
