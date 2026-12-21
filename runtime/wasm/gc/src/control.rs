//! Boxes, closures, structs/subtypes, control objects, errors, and host external handles.
//!
//! Boxes, structs and errors are the VM's objects ([`ragwort_common_core::objects`]), so the printer, `equal?` and the
//! intrinsics treat them the same way in both runtimes.

use std::cell::RefCell;
use std::collections::VecDeque;

use ragwort_common_types::external::{ExternalKind, ExternalRefs};
use ragwort_common_types::gc::{Object, Value};
use ragwort_common_core::failure::Failure;
use ragwort_common_core::objects::{self, BoxFields, Condition, ConditionFields, StructFields, StructTypeFields};
use ragwort_common_core::structs::Structs;
use ragwort_common_core::Fault;

use crate::{
    ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_TYPE, OK, WasmCaseClosure, WasmCaseClosureFields,
    WasmClauses, WasmClausesFields, WasmClosure, WasmClosureFields, WasmContinuation, WasmContinuationFields,
    WasmCoroutine, WasmCoroutineFields, WasmWinder, SMALL, WasmWinderFields, clear_error, code, room,
    with_mutation_i32, with_mutation_u64,
};

pub(crate) fn type_tag_of<T: Object>() -> i32 {
    with_mutation_i32(|mc| match mc.type_tag::<T>() {
        Some(tag) => Ok(i32::from(tag.number())),
        None => Ok(-1),
    })
}

/// Returns the type tag of boxes.
pub fn tag_box() -> i32 {
    type_tag_of::<objects::Box>()
}

/// Returns the dynamic arena type tag for `WasmClosure` (or `-1` if not yet allocated).
pub fn tag_closure() -> i32 {
    type_tag_of::<WasmClosure>()
}

/// Returns the type tag of struct instances.
pub fn tag_struct() -> i32 {
    type_tag_of::<objects::Struct>()
}

/// Returns the dynamic arena type tag for `WasmContinuation` (or `-1` if not yet allocated).
pub fn tag_continuation() -> i32 {
    type_tag_of::<WasmContinuation>()
}

/// Returns the dynamic arena type tag for `WasmCoroutine` (or `-1` if not yet allocated).
pub fn tag_coroutine() -> i32 {
    type_tag_of::<WasmCoroutine>()
}

/// Returns the type tag of error objects.
pub fn tag_error() -> i32 {
    type_tag_of::<Condition>()
}

// ---------------------------------------------------------------------------
// Boxes
// ---------------------------------------------------------------------------

/// Allocates a mutable 1-slot box initialized to `val`.
pub fn make_box(val: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let made = objects::Box::new(mc, Value::from_bits(val)).map_err(code)?;
        Ok(Value::object(mc, made))
    })
}

/// Reads the current value inside a box.
pub fn box_get(b: u64) -> u64 {
    with_mutation_u64(|mc| {
        let cell = Value::from_bits(b).downcast::<objects::Box>(mc).ok_or(ERR_TYPE)?;
        Ok(cell.value(mc))
    })
}

/// Overwrites the value inside a box.
pub fn box_set(b: u64, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let cell = Value::from_bits(b).downcast::<objects::Box>(mc).ok_or(ERR_TYPE)?;
        cell.set_value(mc, Value::from_bits(val));
        Ok(OK)
    })
}

// ---------------------------------------------------------------------------
// Closures
// ---------------------------------------------------------------------------

/// Allocates a Wasm closure with `func_idx` (index into the shared Wasm `funcref` table),
/// encoded `arity`, and `upvalues` GC-traced upvalue slots initialized to `NULL`.
pub fn make_closure(func_idx: u32, arity: u32, upvalues: u32) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, upvalues as usize * 8 + SMALL)?;
        let cl = WasmClosure::new(mc, func_idx, arity, upvalues as usize, Value::NULL).map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, cl))
    })
}

/// Returns a closure's `func_idx` (table index), or a negative error code.
pub fn closure_func(cl: u64) -> i32 {
    with_mutation_i32(|mc| {
        let cl = Value::from_bits(cl).downcast::<WasmClosure>(mc).ok_or(ERR_TYPE)?;
        i32::try_from(cl.func_idx(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Returns a closure's encoded `arity` as a non-negative `i64` (so bit 31 `ARITY_REST` stays positive), or a negative
/// error code.
pub fn closure_arity(cl: u64) -> i64 {
    crate::with_arena_mut(-i64::from(crate::ERR_NOT_INITIALIZED), |rt| {
        let res = rt.arena.mutate(|mc| {
            let cl = Value::from_bits(cl).downcast::<WasmClosure>(mc).ok_or(ERR_TYPE)?;
            Ok(i64::from(cl.arity(mc)))
        });
        match res {
            Ok(arity) => {
                crate::set_last_error(OK);
                arity
            }
            Err(code) => {
                crate::set_last_error(code);
                -i64::from(code)
            }
        }
    })
}

/// Allocates a `WasmClauses` table with `count` clause slots initialized to 0.
pub fn make_clauses(count: u32) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, count as usize * 8 + SMALL)?;
        let clauses = WasmClauses::new(mc, count as usize, 0).map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, clauses))
    })
}

/// Writes clause `index` of `clauses` as `(rel_func, arity)`.
pub fn clauses_set(clauses: u64, index: u32, rel_func: u32, arity: u32) -> i32 {
    with_mutation_i32(|mc| {
        let clauses = Value::from_bits(clauses).downcast::<WasmClauses>(mc).ok_or(ERR_TYPE)?;
        let items = clauses.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        items.set(mc, index as usize, u64::from(rel_func) | (u64::from(arity) << 32));
        Ok(OK)
    })
}

/// Allocates a `WasmCaseClosure` referencing `clauses` (a [`WasmClauses`] table) relative to `table_base`,
/// with `upvalues` GC-traced slots initialized to `NULL`.
pub fn make_case_closure(table_base: u32, clauses: u64, upvalues: u32) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, upvalues as usize * 8 + SMALL)?;
        let clauses = Value::from_bits(clauses).downcast::<WasmClauses>(mc).ok_or(ERR_TYPE)?;
        let cl = WasmCaseClosure::new(mc, table_base, Some(clauses), upvalues as usize, Value::NULL)
            .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, cl))
    })
}

/// Returns the number of upvalue slots on a closure (single-clause or `case-lambda`), or a negative error code.
pub fn closure_len(cl: u64) -> i32 {
    with_mutation_i32(|mc| {
        let val = Value::from_bits(cl);
        let len = if let Some(cl) = val.downcast::<WasmClosure>(mc) {
            cl.len(mc)
        } else if let Some(cl) = val.downcast::<WasmCaseClosure>(mc) {
            cl.len(mc)
        } else {
            return Err(ERR_TYPE);
        };
        i32::try_from(len).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Reads upvalue `index` from a closure (single-clause or `case-lambda`).
pub fn closure_get(cl: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let val = Value::from_bits(cl);
        let items = if let Some(cl) = val.downcast::<WasmClosure>(mc) {
            cl.items(mc)
        } else if let Some(cl) = val.downcast::<WasmCaseClosure>(mc) {
            cl.items(mc)
        } else {
            return Err(ERR_TYPE);
        };
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(items.get(index as usize))
    })
}

/// Writes `val` to upvalue `index` of a closure (single-clause or `case-lambda`).
pub fn closure_set(cl: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let closure = Value::from_bits(cl);
        let items = if let Some(cl) = closure.downcast::<WasmClosure>(mc) {
            cl.items(mc)
        } else if let Some(cl) = closure.downcast::<WasmCaseClosure>(mc) {
            cl.items(mc)
        } else {
            return Err(ERR_TYPE);
        };
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        items.set(mc, index as usize, Value::from_bits(val));
        Ok(OK)
    })
}

// ---------------------------------------------------------------------------
// Structs & subtypes
// ---------------------------------------------------------------------------

/// Creates a struct type from the arguments of the VM's: `name` a symbol, `parent` a struct type or `#f`, `fields` a
/// list of symbols, `field_flags` a list of fixnum `FieldFlags`, `flags` a fixnum of `TypeFlags`, and `owner` the
/// declaring module's token or `#f`. A subtype of an identity type is one too. A sealed parent fails with [`ERR_TYPE`].
pub fn make_struct_type(name: u64, parent: u64, fields: u64, field_flags: u64, flags: u64, owner: u64) -> u64 {
    with_mutation_u64(|mc| {
        let (name, parent, fields) = (Value::from_bits(name), Value::from_bits(parent), Value::from_bits(fields));
        let (field_flags, flags, owner) = (Value::from_bits(field_flags), Value::from_bits(flags), Value::from_bits(owner));
        // A type copies its parent's field names and flags.
        room(mc, 8 * SMALL)?;
        let made = Structs(mc).make_type(name, parent, fields, field_flags, flags, owner).map_err(code)?;
        // Making the type walks its own fields and copies its parent's.
        mc.spend_work(u64::from(made.fields(mc))).map_err(code)?;
        Ok(Value::object(mc, made))
    })
}

/// Creates an enum base type `name` and its variant subtypes from `variants`, a list of `(variant-name fields-list
/// field-flags-list)` triples, and returns the enum base `StructType`.
pub fn make_enum(name: u64, variants: u64, fold: u32) -> u64 {
    with_mutation_u64(|mc| {
        let name = Value::from_bits(name);
        let mut specs = Vec::new();
        let mut at = Value::from_bits(variants);
        while let Some(cell) = ragwort_common_types::pair::Pair::of(at) {
            mc.spend_work(1).map_err(code)?;
            let triple = cell.head(mc);
            let p1 = ragwort_common_types::pair::Pair::of(triple).ok_or(ERR_TYPE)?;
            let p2 = ragwort_common_types::pair::Pair::of(p1.tail(mc)).ok_or(ERR_TYPE)?;
            let p3 = ragwort_common_types::pair::Pair::of(p2.tail(mc)).ok_or(ERR_TYPE)?;
            specs.push((p1.head(mc), p2.head(mc), p3.head(mc)));
            at = cell.tail(mc);
        }
        if at != Value::NULL {
            return Err(ERR_TYPE);
        }
        room(mc, (specs.len() + 2).saturating_mul(8 * SMALL))?;
        let (base, _) = Structs(mc).make_enum_with(name, &specs, fold != 0).map_err(code)?;
        Ok(Value::object(mc, base))
    })
}

/// Returns variant `index` of enum base type `base`.
pub fn enum_variant(base: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let kind = Structs(mc).type_of(Value::from_bits(base)).map_err(code)?;
        let variants = ragwort_common_types::vector::AnyVector::of(kind.variants(mc)).ok_or(ERR_TYPE)?;
        variants.get(mc, index as usize).ok_or(ERR_OUT_OF_BOUNDS)
    })
}

/// Allocates a struct instance of `ty` with every field `Value::VOID`. A constructor fills them with
/// [`struct_init_field`].
pub fn make_struct(ty: u64) -> u64 {
    with_mutation_u64(|mc| {
        let kind = Structs(mc).type_of(Value::from_bits(ty)).map_err(code)?;
        let count = kind.fields(mc);
        room(mc, count as usize * 8 + SMALL)?;
        mc.spend_work(u64::from(count)).map_err(code)?;
        let made = objects::Struct::new(mc, Some(kind), count as usize, Value::VOID).map_err(code)?;
        Ok(Value::object(mc, made))
    })
}

/// Returns the meta table of a struct type, inherited from its parent if it has none, or `#f`.
pub fn struct_type_meta(ty: u64) -> u64 {
    with_mutation_u64(|mc| {
        let kind = Structs(mc).type_of(Value::from_bits(ty)).map_err(code)?;
        Ok(Structs(mc).meta(kind))
    })
}

/// Sets the meta table of a struct type: a table, which is frozen, or `#f` for none (no inheritance either).
pub fn struct_set_meta(ty: u64, meta: u64) -> i32 {
    with_mutation_i32(|mc| {
        let kind = Structs(mc).type_of(Value::from_bits(ty)).map_err(code)?;
        Structs(mc).set_meta(kind, Value::from_bits(meta)).map_err(code)?;
        Ok(OK)
    })
}

/// Returns `1` if `inst` is a struct of `ty` (or a subtype of `ty`), `0` otherwise.
pub fn struct_is(inst: u64, ty: u64) -> i32 {
    with_mutation_i32(|mc| {
        let kind = Structs(mc).type_of(Value::from_bits(ty)).map_err(code)?;
        Ok(i32::from(Structs(mc).of(Value::from_bits(inst), kind).is_some()))
    })
}

/// Reads field `index` of a struct instance.
pub fn struct_ref(inst: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| Structs(mc).field(Value::from_bits(inst), index as usize).map_err(code))
}

/// Writes `val` to field `index` of a struct instance. Fails with `ERR_IMMUTABLE` if the field is not assignable, as
/// the VM's `struct-set!` does. A field with a predicate is checked by the compiled mutator before it calls this.
pub fn struct_set(inst: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let made = Value::from_bits(inst).downcast::<objects::Struct>(mc).ok_or(ERR_TYPE)?;
        let kind = made.kind(mc).ok_or(ERR_TYPE)?;
        let index = index as usize;
        if index >= kind.fields(mc) as usize {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        if !Structs(mc).is_assignable(kind, index) {
            return Err(code(Fault::Immutable));
        }
        made.items(mc).set(mc, index, Value::from_bits(val));
        Ok(OK)
    })
}

/// Initializes field `index` of a struct instance (bypasses immutability check; for constructors).
pub fn struct_init_field(inst: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let made = Value::from_bits(inst).downcast::<objects::Struct>(mc).ok_or(ERR_TYPE)?;
        let items = made.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        items.set(mc, index as usize, Value::from_bits(val));
        Ok(OK)
    })
}

// ---------------------------------------------------------------------------
// Control objects: Winders, Continuations, Coroutines, Errors
// ---------------------------------------------------------------------------

/// Allocates a `dynamic-wind` entry.
pub fn make_winder(before: u64, after: u64, parent: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let w = WasmWinder::new(mc, Value::from_bits(before), Value::from_bits(after), Value::from_bits(parent))
            .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, w))
    })
}

pub fn winder_before(w: u64) -> u64 {
    with_mutation_u64(|mc| {
        let w = Value::from_bits(w).downcast::<WasmWinder>(mc).ok_or(ERR_TYPE)?;
        Ok(w.before(mc))
    })
}

pub fn winder_after(w: u64) -> u64 {
    with_mutation_u64(|mc| {
        let w = Value::from_bits(w).downcast::<WasmWinder>(mc).ok_or(ERR_TYPE)?;
        Ok(w.after(mc))
    })
}

pub fn winder_parent(w: u64) -> u64 {
    with_mutation_u64(|mc| {
        let w = Value::from_bits(w).downcast::<WasmWinder>(mc).ok_or(ERR_TYPE)?;
        Ok(w.parent(mc))
    })
}

pub fn continuation_winders(k: u64) -> u64 {
    with_mutation_u64(|mc| {
        let k = Value::from_bits(k).downcast::<WasmContinuation>(mc).ok_or(ERR_TYPE)?;
        Ok(k.winders(mc))
    })
}

pub fn coroutine_state(co: u64) -> i32 {
    with_mutation_i32(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        Ok(co.state(mc) as i32)
    })
}

pub fn coroutine_entry(co: u64) -> u64 {
    with_mutation_u64(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        Ok(co.proc(mc))
    })
}

pub fn coroutine_winders(co: u64) -> u64 {
    with_mutation_u64(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        Ok(co.winders(mc))
    })
}

pub fn coroutine_set_winders(co: u64, winders: u64) -> i32 {
    with_mutation_i32(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        co.set_winders(mc, Value::from_bits(winders));
        Ok(OK)
    })
}

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

/// Makes an error object of a constant: its failure, as `Wire` writes it, is the first `len` bytes of the scratch buffer.
/// Fails with `ERR_INVALID_ARG` if they do not read as one.
pub fn condition_from_scratch(len: u32, message: u64, irritants: u64, trace: u64) -> u64 {
    crate::with_scratch_u64(len, move |mc, bytes| {
        room(mc, SMALL)?;
        mc.spend_work(bytes.len() as u64).map_err(code)?;
        let mut reader = ragwort_common_types::wire::Reader::new(bytes, &());
        let failure = <Failure as ragwort_common_types::Wire>::read(&mut reader).map_err(|_| crate::ERR_INVALID_ARG)?;
        if !reader.is_empty() {
            return Err(crate::ERR_INVALID_ARG);
        }
        let failure = mc.frozen(failure).map_err(code)?;
        let made = Condition::new(mc, failure, Value::from_bits(message), Value::from_bits(irritants), Value::from_bits(trace)).map_err(code)?;
        Ok(Value::object(mc, made))
    })
}

/// Returns the kind of an error object: its index in the VM's list of fault kinds (`error` is 11).
pub fn error_kind(err: u64) -> i32 {
    with_mutation_i32(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(ERR_TYPE)?;
        let failure = condition.failure(mc).ok_or(ERR_INVALID_ARG)?;
        i32::try_from(failure.fault.kind()).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Returns the message of an error object, or void for a fault that the runtime raised.
pub fn error_message(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(ERR_TYPE)?;
        Ok(condition.message(mc))
    })
}

/// Returns the irritants of an error object.
pub fn error_irritants(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(ERR_TYPE)?;
        Ok(condition.irritants(mc))
    })
}

/// Returns the call trace of an error object: `#f` until it is first raised.
pub fn error_trace(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(ERR_TYPE)?;
        Ok(condition.trace(mc))
    })
}

/// Records the call trace of an error object when it is first raised.
pub fn error_set_trace(err: u64, trace: u64) -> i32 {
    with_mutation_i32(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(ERR_TYPE)?;
        condition.set_trace(mc, Value::from_bits(trace));
        Ok(OK)
    })
}

// ---------------------------------------------------------------------------
// Host external value handles
// ---------------------------------------------------------------------------

thread_local! {
    /// Handles of host values whose references the arena has dropped, oldest first. See [`dead_handle`].
    static DEAD: RefCell<VecDeque<u64>> = const { RefCell::new(VecDeque::new()) };
}

/// A host value that the arena holds: a kind the host chose and the host's handle for it. When the arena drops the
/// reference, the handle goes on the dead list.
struct HostHandle {
    kind_id: u32,
    handle: u64,
}

impl Drop for HostHandle {
    fn drop(&mut self) {
        // An arena dropped while the thread exits may outlive the list. The host is going away then, so nobody asks.
        let _queued = DEAD.try_with(|dead| dead.borrow_mut().push_back(self.handle));
    }
}

/// Puts `handle` on the dead list, for a host value that the arena dropped.
pub(crate) fn queue_dead(handle: u64) {
    // An arena dropped while the thread exits may outlive the list. The host is going away then, so nobody asks.
    let _queued = DEAD.try_with(|dead| dead.borrow_mut().push_back(handle));
}

/// Two references to the same handle of the same kind are `equal?` and the same table key.
static HOST: ExternalKind<HostHandle> = ExternalKind::by_value("host", same_handle, handle_hash);

fn same_handle(first: &HostHandle, second: &HostHandle) -> bool {
    first.kind_id == second.kind_id && first.handle == second.handle
}

fn handle_hash(value: &HostHandle) -> u64 {
    value.handle ^ u64::from(value.kind_id).rotate_left(32)
}

/// Makes a reference to the host's value `handle`, of the host's kind `kind_id`. The arena reports the handle through
/// [`dead_handle`] once the reference is unreachable and collected, once for each reference made.
pub fn make_external(kind_id: u32, handle: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let made = ExternalRefs::new(mc).make(&HOST, HostHandle { kind_id, handle }, 0, Value::NULL).map_err(code)?;
        Ok(made.value(mc))
    })
}

pub fn external_kind(ext: u64) -> i32 {
    with_mutation_i32(|mc| {
        let made = ExternalRefs::new(mc).external(Value::from_bits(ext)).ok_or(ERR_TYPE)?;
        let host = made.data::<HostHandle>(mc).ok_or(ERR_TYPE)?;
        i32::try_from(host.kind_id).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

pub fn external_handle(ext: u64) -> u64 {
    crate::with_arena_mut(0, |rt| {
        let res = rt.arena.mutate(|mc| {
            let made = ExternalRefs::new(mc).external(Value::from_bits(ext))?;
            Some(made.data::<HostHandle>(mc)?.handle)
        });
        match res {
            Some(handle) => {
                crate::set_last_error(OK);
                handle
            }
            None => {
                crate::set_last_error(ERR_TYPE);
                0
            }
        }
    })
}

/// Takes the oldest handle whose reference the arena dropped, so the host can free its value. Returns `0` when there
/// is none; the host does not use `0` as a handle.
pub fn dead_handle() -> u64 {
    clear_error();
    DEAD.with(|dead| dead.borrow_mut().pop_front().unwrap_or(0))
}
