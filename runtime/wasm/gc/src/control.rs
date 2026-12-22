//! Boxes, closures, structs/subtypes, control objects, errors, and host external handles.
//!
//! Boxes, structs and errors are the VM's objects ([`ragwort_common_core::objects`]), so the printer, `equal?` and the
//! intrinsics treat them the same way in both runtimes.

use std::cell::RefCell;
use std::collections::VecDeque;

use ragwort_common_types::external::{ExternalKind, ExternalRefs};
use ragwort_common_types::gc::Value;
use ragwort_common_types::pair::Pairs;
use ragwort_common_core::Fault;
use ragwort_common_core::failure::Failure;
use ragwort_common_core::objects::{self, BoxFields, Condition, ConditionFields};
use ragwort_common_core::report::Entry;
use ragwort_common_core::structs::Structs;

use crate::{
    ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_TYPE, OK, WasmCaseClosure, WasmCaseClosureFields,
    WasmClauses, WasmClosure, WasmClosureFields, WasmWinder, SMALL, clear_error, code, room, with_mutation_i32,
    with_mutation_u64,
};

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

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

/// Returns the kind of an error object: its index in the VM's list of fault kinds (`error` is 10).
pub fn error_kind(err: u64) -> i32 {
    with_mutation_i32(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(ERR_TYPE)?;
        let failure = condition.failure(mc).ok_or(ERR_INVALID_ARG)?;
        i32::try_from(failure.fault.kind()).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Makes an error object of kind `kind`, an index into [`Fault::KINDS`], without raising it. A `message` of void stands for the
/// kind's own words. `calls` is a list of `(name file line)` as `error-object-traceback` returns it: the calls of a host,
/// innermost first, to which the first raise adds the program's.
///
/// Only a host makes these: a script could otherwise forge the calls of a traceback. A kind that ends the program is refused,
/// since no guard ever sees one.
pub fn make_error_object(kind: u32, message: u64, irritants: u64, calls: u64) -> u64 {
    with_mutation_u64(|mc| {
        let fault = Fault::of_kind(kind as usize).ok_or(ERR_OUT_OF_BOUNDS)?;
        if fault.is_fatal() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let irritants = Value::from_bits(irritants);
        if !Pairs::new(mc).is_list(irritants) {
            return Err(ERR_TYPE);
        }
        let mut calls = Value::from_bits(calls);
        Entry::of_calls(mc, calls).map_err(code)?;
        if calls == Value::NULL {
            calls = Value::FALSE;
        }
        room(mc, SMALL)?;
        let failure = mc.frozen(Failure { fault, operation: None }).map_err(code)?;
        let made = Condition::new(mc, failure, Value::from_bits(message), irritants, calls).map_err(code)?;
        Ok(Value::object(mc, made))
    })
}

/// Returns the message of an error object, or void for a fault that the runtime raised.
pub fn error_message(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(ERR_TYPE)?;
        Ok(condition.message(mc))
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
