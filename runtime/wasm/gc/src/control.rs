//! Boxes, closures, structs/subtypes, control objects, errors, and host external handles.
//!
//! Boxes, structs and errors are the VM's objects ([`ragwort_common_core::objects`]), so the printer, `equal?` and the
//! intrinsics treat them the same way in both runtimes.

use ragwort_common_types::external::{ExternalRef, ExternalRefs};
use ragwort_common_types::gc::Value;
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::Symbols;
use ragwort_common_core::Fault;
use ragwort_common_core::failure::{Failure, Operation};
use ragwort_common_core::objects::{self, BoxFields, Condition, ConditionFields};
use ragwort_common_core::report::Entry;
use ragwort_common_core::structs::Structs;
use ragwort_common_intrinsics::Intrinsic;

use crate::{
    ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_TYPE, OK, WasmCaseClosure, WasmCaseClosureFields,
    WasmClauses, WasmClosure, WasmClosureFields, WasmWinder, SMALL, code, room, with_mutation_i32,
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

/// Reads the current value inside a box. A value that is no box fails with `ERR_TYPE`, and the error names `unbox`, since compiled code
/// calls this as the slow path of its inline `unbox`.
pub fn box_get(b: u64) -> u64 {
    with_mutation_u64(|mc| {
        let Some(cell) = Value::from_bits(b).downcast::<objects::Box>(mc) else {
            crate::intrinsics::note_inline_failure(Intrinsic::Unbox, Fault::WrongType, &[b]);
            return Err(ERR_TYPE);
        };
        Ok(cell.value(mc))
    })
}

/// Overwrites the value inside a box. A value that is no box fails with `ERR_TYPE`, and the error names `set-box!`. See [`box_get`].
pub fn box_set(b: u64, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let Some(cell) = Value::from_bits(b).downcast::<objects::Box>(mc) else {
            crate::intrinsics::note_inline_failure(Intrinsic::SetBox, Fault::WrongType, &[b, val]);
            return Err(ERR_TYPE);
        };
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

/// Makes the error object of a fault of kind `kind`, an index into [`Fault::KINDS`], that host call `host` failed with, without
/// raising it. The report names the host call, as it names a built-in procedure. Fails with [`ERR_OUT_OF_BOUNDS`] for a kind that ends the
/// program, and for a host call that `gc_set_hosts` did not declare.
pub fn host_fault(host: u32, kind: u32) -> u64 {
    with_mutation_u64(|mc| {
        let fault = Fault::of_kind(kind as usize).ok_or(ERR_OUT_OF_BOUNDS)?;
        if fault.is_fatal() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let number = u16::try_from(host).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        let declared = crate::compile::hosts().def(number).ok_or(ERR_OUT_OF_BOUNDS)?;
        room(mc, SMALL + declared.name.len())?;
        let irritants = Pairs::new(mc).list(&[host_name(mc, number)?]).map_err(code)?;
        let failure = mc.frozen(Failure { fault, operation: Some(Operation::Host(number)) }).map_err(code)?;
        let made = Condition::new(mc, failure, Value::VOID, irritants, Value::FALSE).map_err(code)?;
        Ok(Value::object(mc, made))
    })
}

/// Returns the symbol that names host function `number`. Fails with [`ERR_OUT_OF_BOUNDS`] if `gc_set_hosts` did not declare it.
pub(crate) fn host_name<'gc>(mc: &ragwort_common_types::gc::Mutation<'gc>, number: u16) -> Result<Value<'gc>, i32> {
    let declared = crate::compile::hosts().def(number).ok_or(ERR_OUT_OF_BOUNDS)?;
    let name = Symbols::of_arena(mc).map_err(code)?.intern_str(&Strings::new(mc), declared.name).map_err(code)?;
    Ok(name.value(mc))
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

/// Makes an external of the host's kind `kind` with the number `number`, and sets the bit of its index if the kind has the bit
/// [`ExternalRef::INDEXED`]. Fails with [`ERR_OUT_OF_BOUNDS`] for a kind over [`ExternalRef::MAX_KIND`], and for an index without a
/// bit: see [`grow_external_marks`].
pub fn make_external(kind: u32, number: u32) -> u64 {
    with_mutation_u64(|mc| {
        if kind > ExternalRef::MAX_KIND || kind & ExternalRef::INDEXED != 0 && !mc.mark_index(u64::from(number)) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        room(mc, SMALL)?;
        Ok(ExternalRefs::new(mc).make(kind, number).map_err(code)?.value(mc))
    })
}

/// Reports `bytes` that the host keeps for an external, or gives them back if `bytes` is negative. They make the next collection
/// come sooner. With `against_heap` not 0 they also count against the arena's limit, and the call fails with [`ERR_OUT_OF_MEMORY`] if
/// they do not fit, after a full collection. The host then gives back what that collection freed and asks again.
pub fn charge(bytes: i64, against_heap: u32) -> i32 {
    // More than the address space holds never fits, and is as good as all of it for pacing.
    let size = usize::try_from(bytes.unsigned_abs()).unwrap_or(usize::MAX);
    let status = with_mutation_i32(|mc| {
        if bytes < 0 {
            mc.refund_outer(size, against_heap != 0);
        } else {
            mc.charge_outer(size, against_heap != 0).map_err(code)?;
        }
        Ok(OK)
    });
    if status == OK {
        crate::with_arena_mut((), crate::Runtime::pause_if_due);
    }
    status
}

/// Returns the address of the window of the bits of the host's indexes (`0` if uninitialized). It stays the same until `gc_init` or
/// `gc_reset`.
pub fn external_marks() -> u32 {
    // `base` is the window's first field, so its address is the window's.
    crate::with_arena_mut(0, |rt| rt.arena.mark_window().base.as_ptr() as usize as u32)
}

/// Makes room for the bits of at least `len` indexes, and of twice as many as before, so a host that takes one index at a time calls
/// this rarely. The bits move, and the window shows where to.
pub fn grow_external_marks(len: u32) -> i32 {
    crate::with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let old = rt.arena.mark_window().len.get();
        let wanted = (len as usize).max(old.saturating_mul(2)).max(64);
        // Growing copies every word of bits, and of the bits that the last collection left.
        let grown = rt.arena.mutate(|mc| {
            mc.spend_work(old as u64 / 32).map_err(code)?;
            mc.grow_marks(wanted).map_err(code)
        });
        crate::report_i32(grown.map(|()| OK))
    })
}
