//! Boxes, closures, structs/subtypes, Direct+Resume control objects, and host external handles.

use ragwort_types::gc::{Object, Value};

use crate::{
    CORO_NEW, ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_TYPE, OK, WasmBox,
    WasmBoxFields, WasmClosure, WasmClosureFields, WasmContinuation, WasmContinuationFields, WasmCoroutine,
    WasmCoroutineFields, WasmError, WasmErrorFields, WasmExternal, WasmExternalFields, WasmFrame, WasmFrameFields,
    WasmStruct, WasmStructFields, WasmStructType, WasmStructTypeFields, WasmWinder, WasmWinderFields,
    with_mutation_i32, with_mutation_u64,
};

fn type_tag_of<T: Object>() -> i32 {
    with_mutation_i32(|mc| match mc.type_tag::<T>() {
        Some(tag) => Ok(i32::from(tag.number())),
        None => Ok(-1),
    })
}

/// Returns the dynamic arena type tag for `WasmBox` (or `-1` if not yet allocated).
pub fn tag_box() -> i32 {
    type_tag_of::<WasmBox>()
}

/// Returns the dynamic arena type tag for `WasmClosure` (or `-1` if not yet allocated).
pub fn tag_closure() -> i32 {
    type_tag_of::<WasmClosure>()
}

/// Returns the dynamic arena type tag for `WasmStruct` (or `-1` if not yet allocated).
pub fn tag_struct() -> i32 {
    type_tag_of::<WasmStruct>()
}

/// Returns the dynamic arena type tag for `WasmFrame` (or `-1` if not yet allocated).
pub fn tag_frame() -> i32 {
    type_tag_of::<WasmFrame>()
}

/// Returns the dynamic arena type tag for `WasmContinuation` (or `-1` if not yet allocated).
pub fn tag_continuation() -> i32 {
    type_tag_of::<WasmContinuation>()
}

/// Returns the dynamic arena type tag for `WasmCoroutine` (or `-1` if not yet allocated).
pub fn tag_coroutine() -> i32 {
    type_tag_of::<WasmCoroutine>()
}

/// Returns the dynamic arena type tag for `WasmError` (or `-1` if not yet allocated).
pub fn tag_error() -> i32 {
    type_tag_of::<WasmError>()
}

/// Returns the dynamic arena type tag for `WasmExternal` (or `-1` if not yet allocated).
pub fn tag_external() -> i32 {
    type_tag_of::<WasmExternal>()
}

// ---------------------------------------------------------------------------
// Boxes
// ---------------------------------------------------------------------------

/// Allocates a mutable 1-slot box initialized to `val`.
pub fn make_box(val: u64) -> u64 {
    with_mutation_u64(|mc| {
        let b = WasmBox::new(mc, Value::from_bits(val)).map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, b))
    })
}

/// Reads the current value inside a box.
pub fn box_get(b: u64) -> u64 {
    with_mutation_u64(|mc| {
        let b = Value::from_bits(b).downcast::<WasmBox>(mc).ok_or(ERR_TYPE)?;
        Ok(b.val(mc))
    })
}

/// Overwrites the value inside a box.
pub fn box_set(b: u64, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let b = Value::from_bits(b).downcast::<WasmBox>(mc).ok_or(ERR_TYPE)?;
        b.set_val(mc, Value::from_bits(val));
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

/// Returns a closure's encoded `arity`, or a negative error code.
pub fn closure_arity(cl: u64) -> i32 {
    with_mutation_i32(|mc| {
        let cl = Value::from_bits(cl).downcast::<WasmClosure>(mc).ok_or(ERR_TYPE)?;
        Ok(cl.arity(mc) as i32)
    })
}

/// Returns the number of upvalue slots on a closure, or a negative error code.
pub fn closure_len(cl: u64) -> i32 {
    with_mutation_i32(|mc| {
        let cl = Value::from_bits(cl).downcast::<WasmClosure>(mc).ok_or(ERR_TYPE)?;
        i32::try_from(cl.len(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Reads upvalue `index` from a closure.
pub fn closure_get(cl: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let cl = Value::from_bits(cl).downcast::<WasmClosure>(mc).ok_or(ERR_TYPE)?;
        let items = cl.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(items.get(index as usize))
    })
}

/// Writes `val` to upvalue `index` of a closure.
pub fn closure_set(cl: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let cl = Value::from_bits(cl).downcast::<WasmClosure>(mc).ok_or(ERR_TYPE)?;
        let items = cl.items(mc);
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

/// Creates a struct type descriptor.
///
/// `parent` is either `Value::FALSE` (no supertype) or another `WasmStructType`. Fails with
/// [`ERR_IMMUTABLE`] if `parent` is sealed. `mutable_mask` has bit `i` set if own field `i` is
/// mutable (combined with `parent`'s mutable mask shifted accordingly).
pub fn make_struct_type(name: u64, parent: u64, meta: u64, field_count: u32, sealed: u32, mutable_mask: u64) -> u64 {
    with_mutation_u64(|mc| {
        // Bits past the type's own fields would mark a subtype's fields mutable.
        let mutable_mask = if field_count < 64 {
            mutable_mask & ((1u64 << field_count) - 1)
        } else {
            mutable_mask
        };
        let parent_val = Value::from_bits(parent);
        let (parent_total, combined_mask) = if parent_val == Value::FALSE || parent_val == Value::NULL {
            (0u32, mutable_mask)
        } else {
            let p = parent_val.downcast::<WasmStructType>(mc).ok_or(ERR_TYPE)?;
            if p.sealed(mc) {
                return Err(ERR_IMMUTABLE);
            }
            let p_total = p.total_fields(mc);
            let shifted = if p_total < 64 { mutable_mask << p_total } else { 0 };
            (p_total, p.mutable_mask(mc) | shifted)
        };
        let total_fields = parent_total.checked_add(field_count).ok_or(ERR_OUT_OF_BOUNDS)?;
        // The mask has one bit per field, so a field past 64 could never be mutable.
        if total_fields > 64 {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let ty = WasmStructType::new(
            mc,
            Value::from_bits(name),
            parent_val,
            Value::from_bits(meta),
            field_count,
            total_fields,
            sealed != 0,
            combined_mask,
        )
        .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, ty))
    })
}

/// Allocates a struct instance of `ty` with all `total_fields` initialized to `Value::VOID`.
pub fn make_struct(ty: u64) -> u64 {
    with_mutation_u64(|mc| {
        let ty_val = Value::from_bits(ty);
        let desc = ty_val.downcast::<WasmStructType>(mc).ok_or(ERR_TYPE)?;
        let total = desc.total_fields(mc) as usize;
        let inst = WasmStruct::new(mc, ty_val, total, Value::VOID).map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, inst))
    })
}

/// Returns the `WasmStructType` of a struct instance.
pub fn struct_type(inst: u64) -> u64 {
    with_mutation_u64(|mc| {
        let inst = Value::from_bits(inst).downcast::<WasmStruct>(mc).ok_or(ERR_TYPE)?;
        Ok(inst.ty(mc))
    })
}

/// Returns the metadata value attached to a struct type.
pub fn struct_type_meta(ty: u64) -> u64 {
    with_mutation_u64(|mc| {
        let desc = Value::from_bits(ty).downcast::<WasmStructType>(mc).ok_or(ERR_TYPE)?;
        Ok(desc.meta(mc))
    })
}

/// Returns `1` if `inst` is a struct of `ty` (or a subtype of `ty`), `0` otherwise.
pub fn struct_is(inst: u64, ty: u64) -> i32 {
    with_mutation_i32(|mc| {
        let _target = Value::from_bits(ty).downcast::<WasmStructType>(mc).ok_or(ERR_TYPE)?;
        let Some(inst) = Value::from_bits(inst).downcast::<WasmStruct>(mc) else {
            return Ok(0);
        };
        let mut cur = inst.ty(mc);
        while let Some(desc) = cur.downcast::<WasmStructType>(mc) {
            if cur.to_bits() == ty {
                return Ok(1);
            }
            cur = desc.parent(mc);
        }
        Ok(0)
    })
}

/// Reads field `index` of a struct instance.
pub fn struct_ref(inst: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let inst = Value::from_bits(inst).downcast::<WasmStruct>(mc).ok_or(ERR_TYPE)?;
        let items = inst.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(items.get(index as usize))
    })
}

/// Writes `val` to field `index` of a struct instance. Fails with [`ERR_IMMUTABLE`] if the field
/// is not marked mutable in its struct type (use `struct_init_field` when initializing a freshly
/// constructed struct).
pub fn struct_set(inst: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let inst = Value::from_bits(inst).downcast::<WasmStruct>(mc).ok_or(ERR_TYPE)?;
        let desc = inst.ty(mc).downcast::<WasmStructType>(mc).ok_or(ERR_TYPE)?;
        let items = inst.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        if index >= 64 || (desc.mutable_mask(mc) & (1u64 << index)) == 0 {
            return Err(ERR_IMMUTABLE);
        }
        items.set(mc, index as usize, Value::from_bits(val));
        Ok(OK)
    })
}

/// Initializes field `index` of a struct instance (bypasses immutability check; for constructors).
pub fn struct_init_field(inst: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let inst = Value::from_bits(inst).downcast::<WasmStruct>(mc).ok_or(ERR_TYPE)?;
        let items = inst.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        items.set(mc, index as usize, Value::from_bits(val));
        Ok(OK)
    })
}

// ---------------------------------------------------------------------------
// Direct+Resume control objects: Frames, Winders, Continuations, Coroutines, Errors
// ---------------------------------------------------------------------------

/// Allocates a heap-materialized activation frame with `locals` slots initialized to `Value::VOID`.
pub fn make_frame(func_idx: u32, resume_pc: u32, parent: u64, marks: u64, locals: u32) -> u64 {
    with_mutation_u64(|mc| {
        let frame = WasmFrame::new(
            mc,
            func_idx,
            resume_pc,
            Value::from_bits(parent),
            Value::from_bits(marks),
            locals as usize,
            Value::VOID,
        )
        .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, frame))
    })
}

pub fn frame_func(frame: u64) -> i32 {
    with_mutation_i32(|mc| {
        let f = Value::from_bits(frame).downcast::<WasmFrame>(mc).ok_or(ERR_TYPE)?;
        i32::try_from(f.func_idx(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

pub fn frame_pc(frame: u64) -> i32 {
    with_mutation_i32(|mc| {
        let f = Value::from_bits(frame).downcast::<WasmFrame>(mc).ok_or(ERR_TYPE)?;
        i32::try_from(f.resume_pc(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

pub fn frame_parent(frame: u64) -> u64 {
    with_mutation_u64(|mc| {
        let f = Value::from_bits(frame).downcast::<WasmFrame>(mc).ok_or(ERR_TYPE)?;
        Ok(f.parent(mc))
    })
}

pub fn frame_marks(frame: u64) -> u64 {
    with_mutation_u64(|mc| {
        let f = Value::from_bits(frame).downcast::<WasmFrame>(mc).ok_or(ERR_TYPE)?;
        Ok(f.marks(mc))
    })
}

pub fn frame_get(frame: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let f = Value::from_bits(frame).downcast::<WasmFrame>(mc).ok_or(ERR_TYPE)?;
        let items = f.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(items.get(index as usize))
    })
}

pub fn frame_set(frame: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let f = Value::from_bits(frame).downcast::<WasmFrame>(mc).ok_or(ERR_TYPE)?;
        let items = f.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        items.set(mc, index as usize, Value::from_bits(val));
        Ok(OK)
    })
}

/// Allocates a `dynamic-wind` entry.
pub fn make_winder(before: u64, after: u64, parent: u64) -> u64 {
    with_mutation_u64(|mc| {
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

/// Allocates a captured continuation (`one_shot != 0` for `call/1cc`).
pub fn make_continuation(frame: u64, winders: u64, one_shot: u32) -> u64 {
    with_mutation_u64(|mc| {
        let k = WasmContinuation::new(mc, Value::from_bits(frame), Value::from_bits(winders), one_shot != 0, false)
            .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, k))
    })
}

pub fn continuation_frame(k: u64) -> u64 {
    with_mutation_u64(|mc| {
        let k = Value::from_bits(k).downcast::<WasmContinuation>(mc).ok_or(ERR_TYPE)?;
        Ok(k.frame(mc))
    })
}

pub fn continuation_winders(k: u64) -> u64 {
    with_mutation_u64(|mc| {
        let k = Value::from_bits(k).downcast::<WasmContinuation>(mc).ok_or(ERR_TYPE)?;
        Ok(k.winders(mc))
    })
}

/// Marks a one-shot continuation as consumed. Returns [`ERR_INVALID_ARG`] if already consumed.
pub fn continuation_consume(k: u64) -> i32 {
    with_mutation_i32(|mc| {
        let k = Value::from_bits(k).downcast::<WasmContinuation>(mc).ok_or(ERR_TYPE)?;
        if k.one_shot(mc) {
            if k.used(mc) {
                return Err(ERR_INVALID_ARG);
            }
            k.set_used(mc, true);
        }
        Ok(OK)
    })
}

/// Allocates a new coroutine in [`CORO_NEW`] state.
pub fn make_coroutine(entry: u64) -> u64 {
    with_mutation_u64(|mc| {
        let co = WasmCoroutine::new(mc, Value::from_bits(entry), Value::FALSE, Value::FALSE, CORO_NEW)
            .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, co))
    })
}

pub fn coroutine_state(co: u64) -> i32 {
    with_mutation_i32(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        Ok(co.state(mc) as i32)
    })
}

pub fn coroutine_set_state(co: u64, state: u32) -> i32 {
    with_mutation_i32(|mc| {
        if state > crate::CORO_DEAD {
            return Err(ERR_INVALID_ARG);
        }
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        co.set_state(mc, state);
        Ok(OK)
    })
}

pub fn coroutine_entry(co: u64) -> u64 {
    with_mutation_u64(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        Ok(co.proc(mc))
    })
}

pub fn coroutine_frame(co: u64) -> u64 {
    with_mutation_u64(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        Ok(co.frame(mc))
    })
}

pub fn coroutine_set_frame(co: u64, frame: u64) -> i32 {
    with_mutation_i32(|mc| {
        let co = Value::from_bits(co).downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        co.set_frame(mc, Value::from_bits(frame));
        Ok(OK)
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

/// Allocates a structured error object.
pub fn make_error(kind: u64, message: u64, irritants: u64, traceback: u64) -> u64 {
    with_mutation_u64(|mc| {
        let err = WasmError::new(
            mc,
            Value::from_bits(kind),
            Value::from_bits(message),
            Value::from_bits(irritants),
            Value::from_bits(traceback),
        )
        .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, err))
    })
}

pub fn error_kind(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let err = Value::from_bits(err).downcast::<WasmError>(mc).ok_or(ERR_TYPE)?;
        Ok(err.kind(mc))
    })
}

pub fn error_message(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let err = Value::from_bits(err).downcast::<WasmError>(mc).ok_or(ERR_TYPE)?;
        Ok(err.message(mc))
    })
}

pub fn error_irritants(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let err = Value::from_bits(err).downcast::<WasmError>(mc).ok_or(ERR_TYPE)?;
        Ok(err.irritants(mc))
    })
}

pub fn error_traceback(err: u64) -> u64 {
    with_mutation_u64(|mc| {
        let err = Value::from_bits(err).downcast::<WasmError>(mc).ok_or(ERR_TYPE)?;
        Ok(err.traceback(mc))
    })
}

// ---------------------------------------------------------------------------
// Host external value handles
// ---------------------------------------------------------------------------

/// Allocates an opaque host external handle tagged with `kind_id`.
pub fn make_external(kind_id: u32, handle: u64) -> u64 {
    with_mutation_u64(|mc| {
        let ext = WasmExternal::new(mc, kind_id, handle).map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(Value::object(mc, ext))
    })
}

pub fn external_kind(ext: u64) -> i32 {
    with_mutation_i32(|mc| {
        let ext = Value::from_bits(ext).downcast::<WasmExternal>(mc).ok_or(ERR_TYPE)?;
        i32::try_from(ext.kind_id(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

pub fn external_handle(ext: u64) -> u64 {
    crate::with_arena_mut(0, |rt| {
        let res = rt.arena.mutate(|mc| Value::from_bits(ext).downcast::<WasmExternal>(mc).map(|e| e.handle(mc)));
        match res {
            Some(handle) => {
                rt.last_error = 0;
                crate::set_last_error(OK);
                handle
            }
            None => {
                rt.last_error = ERR_TYPE as u32;
                crate::set_last_error(ERR_TYPE);
                0
            }
        }
    })
}
