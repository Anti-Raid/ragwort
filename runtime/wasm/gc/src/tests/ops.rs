//! The operations of the exports that intrinsics replaced (`docs/wasm-abi/exports.md`), for the runtime's tests. Each
//! runs its intrinsic and keeps the return convention of the export it replaces: a value or `ERROR_SENTINEL`, or an `i32`
//! (`1`/`0` for a boolean) or a status negated.

use ragwort_common_core::structs::Structs;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Object, Value};
use ragwort_common_types::table::Tables;

use crate::abi::{gcc_car, gcc_cdr, gch_shaped_table};
use crate::{
    ERR_NOT_FOUND, ERROR_SENTINEL, OK, WasmClosure, WasmClosureFields, WasmContinuation, WasmContinuationFields, WasmCoroutine,
    WasmCoroutineFields, WasmWinder, WasmWinderFields, last_error, set_last_error, with_arena_mut,
};

/// Calls the intrinsic `name` on `args` through the running segment.
pub(crate) fn intrinsic(name: &str, args: &[u64]) -> u64 {
    for arg in args {
        assert!(crate::coroutines::push(*arg) >= 0);
    }
    run(name, args.len() as u32)
}

/// Runs the export of the intrinsic `name` on the top `count` slots.
pub(crate) fn run(name: &str, count: u32) -> u64 {
    let intrinsic = Intrinsic::find(name).expect("an intrinsic");
    crate::abi::intrinsics::FUNCTIONS[usize::from(intrinsic.to_u16())](count)
}

/// Returns `bits` as the `i32` of an export: `1` or `0` for a boolean, the number of a fixnum, the code point of a character,
/// and the last error negated for `ERROR_SENTINEL`.
fn small(bits: u64) -> i32 {
    if bits == ERROR_SENTINEL {
        return -(last_error() as i32);
    }
    let value = Value::from_bits(bits);
    if value == Value::TRUE {
        return 1;
    }
    if value == Value::FALSE {
        return 0;
    }
    if let Some(number) = value.as_fixnum() {
        return i32::try_from(number).expect("a small number");
    }
    let character = value.as_char().expect("a boolean, a fixnum or a character");
    character as i32
}

/// Returns [`OK`], or the last error negated if `bits` is `ERROR_SENTINEL`.
fn status(bits: u64) -> i32 {
    if bits == ERROR_SENTINEL {
        return -(last_error() as i32);
    }
    OK
}

fn fix(number: u32) -> u64 {
    Value::fixnum(i64::from(number)).expect("fixnum").to_bits()
}

pub(crate) fn num_add(left: u64, right: u64) -> u64 {
    intrinsic("+", &[left, right])
}

pub(crate) fn num_sub(left: u64, right: u64) -> u64 {
    intrinsic("-", &[left, right])
}

pub(crate) fn num_mul(left: u64, right: u64) -> u64 {
    intrinsic("*", &[left, right])
}

pub(crate) fn num_div(left: u64, right: u64) -> u64 {
    intrinsic("/", &[left, right])
}

pub(crate) fn num_quotient(left: u64, right: u64) -> u64 {
    intrinsic("quotient", &[left, right])
}

pub(crate) fn num_remainder(left: u64, right: u64) -> u64 {
    intrinsic("remainder", &[left, right])
}

pub(crate) fn num_modulo(left: u64, right: u64) -> u64 {
    intrinsic("modulo", &[left, right])
}

pub(crate) fn num_expt(base: u64, power: u64) -> u64 {
    intrinsic("expt", &[base, power])
}

pub(crate) fn num_sqrt(number: u64) -> u64 {
    intrinsic("sqrt", &[number])
}

pub(crate) fn num_floor(number: u64) -> u64 {
    intrinsic("floor", &[number])
}

pub(crate) fn num_ceiling(number: u64) -> u64 {
    intrinsic("ceiling", &[number])
}

pub(crate) fn num_round(number: u64) -> u64 {
    intrinsic("round", &[number])
}

pub(crate) fn num_truncate(number: u64) -> u64 {
    intrinsic("truncate", &[number])
}

pub(crate) fn num_exact(number: u64) -> u64 {
    intrinsic("exact", &[number])
}

pub(crate) fn num_inexact(number: u64) -> u64 {
    intrinsic("inexact", &[number])
}

pub(crate) fn num_equal(left: u64, right: u64) -> i32 {
    small(intrinsic("=", &[left, right]))
}

/// `0` if `left` is less than `right`, `1` if they are equal and `2` if it is greater.
pub(crate) fn num_compare(left: u64, right: u64) -> i32 {
    if small(intrinsic("<", &[left, right])) == 1 {
        return 0;
    }
    if num_equal(left, right) == 1 {
        return 1;
    }
    2
}

pub(crate) fn string_char_at(string: u64, index: u32) -> i32 {
    small(intrinsic("string-ref", &[string, fix(index)]))
}

/// `0` if `left` sorts before `right`, `1` if they are equal and `2` if it sorts after.
pub(crate) fn string_compare(left: u64, right: u64) -> i32 {
    if small(intrinsic("string<?", &[left, right])) == 1 {
        return 0;
    }
    if string_equal(left, right) == 1 {
        return 1;
    }
    2
}

pub(crate) fn string_equal(left: u64, right: u64) -> i32 {
    small(intrinsic("string=?", &[left, right]))
}

pub(crate) fn string_concat(left: u64, right: u64) -> u64 {
    intrinsic("string-append", &[left, right])
}

pub(crate) fn string_slice(string: u64, start: u32, end: u32) -> u64 {
    intrinsic("substring", &[string, fix(start), fix(end)])
}

pub(crate) fn string_builder_length_after(length: u32, added: u64) -> i32 {
    small(intrinsic("string-builder-length-after", &[fix(length), added]))
}

pub(crate) fn string_builder_to_string(builder: u64, length: u32) -> u64 {
    intrinsic("string-builder->string", &[builder, fix(length)])
}

pub(crate) fn string_buffer_len(buffer: u64) -> i32 {
    small(intrinsic("string-buffer-length", &[buffer]))
}

pub(crate) fn string_buffer_to_string(buffer: u64) -> u64 {
    intrinsic("string-buffer->string", &[buffer])
}

/// The value of `key`, or `ERROR_SENTINEL` with `ERR_NOT_FOUND` when the table has none.
pub(crate) fn ephemeron_get(table: u64, key: u64) -> u64 {
    let missing = Value::NONE.to_bits();
    let found = intrinsic("ephemeron-table-ref", &[table, key, missing]);
    if found == missing {
        set_last_error(ERR_NOT_FOUND);
        return ERROR_SENTINEL;
    }
    found
}

pub(crate) fn ephemeron_has(table: u64, key: u64) -> i32 {
    small(intrinsic("ephemeron-table-has?", &[table, key]))
}

/// Deletes `key`, and returns whether the table had it.
pub(crate) fn ephemeron_delete(table: u64, key: u64) -> i32 {
    let had = ephemeron_has(table, key);
    if had < 0 {
        return had;
    }
    let deleted = intrinsic("ephemeron-table-delete!", &[table, key]);
    if deleted == ERROR_SENTINEL {
        return -(last_error() as i32);
    }
    had
}

pub(crate) fn ephemeron_len(table: u64) -> i32 {
    small(intrinsic("ephemeron-table-length", &[table]))
}

pub(crate) fn ephemeron_entries(table: u64) -> u64 {
    intrinsic("ephemeron-table->vector", &[table])
}

pub(crate) fn make_bytevector(length: u32, fill: u32) -> u64 {
    intrinsic("make-bytevector", &[fix(length), fix(fill)])
}

pub(crate) fn bytevector_len(bytes: u64) -> i32 {
    small(intrinsic("bytevector-length", &[bytes]))
}

pub(crate) fn bytevector_ref(bytes: u64, index: u32) -> i32 {
    small(intrinsic("bytevector-int-ref", &[bytes, fix(index), Value::FALSE.to_bits(), fix(1)]))
}

pub(crate) fn bytevector_set(bytes: u64, index: u32, byte: u32) -> i32 {
    let stored = intrinsic("bytevector-int-set!", &[bytes, fix(index), fix(byte), Value::FALSE.to_bits(), fix(1)]);
    if stored == ERROR_SENTINEL {
        return -(last_error() as i32);
    }
    OK
}

pub(crate) fn string_from_bv(bytes: u64, start: u32, end: u32) -> u64 {
    intrinsic("utf8->string", &[bytes, fix(start), fix(end)])
}

pub(crate) fn intern_symbol(string: u64) -> u64 {
    intrinsic("string->symbol", &[string])
}

pub(crate) fn eqv(left: u64, right: u64) -> i32 {
    small(intrinsic("eqv?", &[left, right]))
}

pub(crate) fn equal(left: u64, right: u64) -> i32 {
    small(intrinsic("equal?", &[left, right]))
}

pub(crate) fn struct_type(instance: u64) -> u64 {
    intrinsic("struct-type", &[instance])
}

/// Makes an error object of `message` and the items of the list `irritants`.
pub(crate) fn make_error(message: u64, irritants: u64) -> u64 {
    let mut args = vec![message];
    let mut rest = irritants;
    while rest != Value::NULL.to_bits() {
        args.push(gcc_car(rest));
        rest = gcc_cdr(rest);
    }
    intrinsic("make-error", &args)
}

/// Makes a struct type, as [`ragwort_common_core::structs::Structs::make_type`] does, with no owner.
pub(crate) fn make_struct_type(name: u64, parent: u64, fields: u64, field_flags: u64, flags: u64) -> u64 {
    crate::with_mutation_u64(|mc| {
        let [name, parent, fields, field_flags, flags] = [name, parent, fields, field_flags, flags].map(Value::from_bits);
        let made = Structs(mc).make_type(name, parent, fields, field_flags, flags, Value::FALSE).map_err(|_| crate::ERR_TYPE)?;
        Ok(Value::object(mc, made))
    })
}

/// Makes an instance of the struct type `kind` with a value for every field.
pub(crate) fn make_struct(kind: u64, fields: &[u64]) -> u64 {
    let mut args = vec![kind];
    args.extend(fields);
    intrinsic("make-struct", &args)
}

/// Returns whether `instance` is an instance of the struct type `kind`, or of a type that derives from it.
pub(crate) fn struct_is(instance: u64, kind: u64) -> bool {
    small(intrinsic("struct-derived-from?", &[instance, kind])) == 1
}

pub(crate) fn struct_ref(instance: u64, index: u32) -> u64 {
    intrinsic("struct-field", &[instance, fix(index)])
}

pub(crate) fn make_vector(length: u32, fill: u64) -> u64 {
    intrinsic("make-vector", &[fix(length), fill])
}

pub(crate) fn vector_len(vector: u64) -> i32 {
    small(intrinsic("vector-length", &[vector]))
}

pub(crate) fn vector_ref(vector: u64, index: u32) -> u64 {
    intrinsic("vector-ref", &[vector, fix(index)])
}

/// Returns the float that `bits` is, or `None` if it is no flonum.
pub(crate) fn as_flonum(bits: u64) -> Option<f64> {
    with_arena_mut(None, |rt| rt.arena.mutate(|mc| Value::from_bits(bits).as_flonum(mc)))
}

pub(crate) fn struct_set(instance: u64, index: u32, val: u64) -> i32 {
    status(intrinsic("struct-set!", &[instance, struct_type(instance), fix(index), val]))
}

pub(crate) fn struct_set_meta(kind: u64, meta: u64) -> i32 {
    status(intrinsic("set-struct-meta!", &[kind, meta]))
}

pub(crate) fn struct_meta(kind: u64) -> u64 {
    intrinsic("struct-meta", &[kind])
}

pub(crate) fn table_freeze(table: u64) -> i32 {
    status(intrinsic("table-freeze!", &[table]))
}

/// Returns the shape of tables with the keys `keys`, which can be of any kind, unlike the ones of `gch_shape_from_scratch`.
pub(crate) fn shape_of(keys: &[u64]) -> u64 {
    crate::with_mutation_u64(|mc| {
        let keys: Vec<Value<'_>> = keys.iter().copied().map(Value::from_bits).collect();
        Ok(Tables::new(mc).shape(&keys).map_err(|_| crate::ERR_INVALID_ARG)?.value(mc))
    })
}

/// Writes `text` to the start of the scratch buffer.
pub(crate) fn write_text(text: &str) {
    assert_ne!(crate::scratch_reserve(text.len().max(1) as u32), 0);
    crate::with_arena_mut((), |rt| rt.scratch.bytes[..text.len()].copy_from_slice(text.as_bytes()));
}

/// Writes `texts` to the scratch buffer as `gch_shape_from_scratch` and `gch_strings_from_scratch` read them, and returns their
/// number and the number of bytes.
pub(crate) fn write_texts(texts: &[&str]) -> (u32, u32) {
    let mut bytes = Vec::new();
    for text in texts {
        bytes.extend((text.len() as u32).to_le_bytes());
    }
    for text in texts {
        bytes.extend(text.as_bytes());
    }
    assert_ne!(crate::scratch_reserve(bytes.len().max(1) as u32), 0);
    crate::with_arena_mut((), |rt| rt.scratch.bytes[..bytes.len()].copy_from_slice(&bytes));
    (texts.len() as u32, bytes.len() as u32)
}

/// Returns a table of `shape` with the values `values`.
pub(crate) fn shaped_table(shape: u64, values: &[u64]) -> u64 {
    for &value in values {
        assert!(crate::coroutines::push(value) >= 0);
    }
    gch_shaped_table(shape, values.len() as u32)
}

pub(crate) fn make_weak(target: u64) -> u64 {
    intrinsic("make-weak", &[target])
}

/// The value of the weak reference `weak`, or `#nil` once the object it held has died.
pub(crate) fn weak_get(weak: u64) -> u64 {
    intrinsic("weak/upgrade", &[weak])
}

pub(crate) fn make_ephemeron_table() -> u64 {
    intrinsic("make-ephemeron-table", &[])
}

pub(crate) fn ephemeron_set(table: u64, key: u64, val: u64) -> i32 {
    status(intrinsic("ephemeron-table-set!", &[table, key, val]))
}

pub(crate) fn make_string_builder(bytes: u32) -> u64 {
    intrinsic("make-string-builder", &[fix(bytes)])
}

pub(crate) fn string_builder_add(builder: u64, length: u32, added: u64) -> u64 {
    intrinsic("string-builder-add!", &[builder, fix(length), added])
}

pub(crate) fn make_string_buffer(bytes: u32) -> u64 {
    intrinsic("make-string-buffer", &[fix(bytes)])
}

pub(crate) fn string_buffer_add(buffer: u64, added: u64) -> i32 {
    status(intrinsic("string-buffer-add!", &[buffer, added]))
}

/// Returns root slot `index`, which a host reads from the root window.
pub(crate) fn root(index: u32) -> u64 {
    with_arena_mut(None, |rt| rt.arena.mutate(|mc| mc.host_root(index as usize).map(Value::to_bits))).expect("a root slot")
}

/// Stores `bits` in host root slot `index` as the host does: a plain store into the table, with no barrier.
pub(crate) fn set_root(index: u32, bits: u64) {
    let stored = with_arena_mut(false, |rt| rt.arena.mutate(|mc| mc.set_host_root(index as usize, Value::from_bits(bits))));
    assert!(stored, "slot {index} is in the table");
}

/// Returns whether `bits` is an object of type `T`.
pub(crate) fn is_object<T: Object>(bits: u64) -> bool {
    with_arena_mut(false, |rt| rt.arena.mutate(|mc| Value::from_bits(bits).downcast::<T>(mc).is_some()))
}

/// The function, the arity and the count of upvalues of a closure.
pub(crate) fn closure_parts(closure: u64) -> (u32, u32, usize) {
    let parts = with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| {
            let closure = Value::from_bits(closure).downcast::<WasmClosure>(mc)?;
            Some((closure.func_idx(mc), closure.arity(mc), closure.len(mc)))
        })
    });
    parts.expect("a closure")
}

/// Upvalue `index` of a closure.
pub(crate) fn upvalue(closure: u64, index: usize) -> u64 {
    let read = with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| Some(Value::from_bits(closure).downcast::<WasmClosure>(mc)?.items(mc).get(index).to_bits()))
    });
    read.expect("a closure")
}

/// The `before`, `after` and `parent` of a winder.
pub(crate) fn winder_parts(winder: u64) -> (u64, u64, u64) {
    let parts = with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| {
            let winder = Value::from_bits(winder).downcast::<WasmWinder>(mc)?;
            Some((winder.before(mc).to_bits(), winder.after(mc).to_bits(), winder.parent(mc).to_bits()))
        })
    });
    parts.expect("a winder")
}

pub(crate) fn continuation_winders(continuation: u64) -> u64 {
    let winders = with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| Some(Value::from_bits(continuation).downcast::<WasmContinuation>(mc)?.winders(mc).to_bits()))
    });
    winders.expect("a continuation")
}

pub(crate) fn coroutine_state(coroutine: u64) -> u32 {
    let state = with_arena_mut(None, |rt| rt.arena.mutate(|mc| Some(Value::from_bits(coroutine).downcast::<WasmCoroutine>(mc)?.state(mc))));
    state.expect("a coroutine")
}

/// The procedure and the winders of a coroutine.
pub(crate) fn coroutine_parts(coroutine: u64) -> (u64, u64) {
    let parts = with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| {
            let coroutine = Value::from_bits(coroutine).downcast::<WasmCoroutine>(mc)?;
            Some((coroutine.proc(mc).to_bits(), coroutine.winders(mc).to_bits()))
        })
    });
    parts.expect("a coroutine")
}

pub(crate) fn error_trace(error: u64) -> u64 {
    let trace = with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| {
            let error = Value::from_bits(error).downcast::<ragwort_common_core::objects::Condition>(mc)?;
            Some(ragwort_common_core::objects::ConditionFields::trace(error, mc).to_bits())
        })
    });
    trace.expect("an error object")
}
