//! Pairs, vectors, bytevectors, tables, strings, symbols, and equality (`eqv?` / `equal?`).

use ragwort_common_core::Fault;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::Error;
use ragwort_common_types::equal::Equality;
use ragwort_common_types::gc::Value;
use ragwort_common_core::equal::VmContent;
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::table::{Shape, ShapeError, Table, Tables};
use ragwort_common_types::vector::{AnyVector, EveryVector, VectorError, Vectors};

use crate::{
    ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_NOT_FOUND, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_WORK, ERR_TYPE, OK, SMALL, clear_error, room,
    code, with_mutation_i32, with_mutation_u64,
};

// ---------------------------------------------------------------------------
// Pairs
// ---------------------------------------------------------------------------

pub fn cons(head: u64, tail: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let pair = Pairs::new(mc)
            .cons(Value::from_bits(head), Value::from_bits(tail))
            .map_err(code)?;
        Ok(pair.value(mc))
    })
}

/// Returns the head of `pair`. A value that is no pair fails with `ERR_TYPE`, and blames `car` as the VM does, since compiled
/// code calls this as the slow path of its inline `car`.
pub fn car(pair: u64) -> u64 {
    with_mutation_u64(|mc| {
        let Some(found) = Pair::of(Value::from_bits(pair)) else {
            crate::intrinsics::note_inline_failure(Intrinsic::Car, Fault::WrongType, &[pair]);
            return Err(ERR_TYPE);
        };
        Ok(found.head(mc))
    })
}

/// Returns the tail of `pair`. A value that is no pair fails with `ERR_TYPE`, and blames `cdr`. See [`car`].
pub fn cdr(pair: u64) -> u64 {
    with_mutation_u64(|mc| {
        let Some(found) = Pair::of(Value::from_bits(pair)) else {
            crate::intrinsics::note_inline_failure(Intrinsic::Cdr, Fault::WrongType, &[pair]);
            return Err(ERR_TYPE);
        };
        Ok(found.tail(mc))
    })
}

// ---------------------------------------------------------------------------
// Vectors
// ---------------------------------------------------------------------------

pub fn make_vector(len: u32, fill: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, (len as usize).saturating_mul(8) + SMALL)?;
        mc.spend_work(u64::from(len)).map_err(code)?;
        let vec = Vectors::new(mc)
            .make(len as usize, Value::from_bits(fill))
            .map_err(code)?;
        Ok(vec.value(mc))
    })
}

pub fn vector_len(vec: u64) -> i32 {
    with_mutation_i32(|mc| {
        let vec = EveryVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        i32::try_from(vec.len(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Returns item `index` of `vec`. A vector that the host keeps reads an item from the host the first time and caches it.
pub fn vector_ref(vec: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let vec = EveryVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        if let EveryVector::Arena(arena) = vec {
            return arena.get(mc, index as usize).ok_or(ERR_OUT_OF_BOUNDS);
        }
        // The cache may grow, and the host is asked only after the room is there.
        room(mc, SMALL)?;
        vec.get(mc, index as usize).map_err(code)?.ok_or(ERR_OUT_OF_BOUNDS)
    })
}

/// Writes item `item` of `object`, a vector (immutable too), a box or a struct (field `item`, immutable too), while the loader
/// builds a cyclic constant: one whose parts refer back to it. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
pub fn fill_constant(object: u64, item: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let object = Value::from_bits(object);
        let val = Value::from_bits(val);
        if let Some(vector) = ragwort_common_types::vector::AnyVector::of(object) {
            if vector.fill(mc, item as usize, val) {
                return Ok(OK);
            }
            return Err(ERR_OUT_OF_BOUNDS);
        }
        if let Some(inst) = object.downcast::<ragwort_common_core::objects::Struct>(mc) {
            let fields = ragwort_common_core::objects::StructFields::items(inst, mc);
            if item as usize >= fields.len() {
                return Err(ERR_OUT_OF_BOUNDS);
            }
            fields.set(mc, item as usize, val);
            return Ok(OK);
        }
        let made = object.downcast::<ragwort_common_core::objects::Box>(mc).ok_or(ERR_TYPE)?;
        if item != 0 {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        ragwort_common_core::objects::BoxFields::set_value(made, mc, val);
        Ok(OK)
    })
}

pub fn vector_set(vec: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let vec = EveryVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        if let EveryVector::External(_) = vec {
            room(mc, SMALL)?;
        }
        match vec.set(mc, index as usize, Value::from_bits(val)) {
            Ok(()) => Ok(OK),
            Err(VectorError::Immutable) => Err(ERR_IMMUTABLE),
            Err(VectorError::OutOfRange) => Err(ERR_OUT_OF_BOUNDS),
            // The VM refuses a value that the host cannot keep as a wrong type.
            Err(VectorError::Refused) => Err(ERR_TYPE),
            Err(VectorError::Arena(error)) => Err(code(error)),
        }
    })
}

/// Returns an immutable snapshot of `vec`.
pub fn vector_freeze(vec: u64) -> u64 {
    with_mutation_u64(|mc| {
        let vec = Vectors::new(mc).vector(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        room(mc, vec.len(mc).saturating_mul(8) + SMALL)?;
        mc.spend_work(vec.len(mc) as u64).map_err(code)?;
        let frozen = Vectors::new(mc).freeze(vec).map_err(code)?;
        Ok(frozen.value(mc))
    })
}

// ---------------------------------------------------------------------------
// Bytevectors
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Tables
// ---------------------------------------------------------------------------

pub fn make_table() -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let table = Tables::new(mc).make().map_err(code)?;
        Ok(table.value(mc))
    })
}

pub fn table_len(table: u64) -> i32 {
    with_mutation_i32(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        i32::try_from(table.len(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Returns the value of `key` in `table`. A table that the host keeps reads a key from the host the first time and caches it.
pub fn table_get(table: u64, key: u64) -> u64 {
    with_mutation_u64(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        if table.is_external() {
            // The cache may grow, and the host is asked only after the room is there.
            room(mc, SMALL)?;
        }
        match table.get(mc, Value::from_bits(key)) {
            Ok(Some(val)) => Ok(val),
            Ok(None) => Err(ERR_NOT_FOUND),
            Err(error) => Err(code(error)),
        }
    })
}

pub fn table_has(table: u64, key: u64) -> i32 {
    with_mutation_i32(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        let present = table.has(mc, Value::from_bits(key)).map_err(code)?;
        Ok(i32::from(present))
    })
}

pub fn table_set(table: u64, key: u64, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        if table.is_external() {
            // Only the cache grows. Its length would be a question to the host, asked again if a collection runs first.
            room(mc, SMALL)?;
        } else {
            // Growing may copy every entry into a table twice the size.
            room(mc, table.len(mc).saturating_mul(32) + SMALL)?;
        }
        match table.set(mc, Value::from_bits(key), Value::from_bits(val)) {
            Ok(()) => Ok(OK),
            Err(error) => Err(code(error)),
        }
    })
}

pub fn table_delete(table: u64, key: u64) -> i32 {
    with_mutation_i32(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        match table.delete(mc, Value::from_bits(key)) {
            Ok(removed) => Ok(i32::from(removed)),
            Err(error) => Err(code(error)),
        }
    })
}

/// Freezes `table` in place so future mutations fail with [`ERR_IMMUTABLE`].
pub fn table_freeze(table: u64) -> i32 {
    with_mutation_i32(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        table.freeze(mc).map_err(code)?;
        Ok(OK)
    })
}

/// Returns a newly allocated vector of all keys in `table` in insertion order.
pub fn table_keys(table: u64) -> u64 {
    with_mutation_u64(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        // The length of a table that the host keeps is a question to the host, so it is asked once.
        let len = table.len(mc);
        room(mc, len.saturating_mul(8) + SMALL)?;
        mc.spend_work(len as u64).map_err(code)?;
        let entries = table.entries(mc).map_err(code)?;
        let mut keys = Vec::with_capacity(len);
        for (k, _v) in entries {
            keys.push(k);
        }
        let vec = Vectors::new(mc).from_slice(&keys).map_err(code)?;
        Ok(vec.value(mc))
    })
}

/// Returns the shape of the tables whose keys are the items of the vector `keys`, in order. It spends a unit of work for each.
pub fn make_shape(keys: u64) -> u64 {
    with_mutation_u64(|mc| {
        let keys = AnyVector::of(Value::from_bits(keys)).ok_or(ERR_TYPE)?;
        let len = keys.len(mc);
        room(mc, len.saturating_mul(64) + SMALL)?;
        mc.spend_work(len as u64).map_err(code)?;
        let mut listed = Vec::with_capacity(len);
        for index in 0..len {
            listed.push(keys.get(mc, index).ok_or(ERR_OUT_OF_BOUNDS)?);
        }
        match Tables::new(mc).shape(&listed) {
            Ok(shape) => Ok(shape.value(mc)),
            Err(ShapeError::Duplicate(_) | ShapeError::Identity(_)) => Err(ERR_INVALID_ARG),
            Err(ShapeError::TooMany(_)) => Err(ERR_OUT_OF_BOUNDS),
            Err(ShapeError::Arena(error)) => Err(code(error)),
        }
    })
}

/// Returns whether `value` is a shape: `1` or `0`.
pub fn is_shape(value: u64) -> i32 {
    with_mutation_i32(|_| Ok(i32::from(Shape::of(Value::from_bits(value)).is_some())))
}

/// Returns a table of `shape` whose values are the items of the vector `values`, in the order of its keys. It spends a unit of
/// work for each.
pub fn make_shaped_table(shape: u64, values: u64) -> u64 {
    with_mutation_u64(|mc| {
        let shape = Shape::of(Value::from_bits(shape)).ok_or(ERR_TYPE)?;
        let values = AnyVector::of(Value::from_bits(values)).ok_or(ERR_TYPE)?;
        let len = values.len(mc);
        room(mc, len.saturating_mul(8) + SMALL)?;
        mc.spend_work(len as u64).map_err(code)?;
        let mut listed = Vec::with_capacity(len);
        for index in 0..len {
            listed.push(values.get(mc, index));
        }
        Ok(Tables::new(mc).shaped(shape, listed.into_iter()).map_err(code)?.value(mc))
    })
}

// ---------------------------------------------------------------------------
// Strings & Symbols
// ---------------------------------------------------------------------------

pub fn string_len(s: u64) -> i32 {
    with_mutation_i32(|mc| {
        let strings = Strings::new(mc);
        let s = strings.string(Value::from_bits(s)).ok_or(ERR_TYPE)?;
        i32::try_from(string::len(&strings, s)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

pub fn string_byte_len(s: u64) -> i32 {
    with_mutation_i32(|mc| {
        let strings = Strings::new(mc);
        let s = strings.string(Value::from_bits(s)).ok_or(ERR_TYPE)?;
        i32::try_from(string::byte_len(&strings, s)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

// ---------------------------------------------------------------------------
// Equality
// ---------------------------------------------------------------------------

pub fn eqv(a: u64, b: u64) -> i32 {
    if a == b {
        clear_error();
        return 1;
    }
    with_mutation_i32(|mc| {
        let same = Equality(mc).eqv_charged(Value::from_bits(a), Value::from_bits(b)).map_err(code)?;
        Ok(i32::from(same))
    })
}

/// Compares with Scheme `equal?`, including cyclic values. Each comparison spends a unit of the work allowance.
pub fn equal(a: u64, b: u64) -> i32 {
    if a == b {
        clear_error();
        return 1;
    }
    with_mutation_i32(|mc| {
        let most = mc.work_left();
        // Boxes and structs are the VM's, so they compare as in the VM.
        match Equality(mc).equal(VmContent, Value::from_bits(a), Value::from_bits(b), most) {
            Ok((same, compared)) => {
                mc.spend_work(compared).map_err(code)?;
                Ok(i32::from(same))
            }
            Err(Error::OutOfWork) => {
                // The comparison stopped at the bound, so the allowance is spent.
                let _spent = mc.spend_work(u64::MAX);
                Err(ERR_OUT_OF_WORK)
            }
            Err(error) => Err(code(error)),
        }
    })
}
