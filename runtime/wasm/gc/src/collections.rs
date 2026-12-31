//! Pairs, vectors, tables, and strings.

use ragwort_common_core::Fault;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::table::{SHAPE_KEYS, Shape, ShapeError, Table, Tables};
use ragwort_common_types::vector::{AnyVector, VectorError, Vectors};

use crate::{
    ERR_DUPLICATE, ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_NOT_FOUND, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_TYPE, ERROR_SENTINEL, OK, SMALL, Scratch,
    code, room, set_last_error, with_mutation_i32, with_mutation_u64, with_slots,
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

pub fn vector_set(vec: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let vec = AnyVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        match vec.set(mc, index as usize, Value::from_bits(val)) {
            Ok(()) => Ok(OK),
            Err(VectorError::Immutable) => Err(ERR_IMMUTABLE),
            Err(VectorError::OutOfRange) => Err(ERR_OUT_OF_BOUNDS),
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

/// Returns the value of `key` in `table`.
pub fn table_get(table: u64, key: u64) -> u64 {
    with_mutation_u64(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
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
        // Growing may copy every entry into a table twice the size.
        room(mc, table.len(mc).saturating_mul(32) + SMALL)?;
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

/// Returns a newly allocated vector of all keys in `table` in insertion order.
pub fn table_keys(table: u64) -> u64 {
    with_mutation_u64(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        let len = table.len(mc);
        room(mc, len.saturating_mul(8) + SMALL)?;
        mc.spend_work(len as u64).map_err(code)?;
        let mut keys = Vec::with_capacity(len);
        for (k, _v) in table.entries(mc) {
            keys.push(k);
        }
        let vec = Vectors::new(mc).from_slice(&keys).map_err(code)?;
        Ok(vec.value(mc))
    })
}

/// Makes `table` read-only for good. The values in it stay as they are.
pub fn table_freeze(table: u64) -> i32 {
    with_mutation_i32(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        // The first frozen table of a shape makes the frozen twin of the shape.
        room(mc, SMALL)?;
        table.freeze(mc).map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(OK)
    })
}

/// Returns the shape with the keys of `shape` in which the read-only keys of `shape` and those of `keys` are read-only. Bit `n` of `keys` is for the
/// key at position `n`.
pub fn shape_freeze_keys(shape: u64, keys: u64) -> u64 {
    with_mutation_u64(|mc| {
        let shape = Shape::of(Value::from_bits(shape)).ok_or(ERR_TYPE)?;
        if u64::BITS - keys.leading_zeros() > shape.len(mc) as u32 {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        // A shape, and the list of the shapes made from the plain one.
        room(mc, 4 * SMALL)?;
        Ok(shape.with_locked(mc, shape.locked(mc) | keys).map_err(|_| ERR_OUT_OF_MEMORY)?.value(mc))
    })
}

/// Returns the shape of the tables whose keys are the symbols named by the `count` texts in the first `len` bytes of the scratch
/// buffer. See `Texts` in the crate root.
pub fn shape_from_scratch(count: u32, len: u32) -> u64 {
    if count as usize > SHAPE_KEYS {
        set_last_error(ERR_OUT_OF_BOUNDS);
        return ERROR_SENTINEL;
    }
    let Some(scratch) = Scratch::take(len) else { return ERROR_SENTINEL };
    let made = with_mutation_u64(|mc| {
        // A new name makes a string, a symbol and a shape.
        let names = scratch.texts(mc, count, 3 * SMALL)?;
        let strings = Strings::new(mc);
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        let mut shape = Tables::new(mc).root().map_err(code)?;
        for name in names {
            let key = symbols.intern_str(&strings, name?).map_err(code)?;
            shape = match shape.child(mc, key.value(mc)) {
                Ok(shape) => shape,
                Err(ShapeError::Duplicate(_)) => return Err(ERR_DUPLICATE),
                Err(ShapeError::Identity(_)) => return Err(ERR_INVALID_ARG),
                Err(ShapeError::TooMany(_)) => return Err(ERR_OUT_OF_BOUNDS),
                Err(ShapeError::Arena(error)) => return Err(code(error)),
            };
        }
        Ok(shape.value(mc))
    });
    scratch.give_back();
    made
}

/// Returns a new type of tables. The first `len` bytes of the scratch buffer hold `count` texts: the name of the type, then its keys. The key at
/// position `n` can change if bit `n` of `mutable` is set. The tables of the type have the meta table `meta`, or none if it is `#f`.
pub fn table_type(count: u32, len: u32, mutable: u64, meta: u64) -> u64 {
    let Some(scratch) = Scratch::take(len) else { return ERROR_SENTINEL };
    let made = with_mutation_u64(|mc| {
        let keys = count.checked_sub(1).ok_or(ERR_INVALID_ARG)?;
        if keys as usize > SHAPE_KEYS || u64::BITS - mutable.leading_zeros() > keys {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let meta = type_meta(meta)?;
        let (name, fields) = type_names(mc, &scratch, count)?;
        Ok(Tables::new(mc).make_type(name.name(mc), &fields, mutable, meta).map_err(type_status)?.value(mc))
    });
    scratch.give_back();
    made
}

/// Returns a new enum with the name `name`, a string. It has no variants yet: see [`variant_type`]. The tables of all its variants have the meta table `meta`, or none if it
/// is `#f`.
pub fn enum_type(name: u64, meta: u64) -> u64 {
    with_mutation_u64(|mc| {
        let name = Strings::new(mc).string(Value::from_bits(name)).ok_or(ERR_TYPE)?;
        let meta = type_meta(meta)?;
        room(mc, 3 * SMALL)?;
        Ok(Tables::new(mc).make_enum(name, meta).map_err(type_status)?.value(mc))
    })
}

/// Adds a variant to the enum `whole`, after those that it has, and returns the variant's type. The first `len` bytes of the scratch buffer hold `count` texts: the name of
/// the type, then its keys, which are all read-only.
pub fn variant_type(whole: u64, count: u32, len: u32) -> u64 {
    let Some(scratch) = Scratch::take(len) else { return ERROR_SENTINEL };
    let made = with_mutation_u64(|mc| {
        let whole = Shape::of_enum(mc, Value::from_bits(whole)).ok_or(ERR_TYPE)?;
        if count as usize > 1 + SHAPE_KEYS {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let (name, fields) = type_names(mc, &scratch, count)?;
        Ok(Tables::new(mc).make_variant(whole, name.name(mc), &fields).map_err(type_status)?.value(mc))
    });
    scratch.give_back();
    made
}

/// Returns the meta table `meta` of a new type, or `None` if it is `#f`.
fn type_meta<'gc>(meta: u64) -> Result<Option<Table<'gc>>, i32> {
    let meta = Value::from_bits(meta);
    if meta == Value::FALSE {
        return Ok(None);
    }
    Ok(Some(Table::of(meta).ok_or(ERR_TYPE)?))
}

/// Returns the name of a new type and its keys, which are the `count` texts in `scratch`.
fn type_names<'gc>(mc: &Mutation<'gc>, scratch: &Scratch, count: u32) -> Result<(Symbol<'gc>, Vec<Value<'gc>>), i32> {
    // A new name makes a string, a symbol and a shape, and so does the type.
    let mut names = scratch.texts(mc, count, 3 * SMALL)?;
    let strings = Strings::new(mc);
    let symbols = Symbols::of_arena(mc).map_err(code)?;
    let name = symbols.intern_str(&strings, names.next().ok_or(ERR_INVALID_ARG)??).map_err(code)?;
    let mut fields = Vec::with_capacity(count as usize);
    for key in names {
        fields.push(symbols.intern_str(&strings, key?).map_err(code)?.value(mc));
    }
    Ok((name, fields))
}

/// Returns the status for a type that could not be made.
fn type_status(error: ShapeError) -> i32 {
    match error {
        ShapeError::Duplicate(_) => ERR_DUPLICATE,
        ShapeError::Identity(_) => ERR_INVALID_ARG,
        ShapeError::TooMany(_) => ERR_OUT_OF_BOUNDS,
        ShapeError::Arena(error) => code(error),
    }
}

/// Returns a table of `shape` whose values are the top `count` slots below `sp`, deepest first, and pops them. Keys
/// past the last value stay absent. It spends a unit of work for each value.
pub fn shaped_table(shape: u64, count: u32) -> u64 {
    with_slots::<SHAPE_KEYS>(count, |mc, values| {
        // Nothing checks the values, so typed code could not trust a table of its own types from here.
        let shape = Shape::of(Value::from_bits(shape)).filter(|shape| !shape.is_checked(mc)).ok_or(ERR_TYPE)?;
        room(mc, values.len().saturating_mul(8) + SMALL)?;
        mc.spend_work(values.len() as u64).map_err(code)?;
        let values = values.iter().map(|&value| Some(Value::from_bits(value)));
        Ok(Tables::new(mc).shaped(shape, values).map_err(code)?.value(mc))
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
