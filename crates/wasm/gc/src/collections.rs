//! Pairs, vectors, bytevectors, tables, strings, symbols, and equality (`eqv?` / `equal?`).

use std::cmp::Ordering;

use ragwort_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_types::Error;
use ragwort_types::equal::Equality;
use ragwort_types::gc::Value;
use ragwort_vm_core::equal::VmContent;
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_types::table::{Table, Tables};
use ragwort_types::vector::{AnyVector, Vectors};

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

pub fn car(pair: u64) -> u64 {
    with_mutation_u64(|mc| {
        let pair = Pair::of(Value::from_bits(pair)).ok_or(ERR_TYPE)?;
        Ok(pair.head(mc))
    })
}

pub fn cdr(pair: u64) -> u64 {
    with_mutation_u64(|mc| {
        let pair = Pair::of(Value::from_bits(pair)).ok_or(ERR_TYPE)?;
        Ok(pair.tail(mc))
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
        let vec = AnyVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        i32::try_from(vec.len(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

pub fn vector_ref(vec: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let vec = AnyVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        vec.get(mc, index as usize).ok_or(ERR_OUT_OF_BOUNDS)
    })
}

pub fn vector_set(vec: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let any = AnyVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        let AnyVector::Mutable(mutable) = any else {
            return Err(ERR_IMMUTABLE);
        };
        let items = mutable.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        items.set(mc, index as usize, Value::from_bits(val));
        Ok(OK)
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

pub fn make_bytevector(len: u32, fill: u32) -> u64 {
    with_mutation_u64(|mc| {
        let byte = u8::try_from(fill).map_err(|_| ERR_INVALID_ARG)?;
        room(mc, len as usize + SMALL)?;
        mc.spend_work(u64::from(len.div_ceil(8))).map_err(code)?;
        let bv = Bytevectors::new(mc).make(len as usize, byte).map_err(code)?;
        Ok(bv.value(mc))
    })
}

pub fn bytevector_len(bv: u64) -> i32 {
    with_mutation_i32(|mc| {
        let bv = AnyBytevector::of(Value::from_bits(bv)).ok_or(ERR_TYPE)?;
        i32::try_from(bv.len(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

pub fn bytevector_ref(bv: u64, index: u32) -> i32 {
    with_mutation_i32(|mc| {
        let bv = AnyBytevector::of(Value::from_bits(bv)).ok_or(ERR_TYPE)?;
        let byte = bv.get(mc, index as usize).ok_or(ERR_OUT_OF_BOUNDS)?;
        Ok(i32::from(byte))
    })
}

pub fn bytevector_set(bv: u64, index: u32, byte: u32) -> i32 {
    with_mutation_i32(|mc| {
        let byte = u8::try_from(byte).map_err(|_| ERR_INVALID_ARG)?;
        let val = Value::from_bits(bv);
        let _any = AnyBytevector::of(val).ok_or(ERR_TYPE)?;
        let mutable = Bytevectors::new(mc).mutable(val).ok_or(ERR_IMMUTABLE)?;
        if !mutable.set(mc, index as usize, byte) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(OK)
    })
}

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
        room(mc, table.len(mc).saturating_mul(8) + SMALL)?;
        mc.spend_work(table.len(mc) as u64).map_err(code)?;
        let entries = table.entries(mc).map_err(code)?;
        let mut keys = Vec::with_capacity(table.len(mc));
        for (k, _v) in entries {
            keys.push(k);
        }
        let vec = Vectors::new(mc).from_slice(&keys).map_err(code)?;
        Ok(vec.value(mc))
    })
}

// ---------------------------------------------------------------------------
// Strings & Symbols
// ---------------------------------------------------------------------------

pub fn string_from_bv(bv: u64, start: u32, end: u32) -> u64 {
    with_mutation_u64(|mc| {
        let bv = AnyBytevector::of(Value::from_bits(bv)).ok_or(ERR_TYPE)?;
        let (start, end) = (start as usize, end as usize);
        if start > end || end > bv.len(mc) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        room(mc, end - start + SMALL)?;
        let s = Strings::new(mc)
            .from_utf8_of(bv, start, end)
            .map_err(code)?;
        Ok(s.value())
    })
}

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

pub fn string_equal(a: u64, b: u64) -> i32 {
    with_mutation_i32(|mc| {
        let strings = Strings::new(mc);
        let a = strings.string(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = strings.string(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let eq = string::equal(&strings, a, b).map_err(code)?;
        Ok(i32::from(eq))
    })
}

/// Compares two strings lexicographically: `0` = less, `1` = equal, `2` = greater, or negative error.
pub fn string_compare(a: u64, b: u64) -> i32 {
    with_mutation_i32(|mc| {
        let strings = Strings::new(mc);
        let a = strings.string(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = strings.string(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        match string::compare(&strings, a, b).map_err(code)? {
            Ordering::Less => Ok(0),
            Ordering::Equal => Ok(1),
            Ordering::Greater => Ok(2),
        }
    })
}

pub fn string_concat(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        let strings = Strings::new(mc);
        let a = strings.string(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = strings.string(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        room(mc, string::byte_len(&strings, a) + string::byte_len(&strings, b) + SMALL)?;
        let out = string::concat(&strings, a, b).map_err(code)?;
        Ok(out.value())
    })
}

/// Returns the Unicode scalar value (`u32` as `i32`) at character index `index`, or negative error.
pub fn string_char_at(s: u64, index: u32) -> i32 {
    with_mutation_i32(|mc| {
        let strings = Strings::new(mc);
        let s = strings.string(Value::from_bits(s)).ok_or(ERR_TYPE)?;
        let idx = index as usize;
        if idx >= string::len(&strings, s) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let ch = string::char_at(&strings, s, idx).map_err(code)?;
        Ok(ch as i32)
    })
}

/// Returns the substring `[start..end)` by character index.
pub fn string_slice(s: u64, start: u32, end: u32) -> u64 {
    with_mutation_u64(|mc| {
        let strings = Strings::new(mc);
        let s = strings.string(Value::from_bits(s)).ok_or(ERR_TYPE)?;
        let (start, end) = (start as usize, end as usize);
        if start > end || end > string::len(&strings, s) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        room(mc, string::byte_len(&strings, s) + SMALL)?;
        let out = string::substring(&strings, s, start, end).map_err(code)?;
        Ok(out.value())
    })
}

pub fn intern_symbol(s: u64) -> u64 {
    with_mutation_u64(|mc| {
        let strings = Strings::new(mc);
        let s = strings.string(Value::from_bits(s)).ok_or(ERR_TYPE)?;
        room(mc, string::byte_len(&strings, s) + SMALL)?;
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        let sym = symbols.intern(&strings, s).map_err(code)?;
        Ok(sym.value(mc))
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
