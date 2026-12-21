//! The operations of the exports that `gc_intrinsic` replaced (`docs/wasm-abi/exports.md`), for the runtime's tests. Each
//! runs its intrinsic and keeps the return convention of the export it replaces: a value or `ERROR_SENTINEL`, or an `i32`
//! (`1`/`0` for a boolean) or a status negated.

use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::Value;

use crate::abi::{gc_car, gc_cdr, gc_intrinsic};
use crate::{ERR_NOT_FOUND, ERROR_SENTINEL, OK, last_error, set_last_error};

/// Calls the intrinsic `name` on `args` through the running segment.
pub(crate) fn intrinsic(name: &str, args: &[u64]) -> u64 {
    let number = u32::from(Intrinsic::find(name).expect("an intrinsic").to_u16());
    for arg in args {
        assert!(crate::coroutines::push(*arg) >= 0);
    }
    gc_intrinsic(number, args.len() as u32)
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
        args.push(gc_car(rest));
        rest = gc_cdr(rest);
    }
    intrinsic("make-error", &args)
}
