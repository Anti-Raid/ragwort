//! Tables and vectors that the host keeps. The runtime holds only the host's handle, in an external reference of kind
//! [`HOST_TABLE_KIND`] or [`HOST_VECTOR_KIND`], and asks the host on every access through the import
//! `ragwort.host_object`. Nothing of the host's data is copied into the arena but the values that an access returns. See
//! `ABI.md`, section 4.10.
//!
//! An access runs in three parts, so that a collection never repeats a question to the host: a mutation reads the arguments,
//! the import runs outside any mutation, and a last mutation makes the answer, which it can run again after a collection.

use std::cell::RefCell;

use ragwort_common_core::kind::Kind;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::num::{Ints, Nums};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::table::{Key, KeyCopy};
use ragwort_common_types::vector::Vectors;

use crate::{ERR_INVALID_ARG, ERR_NOT_FOUND, ERR_OUT_OF_BOUNDS, OK, SMALL, code, room, with_arena_mut, with_mutation_u64};

/// The external kind of a table that the host keeps.
pub const HOST_TABLE_KIND: u32 = 2;
/// The external kind of a vector that the host keeps.
pub const HOST_VECTOR_KIND: u32 = 3;

// The operations of `ragwort.host_object`.
const TABLE_LEN: u32 = 0;
const TABLE_HAS: u32 = 1;
const TABLE_GET: u32 = 2;
const TABLE_SET: u32 = 3;
const TABLE_DELETE: u32 = 4;
const TABLE_KEYS: u32 = 5;
const TABLE_KEY: u32 = 6;
const VECTOR_LEN: u32 = 7;
const VECTOR_GET: u32 = 8;
const VECTOR_SET: u32 = 9;
const TAKE_TEXT: u32 = 10;

// The tags of an item of the exchange record.
const TAG_VOID: u64 = 0;
const TAG_NONE: u64 = 1;
const TAG_BOOLEAN: u64 = 2;
const TAG_CHAR: u64 = 3;
const TAG_INTEGER: u64 = 4;
const TAG_REAL: u64 = 5;
const TAG_STRING: u64 = 6;
const TAG_SYMBOL: u64 = 7;
const TAG_TABLE: u64 = 8;
const TAG_VECTOR: u64 = 9;

/// The words of an item: its tag, its bits, and the address and length of its text.
const ITEM_WORDS: usize = 4;
/// The first word of each item, and of the result buffer's address and capacity.
const KEY: usize = 0;
const VALUE: usize = KEY + ITEM_WORDS;
const RESULT: usize = VALUE + ITEM_WORDS;
const BUFFER: usize = RESULT + ITEM_WORDS;
const EXCHANGE_WORDS: usize = BUFFER + 2;
/// The bytes of result text that the buffer holds before the host has to keep the text for [`TAKE_TEXT`].
const BUFFER_BYTES: usize = 256;

/// The record that the runtime and the host exchange items in, with the text of each item.
struct Exchange {
    words: Vec<u64>,
    key_text: Vec<u8>,
    value_text: Vec<u8>,
    result_text: Vec<u8>,
}

thread_local! {
    static EXCHANGE: RefCell<Exchange> = RefCell::new(Exchange {
        words: vec![0; EXCHANGE_WORDS],
        key_text: Vec::new(),
        value_text: Vec::new(),
        result_text: vec![0; BUFFER_BYTES],
    });
}

/// A value as the host reads it: a tag, bits, and the text of a string or symbol.
struct Item {
    tag: u64,
    bits: u64,
    text: Vec<u8>,
}

impl Item {
    /// Returns `key` as an item.
    fn of_key(key: Key<'_>) -> Self {
        let (tag, bits, text) = match key {
            Key::String(text) => (TAG_STRING, 0, text.as_bytes().to_vec()),
            Key::Symbol(name) => (TAG_SYMBOL, 0, name.as_bytes().to_vec()),
            Key::Integer(integer) => (TAG_INTEGER, integer as u64, Vec::new()),
            Key::Float(real) => (TAG_REAL, real.to_bits(), Vec::new()),
            Key::Char(character) => (TAG_CHAR, u64::from(character), Vec::new()),
            Key::Boolean(boolean) => (TAG_BOOLEAN, u64::from(boolean), Vec::new()),
        };
        Self { tag, bits, text }
    }

    /// Returns the index `index` as an item.
    fn of_index(index: u32) -> Self {
        Self { tag: TAG_INTEGER, bits: u64::from(index), text: Vec::new() }
    }

    /// Returns `value` as an item, or `None` if a [`Key`] cannot say it. It spends work by the length of its text.
    fn of_value<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Option<Self>, i32> {
        let Some(copy) = KeyCopy::of(mc, value) else { return Ok(None) };
        let item = Self::of_key(copy.key());
        mc.spend_work(item.text.len() as u64).map_err(code)?;
        Ok(Some(item))
    }

    /// Makes the value that the item says. Tables and vectors become references to the host's handle.
    fn make<'gc>(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, i32> {
        let text = std::str::from_utf8(&self.text).map_err(|_| ERR_INVALID_ARG);
        match self.tag {
            TAG_VOID => Ok(Value::VOID),
            TAG_NONE => Ok(Value::NONE),
            TAG_BOOLEAN => Ok(Value::boolean(self.bits != 0)),
            TAG_CHAR => u32::try_from(self.bits).ok().and_then(char::from_u32).map(Value::char).ok_or(ERR_INVALID_ARG),
            TAG_INTEGER => {
                room(mc, SMALL)?;
                let nums = Nums::new(mc);
                Ok(Ints(&nums).from_i64(self.bits as i64).map_err(code)?.value())
            }
            TAG_REAL => {
                room(mc, SMALL)?;
                Value::flonum(mc, f64::from_bits(self.bits)).map_err(code)
            }
            TAG_STRING => {
                room(mc, self.text.len() + SMALL)?;
                mc.spend_work(self.text.len() as u64).map_err(code)?;
                Ok(string::from_str(&Strings::new(mc), text?).map_err(code)?.value())
            }
            TAG_SYMBOL => {
                room(mc, self.text.len() + SMALL)?;
                mc.spend_work(self.text.len() as u64).map_err(code)?;
                let symbols = Symbols::of_arena(mc).map_err(code)?;
                Ok(symbols.intern_str(&Strings::new(mc), text?).map_err(code)?.value(mc))
            }
            TAG_TABLE => crate::control::host_reference(mc, HOST_TABLE_KIND, self.bits),
            TAG_VECTOR => crate::control::host_reference(mc, HOST_VECTOR_KIND, self.bits),
            _ => Err(ERR_INVALID_ARG),
        }
    }
}

/// Returns the host's handle of `bits` if it is a reference to a host object of kind `kind_id`.
pub(crate) fn handle_of(bits: u64, kind_id: u32) -> Option<u64> {
    // Only an external reference can be one, and the check needs no step.
    if Kind::of_in(Value::from_bits(bits), &[]) != Kind::External {
        return None;
    }
    with_arena_mut(None, |rt| rt.arena.mutate(|mc| crate::control::host_handle(mc, Value::from_bits(bits), kind_id)))
}

/// Reads `value` as an item in a mutation, and spends a unit of work for the access.
fn read_item(value: u64) -> Result<Option<Item>, i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        rt.arena.mutate(|mc| {
            mc.spend_work(1).map_err(code)?;
            Item::of_value(mc, Value::from_bits(value))
        })
    })
}

/// Spends a unit of work for an access that reads no value.
fn spend_access() -> Result<(), i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| rt.arena.mutate(|mc| mc.spend_work(1).map_err(code)))
}

/// Writes `item` at word `at` of the exchange, with its text in `text`.
fn write_item(words: &mut [u64], at: usize, item: &Item, text: &mut Vec<u8>) {
    text.clear();
    text.extend_from_slice(&item.text);
    words[at] = item.tag;
    words[at + 1] = item.bits;
    words[at + 2] = text.as_ptr() as usize as u64;
    words[at + 3] = text.len() as u64;
}

/// Asks the host operation `op` of the object `handle`, with the items `key` and `value`. Returns the host's answer, or its
/// status as an error.
fn ask(op: u32, handle: u64, key: Option<&Item>, value: Option<&Item>) -> Result<i64, i32> {
    let address = EXCHANGE.with(|exchange| {
        let mut exchange = exchange.borrow_mut();
        let Exchange { words, key_text, value_text, result_text } = &mut *exchange;
        if let Some(key) = key {
            write_item(words, KEY, key, key_text);
        }
        if let Some(value) = value {
            write_item(words, VALUE, value, value_text);
        }
        words[BUFFER] = result_text.as_ptr() as usize as u64;
        words[BUFFER + 1] = result_text.len() as u64;
        words.as_ptr() as usize as u32
    });
    // No borrow of the exchange is held while the host writes to it.
    let answer = crate::abi::host_object(op, handle, address);
    if answer < 0 {
        return Err(i32::try_from(-answer).unwrap_or(ERR_INVALID_ARG));
    }
    Ok(answer)
}

/// Returns the result item that the host wrote. Text longer than the buffer is taken with [`TAKE_TEXT`].
fn result(handle: u64) -> Result<Item, i32> {
    let (tag, bits, len) = EXCHANGE.with(|exchange| {
        let words = &exchange.borrow().words;
        (words[RESULT], words[RESULT + 1], words[RESULT + 3] as usize)
    });
    let fits = EXCHANGE.with(|exchange| len <= exchange.borrow().result_text.len());
    if !fits {
        EXCHANGE.with(|exchange| exchange.borrow_mut().result_text.resize(len, 0));
        ask(TAKE_TEXT, handle, None, None)?;
    }
    let text = EXCHANGE.with(|exchange| exchange.borrow().result_text[..len].to_vec());
    Ok(Item { tag, bits, text })
}

/// Makes the value of `item` in a mutation, collecting first if [`room`] asks for it.
fn make(item: &Item) -> u64 {
    with_mutation_u64(|mc| item.make(mc))
}

/// Records `status` as the last error and returns it negated, as an export that returns a status does.
fn failed_i32(status: i32) -> i32 {
    crate::set_last_error(status);
    -status
}

/// Records `status` as the last error and returns [`crate::ERROR_SENTINEL`].
fn failed_u64(status: i32) -> u64 {
    crate::set_last_error(status);
    crate::ERROR_SENTINEL
}

/// Returns `answer` as a status of an export, which fits an `i32`.
fn status(answer: i64) -> i32 {
    crate::set_last_error(OK);
    i32::try_from(answer).unwrap_or(i32::MAX)
}

pub(crate) fn table_len(handle: u64) -> i32 {
    match spend_access().and_then(|()| ask(TABLE_LEN, handle, None, None)) {
        Ok(answer) => status(answer),
        Err(error) => failed_i32(error),
    }
}

pub(crate) fn table_has(handle: u64, key: u64) -> i32 {
    let asked = read_item(key).and_then(|item| match item {
        Some(item) => ask(TABLE_HAS, handle, Some(&item), None),
        // A value that a key cannot say is never a key of a host table.
        None => Ok(0),
    });
    match asked {
        Ok(answer) => status(answer),
        Err(error) => failed_i32(error),
    }
}

pub(crate) fn table_get(handle: u64, key: u64) -> u64 {
    let Ok(Some(item)) = read_item(key) else { return failed_u64(ERR_NOT_FOUND) };
    match ask(TABLE_GET, handle, Some(&item), None) {
        Ok(0) => failed_u64(ERR_NOT_FOUND),
        Ok(_) => match result(handle) {
            Ok(found) => make(&found),
            Err(error) => failed_u64(error),
        },
        Err(error) => failed_u64(error),
    }
}

pub(crate) fn table_set(handle: u64, key: u64, value: u64) -> i32 {
    let items = read_item(key).and_then(|key| Ok((key, read_item(value)?)));
    let asked = match items {
        Ok((Some(key), Some(value))) => ask(TABLE_SET, handle, Some(&key), Some(&value)),
        // The host refuses what a key cannot say.
        Ok(_) => Err(ERR_INVALID_ARG),
        Err(error) => Err(error),
    };
    match asked {
        Ok(_) => status(i64::from(OK)),
        Err(error) => failed_i32(error),
    }
}

pub(crate) fn table_delete(handle: u64, key: u64) -> i32 {
    let asked = read_item(key).and_then(|item| match item {
        Some(item) => ask(TABLE_DELETE, handle, Some(&item), None),
        None => Ok(0),
    });
    match asked {
        Ok(answer) => status(answer),
        Err(error) => failed_i32(error),
    }
}

/// Returns a new vector of the keys of the host's table, in its order.
pub(crate) fn table_keys(handle: u64) -> u64 {
    let count = match spend_access().and_then(|()| ask(TABLE_KEYS, handle, None, None)) {
        Ok(count) => count,
        Err(error) => return failed_u64(error),
    };
    let Ok(count) = u32::try_from(count) else { return failed_u64(ERR_OUT_OF_BOUNDS) };
    let mut keys = Vec::with_capacity(count as usize);
    for index in 0..count {
        let asked = ask(TABLE_KEY, handle, Some(&Item::of_index(index)), None).and_then(|_| result(handle));
        match asked {
            Ok(key) => keys.push(key),
            Err(error) => return failed_u64(error),
        }
    }
    let text: usize = keys.iter().map(|key| key.text.len()).sum();
    with_mutation_u64(|mc| {
        // The room covers every key, so nothing collects while the keys are made.
        room(mc, text + keys.len() * (SMALL + 8) + SMALL)?;
        mc.spend_work(keys.len() as u64).map_err(code)?;
        let mut made = Vec::with_capacity(keys.len());
        for key in &keys {
            made.push(key.make(mc)?);
        }
        Ok(Vectors::new(mc).from_slice(&made).map_err(code)?.value(mc))
    })
}

pub(crate) fn vector_len(handle: u64) -> i32 {
    match spend_access().and_then(|()| ask(VECTOR_LEN, handle, None, None)) {
        Ok(answer) => status(answer),
        Err(error) => failed_i32(error),
    }
}

pub(crate) fn vector_ref(handle: u64, index: u32) -> u64 {
    let asked = spend_access().and_then(|()| ask(VECTOR_GET, handle, Some(&Item::of_index(index)), None));
    match asked.and_then(|_| result(handle)) {
        Ok(item) => make(&item),
        Err(error) => failed_u64(error),
    }
}

pub(crate) fn vector_set(handle: u64, index: u32, value: u64) -> i32 {
    let asked = read_item(value).and_then(|item| match item {
        Some(item) => ask(VECTOR_SET, handle, Some(&Item::of_index(index)), Some(&item)),
        None => Err(ERR_INVALID_ARG),
    });
    match asked {
        Ok(_) => status(i64::from(OK)),
        Err(error) => failed_i32(error),
    }
}
