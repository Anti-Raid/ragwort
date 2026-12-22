//! Tables and vectors that the host keeps, on the wasm runtime. The runtime makes each one an external table or vector of its
//! arena, caches what it reads as the VM does, and asks the host on a miss through the import `ragwort.host_object`, which
//! [`host_object`] runs. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
//!
//! The objects live in [`HostObjects`], apart from [`HostState`](crate::HostState), so the runtime can ask about them while a
//! host call holds the state.

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

use ragwort_embedding_host::host::{HostOut, HostTable, HostText, HostVector, Key};

// The runtime's status codes that an access fails with. See `docs/wasm-abi/values-and-errors.md`, section 2.
use crate::layout::{
    HOST_OBJECT_OP_TABLE_LEN as TABLE_LEN, HOST_OBJECT_OP_TABLE_HAS as TABLE_HAS, HOST_OBJECT_OP_TABLE_GET as TABLE_GET,
    HOST_OBJECT_OP_TABLE_SET as TABLE_SET, HOST_OBJECT_OP_TABLE_DELETE as TABLE_DELETE,
    HOST_OBJECT_OP_TABLE_KEYS as TABLE_KEYS, HOST_OBJECT_OP_TABLE_GET_AT as TABLE_GET_AT,
    HOST_OBJECT_OP_TABLE_CLEAR as TABLE_CLEAR, HOST_OBJECT_OP_VECTOR_GET as VECTOR_GET,
    HOST_OBJECT_OP_VECTOR_SET as VECTOR_SET, HOST_OBJECT_OP_TAKE_TEXT as TAKE_TEXT,
    HOST_OBJECT_OP_STRING_TEXT as STRING_TEXT, HOST_OBJECT_TAG_VOID as TAG_VOID, HOST_OBJECT_TAG_NONE as TAG_NONE,
    HOST_OBJECT_TAG_BOOLEAN as TAG_BOOLEAN, HOST_OBJECT_TAG_CHAR as TAG_CHAR, HOST_OBJECT_TAG_INTEGER as TAG_INTEGER,
    HOST_OBJECT_TAG_REAL as TAG_REAL, HOST_OBJECT_TAG_STRING as TAG_STRING, HOST_OBJECT_TAG_SYMBOL as TAG_SYMBOL,
    HOST_OBJECT_TAG_TABLE as TAG_TABLE, HOST_OBJECT_TAG_VECTOR as TAG_VECTOR,
    HOST_OBJECT_REFUSED as REFUSED,
    HOST_OBJECT_NO_POSITIONS as NO_POSITIONS, HOST_OBJECT_NO_LIMIT as NO_LIMIT, STATUS_IMMUTABLE as ERR_IMMUTABLE,
    STATUS_INVALID_ARG as ERR_INVALID_ARG, STATUS_OUT_OF_BOUNDS as ERR_OUT_OF_BOUNDS, STATUS_TYPE as ERR_TYPE,
};

// The word positions of the exchange record's items and of its buffer.
const KEY: u32 = crate::layout::HOST_OBJECT_EXCHANGE_KEY / 8;
const VALUE: u32 = crate::layout::HOST_OBJECT_EXCHANGE_VALUE / 8;
const RESULT: u32 = crate::layout::HOST_OBJECT_EXCHANGE_RESULT / 8;
const BUFFER: u32 = crate::layout::HOST_OBJECT_EXCHANGE_BUFFER_ADDRESS / 8;

/// The bit that marks a handle of [`HostObjects`], so a dead handle finds its owner. Handles of plain external references
/// count up from 1 and never reach it.
pub(crate) const OBJECT_BIT: u64 = 1 << 63;

/// A table, vector or text that the host keeps, with what was read of it when it was made.
enum Object {
    Table { table: Box<dyn HostTable>, writable: bool },
    Vector { vector: Box<dyn HostVector>, writable: bool, len: usize },
    Text { text: Box<dyn AnyText> },
}

/// A [`HostText`] whose type is erased, which [`HostObjects::text`] gives back as its own type.
trait AnyText {
    fn text(&self) -> &str;
    fn as_any(&self) -> &dyn Any;
}

impl<T: HostText> AnyText for T {
    fn text(&self) -> &str {
        HostText::text(self)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// The tables and vectors that the host keeps for an instance of the runtime, by handle.
#[derive(Default)]
pub struct HostObjects {
    slots: Vec<Option<Object>>,
    free: Vec<usize>,
    live: usize,
    /// The text of the last result, which waits here when it is longer than the runtime's buffer.
    text: Vec<u8>,
}

impl std::fmt::Debug for HostObjects {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("HostObjects").field("live", &self.live).finish()
    }
}

/// The objects of an instance, which the runtime's import and the host's state share.
pub(crate) type SharedObjects = Rc<RefCell<HostObjects>>;

impl HostObjects {
    /// Keeps `table` and returns its handle, whether it is writable, and its cache limit word.
    pub(crate) fn keep_table(&mut self, table: Box<dyn HostTable>) -> (u64, bool, u32) {
        let writable = table.writable();
        let limit = limit_word(table.cache_limit());
        (self.keep(Object::Table { table, writable }), writable, limit)
    }

    /// Keeps `vector` and returns its handle, whether it is writable, its length, and its cache limit word.
    pub(crate) fn keep_vector(&mut self, vector: Box<dyn HostVector>) -> (u64, bool, usize, u32) {
        let writable = vector.writable();
        let len = vector.len();
        let limit = limit_word(vector.cache_limit());
        (self.keep(Object::Vector { vector, writable, len }), writable, len, limit)
    }

    /// Keeps `text` and returns its handle.
    pub(crate) fn keep_text<T: HostText>(&mut self, text: T) -> u64 {
        self.keep(Object::Text { text: Box::new(text) })
    }

    /// Returns the text of `handle` if it is a `T`.
    pub(crate) fn text<T: HostText>(&self, handle: u64) -> Option<&T> {
        let Ok(Object::Text { text }) = object(&self.slots, handle) else { return None };
        text.as_any().downcast_ref::<T>()
    }

    /// Returns the text of `handle`, of any type.
    pub(crate) fn any_text(&self, handle: u64) -> Option<&str> {
        let Ok(Object::Text { text }) = object(&self.slots, handle) else { return None };
        Some(text.text())
    }

    fn keep(&mut self, object: Object) -> u64 {
        self.live += 1;
        let index = match self.free.pop() {
            Some(index) => {
                self.slots[index] = Some(object);
                index
            }
            None => {
                self.slots.push(Some(object));
                self.slots.len() - 1
            }
        };
        OBJECT_BIT | (index as u64 + 1)
    }

    /// Drops the object of `handle`, whose table, vector or string the runtime collected.
    pub(crate) fn drop_handle(&mut self, handle: u64) {
        let Some(index) = (handle & !OBJECT_BIT).checked_sub(1).and_then(|index| usize::try_from(index).ok()) else { return };
        if let Some(slot) = self.slots.get_mut(index)
            && slot.take().is_some()
        {
            self.live -= 1;
            self.free.push(index);
        }
    }

    /// Returns the number of tables, vectors and texts that the host still keeps.
    pub fn live(&self) -> usize {
        self.live
    }
}

/// Runs the import `ragwort.host_object(op, handle, exchange) -> answer`: operation `op` of the host object `handle`, with the
/// exchange record at address `exchange` of `memory`. A failure answers its status code negated.
pub fn host_object(memory: &mut [u8], objects: &mut HostObjects, op: i32, handle: i64, exchange: i32) -> i64 {
    if (handle as u64) & OBJECT_BIT == 0 {
        return -i64::from(ERR_TYPE);
    }
    let Ok(op) = u32::try_from(op) else { return -i64::from(ERR_INVALID_ARG) };
    let mut asked = Asked { memory, exchange: exchange as u32 };
    match asked.answer(objects, op, handle as u64) {
        Ok(answer) => answer,
        Err(status) => -i64::from(status),
    }
}

/// A value that a host object returned. Text is in [`HostObjects::text`].
enum Made {
    Void,
    None,
    Boolean(bool),
    Char(char),
    Integer(i64),
    Real(f64),
    String,
    Symbol,
    Table(Box<dyn HostTable>, usize),
    Vector(Box<dyn HostVector>, usize),
}

/// The [`HostOut`] of the runtime's questions. It writes text to a buffer that it reuses.
struct WasmOut<'a> {
    made: Made,
    text: &'a mut Vec<u8>,
}

impl WasmOut<'_> {
    fn put_text(&mut self, text: &str) {
        self.text.clear();
        self.text.extend_from_slice(text.as_bytes());
    }
}

impl HostOut for WasmOut<'_> {
    fn void(&mut self) {
        self.made = Made::Void;
    }

    fn none(&mut self) {
        self.made = Made::None;
    }

    fn boolean(&mut self, boolean: bool) {
        self.made = Made::Boolean(boolean);
    }

    fn char(&mut self, character: char) {
        self.made = Made::Char(character);
    }

    fn integer(&mut self, integer: i64) {
        self.made = Made::Integer(integer);
    }

    fn real(&mut self, real: f64) {
        self.made = Made::Real(real);
    }

    fn string(&mut self, text: &str) {
        self.put_text(text);
        self.made = Made::String;
    }

    fn symbol(&mut self, name: &str) {
        self.put_text(name);
        self.made = Made::Symbol;
    }

    fn table(&mut self, table: Box<dyn HostTable>, bytes: usize) {
        self.made = Made::Table(table, bytes);
    }

    fn vector(&mut self, vector: Box<dyn HostVector>, bytes: usize) {
        self.made = Made::Vector(vector, bytes);
    }
}

/// A question that the runtime asked: its memory, and the record it wrote.
struct Asked<'a> {
    memory: &'a mut [u8],
    exchange: u32,
}

impl Asked<'_> {
    fn answer(&mut self, objects: &mut HostObjects, op: u32, handle: u64) -> Result<i64, i32> {
        let HostObjects { slots, text, .. } = &mut *objects;
        let mut out = WasmOut { made: Made::Void, text };
        let answer = match op {
            TABLE_LEN => {
                let Object::Table { table, .. } = object(slots, handle)? else { return Err(ERR_TYPE) };
                return Ok(table.len() as i64);
            }
            TABLE_HAS => {
                let Object::Table { table, .. } = object(slots, handle)? else { return Err(ERR_TYPE) };
                return Ok(i64::from(table.has(self.key(KEY)?)));
            }
            TABLE_GET => {
                let Object::Table { table, .. } = object(slots, handle)? else { return Err(ERR_TYPE) };
                if !table.get(self.key(KEY)?, &mut out) {
                    return Ok(0);
                }
                1
            }
            TABLE_GET_AT => {
                let Object::Table { table, .. } = object(slots, handle)? else { return Err(ERR_TYPE) };
                let position = usize::try_from(self.word(KEY + 1)?).map_err(|_| ERR_OUT_OF_BOUNDS)?;
                match table.get_at(position, &mut out) {
                    None => return Ok(NO_POSITIONS),
                    Some(false) => return Ok(0),
                    Some(true) => 1,
                }
            }
            TABLE_SET => {
                let (key, value) = (self.key(KEY)?, self.key(VALUE)?);
                let Object::Table { table, writable } = object_mut(slots, handle)? else { return Err(ERR_TYPE) };
                if !*writable {
                    return Err(ERR_IMMUTABLE);
                }
                if table.set(key, value).is_err() {
                    return Ok(REFUSED);
                }
                return Ok(0);
            }
            TABLE_DELETE => {
                let key = self.key(KEY)?;
                let Object::Table { table, writable } = object_mut(slots, handle)? else { return Err(ERR_TYPE) };
                if !*writable {
                    return Err(ERR_IMMUTABLE);
                }
                return Ok(i64::from(table.delete(key)));
            }
            TABLE_CLEAR => {
                let Object::Table { table, writable } = object_mut(slots, handle)? else { return Err(ERR_TYPE) };
                if !*writable {
                    return Err(ERR_IMMUTABLE);
                }
                table.clear();
                return Ok(0);
            }
            TABLE_KEYS => {
                let Object::Table { table, .. } = object(slots, handle)? else { return Err(ERR_TYPE) };
                let keys = table.keys();
                out.text.clear();
                for key in &keys {
                    list_key(out.text, *key);
                }
                let count = keys.len() as i64;
                drop(keys);
                self.put_text(out.text, TAG_VOID, 0, 0)?;
                return Ok(count);
            }
            VECTOR_GET => {
                let Object::Vector { vector, len, .. } = object(slots, handle)? else { return Err(ERR_TYPE) };
                let index = usize::try_from(self.word(KEY + 1)?).map_err(|_| ERR_OUT_OF_BOUNDS)?;
                if index >= *len {
                    return Err(ERR_OUT_OF_BOUNDS);
                }
                vector.get(index, &mut out);
                1
            }
            VECTOR_SET => {
                let value = self.key(VALUE)?;
                let index = usize::try_from(self.word(KEY + 1)?).map_err(|_| ERR_OUT_OF_BOUNDS)?;
                let Object::Vector { vector, writable, len } = object_mut(slots, handle)? else { return Err(ERR_TYPE) };
                if !*writable {
                    return Err(ERR_IMMUTABLE);
                }
                if index >= *len {
                    return Err(ERR_OUT_OF_BOUNDS);
                }
                if vector.set(index, value).is_err() {
                    return Ok(REFUSED);
                }
                return Ok(0);
            }
            STRING_TEXT => {
                let Object::Text { text } = object(slots, handle)? else { return Err(ERR_TYPE) };
                let bytes = text.text().as_bytes();
                // The runtime made the buffer as long as the text was when the string was made. A text that grew does not fit.
                let capacity = usize::try_from(self.word(BUFFER + 1)?).map_err(|_| ERR_INVALID_ARG)?;
                if bytes.len() > capacity {
                    return Err(ERR_INVALID_ARG);
                }
                let address = self.word(BUFFER)? as u32;
                self.bytes_mut(address, bytes.len())?.copy_from_slice(bytes);
                return Ok(bytes.len() as i64);
            }
            TAKE_TEXT => {
                let capacity = usize::try_from(self.word(BUFFER + 1)?).map_err(|_| ERR_INVALID_ARG)?;
                if out.text.len() > capacity {
                    return Err(ERR_OUT_OF_BOUNDS);
                }
                let address = self.word(BUFFER)? as u32;
                self.bytes_mut(address, out.text.len())?.copy_from_slice(out.text);
                return Ok(out.text.len() as i64);
            }
            _ => return Err(ERR_INVALID_ARG),
        };
        let made = out.made;
        self.put(objects, made)?;
        Ok(answer)
    }

    /// Returns word `at` of the exchange record.
    fn word(&self, at: u32) -> Result<u64, i32> {
        let start = self.exchange.wrapping_add(at * 8) as usize;
        let bytes = self.memory.get(start..start + 8).ok_or(ERR_INVALID_ARG)?;
        let bytes: [u8; 8] = bytes.try_into().map_err(|_| ERR_INVALID_ARG)?;
        Ok(u64::from_le_bytes(bytes))
    }

    fn set_word(&mut self, at: u32, word: u64) -> Result<(), i32> {
        let start = self.exchange.wrapping_add(at * 8) as usize;
        let bytes = self.memory.get_mut(start..start + 8).ok_or(ERR_INVALID_ARG)?;
        bytes.copy_from_slice(&word.to_le_bytes());
        Ok(())
    }

    fn bytes_mut(&mut self, address: u32, len: usize) -> Result<&mut [u8], i32> {
        let start = address as usize;
        self.memory.get_mut(start..start.checked_add(len).ok_or(ERR_INVALID_ARG)?).ok_or(ERR_INVALID_ARG)
    }

    /// Reads the item at word `at` as a key. Its text is read where the runtime keeps it, with no copy.
    fn key(&self, at: u32) -> Result<Key<'_>, i32> {
        let (tag, bits) = (self.word(at)?, self.word(at + 1)?);
        Ok(match tag {
            TAG_STRING => Key::String(self.text(at)?),
            TAG_SYMBOL => Key::Symbol(self.text(at)?),
            TAG_INTEGER => Key::Integer(bits as i64),
            TAG_REAL => Key::Float(f64::from_bits(bits)),
            TAG_CHAR => Key::Char(u32::try_from(bits).ok().and_then(char::from_u32).ok_or(ERR_INVALID_ARG)?),
            TAG_BOOLEAN => Key::Boolean(bits != 0),
            _ => return Err(ERR_INVALID_ARG),
        })
    }

    /// Reads the text of the item at word `at`.
    fn text(&self, at: u32) -> Result<&str, i32> {
        let start = usize::try_from(self.word(at + 2)?).map_err(|_| ERR_INVALID_ARG)?;
        let len = usize::try_from(self.word(at + 3)?).map_err(|_| ERR_INVALID_ARG)?;
        let bytes = self.memory.get(start..start.checked_add(len).ok_or(ERR_INVALID_ARG)?).ok_or(ERR_INVALID_ARG)?;
        std::str::from_utf8(bytes).map_err(|_| ERR_INVALID_ARG)
    }

    /// Writes `made` as the result item. A table or vector is kept first, and the runtime takes its handle.
    fn put(&mut self, objects: &mut HostObjects, made: Made) -> Result<(), i32> {
        let (tag, bits, extra, len) = match made {
            Made::Void => (TAG_VOID, 0, 0, 0),
            Made::None => (TAG_NONE, 0, 0, 0),
            Made::Boolean(boolean) => (TAG_BOOLEAN, u64::from(boolean), 0, 0),
            Made::Char(character) => (TAG_CHAR, u64::from(character), 0, 0),
            Made::Integer(integer) => (TAG_INTEGER, integer as u64, 0, 0),
            Made::Real(real) => (TAG_REAL, real.to_bits(), 0, 0),
            Made::String => return self.put_text(&objects.text, TAG_STRING, 0, 0),
            Made::Symbol => return self.put_text(&objects.text, TAG_SYMBOL, 0, 0),
            // Word 3 has the cache limit in its high half, and a vector's length in its low half.
            Made::Table(table, bytes) => {
                let (handle, writable, limit) = objects.keep_table(table);
                (TAG_TABLE, handle, flags(writable, bytes), u64::from(limit) << 32)
            }
            Made::Vector(vector, bytes) => {
                let Ok(len) = u32::try_from(vector.len()) else { return Err(ERR_OUT_OF_BOUNDS) };
                let (handle, writable, _, limit) = objects.keep_vector(vector);
                (TAG_VECTOR, handle, flags(writable, bytes), u64::from(len) | u64::from(limit) << 32)
            }
        };
        self.set_word(RESULT, tag)?;
        self.set_word(RESULT + 1, bits)?;
        self.set_word(RESULT + 2, extra)?;
        self.set_word(RESULT + 3, len)
    }

    /// Writes a result item with `text`, which goes to the runtime's buffer if it fits. Otherwise it waits for [`TAKE_TEXT`].
    fn put_text(&mut self, text: &[u8], tag: u64, bits: u64, extra: u64) -> Result<(), i32> {
        self.set_word(RESULT, tag)?;
        self.set_word(RESULT + 1, bits)?;
        self.set_word(RESULT + 2, extra)?;
        self.set_word(RESULT + 3, text.len() as u64)?;
        let capacity = usize::try_from(self.word(BUFFER + 1)?).map_err(|_| ERR_INVALID_ARG)?;
        if text.len() <= capacity {
            let address = self.word(BUFFER)? as u32;
            self.bytes_mut(address, text.len())?.copy_from_slice(text);
        }
        Ok(())
    }
}

fn object(slots: &[Option<Object>], handle: u64) -> Result<&Object, i32> {
    let index = (handle & !OBJECT_BIT).checked_sub(1).ok_or(ERR_TYPE)?;
    let index = usize::try_from(index).map_err(|_| ERR_TYPE)?;
    slots.get(index).and_then(Option::as_ref).ok_or(ERR_TYPE)
}

fn object_mut(slots: &mut [Option<Object>], handle: u64) -> Result<&mut Object, i32> {
    let index = (handle & !OBJECT_BIT).checked_sub(1).ok_or(ERR_TYPE)?;
    let index = usize::try_from(index).map_err(|_| ERR_TYPE)?;
    slots.get_mut(index).and_then(Option::as_mut).ok_or(ERR_TYPE)
}

/// Returns the third word of a table or vector result: whether it is writable, and the bytes that the arena counts for it.
fn flags(writable: bool, bytes: usize) -> u64 {
    (bytes as u64) << 1 | u64::from(writable)
}

/// Returns `limit` as the runtime reads it. A limit of `u32::MAX` or more caches as much as no limit would.
pub(crate) fn limit_word(limit: Option<usize>) -> u32 {
    match limit {
        Some(limit) => u32::try_from(limit).unwrap_or(NO_LIMIT - 1).min(NO_LIMIT - 1),
        None => NO_LIMIT,
    }
}

/// Appends `key` to a listing of keys: its tag, bits and text length as words, then its text, padded to a word.
fn list_key(listing: &mut Vec<u8>, key: Key<'_>) {
    let (tag, bits, text) = match key {
        Key::String(text) => (TAG_STRING, 0, text.as_bytes()),
        Key::Symbol(name) => (TAG_SYMBOL, 0, name.as_bytes()),
        Key::Integer(integer) => (TAG_INTEGER, integer as u64, &[][..]),
        Key::Float(real) => (TAG_REAL, real.to_bits(), &[][..]),
        Key::Char(character) => (TAG_CHAR, u64::from(character), &[][..]),
        Key::Boolean(boolean) => (TAG_BOOLEAN, u64::from(boolean), &[][..]),
    };
    listing.extend_from_slice(&tag.to_le_bytes());
    listing.extend_from_slice(&bits.to_le_bytes());
    listing.extend_from_slice(&(text.len() as u64).to_le_bytes());
    listing.extend_from_slice(text);
    listing.resize(listing.len().next_multiple_of(8), 0);
}
