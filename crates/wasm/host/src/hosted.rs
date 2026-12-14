//! Tables and vectors that the host keeps, on the wasm runtime. The runtime holds only their handle and asks the host on every
//! access through the import `ragwort.host_object`, which [`host_object`] runs. See `ABI.md`, section 4.10.
//!
//! A host call reaches them without the runtime: [`crate::WasmCx`] calls the kept object itself, as the runtime would ask it.

use ragwort_common_core::host::{HostOut, HostTable, HostVector, Key};

use crate::engine::{Access, Trap};
use crate::state::{HostState, KeptTable, KeptVector};

// The operations of `ragwort.host_object`.
const TABLE_LEN: i32 = 0;
const TABLE_HAS: i32 = 1;
const TABLE_GET: i32 = 2;
const TABLE_SET: i32 = 3;
const TABLE_DELETE: i32 = 4;
const TABLE_KEYS: i32 = 5;
const TABLE_KEY: i32 = 6;
const VECTOR_LEN: i32 = 7;
const VECTOR_GET: i32 = 8;
const VECTOR_SET: i32 = 9;
const TAKE_TEXT: i32 = 10;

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
const KEY: usize = 0;
const VALUE: usize = KEY + ITEM_WORDS;
const RESULT: usize = VALUE + ITEM_WORDS;
const BUFFER: usize = RESULT + ITEM_WORDS;
const EXCHANGE_WORDS: usize = BUFFER + 2;

// The runtime's status codes that an access fails with. See `ABI.md`, section 2.
const ERR_TYPE: i32 = 3;
const ERR_OUT_OF_BOUNDS: i32 = 4;
const ERR_IMMUTABLE: i32 = 5;
const ERR_INVALID_ARG: i32 = 6;

/// A key, or a value that a host object stores, copied out of the runtime.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Owned {
    String(String),
    Symbol(String),
    Integer(i64),
    Float(f64),
    Char(char),
    Boolean(bool),
}

impl Owned {
    pub(crate) fn of_key(key: Key<'_>) -> Self {
        match key {
            Key::String(text) => Self::String(text.to_string()),
            Key::Symbol(name) => Self::Symbol(name.to_string()),
            Key::Integer(integer) => Self::Integer(integer),
            Key::Float(real) => Self::Float(real),
            Key::Char(character) => Self::Char(character),
            Key::Boolean(boolean) => Self::Boolean(boolean),
        }
    }

    pub(crate) fn key(&self) -> Key<'_> {
        match self {
            Self::String(text) => Key::String(text),
            Self::Symbol(name) => Key::Symbol(name),
            Self::Integer(integer) => Key::Integer(*integer),
            Self::Float(real) => Key::Float(*real),
            Self::Char(character) => Key::Char(*character),
            Self::Boolean(boolean) => Key::Boolean(*boolean),
        }
    }

    /// Returns the key as the value it names.
    pub(crate) fn made(self) -> Made {
        match self {
            Self::String(text) => Made::String(text),
            Self::Symbol(name) => Made::Symbol(name),
            Self::Integer(integer) => Made::Integer(integer),
            Self::Float(real) => Made::Real(real),
            Self::Char(character) => Made::Char(character),
            Self::Boolean(boolean) => Made::Boolean(boolean),
        }
    }
}

/// A value that a host object returned, before the runtime makes it.
pub(crate) enum Made {
    Void,
    None,
    Boolean(bool),
    Char(char),
    Integer(i64),
    Real(f64),
    String(String),
    Symbol(String),
    Table(Box<dyn HostTable>),
    Vector(Box<dyn HostVector>),
}

/// The [`HostOut`] of wasm: it keeps the value, which the runtime or a host call makes later.
pub(crate) struct WasmOut {
    pub(crate) made: Made,
}

impl WasmOut {
    pub(crate) fn new() -> Self {
        Self { made: Made::Void }
    }
}

impl HostOut for WasmOut {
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
        self.made = Made::String(text.to_string());
    }

    fn symbol(&mut self, name: &str) {
        self.made = Made::Symbol(name.to_string());
    }

    /// The runtime counts no bytes for host objects.
    fn table(&mut self, table: Box<dyn HostTable>, _bytes: usize) {
        self.made = Made::Table(table);
    }

    fn vector(&mut self, vector: Box<dyn HostVector>, _bytes: usize) {
        self.made = Made::Vector(vector);
    }
}

/// Keeps `table` and returns the handle of its reference.
pub(crate) fn keep_table(state: &mut HostState, table: Box<dyn HostTable>) -> u64 {
    let writable = table.writable();
    state.externals.keep(Box::new(KeptTable { table, writable }))
}

/// Keeps `vector` and returns the handle of its reference.
pub(crate) fn keep_vector(state: &mut HostState, vector: Box<dyn HostVector>) -> u64 {
    let writable = vector.writable();
    let len = vector.len();
    state.externals.keep(Box::new(KeptVector { vector, writable, len }))
}

/// Returns the table of handle `handle`.
pub(crate) fn table(state: &HostState, handle: u64) -> Option<&KeptTable> {
    state.externals.get(handle)?.downcast_ref::<KeptTable>()
}

/// Returns the table of handle `handle` to change.
pub(crate) fn table_mut(state: &mut HostState, handle: u64) -> Option<&mut KeptTable> {
    state.externals.get_mut(handle)?.downcast_mut::<KeptTable>()
}

/// Returns the vector of handle `handle`.
pub(crate) fn vector(state: &HostState, handle: u64) -> Option<&KeptVector> {
    state.externals.get(handle)?.downcast_ref::<KeptVector>()
}

/// Returns the vector of handle `handle` to change.
pub(crate) fn vector_mut(state: &mut HostState, handle: u64) -> Option<&mut KeptVector> {
    state.externals.get_mut(handle)?.downcast_mut::<KeptVector>()
}

/// Runs the import `ragwort.host_object(op, handle, exchange) -> answer`: operation `op` of the host object `handle`, with the
/// exchange record at address `exchange`. A failure answers its status code negated.
pub fn host_object(access: &mut dyn Access, state: &mut HostState, op: i32, handle: i64, exchange: i32) -> i64 {
    let mut asked = Asked { access, exchange: exchange as u32, words: [0; EXCHANGE_WORDS] };
    match asked.answer(state, op, handle as u64) {
        Ok(answer) => answer,
        Err(status) => -i64::from(status),
    }
}

/// An access that the runtime asked: the record it wrote, and the memory to answer in.
struct Asked<'a> {
    access: &'a mut dyn Access,
    exchange: u32,
    words: [u64; EXCHANGE_WORDS],
}

/// The runtime broke the protocol, or its memory is out of reach.
fn broken(_trap: Trap) -> i32 {
    ERR_INVALID_ARG
}

impl Asked<'_> {
    fn answer(&mut self, state: &mut HostState, op: i32, handle: u64) -> Result<i64, i32> {
        let mut bytes = [0; EXCHANGE_WORDS * 8];
        self.access.read(self.exchange, &mut bytes).map_err(broken)?;
        let (chunks, _) = bytes.as_chunks::<8>();
        for (word, chunk) in self.words.iter_mut().zip(chunks) {
            *word = u64::from_le_bytes(*chunk);
        }
        match op {
            TABLE_LEN => Ok(table(state, handle).ok_or(ERR_TYPE)?.table.len() as i64),
            TABLE_HAS => {
                let key = self.item(KEY)?;
                Ok(i64::from(table(state, handle).ok_or(ERR_TYPE)?.table.has(key.key())))
            }
            TABLE_GET => {
                let key = self.item(KEY)?;
                let mut out = WasmOut::new();
                if !table(state, handle).ok_or(ERR_TYPE)?.table.get(key.key(), &mut out) {
                    return Ok(0);
                }
                self.put(state, out.made)?;
                Ok(1)
            }
            TABLE_SET => {
                let (key, value) = (self.item(KEY)?, self.item(VALUE)?);
                let kept = table_mut(state, handle).ok_or(ERR_TYPE)?;
                if !kept.writable {
                    return Err(ERR_IMMUTABLE);
                }
                kept.table.set(key.key(), value.key()).map_err(|_| ERR_INVALID_ARG)?;
                Ok(0)
            }
            TABLE_DELETE => {
                let key = self.item(KEY)?;
                let kept = table_mut(state, handle).ok_or(ERR_TYPE)?;
                if !kept.writable {
                    return Err(ERR_IMMUTABLE);
                }
                Ok(i64::from(kept.table.delete(key.key())))
            }
            TABLE_KEYS => {
                let kept = table(state, handle).ok_or(ERR_TYPE)?;
                let mut keys = Vec::new();
                for key in kept.table.keys() {
                    keys.push(Owned::of_key(key));
                }
                let count = keys.len() as i64;
                state.pending.keys = keys;
                Ok(count)
            }
            TABLE_KEY => {
                let index = usize::try_from(self.words[KEY + 1]).map_err(|_| ERR_OUT_OF_BOUNDS)?;
                let key = state.pending.keys.get(index).ok_or(ERR_OUT_OF_BOUNDS)?.clone();
                self.put(state, key.made())?;
                Ok(1)
            }
            VECTOR_LEN => Ok(vector(state, handle).ok_or(ERR_TYPE)?.len as i64),
            VECTOR_GET => {
                let index = usize::try_from(self.words[KEY + 1]).map_err(|_| ERR_OUT_OF_BOUNDS)?;
                let kept = vector(state, handle).ok_or(ERR_TYPE)?;
                if index >= kept.len {
                    return Err(ERR_OUT_OF_BOUNDS);
                }
                let mut out = WasmOut::new();
                kept.vector.get(index, &mut out);
                self.put(state, out.made)?;
                Ok(1)
            }
            VECTOR_SET => {
                let index = usize::try_from(self.words[KEY + 1]).map_err(|_| ERR_OUT_OF_BOUNDS)?;
                let value = self.item(VALUE)?;
                let kept = vector_mut(state, handle).ok_or(ERR_TYPE)?;
                if !kept.writable {
                    return Err(ERR_IMMUTABLE);
                }
                if index >= kept.len {
                    return Err(ERR_OUT_OF_BOUNDS);
                }
                kept.vector.set(index, value.key()).map_err(|_| ERR_INVALID_ARG)?;
                Ok(0)
            }
            TAKE_TEXT => {
                let text = std::mem::take(&mut state.pending.text);
                if (text.len() as u64) > self.words[BUFFER + 1] {
                    return Err(ERR_OUT_OF_BOUNDS);
                }
                self.access.write(self.words[BUFFER] as u32, &text).map_err(broken)?;
                Ok(text.len() as i64)
            }
            _ => Err(ERR_INVALID_ARG),
        }
    }

    /// Reads the item at word `at`.
    fn item(&mut self, at: usize) -> Result<Owned, i32> {
        let (tag, bits) = (self.words[at], self.words[at + 1]);
        Ok(match tag {
            TAG_STRING => Owned::String(self.text(at)?),
            TAG_SYMBOL => Owned::Symbol(self.text(at)?),
            TAG_INTEGER => Owned::Integer(bits as i64),
            TAG_REAL => Owned::Float(f64::from_bits(bits)),
            TAG_CHAR => Owned::Char(u32::try_from(bits).ok().and_then(char::from_u32).ok_or(ERR_INVALID_ARG)?),
            TAG_BOOLEAN => Owned::Boolean(bits != 0),
            _ => return Err(ERR_INVALID_ARG),
        })
    }

    /// Reads the text of the item at word `at`.
    fn text(&mut self, at: usize) -> Result<String, i32> {
        let len = usize::try_from(self.words[at + 3]).map_err(|_| ERR_INVALID_ARG)?;
        let mut bytes = vec![0; len];
        self.access.read(self.words[at + 2] as u32, &mut bytes).map_err(broken)?;
        String::from_utf8(bytes).map_err(|_| ERR_INVALID_ARG)
    }

    /// Writes `made` as the result item. Text longer than the runtime's buffer waits in `state` for [`TAKE_TEXT`].
    fn put(&mut self, state: &mut HostState, made: Made) -> Result<(), i32> {
        let (tag, bits, text) = match made {
            Made::Void => (TAG_VOID, 0, Vec::new()),
            Made::None => (TAG_NONE, 0, Vec::new()),
            Made::Boolean(boolean) => (TAG_BOOLEAN, u64::from(boolean), Vec::new()),
            Made::Char(character) => (TAG_CHAR, u64::from(character), Vec::new()),
            Made::Integer(integer) => (TAG_INTEGER, integer as u64, Vec::new()),
            Made::Real(real) => (TAG_REAL, real.to_bits(), Vec::new()),
            Made::String(text) => (TAG_STRING, 0, text.into_bytes()),
            Made::Symbol(name) => (TAG_SYMBOL, 0, name.into_bytes()),
            Made::Table(table) => (TAG_TABLE, keep_table(state, table), Vec::new()),
            Made::Vector(vector) => (TAG_VECTOR, keep_vector(state, vector), Vec::new()),
        };
        let mut record = [0; ITEM_WORDS * 8];
        record[..8].copy_from_slice(&tag.to_le_bytes());
        record[8..16].copy_from_slice(&bits.to_le_bytes());
        record[24..].copy_from_slice(&(text.len() as u64).to_le_bytes());
        self.access.write(self.exchange + (RESULT * 8) as u32, &record).map_err(broken)?;
        if (text.len() as u64) <= self.words[BUFFER + 1] {
            self.access.write(self.words[BUFFER] as u32, &text).map_err(broken)?;
        } else {
            state.pending.text = text;
        }
        Ok(())
    }
}
