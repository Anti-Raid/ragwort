//! Tables, vectors and strings whose data the host keeps. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
//!
//! The runtime holds a number for each one and asks the host through the import `ragwort.host_object`, which
//! [`Externals::ask`] runs.

use std::borrow::Cow;
use std::cell::RefCell;

use ragwort_wasm_engine::layout::{
    HOST_OBJECT_EXCHANGE_RESULT, HOST_OBJECT_ITEM_BITS, HOST_OBJECT_ITEM_EXTRA, HOST_OBJECT_ITEM_TAG,
    HOST_OBJECT_ITEM_TEXT_LEN, HOST_OBJECT_NO_LIMIT, HOST_OBJECT_NO_POSITIONS,
    HOST_OBJECT_OP_TABLE_CLEAR, HOST_OBJECT_OP_TABLE_DELETE, HOST_OBJECT_OP_TABLE_GET, HOST_OBJECT_OP_TABLE_GET_AT,
    HOST_OBJECT_OP_TABLE_HAS, HOST_OBJECT_OP_TABLE_KEYS, HOST_OBJECT_OP_TABLE_LEN, HOST_OBJECT_OP_TABLE_SET,
    HOST_OBJECT_OP_STRING_TEXT, HOST_OBJECT_OP_TAKE_TEXT, HOST_OBJECT_OP_VECTOR_GET, HOST_OBJECT_OP_VECTOR_SET,
    HOST_OBJECT_REFUSED, HOST_OBJECT_STORED,
    HOST_OBJECT_TAG_BOOLEAN, HOST_OBJECT_TAG_CHAR, HOST_OBJECT_TAG_INTEGER, HOST_OBJECT_TAG_NONE, HOST_OBJECT_TAG_REAL,
    HOST_OBJECT_TAG_STRING, HOST_OBJECT_TAG_SYMBOL, HOST_OBJECT_TAG_TABLE, HOST_OBJECT_TAG_VECTOR, HOST_OBJECT_TAG_VOID,
    STATUS_IMMUTABLE, STATUS_INVALID_ARG, STATUS_OUT_OF_BOUNDS, STATUS_TYPE, VALUE_FALSE,
};

use crate::host::base::{BaseHost, Export, GcRef, MemoryView, RecordView, Slot, Word, objects, records};
use crate::host::{Fault, Host, HeldList};

/// The number of plain values that the runtime caches of a table or vector, unless its host chooses another limit.
pub const CACHE_LIMIT: usize = 256;

/// The bytes that a text needs for [`Host::make_external_string`] to leave it on the host. A shorter one costs no more as a copy.
pub const EXTERNAL_TEXT: usize = 128;

/// A key, or a value that a program stores in a table or vector of the host.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PlainValue<'a> {
    Boolean(bool),
    Char(char),
    Integer(i64),
    Real(f64),
    String(&'a str),
    /// A symbol, by its name.
    Symbol(&'a str),
}

/// A value that a table or vector of the host returns.
pub enum ExternalValue<'a> {
    Void,
    /// `#none`, the value of a missing field.
    None,
    Boolean(bool),
    Char(char),
    Integer(i64),
    Real(f64),
    String(Cow<'a, str>),
    /// A symbol, by its name.
    Symbol(Cow<'a, str>),
    Table(Box<dyn ExternalTable>),
    Vector(Box<dyn ExternalVector>),
}

impl From<bool> for ExternalValue<'_> {
    fn from(boolean: bool) -> Self {
        Self::Boolean(boolean)
    }
}

impl From<i64> for ExternalValue<'_> {
    fn from(integer: i64) -> Self {
        Self::Integer(integer)
    }
}

impl From<f64> for ExternalValue<'_> {
    fn from(real: f64) -> Self {
        Self::Real(real)
    }
}

impl<'a> From<&'a str> for ExternalValue<'a> {
    fn from(text: &'a str) -> Self {
        Self::String(Cow::Borrowed(text))
    }
}

impl From<String> for ExternalValue<'_> {
    fn from(text: String) -> Self {
        Self::String(Cow::Owned(text))
    }
}

/// The host does not store the value that a program wrote. The program gets a `wrong-type` error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused;

/// A table whose entries the host keeps. See [`Host::make_external_table`].
///
/// Programs use it like any other table. The runtime asks for a value when a program first reads it, and then caches it, so a change
/// that the host makes itself may not show. A table that the host changes has a [`cache_limit`](ExternalTable::cache_limit) of
/// `Some(0)`.
///
/// `get`, `has`, `len` and `keys` must agree with each other.
pub trait ExternalTable: 'static {
    /// Returns the number of entries.
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the value of `key`, or `None` if there is no entry for it.
    fn get(&self, key: PlainValue<'_>) -> Option<ExternalValue<'_>>;

    /// Returns every key once, in an order that stays the same until the table changes.
    fn keys(&self) -> Vec<PlainValue<'_>>;

    /// Returns whether there is an entry for `key`.
    fn has(&self, key: PlainValue<'_>) -> bool {
        self.get(key).is_some()
    }

    /// Returns whether programs can change the table. Read once, when the table is made.
    fn writable(&self) -> bool {
        false
    }

    /// Sets `key` to `value`. Called only if the table is writable, as are `delete` and `clear`.
    fn set(&mut self, key: PlainValue<'_>, value: PlainValue<'_>) -> Result<(), Refused> {
        let _ = (key, value);
        Err(Refused)
    }

    /// Removes the entry of `key`, and returns whether there was one.
    fn delete(&mut self, key: PlainValue<'_>) -> bool {
        let _ = key;
        false
    }

    /// Removes every entry.
    fn clear(&mut self) {}

    /// Returns how many plain values the runtime caches. `Some(0)` caches none, and `None` caches all. Read once, when the table is
    /// made.
    ///
    /// Past the limit, a new value pushes out the oldest. A table or vector in this one is always cached, so that a program gets the
    /// same one each time, and does not count.
    fn cache_limit(&self) -> Option<usize> {
        Some(CACHE_LIMIT)
    }

    /// Returns how many bytes of the runtime's memory budget the table takes for the host's data. Read once, when the table is made.
    fn bytes(&self) -> usize {
        0
    }
}

/// A vector whose items the host keeps. See [`Host::make_external_vector`], and [`ExternalTable`] for what the runtime caches.
pub trait ExternalVector: 'static {
    /// Returns the number of items. Read once, when the vector is made.
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns item `index`, which is less than the length that the vector was made with.
    ///
    /// `None` fails the operation that reads the item with `out-of-range`. That includes printing the vector, also in an error report.
    fn get(&self, index: usize) -> Option<ExternalValue<'_>>;

    /// Returns whether programs can change the items. Read once, when the vector is made.
    fn writable(&self) -> bool {
        false
    }

    /// Sets item `index` to `value`. Called only if the vector is writable.
    fn set(&mut self, index: usize, value: PlainValue<'_>) -> Result<(), Refused> {
        let _ = (index, value);
        Err(Refused)
    }

    /// See [`ExternalTable::cache_limit`].
    fn cache_limit(&self) -> Option<usize> {
        Some(CACHE_LIMIT)
    }

    /// See [`ExternalTable::bytes`].
    fn bytes(&self) -> usize {
        0
    }
}

impl Host<'_> {
    /// Returns a new table whose entries `table` keeps. May collect. The table is not rooted: see
    /// [`BaseHost::call_value`](crate::host::base::BaseHost::call_value).
    ///
    /// `table` is dropped once the runtime has collected the new table and [`Host::clear_externals`] has run, or if this fails.
    ///
    /// ```
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{ExternalTable, ExternalValue, Fault, Host, PlainValue};
    ///
    /// struct Message {
    ///     id: i64,
    ///     content: String,
    /// }
    ///
    /// impl ExternalTable for Message {
    ///     fn len(&self) -> usize {
    ///         2
    ///     }
    ///
    ///     fn get(&self, key: PlainValue<'_>) -> Option<ExternalValue<'_>> {
    ///         match key {
    ///             PlainValue::Symbol("id") => Some(self.id.into()),
    ///             PlainValue::Symbol("content") => Some(self.content.as_str().into()),
    ///             _ => None,
    ///         }
    ///     }
    ///
    ///     fn keys(&self) -> Vec<PlainValue<'_>> {
    ///         vec![PlainValue::Symbol("id"), PlainValue::Symbol("content")]
    ///     }
    /// }
    ///
    /// /// Pushes a table with the fields `id` and `content`. The text is copied only if a program reads it.
    /// fn push_message(host: &mut Host<'_>, message: Message) -> Result<Slot, Fault> {
    ///     host.push_external_table(message)
    /// }
    /// ```
    pub fn make_external_table<T: ExternalTable>(&mut self, table: T) -> Result<GcRef<'_>, Fault> {
        let made = self.externals.keep(Object::Table(Box::new(table)))?;
        let args = [made.handle, VALUE_FALSE, u64::from(made.writable), u64::from(made.bytes), u64::from(made.limit)];
        self.base.call_value(Export::MakeHostTable, &args)
    }

    /// Pushes a new table whose entries `table` keeps, and returns its slot. Otherwise like [`Host::make_external_table`].
    pub fn push_external_table<T: ExternalTable>(&mut self, table: T) -> Result<Slot, Fault> {
        let table = self.make_external_table(table)?.word();
        self.base.push_args(&[table])
    }

    /// Returns a new vector whose items `vector` keeps. Otherwise like [`Host::make_external_table`].
    ///
    /// Fails with [`Fault::OutOfRange`] if the length does not fit a `u32`.
    pub fn make_external_vector<T: ExternalVector>(&mut self, vector: T) -> Result<GcRef<'_>, Fault> {
        let made = self.externals.keep(Object::Vector(Box::new(vector)))?;
        let args = [made.handle, u64::from(made.len), u64::from(made.writable), u64::from(made.bytes), u64::from(made.limit)];
        self.base.call_value(Export::MakeHostVector, &args)
    }

    /// Pushes a new vector whose items `vector` keeps, and returns its slot. Otherwise like [`Host::make_external_vector`].
    pub fn push_external_vector<T: ExternalVector>(&mut self, vector: T) -> Result<Slot, Fault> {
        let vector = self.make_external_vector(vector)?.word();
        self.base.push_args(&[vector])
    }

    /// Returns a new string whose text stays in `text`, on the host. May collect. The string is not rooted: see
    /// [`BaseHost::call_value`](crate::host::base::BaseHost::call_value).
    ///
    /// `text` is a `String`, an `Rc<str>`, a `&'static str` or a type of the embedder. It must return the same text each time.
    /// Otherwise a run that needs the characters may fail with [`Fault::Malformed`].
    ///
    /// The runtime copies the text the first time that a program needs its characters, as `equal?` or `string-append` do, and keeps
    /// the copy. Its length needs no copy, and neither does [`Host::read_string`]. The arena counts the bytes of the text from the
    /// start. A text of less than [`EXTERNAL_TEXT`] bytes is copied at once.
    ///
    /// `text` is dropped once the runtime has collected the string, and every part of it that a program took, and
    /// [`Host::clear_externals`] has run, or if this fails.
    ///
    /// ```
    /// use std::rc::Rc;
    ///
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Fault, Host};
    ///
    /// /// Pushes the text of a page that the host goes on using.
    /// fn push_page(host: &mut Host<'_>, page: &Rc<str>) -> Result<Slot, Fault> {
    ///     host.push_external_string(Rc::clone(page))
    /// }
    /// ```
    pub fn make_external_string<T: AsRef<str> + 'static>(&mut self, text: T) -> Result<GcRef<'_>, Fault> {
        let content = text.as_ref();
        if content.len() < EXTERNAL_TEXT {
            return self.make_string(content);
        }
        let bytes = u32::try_from(content.len()).map_err(|_| Fault::OutOfMemory)?;
        let chars = content.chars().count() as u64;
        let handle = self.externals.keep_text(Box::new(text));
        self.base.call_value(Export::MakeHostString, &[handle, u64::from(bytes), chars])
    }

    /// Pushes a new string whose text stays in `text`, and returns its slot. Otherwise like [`Host::make_external_string`].
    pub fn push_external_string<T: AsRef<str> + 'static>(&mut self, text: T) -> Result<Slot, Fault> {
        let string = self.make_external_string(text)?.word();
        self.base.push_args(&[string])
    }

    /// Returns a copy of the text of `string` if it is an external string or a part of one. Does not call the runtime.
    pub(super) fn external_text(&self, string: Word) -> Result<Option<String>, Fault> {
        let Some(view) = self.base.value(string)?.view_cells::<objects::ExternString>()? else { return Ok(None) };
        if view.host() == 0 {
            return Ok(None);
        }
        let (start, len) = ((view.range() >> 32) as usize, view.range() as u32 as usize);
        let slots = self.externals.slots.borrow();
        let part = slots.text(view.host())?.get(start..start + len).ok_or(Fault::Malformed)?;
        Ok(Some(part.to_string()))
    }

    /// Drops the host's tables, vectors and texts that the runtime has collected. Each new [`Step`](crate::host::Step) does this too.
    pub fn clear_externals(&mut self) -> Result<(), Fault> {
        self.externals.clear(&mut self.base)
    }
}

/// The bit that every handle of [`Externals`] has. No handle is 0, which `gc_dead_handle` returns when there is none.
const HANDLE_BIT: u64 = 1 << 63;

enum Object {
    Table(Box<dyn ExternalTable>),
    Vector(Box<dyn ExternalVector>),
    Text(Box<dyn AsRef<str>>),
}

struct Kept {
    object: Object,
    writable: bool,
}

/// What the runtime must know of a table or vector that [`Externals`] keeps.
struct Made {
    handle: u64,
    writable: bool,
    /// The length of a vector, and 0 for a table.
    len: u32,
    bytes: u32,
    limit: u32,
}

/// The tables, vectors and texts that the host keeps for one runtime. Pass it to every [`Host`] of that runtime.
#[derive(Default)]
pub struct Externals {
    slots: RefCell<Slots>,
    held: HeldList,
}

impl Externals {
    /// Returns how many tables, vectors and texts the host keeps.
    pub fn live(&self) -> usize {
        self.slots.borrow().live()
    }

    /// Returns the values that externals stand for.
    pub fn held(&self) -> &HeldList {
        &self.held
    }

    /// Drops the tables, vectors and texts that the runtime of `base` has collected.
    pub fn clear(&self, base: &mut BaseHost<'_>) -> Result<(), Fault> {
        self.held.clear(base)?;
        while self.live() > 0 {
            let handle = base.call(Export::DeadHandle, &[])?;
            if handle == 0 {
                break;
            }
            // The borrow ends before the embedder's own drop code runs.
            let released = self.slots.borrow_mut().release(handle);
            drop(released);
        }
        Ok(())
    }

    fn keep(&self, object: Object) -> Result<Made, Fault> {
        self.slots.borrow_mut().keep(object)
    }

    /// Keeps `text`, and returns its handle.
    fn keep_text(&self, text: Box<dyn AsRef<str>>) -> u64 {
        self.slots.borrow_mut().insert(Kept { object: Object::Text(text), writable: false })
    }

    /// Runs `ragwort.host_object(op, handle, exchange)` on the runtime's `memory`, and returns its answer.
    pub fn ask(&self, memory: &mut [u8], op: u32, handle: u64, exchange: u32) -> i64 {
        let answer = self.slots.borrow_mut().answer(Question { memory, exchange }, op, handle);
        let status = match answer {
            Ok(answer) => return answer,
            Err(Fault::WrongType) => STATUS_TYPE,
            Err(Fault::OutOfRange) => STATUS_OUT_OF_BOUNDS,
            Err(Fault::Immutable) => STATUS_IMMUTABLE,
            Err(_) => STATUS_INVALID_ARG,
        };
        -i64::from(status)
    }
}

#[derive(Default)]
struct Slots {
    kept: Vec<Option<Kept>>,
    free: Vec<usize>,
    /// The text of the last result, if it did not fit the runtime's buffer. The runtime asks for it next.
    text: Vec<u8>,
}

impl Slots {
    fn live(&self) -> usize {
        self.kept.len() - self.free.len()
    }

    fn index(handle: u64) -> Result<usize, Fault> {
        usize::try_from(handle ^ HANDLE_BIT).map_err(|_| Fault::WrongType)
    }

    /// Keeps `object` until [`Slots::release`]. The runtime must get the handle, since it says when to release it.
    fn keep(&mut self, object: Object) -> Result<Made, Fault> {
        let (writable, len, bytes, limit) = match &object {
            Object::Table(table) => (table.writable(), 0, table.bytes(), table.cache_limit()),
            Object::Vector(vector) => (vector.writable(), vector.len(), vector.bytes(), vector.cache_limit()),
            Object::Text(_) => return Err(Fault::WrongType),
        };
        let len = u32::try_from(len).map_err(|_| Fault::OutOfRange)?;
        let bytes = u32::try_from(bytes).map_err(|_| Fault::OutOfMemory)?;
        let limit = match limit {
            // No cache holds that many values, so a larger limit changes nothing.
            Some(limit) => u32::try_from(limit).unwrap_or(HOST_OBJECT_NO_LIMIT).min(HOST_OBJECT_NO_LIMIT - 1),
            None => HOST_OBJECT_NO_LIMIT,
        };
        let handle = self.insert(Kept { object, writable });
        Ok(Made { handle, writable, len, bytes, limit })
    }

    /// Stores `kept` in a free place, and returns its handle.
    fn insert(&mut self, kept: Kept) -> u64 {
        let index = match self.free.pop() {
            Some(index) => {
                self.kept[index] = Some(kept);
                index
            }
            None => {
                self.kept.push(Some(kept));
                self.kept.len() - 1
            }
        };
        HANDLE_BIT | index as u64
    }

    /// Removes the table, vector or text of `handle`. Returns `None` for a handle of something else.
    fn release(&mut self, handle: u64) -> Option<Kept> {
        let index = Self::index(handle).ok()?;
        let kept = self.kept.get_mut(index)?.take()?;
        self.free.push(index);
        Some(kept)
    }

    fn table(&self, handle: u64) -> Result<&dyn ExternalTable, Fault> {
        match self.kept.get(Self::index(handle)?) {
            Some(Some(Kept { object: Object::Table(table), .. })) => Ok(&**table),
            _ => Err(Fault::WrongType),
        }
    }

    fn vector(&self, handle: u64) -> Result<&dyn ExternalVector, Fault> {
        match self.kept.get(Self::index(handle)?) {
            Some(Some(Kept { object: Object::Vector(vector), .. })) => Ok(&**vector),
            _ => Err(Fault::WrongType),
        }
    }

    fn text(&self, handle: u64) -> Result<&str, Fault> {
        match self.kept.get(Self::index(handle)?) {
            Some(Some(Kept { object: Object::Text(text), .. })) => Ok((**text).as_ref()),
            _ => Err(Fault::WrongType),
        }
    }

    /// Returns the table of `handle` if programs can change it.
    fn writable_table(&mut self, handle: u64) -> Result<&mut dyn ExternalTable, Fault> {
        match self.kept.get_mut(Self::index(handle)?) {
            Some(Some(Kept { object: Object::Table(table), writable: true })) => Ok(&mut **table),
            Some(Some(Kept { object: Object::Table(_), writable: false })) => Err(Fault::Immutable),
            _ => Err(Fault::WrongType),
        }
    }

    /// Returns the vector of `handle` if programs can change it.
    fn writable_vector(&mut self, handle: u64) -> Result<&mut dyn ExternalVector, Fault> {
        match self.kept.get_mut(Self::index(handle)?) {
            Some(Some(Kept { object: Object::Vector(vector), writable: true })) => Ok(&mut **vector),
            Some(Some(Kept { object: Object::Vector(_), writable: false })) => Err(Fault::Immutable),
            _ => Err(Fault::WrongType),
        }
    }

    /// Runs operation `op` on the table, vector or text of `handle`.
    fn answer(&mut self, mut question: Question<'_>, op: u32, handle: u64) -> Result<i64, Fault> {
        match op {
            HOST_OBJECT_OP_TABLE_LEN => i64::try_from(self.table(handle)?.len()).map_err(|_| Fault::OutOfRange),
            HOST_OBJECT_OP_TABLE_HAS => Ok(i64::from(self.table(handle)?.has(question.key()?))),
            HOST_OBJECT_OP_TABLE_GET => {
                let Some(value) = self.table(handle)?.get(question.key()?) else { return Ok(0) };
                let written = question.put(value)?;
                self.finish(question, written)
            }
            // A table with a shape could be read by the position of a key. No table is made with one.
            HOST_OBJECT_OP_TABLE_GET_AT => Ok(HOST_OBJECT_NO_POSITIONS),
            HOST_OBJECT_OP_TABLE_SET => Ok(Self::stored(self.writable_table(handle)?.set(question.key()?, question.value()?))),
            HOST_OBJECT_OP_TABLE_DELETE => Ok(i64::from(self.writable_table(handle)?.delete(question.key()?))),
            HOST_OBJECT_OP_TABLE_CLEAR => {
                self.writable_table(handle)?.clear();
                Ok(0)
            }
            HOST_OBJECT_OP_TABLE_KEYS => {
                let (count, listing) = PlainValue::listing(&self.table(handle)?.keys());
                self.text = question.put_text(HOST_OBJECT_TAG_VOID, &listing)?;
                Ok(count)
            }
            HOST_OBJECT_OP_VECTOR_GET => {
                let value = self.vector(handle)?.get(question.index()?).ok_or(Fault::OutOfRange)?;
                let written = question.put(value)?;
                self.finish(question, written)
            }
            HOST_OBJECT_OP_VECTOR_SET => {
                let index = question.index()?;
                Ok(Self::stored(self.writable_vector(handle)?.set(index, question.value()?)))
            }
            HOST_OBJECT_OP_STRING_TEXT => {
                let text = self.text(handle)?;
                if !question.fill_buffer(text.as_bytes())? {
                    return Err(Fault::Malformed);
                }
                i64::try_from(text.len()).map_err(|_| Fault::OutOfRange)
            }
            HOST_OBJECT_OP_TAKE_TEXT => {
                let text = std::mem::take(&mut self.text);
                if !question.fill_buffer(&text)? {
                    return Err(Fault::OutOfRange);
                }
                i64::try_from(text.len()).map_err(|_| Fault::OutOfRange)
            }
            _ => Err(Fault::Malformed),
        }
    }

    /// Ends a read whose value `question` has written, and returns its answer.
    fn finish(&mut self, mut question: Question<'_>, written: Written) -> Result<i64, Fault> {
        match written {
            Written::Whole { rest } => self.text = rest,
            Written::Handle { tag, object } => {
                let made = self.keep(object)?;
                question.put_handle(tag, &made)?;
            }
        }
        Ok(1)
    }

    fn stored(stored: Result<(), Refused>) -> i64 {
        match stored {
            Ok(()) => HOST_OBJECT_STORED,
            Err(Refused) => HOST_OBJECT_REFUSED,
        }
    }
}

/// How far [`Question::put`] got with a value.
enum Written {
    /// The value is in the exchange record. `rest` is its text, if that did not fit the runtime's buffer.
    Whole { rest: Vec<u8> },
    /// The value is a table or vector, which needs a handle first.
    Handle { tag: u64, object: Object },
}

/// A question of the runtime: its memory, and the address of its exchange record.
struct Question<'m> {
    memory: &'m mut [u8],
    exchange: u32,
}

impl Question<'_> {
    fn record(&self) -> Result<RecordView<'_, records::HostObjectExchange>, Fault> {
        // The heap base is only for object references, and the record holds none.
        RecordView::read(MemoryView::new(self.memory, 0), self.exchange)
    }

    fn key(&self) -> Result<PlainValue<'_>, Fault> {
        self.plain(self.record()?.key()?)
    }

    fn value(&self) -> Result<PlainValue<'_>, Fault> {
        self.plain(self.record()?.value()?)
    }

    /// Returns the index that the key item holds.
    fn index(&self) -> Result<usize, Fault> {
        usize::try_from(self.record()?.key()?.bits()).map_err(|_| Fault::OutOfRange)
    }

    fn plain<'q>(&'q self, item: RecordView<'q, records::HostObjectItem>) -> Result<PlainValue<'q>, Fault> {
        let bits = item.bits();
        Ok(match item.tag() {
            HOST_OBJECT_TAG_BOOLEAN => PlainValue::Boolean(bits != 0),
            HOST_OBJECT_TAG_CHAR => PlainValue::Char(u32::try_from(bits).ok().and_then(char::from_u32).ok_or(Fault::Malformed)?),
            HOST_OBJECT_TAG_INTEGER => PlainValue::Integer(bits as i64),
            HOST_OBJECT_TAG_REAL => PlainValue::Real(f64::from_bits(bits)),
            HOST_OBJECT_TAG_STRING => PlainValue::String(self.text(&item)?),
            HOST_OBJECT_TAG_SYMBOL => PlainValue::Symbol(self.text(&item)?),
            _ => return Err(Fault::Malformed),
        })
    }

    /// Returns the text of a key or value item. Its `extra` word is the address of the text.
    fn text(&self, item: &RecordView<'_, records::HostObjectItem>) -> Result<&str, Fault> {
        let len = usize::try_from(item.text_len()).map_err(|_| Fault::Malformed)?;
        let text = MemoryView::new(self.memory, 0).from(item.extra())?.get(..len).ok_or(Fault::Malformed)?;
        std::str::from_utf8(text).map_err(|_| Fault::Malformed)
    }

    /// Writes `value` as the result, unless it is a table or vector.
    fn put(&mut self, value: ExternalValue<'_>) -> Result<Written, Fault> {
        let (tag, bits) = match value {
            ExternalValue::Void => (HOST_OBJECT_TAG_VOID, 0),
            ExternalValue::None => (HOST_OBJECT_TAG_NONE, 0),
            ExternalValue::Boolean(boolean) => (HOST_OBJECT_TAG_BOOLEAN, u64::from(boolean)),
            ExternalValue::Char(character) => (HOST_OBJECT_TAG_CHAR, u64::from(character)),
            ExternalValue::Integer(integer) => (HOST_OBJECT_TAG_INTEGER, integer as u64),
            ExternalValue::Real(real) => (HOST_OBJECT_TAG_REAL, real.to_bits()),
            ExternalValue::String(text) => {
                return Ok(Written::Whole { rest: self.put_text(HOST_OBJECT_TAG_STRING, text.as_bytes())? });
            }
            ExternalValue::Symbol(name) => {
                return Ok(Written::Whole { rest: self.put_text(HOST_OBJECT_TAG_SYMBOL, name.as_bytes())? });
            }
            ExternalValue::Table(table) => {
                return Ok(Written::Handle { tag: HOST_OBJECT_TAG_TABLE, object: Object::Table(table) });
            }
            ExternalValue::Vector(vector) => {
                return Ok(Written::Handle { tag: HOST_OBJECT_TAG_VECTOR, object: Object::Vector(vector) });
            }
        };
        self.put_item([tag, bits, 0, 0])?;
        Ok(Written::Whole { rest: Vec::new() })
    }

    /// Writes a result with `text`. Returns the text if it does not fit the runtime's buffer, and otherwise nothing.
    fn put_text(&mut self, tag: u64, text: &[u8]) -> Result<Vec<u8>, Fault> {
        self.put_item([tag, 0, 0, text.len() as u64])?;
        if self.fill_buffer(text)? {
            return Ok(Vec::new());
        }
        Ok(text.to_vec())
    }

    /// Writes the result of a table or vector that `made` describes.
    fn put_handle(&mut self, tag: u64, made: &Made) -> Result<(), Fault> {
        let extra = u64::from(made.bytes) << 1 | u64::from(made.writable);
        self.put_item([tag, made.handle, extra, u64::from(made.limit) << 32 | u64::from(made.len)])
    }

    /// Writes the words of the result item: tag, bits, extra and text length.
    fn put_item(&mut self, words: [u64; 4]) -> Result<(), Fault> {
        let mut address = u64::from(self.exchange) + u64::from(HOST_OBJECT_EXCHANGE_RESULT);
        for word in words {
            BaseHost::store(self.memory, address, &word.to_le_bytes())?;
            address += 8;
        }
        Ok(())
    }

    /// Writes `text` to the runtime's buffer, and returns whether it fits.
    fn fill_buffer(&mut self, text: &[u8]) -> Result<bool, Fault> {
        let record = self.record()?;
        let (address, capacity) = (record.buffer_address(), record.buffer_capacity());
        if text.len() as u64 > capacity {
            return Ok(false);
        }
        BaseHost::store(self.memory, address, text)?;
        Ok(true)
    }
}

// `Question::put_item` writes the words of an item in this order.
const _: () = assert!(
    HOST_OBJECT_ITEM_TAG == 0 && HOST_OBJECT_ITEM_BITS == 8 && HOST_OBJECT_ITEM_EXTRA == 16 && HOST_OBJECT_ITEM_TEXT_LEN == 24
);

impl PlainValue<'_> {
    /// Returns how many keys there are, and the text that lists them for the runtime: for each key its tag, bits and text length as
    /// words, then its text, padded to a word.
    fn listing(keys: &[PlainValue<'_>]) -> (i64, Vec<u8>) {
        let mut listing = Vec::new();
        for key in keys {
            let (tag, bits, text) = match *key {
                PlainValue::Boolean(boolean) => (HOST_OBJECT_TAG_BOOLEAN, u64::from(boolean), ""),
                PlainValue::Char(character) => (HOST_OBJECT_TAG_CHAR, u64::from(character), ""),
                PlainValue::Integer(integer) => (HOST_OBJECT_TAG_INTEGER, integer as u64, ""),
                PlainValue::Real(real) => (HOST_OBJECT_TAG_REAL, real.to_bits(), ""),
                PlainValue::String(text) => (HOST_OBJECT_TAG_STRING, 0, text),
                PlainValue::Symbol(name) => (HOST_OBJECT_TAG_SYMBOL, 0, name),
            };
            for word in [tag, bits, text.len() as u64] {
                listing.extend_from_slice(&word.to_le_bytes());
            }
            listing.extend_from_slice(text.as_bytes());
            listing.resize(listing.len().next_multiple_of(8), 0);
        }
        (keys.len() as i64, listing)
    }
}
