//! Tables and vectors that the host keeps. Each one is an external table or vector of the arena, as on the VM, whose host is a
//! [`Remote`] that asks the real host through the import `ragwort.host_object`. The arena caches what it reads, as for the VM's
//! external tables, so the host sees a key once until a program writes it or the cache limit pushes it out. Nothing of the
//! host's data is copied up front.
//! See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
//!
//! The import runs inside the mutation of the export that reads the table. Each such export asks [`room`](crate::room)
//! before the access and nothing after it. If the operation then runs out of memory, it runs again after a collection, unless
//! it asked the host to change an object. So the host may see a read twice, but never a write.

use std::cell::{Cell, OnceCell, RefCell};

use ragwort_common_types::Error;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::num::{Ints, Nums};
use ragwort_common_types::string::{self, External, Strings};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::table::{ExternalTable, Key, KeyCopy, Refused, Shape, Table, Tables};
use ragwort_common_types::vector::{ExternVector, ExternalVector, Vectors};

use crate::control::queue_dead;
use crate::{ERR_INVALID_ARG, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, OK, SMALL, code, room, with_mutation_u64};
use ragwort_wasm_layout::host_object::*;
use ragwort_wasm_layout::{HOST_TEXT_BYTES, HOST_TEXT_LEN, HOST_TEXT_START};

/// The bytes of result text that the buffer holds before the host has to keep the text for [`TAKE_TEXT`].
const BUFFER_BYTES: usize = 256;

thread_local! {
    /// The record that the runtime and the host exchange items in. Its address never changes.
    static WORDS: [Cell<u64>; EXCHANGE_WORDS as usize] = const { [const { Cell::new(0) }; EXCHANGE_WORDS as usize] };
    /// The buffer that the host writes result text to.
    static BUFFER_TEXT: RefCell<Vec<u8>> = RefCell::new(vec![0; BUFFER_BYTES]);
    /// The status of the first question to the host that failed in the running export, which the export reports.
    static FAILED: Cell<Option<i32>> = const { Cell::new(None) };
    /// Whether the running operation asked the host to change an object, or took its handle. See [`changed_host`].
    static CHANGED: Cell<bool> = const { Cell::new(false) };
    /// The work of host texts read since an export last paid for them. See [`settle_work`].
    static TEXT_WORK: Cell<u64> = const { Cell::new(0) };
}

fn set_word(at: u32, word: u64) {
    WORDS.with(|words| words[at as usize].set(word));
}

fn word(at: u32) -> u64 {
    WORDS.with(|words| words[at as usize].get())
}

/// Writes `key` as the item at word `at`. Its text stays where it is: the host reads it there during the question.
fn put_key(at: u32, key: Key<'_>) {
    let (tag, bits, text) = match key {
        Key::String(text) => (TAG_STRING, 0, text.as_bytes()),
        Key::Symbol(name) => (TAG_SYMBOL, 0, name.as_bytes()),
        Key::Integer(integer) => (TAG_INTEGER, integer as u64, &[][..]),
        Key::Float(real) => (TAG_REAL, real.to_bits(), &[][..]),
        Key::Char(character) => (TAG_CHAR, u64::from(character), &[][..]),
        Key::Boolean(boolean) => (TAG_BOOLEAN, u64::from(boolean), &[][..]),
    };
    set_word(at, tag);
    set_word(at + 1, bits);
    set_word(at + 2, text.as_ptr() as usize as u64);
    set_word(at + 3, text.len() as u64);
}

/// Forgets the failure of a question of an earlier export. Every export calls it first.
pub(crate) fn begin() {
    FAILED.set(None);
}

/// Takes the status of a question to the host that failed in the running export.
pub(crate) fn failure() -> Option<i32> {
    FAILED.take()
}

/// Asks the host operation `op` of the object `handle`, with the items already written. Returns the host's answer. A failure
/// is kept for the export to report, and returns `None`.
fn ask(op: u32, handle: u64) -> Option<i64> {
    BUFFER_TEXT.with(|buffer| {
        let buffer = buffer.borrow();
        set_word(BUFFER, buffer.as_ptr() as usize as u64);
        set_word(BUFFER + 1, buffer.len() as u64);
    });
    ask_written(op, handle)
}

/// Asks as [`ask`] does, with the result buffer's address and capacity already written.
fn ask_written(op: u32, handle: u64) -> Option<i64> {
    let address = WORDS.with(|words| words.as_ptr() as usize as u32);
    set_word(RESULT, TAG_UNSET);
    if matches!(op, TABLE_SET | TABLE_DELETE | TABLE_CLEAR | VECTOR_SET) {
        CHANGED.set(true);
    }
    // No borrow of the buffer is held while the host writes to it.
    let answer = crate::abi::host_object(op, handle, address);
    if answer < 0 {
        let status = answer.checked_neg().and_then(|status| i32::try_from(status).ok());
        fail(status.unwrap_or(ERR_INVALID_ARG));
        return None;
    }
    Some(answer)
}

/// Notes that an operation starts, for [`changed_host`].
pub(crate) fn begin_operation() {
    CHANGED.set(false);
}

/// Returns whether the running operation asked the host to change an object or took a handle of the host. It must not run
/// again then: the host would see the change twice, or get a handle back that is in use. A read may be repeated.
pub(crate) fn changed_host() -> bool {
    CHANGED.get()
}

/// Keeps `status` as the failure of the running export, unless an earlier one is kept.
fn fail(status: i32) {
    if FAILED.get().is_none() {
        FAILED.set(Some(status));
    }
}

/// Makes the value of the result that the host wrote, in `mc`.
fn result<'gc>(mc: &Mutation<'gc>, handle: u64) -> Result<Option<Value<'gc>>, Error> {
    let (tag, bits, extra, len) = (word(RESULT), word(RESULT + 1), word(RESULT + 2), word(RESULT + 3));
    match tag {
        TAG_VOID => return Ok(Some(Value::VOID)),
        TAG_NONE => return Ok(Some(Value::NONE)),
        TAG_BOOLEAN => return Ok(Some(Value::boolean(bits != 0))),
        TAG_CHAR => {
            let Some(character) = u32::try_from(bits).ok().and_then(char::from_u32) else {
                fail(ERR_INVALID_ARG);
                return Ok(None);
            };
            return Ok(Some(Value::char(character)));
        }
        TAG_INTEGER => {
            if let Some(fixnum) = Value::fixnum(bits as i64) {
                return Ok(Some(fixnum));
            }
            let nums = Nums::new(mc);
            return Ok(Some(Ints(&nums).from_i64(bits as i64)?.value()));
        }
        TAG_REAL => return Ok(Some(Value::flonum(mc, f64::from_bits(bits))?)),
        // The handle is given to a `Handle` at once, which gives it back to the host if making the table fails.
        // Word 3 of a table or vector has the cache limit in its high half, and a vector's length in its low half.
        TAG_TABLE => {
            let made = Made { writable: extra & 1 != 0, bytes: (extra >> 1) as usize, limit: cache_limit((len >> 32) as u32) };
            let table = remote_table(mc, Handle(bits), None, made)?;
            return Ok(Some(table.value(mc)));
        }
        TAG_VECTOR => {
            let made = Made { writable: extra & 1 != 0, bytes: (extra >> 1) as usize, limit: cache_limit((len >> 32) as u32) };
            let vector = remote_vector(mc, Handle(bits), (len & u64::from(u32::MAX)) as usize, made)?;
            return Ok(Some(vector.value(mc)));
        }
        TAG_STRING | TAG_SYMBOL => {}
        _ => {
            fail(ERR_INVALID_ARG);
            return Ok(None);
        }
    }
    let Some(len) = text_len(len) else { return Ok(None) };
    mc.spend_work(len as u64)?;
    if !take_text(handle, len) {
        return Ok(None);
    }
    let made = BUFFER_TEXT.with(|buffer| {
        let buffer = buffer.borrow();
        let Ok(text) = std::str::from_utf8(&buffer[..len]) else {
            fail(ERR_INVALID_ARG);
            return Ok(None);
        };
        let strings = Strings::new(mc);
        if tag == TAG_STRING {
            return Ok(Some(string::from_str(&strings, text)?.value()));
        }
        Ok(Some(Symbols::of_arena(mc)?.intern_str(&strings, text)?.value(mc)))
    });
    release_buffer();
    made
}

/// The longest result text that the runtime takes.
const MAX_TEXT: usize = 1 << 30;

/// Returns the length of a result's text, or `None`, with the failure kept, if the runtime does not take that much.
fn text_len(len: u64) -> Option<usize> {
    let len = usize::try_from(len).ok().filter(|len| *len <= MAX_TEXT);
    if len.is_none() {
        fail(ERR_INVALID_ARG);
    }
    len
}

/// Makes sure the buffer holds the result's `len` bytes of text, taking them from the host if they did not fit. Returns
/// `false` if the host failed.
fn take_text(handle: u64, len: usize) -> bool {
    let fits = BUFFER_TEXT.with(|buffer| len <= buffer.borrow().len());
    if fits {
        return true;
    }
    BUFFER_TEXT.with(|buffer| buffer.borrow_mut().resize(len, 0));
    ask(TAKE_TEXT, handle).is_some()
}

/// Gives back what a long text grew the buffer by.
fn release_buffer() {
    BUFFER_TEXT.with(|buffer| {
        let mut buffer = buffer.borrow_mut();
        if buffer.len() > BUFFER_BYTES {
            buffer.truncate(BUFFER_BYTES);
            buffer.shrink_to_fit();
        }
    });
}

/// Reads the keys that [`TABLE_KEYS`] listed in the result text: for each key its tag, bits and text length as words, then
/// its text, padded to a word.
fn listed_keys(handle: u64, count: usize) -> Vec<Listed> {
    let Some(len) = text_len(word(RESULT + 3)) else { return Vec::new() };
    if !take_text(handle, len) {
        return Vec::new();
    }
    let keys = BUFFER_TEXT.with(|buffer| {
        let buffer = buffer.borrow();
        // Each key takes at least three words, which bounds a count that the host got wrong.
        let mut keys = Vec::with_capacity(count.min(len / 24));
        let mut at = 0;
        for _ in 0..count {
            let Some(key) = Listed::read(&buffer[..len], &mut at) else {
                fail(ERR_INVALID_ARG);
                return Vec::new();
            };
            keys.push(key);
        }
        keys
    });
    release_buffer();
    keys
}

/// A key that the host listed, copied out of the result text.
enum Listed {
    String(Box<str>),
    Symbol(Box<str>),
    Integer(i64),
    Float(f64),
    Char(char),
    Boolean(bool),
}

impl Listed {
    /// Reads the key at byte `at` of `text`, and moves `at` past it.
    fn read(text: &[u8], at: &mut usize) -> Option<Self> {
        let tag = read_word(text, *at)?;
        let bits = read_word(text, *at + 8)?;
        let len = usize::try_from(read_word(text, *at + 16)?).ok()?;
        let start = *at + 24;
        let end = start.checked_add(len)?;
        let name = text.get(start..end)?;
        *at = end.checked_next_multiple_of(8)?;
        Some(match tag {
            TAG_STRING => Self::String(std::str::from_utf8(name).ok()?.into()),
            TAG_SYMBOL => Self::Symbol(std::str::from_utf8(name).ok()?.into()),
            TAG_INTEGER => Self::Integer(bits as i64),
            TAG_REAL => Self::Float(f64::from_bits(bits)),
            TAG_CHAR => Self::Char(u32::try_from(bits).ok().and_then(char::from_u32)?),
            TAG_BOOLEAN => Self::Boolean(bits != 0),
            _ => return None,
        })
    }

    fn key(&self) -> Key<'_> {
        match self {
            Self::String(text) => Key::String(text),
            Self::Symbol(name) => Key::Symbol(name),
            Self::Integer(integer) => Key::Integer(*integer),
            Self::Float(real) => Key::Float(*real),
            Self::Char(character) => Key::Char(*character),
            Self::Boolean(boolean) => Key::Boolean(*boolean),
        }
    }
}

/// Returns the little-endian word at byte `at` of `text`.
fn read_word(text: &[u8], at: usize) -> Option<u64> {
    let bytes = text.get(at..at.checked_add(8)?)?;
    Some(u64::from_le_bytes(bytes.try_into().ok()?))
}

/// Pays for the host texts read since the last export paid, as work in `mc`. A text is read inside an operation that has no
/// mutation at hand, so the export that ran it pays when it ends. Fails with `ERR_OUT_OF_WORK` once the allowance is spent.
pub(crate) fn settle_work(mc: &Mutation<'_>) -> Result<(), i32> {
    let work = TEXT_WORK.take();
    if work == 0 {
        return Ok(());
    }
    mc.spend_work(work).map_err(|_| ERR_OUT_OF_WORK)
}

/// Text that the host keeps, read into the runtime the first time an operation needs its characters. Until then its length
/// and character count, which the host gave, answer for it. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
struct RemoteText {
    handle: Handle,
    bytes: usize,
    chars: usize,
    /// The text, once it is read.
    read: OnceCell<Box<str>>,
    /// The status of a read that failed. Every later read fails its export with it.
    failed: Cell<Option<i32>>,
    /// Text of the right length and character count that stands in after a failed read, so no operation sees a wrong length.
    stand_in: OnceCell<Box<str>>,
}

impl RemoteText {
    /// Reads the text from the host into a new buffer of the length the host gave, and checks it.
    fn load(&self) -> Result<Box<str>, i32> {
        let mut buffer = Vec::new();
        buffer.try_reserve_exact(self.bytes).map_err(|_| ERR_OUT_OF_MEMORY)?;
        buffer.resize(self.bytes, 0);
        set_word(BUFFER, buffer.as_mut_ptr() as usize as u64);
        set_word(BUFFER + 1, self.bytes as u64);
        // The host writes the text to the buffer, and no borrow of it is held meanwhile.
        let written = ask_written(STRING_TEXT, self.handle.0).ok_or(ERR_INVALID_ARG)?;
        // Checking the text reads each byte once, which the export pays for.
        TEXT_WORK.set(TEXT_WORK.get().saturating_add(self.bytes as u64));
        if written != self.bytes as i64 {
            return Err(ERR_INVALID_ARG);
        }
        let text = String::from_utf8(buffer).map_err(|_| ERR_INVALID_ARG)?;
        if text.chars().count() != self.chars {
            return Err(ERR_INVALID_ARG);
        }
        Ok(text.into_boxed_str())
    }
}

impl External for RemoteText {
    fn text(&self) -> &str {
        if let Some(text) = self.read.get() {
            return text;
        }
        if self.failed.get().is_none() {
            match self.load() {
                Ok(text) => {
                    let _set = self.read.set(text);
                    if let Some(text) = self.read.get() {
                        return text;
                    }
                }
                Err(status) => self.failed.set(Some(status)),
            }
        }
        fail(self.failed.get().unwrap_or(ERR_INVALID_ARG));
        if self.stand_in.get().is_none() {
            let _set = self.stand_in.set(stand_in(self.bytes, self.chars));
        }
        self.stand_in.get().map_or("", |text| &**text)
    }

    fn len(&self) -> usize {
        self.bytes
    }

    fn as_any(&self) -> Option<&dyn std::any::Any> {
        Some(self)
    }
}

/// Returns text of `bytes` bytes and `chars` characters, as a host text of that length would be. `chars` is at most `bytes`, and
/// `bytes` at most four times `chars`.
fn stand_in(bytes: usize, chars: usize) -> Box<str> {
    // Each character takes one byte, and some take up to three more until the bytes are used up.
    let mut extra = bytes.saturating_sub(chars);
    let mut text = String::with_capacity(bytes);
    for _ in 0..chars {
        let more = extra.min(3);
        extra -= more;
        let character = match more {
            0 => 'x',
            1 => '\u{e9}',
            2 => '\u{fffd}',
            _ => '\u{1f600}',
        };
        text.push(character);
    }
    text.into_boxed_str()
}

/// Makes a string of the host's text `handle`, of `bytes` bytes and `chars` characters, without reading the text. The runtime
/// takes the handle, as for [`make_host_table`]. The arena counts the text's bytes.
pub fn make_host_string(handle: u64, bytes: u32, chars: u32) -> u64 {
    let unused = Cell::new(Some(Handle(handle)));
    with_mutation_u64(|mc| {
        room(mc, SMALL + bytes as usize)?;
        ready_for_handle(mc, bytes as usize)?;
        let handle = unused.take().ok_or(ERR_INVALID_ARG)?;
        let number = handle.0;
        let text = RemoteText {
            handle,
            bytes: bytes as usize,
            chars: chars as usize,
            read: OnceCell::new(),
            failed: Cell::new(None),
            stand_in: OnceCell::new(),
        };
        // The view holds the handle too, where a host that reads memory finds it.
        Ok(Strings::new(mc).external_counted(text, chars as usize, number).map_err(code)?.value())
    })
}

/// Where `gc_string_host_text` leaves the byte range of a part of a host's text, at the offsets of `ragwort_wasm_layout`.
#[repr(C)]
pub(crate) struct HostTextArea {
    start: Cell<u32>,
    len: Cell<u32>,
}

const _: () = {
    assert!(std::mem::offset_of!(HostTextArea, start) == HOST_TEXT_START as usize);
    assert!(std::mem::offset_of!(HostTextArea, len) == HOST_TEXT_LEN as usize);
    assert!(size_of::<HostTextArea>() == HOST_TEXT_BYTES as usize);
};

thread_local! {
    static HOST_TEXT: HostTextArea = const { HostTextArea { start: Cell::new(0), len: Cell::new(0) } };
}

/// Returns the byte address of the area where `gc_string_host_text` leaves a byte range. It is a static, so its address never
/// changes and works before `gc_init`.
pub fn host_text_addr() -> u32 {
    HOST_TEXT.with(|area| area.start.as_ptr() as usize as u32)
}

/// Returns the start and length in the area at `gc_host_text_addr()`, for tests on a native build, whose addresses do not fit
/// in a `u32`.
#[cfg(test)]
pub(crate) fn host_text_area() -> (u32, u32) {
    HOST_TEXT.with(|area| (area.start.get(), area.len.get()))
}

/// Returns the handle of the host's text that the string `value` is a part of, and leaves the part's byte range in the area
/// at `gc_host_text_addr()`. Returns `0` and leaves the area alone if `value` is no part of such a text. Reads no text.
pub fn string_host_text(value: u64) -> u64 {
    crate::with_arena_mut(0, |rt| {
        let part = rt.arena.mutate(|mc| remote_part(mc, value));
        crate::set_last_error(OK);
        let Some((handle, start, len)) = part else { return 0 };
        HOST_TEXT.with(|area| {
            area.start.set(start as u32);
            area.len.set(len as u32);
        });
        handle
    })
}

/// Returns the handle of the host's text that the string `value` is a part of, with the start and length of the part. It
/// reads the fields that a host may read in place instead. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
fn remote_part(mc: &Mutation<'_>, value: u64) -> Option<(u64, usize, usize)> {
    let strings = Strings::new(mc);
    let string = strings.string(Value::from_bits(value))?;
    strings.host_of(string)
}

/// Gives `handle` back to the host once the arena drops the table, vector or string that holds it.
struct Handle(u64);

impl Drop for Handle {
    fn drop(&mut self) {
        queue_dead(self.0);
    }
}

/// The most that an object which holds a handle takes in the arena, with a new page for it.
const HANDLE_ROOM: usize = 8 << 10;

/// An operation calls this before it gives the host's handle to an object that counts `bytes` outside the arena's pages. If
/// making the object fails, the handle goes back to the host, so the operation cannot run again after this. It fails here,
/// where it still can, if there is no room.
pub(crate) fn ready_for_handle(mc: &Mutation<'_>, bytes: usize) -> Result<(), i32> {
    if !mc.fits(bytes.saturating_add(HANDLE_ROOM)) {
        return Err(ERR_OUT_OF_MEMORY);
    }
    CHANGED.set(true);
    Ok(())
}

/// Returns the cache limit that the host wrote as `word`.
fn cache_limit(word: u32) -> Option<usize> {
    if word == NO_LIMIT {
        None
    } else {
        Some(word as usize)
    }
}

/// What the host said of a table or vector it made: whether it is writable, the bytes the arena counts for it, and its cache
/// limit.
#[derive(Clone, Copy)]
struct Made {
    writable: bool,
    bytes: usize,
    limit: Option<usize>,
}

/// The host of an external table whose entries the real host keeps. `WRITABLE` is whether the host's table was writable when
/// it was made.
struct Remote<const WRITABLE: bool> {
    handle: Handle,
    /// The keys of the last listing, until a program writes the table.
    keys: OnceCell<Vec<Listed>>,
    limit: Option<usize>,
}

impl<const WRITABLE: bool> Remote<WRITABLE> {
    fn new(handle: Handle, limit: Option<usize>) -> Self {
        Self { handle, keys: OnceCell::new(), limit }
    }
}

impl<const WRITABLE: bool> ExternalTable for Remote<WRITABLE> {
    const WRITABLE: bool = WRITABLE;

    fn len(&self) -> usize {
        ask(TABLE_LEN, self.handle.0).map_or(0, |len| len as usize)
    }

    fn has(&self, key: Key<'_>) -> bool {
        put_key(KEY, key);
        ask(TABLE_HAS, self.handle.0) == Some(1)
    }

    fn get<'gc>(&self, mc: &Mutation<'gc>, key: Key<'_>) -> Result<Option<Value<'gc>>, Error> {
        put_key(KEY, key);
        if ask(TABLE_GET, self.handle.0) != Some(1) {
            return Ok(None);
        }
        result(mc, self.handle.0)
    }

    fn keys(&self) -> impl Iterator<Item = Key<'_>> {
        if self.keys.get().is_none() {
            let count = ask(TABLE_KEYS, self.handle.0).map_or(0, |count| count as usize);
            let listed = listed_keys(self.handle.0, count);
            // A failed listing is not kept: the export fails, and the next one asks again.
            if FAILED.get().is_none() {
                let _filled = self.keys.set(listed);
            }
        }
        self.keys.get().map_or(&[][..], Vec::as_slice).iter().map(Listed::key)
    }

    fn get_at<'gc>(&self, mc: &Mutation<'gc>, position: usize) -> Option<Result<Option<Value<'gc>>, Error>> {
        set_word(KEY + 1, position as u64);
        match ask(TABLE_GET_AT, self.handle.0) {
            Some(1) => Some(result(mc, self.handle.0)),
            Some(NO_POSITIONS) => None,
            _ => Some(Ok(None)),
        }
    }

    fn set<'gc>(&mut self, mc: &Mutation<'gc>, key: Key<'_>, value: Value<'gc>) -> Result<(), Refused> {
        let copy = KeyCopy::of(mc, value).ok_or(Refused)?;
        put_key(KEY, key);
        put_key(VALUE, copy.key());
        self.keys = OnceCell::new();
        if ask(TABLE_SET, self.handle.0) == Some(STORED) {
            return Ok(());
        }
        Err(Refused)
    }

    fn delete(&mut self, key: Key<'_>) -> bool {
        put_key(KEY, key);
        self.keys = OnceCell::new();
        ask(TABLE_DELETE, self.handle.0) == Some(1)
    }

    fn clear(&mut self) {
        self.keys = OnceCell::new();
        ask(TABLE_CLEAR, self.handle.0);
    }

    fn cache_limit(&self) -> Option<usize> {
        self.limit
    }
}

/// The host of an external vector whose items the real host keeps.
struct RemoteVector<const WRITABLE: bool> {
    handle: Handle,
    len: usize,
    limit: Option<usize>,
}

impl<const WRITABLE: bool> ExternalVector for RemoteVector<WRITABLE> {
    const WRITABLE: bool = WRITABLE;

    fn len(&self) -> usize {
        self.len
    }

    fn get<'gc>(&self, mc: &Mutation<'gc>, index: usize) -> Result<Value<'gc>, Error> {
        set_word(KEY + 1, index as u64);
        if ask(VECTOR_GET, self.handle.0).is_some()
            && let Some(value) = result(mc, self.handle.0)?
        {
            return Ok(value);
        }
        // The host's failure is kept, and the export reports it in place of this error. An error leaves nothing cached.
        Err(Error::OutOfMemory)
    }

    fn set<'gc>(&mut self, mc: &Mutation<'gc>, index: usize, value: Value<'gc>) -> Result<(), Refused> {
        let copy = KeyCopy::of(mc, value).ok_or(Refused)?;
        set_word(KEY + 1, index as u64);
        put_key(VALUE, copy.key());
        if ask(VECTOR_SET, self.handle.0) == Some(STORED) {
            return Ok(());
        }
        Err(Refused)
    }

    fn cache_limit(&self) -> Option<usize> {
        self.limit
    }
}

/// Makes an external table of the host's table `handle`. The arena counts `made.bytes` for it. The handle goes back to the
/// host when the table is collected, or at once if making it fails.
fn remote_table<'gc>(mc: &Mutation<'gc>, handle: Handle, shape: Option<Shape<'gc>>, made: Made) -> Result<Table<'gc>, Error> {
    let tables = Tables::new(mc);
    let bytes = made.bytes;
    match (shape, made.writable) {
        (Some(shape), true) => tables.external_shaped(shape, Remote::<true>::new(handle, made.limit), bytes),
        (Some(shape), false) => tables.external_shaped(shape, Remote::<false>::new(handle, made.limit), bytes),
        (None, true) => tables.external(Remote::<true>::new(handle, made.limit), bytes),
        (None, false) => tables.external(Remote::<false>::new(handle, made.limit), bytes),
    }
}

/// Makes an external vector of `len` items of the host's vector `handle`, as [`remote_table`] does.
fn remote_vector<'gc>(mc: &Mutation<'gc>, handle: Handle, len: usize, made: Made) -> Result<ExternVector<'gc>, Error> {
    let vectors = Vectors::new(mc);
    let limit = made.limit;
    if made.writable {
        return Ok(vectors.external(RemoteVector::<true> { handle, len, limit }, made.bytes)?);
    }
    Ok(vectors.external(RemoteVector::<false> { handle, len, limit }, made.bytes)?)
}

/// Makes an external table of the host's table `handle`, with the shape `shape`, or with none if `shape` is `#f`. The runtime
/// takes the handle: it puts it on the dead list when the table is collected, or at once if making the table fails. `limit` is
/// the table's cache limit, or `u32::MAX` for none.
pub fn make_host_table(handle: u64, shape: u64, writable: u32, bytes: u32, limit: u32) -> u64 {
    // The handle goes back to the host when this returns, unless a table took it.
    let unused = Cell::new(Some(Handle(handle)));
    with_mutation_u64(|mc| {
        room(mc, SMALL + bytes as usize)?;
        let shape = Value::from_bits(shape);
        let shape = if shape == Value::FALSE {
            None
        } else {
            Some(Shape::of(shape).ok_or(ERR_TYPE)?)
        };
        ready_for_handle(mc, bytes as usize)?;
        let handle = unused.take().ok_or(ERR_INVALID_ARG)?;
        let made = Made { writable: writable != 0, bytes: bytes as usize, limit: cache_limit(limit) };
        Ok(remote_table(mc, handle, shape, made).map_err(code)?.value(mc))
    })
}

/// Makes an external vector of `len` items of the host's vector `handle`. The runtime takes the handle, as for
/// [`make_host_table`].
pub fn make_host_vector(handle: u64, len: u32, writable: u32, bytes: u32, limit: u32) -> u64 {
    let unused = Cell::new(Some(Handle(handle)));
    with_mutation_u64(|mc| {
        room(mc, SMALL + bytes as usize)?;
        ready_for_handle(mc, bytes as usize)?;
        let handle = unused.take().ok_or(ERR_INVALID_ARG)?;
        let made = Made { writable: writable != 0, bytes: bytes as usize, limit: cache_limit(limit) };
        Ok(remote_vector(mc, handle, len as usize, made).map_err(code)?.value(mc))
    })
}

#[cfg(test)]
#[path = "tests/hosted.rs"]
mod tests;
