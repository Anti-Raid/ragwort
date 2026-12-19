//! Reads of the runtime's memory that need no export: the stack window, the root window, and the objects whose layout the
//! constants of [`ragwort_wasm_layout`] give. The runtime is built from the same constants, which the stamp checks at load.
//!
//! Inside a step nothing moves, so an object's address stays valid until the next export call that may collect. Every
//! read is bounds-checked: a broken runtime gives [`Fault::Malformed`], never a panic.

use ragwort_common_core::Fault;
use ragwort_common_types::string::Inline;
use ragwort_wasm_layout::{
    BOXED_FLONUM, BROKEN, EXTERN_COUNTED_BITS, EXTERN_STRING, EXTERN_STRING_HASH, EXTERN_STRING_HOST, EXTERN_STRING_RANGE,
    EXTERN_TABLE, EXTERN_TABLE_FIELDS, EXTERN_TABLE_MEMO, FLAT_CHARS_BITS, FLAT_STRING, FLAT_STRING_CHARS,
    FLAT_UNUSED_SHIFT, HINT_ABSENT, HINT_CELL_KEY, HINT_CELL_POSITION, HINT_CELL_SHAPE, IMMUTABLE_VECTOR, INDEX_MASK,
    INDEX_SHIFT, INLINE_BYTES_SHIFT, INLINE_LEN_SHIFT, INLINE_STRING_TAG, LENGTH_SHIFT, OBJECT_TAG, ObjectLayout, PAIR, PAIR_HEAD, PAIR_TAIL, ROOTS_BASE, ROOTS_LEN,
    SHAPE, TABLE, TABLE_ENTRIES, TABLE_PAIRS, TABLE_RECORD,
    TABLE_RECORD_SHAPE, TABLE_SHAPE, TAG_MASK, TYPE_MASK, TYPE_SHIFT, VECTOR, WINDOW_BASE, WINDOW_END, WINDOW_SP,
};

/// Where the host reads objects in place: the heap base, once the runtime has an arena.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Layouts {
    heap_base: Option<u32>,
}

/// A flat string as it is in memory.
pub(crate) struct Flat<'m> {
    pub(crate) chars: usize,
    pub(crate) bytes: &'m [u8],
}

/// What a read of a table through a cell of the inline table read found. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Hinted {
    /// The value of the key.
    Found(u64),
    /// The table has no value for the key, as `gc_table_get` answers with `ERR_NOT_FOUND`.
    Absent,
    /// The cell does not fit the table: the runtime answers.
    Miss,
}

/// Where the text of a string is, as a host reads it in place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TextPlace {
    /// A part of the host's text: the handle that the host gave it, and the part's start and length in bytes.
    Host { handle: u64, start: u32, len: u32 },
    /// The runtime keeps the text.
    Runtime,
    /// The host cannot read the runtime's memory: the runtime answers.
    Unknown,
}

impl Layouts {
    /// `heap_base` is the runtime's `gc_heap_base()`.
    pub(crate) fn new(heap_base: u32) -> Self {
        Self { heap_base: Some(heap_base) }
    }

    /// Returns the address of the header of the object `bits` refers to, if it refers to one of layout `layout`.
    fn header(&self, bits: u64, layout: ObjectLayout) -> Option<u32> {
        let heap_base = self.heap_base?;
        if bits & (TAG_MASK | TYPE_MASK << TYPE_SHIFT) != layout.reference_bits() {
            return None;
        }
        let index = (bits >> INDEX_SHIFT & INDEX_MASK) as u32;
        Some(heap_base.wrapping_add(index << 3))
    }

    /// Returns the address of the header of the object `bits` refers to, as [`Layouts::header`] does, once its header says
    /// that it is of layout `layout`. A header that says otherwise is broken memory.
    fn checked(&self, memory: &[u8], bits: u64, layout: ObjectLayout) -> Result<Option<u32>, Fault> {
        let Some(header) = self.header(bits, layout) else { return Ok(None) };
        Self::check(memory, header, layout)?;
        Ok(Some(header))
    }

    /// Fails with [`Fault::Malformed`] unless the header at `header` is of an object of layout `layout`.
    fn check(memory: &[u8], header: u32, layout: ObjectLayout) -> Result<(), Fault> {
        if word(memory, header)? & TYPE_MASK != u64::from(layout.number) {
            return Err(Fault::Malformed);
        }
        Ok(())
    }

    /// Returns the address of the header of the object of layout `layout` whose word index the field word `member` holds, as
    /// a field that refers to an object of a fixed type holds it.
    fn member(&self, memory: &[u8], member: u64, layout: ObjectLayout) -> Result<u32, Fault> {
        let heap_base = self.heap_base.ok_or(Fault::Malformed)?;
        let header = heap_base.wrapping_add((member as u32) << 3 & (INDEX_MASK << 3) as u32);
        Self::check(memory, header, layout)?;
        Ok(header)
    }

    /// Returns the item count in the header at `header`.
    fn items(memory: &[u8], header: u32) -> Result<u32, Fault> {
        Ok((word(memory, header)? >> LENGTH_SHIFT) as u32)
    }

    /// Returns the word of field `field` of the object at `header`, of layout `layout`.
    fn field(memory: &[u8], header: u32, layout: ObjectLayout, field: usize) -> Result<u64, Fault> {
        word(memory, header.wrapping_add(layout.field_offset(field)))
    }

    /// Returns the head (`tail` false) or the tail of the pair `bits`, or `None` if `bits` is no pair.
    pub(crate) fn pair_field(&self, memory: &[u8], bits: u64, tail: bool) -> Result<Option<u64>, Fault> {
        let Some(header) = self.checked(memory, bits, PAIR)? else { return Ok(None) };
        let field = if tail {
            PAIR_TAIL
        } else {
            PAIR_HEAD
        };
        Ok(Some(word(memory, header.wrapping_add(PAIR.field_offset(field)))?))
    }

    /// Returns the header of the vector `bits`, mutable or not, or `None` if it is no vector.
    fn vector(&self, memory: &[u8], bits: u64) -> Result<Option<(u32, ObjectLayout)>, Fault> {
        if let Some(header) = self.checked(memory, bits, VECTOR)? {
            return Ok(Some((header, VECTOR)));
        }
        let Some(header) = self.checked(memory, bits, IMMUTABLE_VECTOR)? else { return Ok(None) };
        Ok(Some((header, IMMUTABLE_VECTOR)))
    }

    /// Returns the length of the vector `bits`, or `None` if it is no vector.
    pub(crate) fn vector_len(&self, memory: &[u8], bits: u64) -> Result<Option<usize>, Fault> {
        let Some((header, _)) = self.vector(memory, bits)? else { return Ok(None) };
        Ok(Some(Self::items(memory, header)? as usize))
    }

    /// Returns item `index` of the vector `bits`, or `None` if it is no vector. An index past the end fails with
    /// [`Fault::OutOfRange`], as `gc_vector_ref` does.
    pub(crate) fn vector_ref(&self, memory: &[u8], bits: u64, index: usize) -> Result<Option<u64>, Fault> {
        let Some((header, layout)) = self.vector(memory, bits)? else { return Ok(None) };
        if index >= Self::items(memory, header)? as usize {
            return Err(Fault::OutOfRange);
        }
        Ok(Some(word(memory, Self::item_address(header, layout, index as u64)?)?))
    }

    /// Returns the flat string `bits`, or `None` if it is no flat string.
    pub(crate) fn flat<'m>(&self, memory: &'m [u8], bits: u64) -> Result<Option<Flat<'m>>, Fault> {
        let Some(header) = self.checked(memory, bits, FLAT_STRING)? else { return Ok(None) };
        let items = Self::items(memory, header)? as usize;
        let counts = word(memory, header.wrapping_add(FLAT_STRING.field_offset(FLAT_STRING_CHARS)))?;
        let len = (items * 8).saturating_sub((counts >> FLAT_UNUSED_SHIFT & 7) as usize);
        let start = header.wrapping_add(FLAT_STRING.items_offset()) as usize;
        let bytes = memory.get(start..start.saturating_add(len)).ok_or(Fault::Malformed)?;
        let chars_mask = (1_u64 << FLAT_CHARS_BITS) - 1;
        Ok(Some(Flat { chars: (counts & chars_mask) as usize, bytes }))
    }

    /// Returns the character count and the byte length of the string `bits` if it is a view of text outside the arena whose
    /// characters are counted, as `gc_string_len` and `gc_string_byte_len` give them. Otherwise `None`.
    pub(crate) fn extern_counts(&self, memory: &[u8], bits: u64) -> Result<Option<(usize, usize)>, Fault> {
        let Some(header) = self.checked(memory, bits, EXTERN_STRING)? else { return Ok(None) };
        let counted = Self::field(memory, header, EXTERN_STRING, EXTERN_STRING_HASH)? & ((1 << EXTERN_COUNTED_BITS) - 1);
        if counted == 0 {
            return Ok(None);
        }
        let range = Self::field(memory, header, EXTERN_STRING, EXTERN_STRING_RANGE)?;
        Ok(Some((counted as usize - 1, (range & 0xFFFF_FFFF) as usize)))
    }

    /// Returns where the text of the string `bits` is, as `gc_string_host_text` answers: the host's text that it is a view of.
    pub(crate) fn text_place(&self, memory: &[u8], bits: u64) -> Result<TextPlace, Fault> {
        if self.heap_base.is_none() {
            return Ok(TextPlace::Unknown);
        }
        let Some(header) = self.checked(memory, bits, EXTERN_STRING)? else { return Ok(TextPlace::Runtime) };
        let handle = Self::field(memory, header, EXTERN_STRING, EXTERN_STRING_HOST)?;
        if handle == 0 {
            return Ok(TextPlace::Runtime);
        }
        let range = Self::field(memory, header, EXTERN_STRING, EXTERN_STRING_RANGE)?;
        Ok(TextPlace::Host { handle, start: (range >> 32) as u32, len: range as u32 })
    }

    /// Returns whether `bits` are of a shape, as `gc_is_shape` answers.
    pub(crate) fn is_shape(&self, memory: &[u8], bits: u64) -> Result<bool, Fault> {
        Ok(self.checked(memory, bits, SHAPE)?.is_some())
    }

    /// Returns the `f64` of the boxed flonum `bits`, or `None` if it is none.
    pub(crate) fn boxed_flonum(&self, memory: &[u8], bits: u64) -> Result<Option<f64>, Fault> {
        let Some(header) = self.checked(memory, bits, BOXED_FLONUM)? else { return Ok(None) };
        Ok(Some(f64::from_bits(Self::field(memory, header, BOXED_FLONUM, 0)?)))
    }

    /// Reads the value of `key` in the table `table` through the cell at `cell`, as the inline table read of compiled code
    /// does (`FastPaths::table_ref_hinted` in `ragwort-wasm-inline`). `epoch` is the word at `gc_hint_epoch_addr()`.
    pub(crate) fn table_hinted(&self, memory: &[u8], table: u64, key: u64, cell: u32, epoch: u64) -> Result<Hinted, Fault> {
        if word(memory, cell.wrapping_add(HINT_CELL_KEY))? != key {
            return Ok(Hinted::Miss);
        }
        let cell_shape = word(memory, cell.wrapping_add(HINT_CELL_SHAPE))?;
        let position = half(memory, cell.wrapping_add(HINT_CELL_POSITION))?;
        // A host table answers for itself, so its cache is read only for values that it holds.
        let mut hosted = false;
        let holder;
        let compact;
        if let Some(header) = self.checked(memory, table, EXTERN_TABLE)? {
            hosted = true;
            let fields = Self::field(memory, header, EXTERN_TABLE, EXTERN_TABLE_FIELDS)?;
            if fields != 0 {
                holder = self.member(memory, fields, TABLE_RECORD)?;
                compact = true;
            } else {
                let memo = Self::field(memory, header, EXTERN_TABLE, EXTERN_TABLE_MEMO)?;
                if memo == 0 {
                    return Ok(Hinted::Miss);
                }
                holder = self.member(memory, memo, TABLE)?;
                compact = false;
            }
        } else if let Some(header) = self.checked(memory, table, TABLE_RECORD)? {
            holder = header;
            compact = true;
        } else if let Some(header) = self.checked(memory, table, TABLE)? {
            holder = header;
            compact = false;
        } else {
            return Ok(Hinted::Miss);
        }
        if compact {
            let shape = Self::field(memory, holder, TABLE_RECORD, TABLE_RECORD_SHAPE)?;
            if shape == 0 || shape | epoch != cell_shape {
                return Ok(Hinted::Miss);
            }
            return Self::item_at(memory, holder, TABLE_RECORD, position, hosted);
        }
        let shape = Self::field(memory, holder, TABLE, TABLE_SHAPE)?;
        if shape | epoch != cell_shape {
            return Ok(Hinted::Miss);
        }
        let pairs = Self::field(memory, holder, TABLE, TABLE_PAIRS)?;
        if pairs == 0 {
            return Ok(Hinted::Miss);
        }
        let entries = self.member(memory, pairs, TABLE_ENTRIES)?;
        // The low half of the cell's shape word is the shape's word index, or 0 for a table without a shape.
        if cell_shape as u32 != 0 {
            return Self::item_at(memory, entries, TABLE_ENTRIES, position, hosted);
        }
        // A table without a shape holds `(key, value)` pairs: the pair's key must be `key`.
        if u64::from(position) * 2 + 1 >= u64::from(Self::items(memory, entries)?) {
            return Ok(Hinted::Miss);
        }
        let entry = Self::item_address(entries, TABLE_ENTRIES, u64::from(position) * 2)?;
        if word(memory, entry)? != key {
            return Ok(Hinted::Miss);
        }
        let value = word(memory, entry.wrapping_add(8))?;
        if value == BROKEN {
            return Ok(Hinted::Miss);
        }
        Ok(Hinted::Found(value))
    }

    /// Returns the value at item `position` of the object at `holder`, one value per key of a shape. A position past the items
    /// is an absent key if the cell says so and the table is no host table.
    fn item_at(memory: &[u8], holder: u32, layout: ObjectLayout, position: u32, hosted: bool) -> Result<Hinted, Fault> {
        if position >= Self::items(memory, holder)? {
            if position == HINT_ABSENT && !hosted {
                return Ok(Hinted::Absent);
            }
            return Ok(Hinted::Miss);
        }
        let value = word(memory, Self::item_address(holder, layout, u64::from(position))?)?;
        if value == BROKEN {
            return Ok(Hinted::Miss);
        }
        Ok(Hinted::Found(value))
    }

    /// Returns the address of item `item` of the object at `header`, of layout `layout`.
    fn item_address(header: u32, layout: ObjectLayout, item: u64) -> Result<u32, Fault> {
        let offset = u64::from(layout.items_offset()) + item * 8;
        let address = u64::from(header) + offset;
        u32::try_from(address).map_err(|_| Fault::Malformed)
    }
}

/// Returns the bytes of the inline string `bits`, or `None` if it is none. They are in the value itself: the length in bits
/// 4 to 7, the bytes from bit 8.
pub(crate) fn inline_string(bits: u64) -> Option<Inline> {
    if bits & TAG_MASK != INLINE_STRING_TAG {
        return None;
    }
    Some(Inline::new(bits >> INLINE_BYTES_SHIFT, (bits >> INLINE_LEN_SHIFT & 0xF) as usize))
}

/// Reads the little-endian word at `address`.
pub(crate) fn word(memory: &[u8], address: u32) -> Result<u64, Fault> {
    let start = address as usize;
    let bytes = memory.get(start..start.saturating_add(8)).ok_or(Fault::Malformed)?;
    let mut word = [0; 8];
    word.copy_from_slice(bytes);
    Ok(u64::from_le_bytes(word))
}

/// Writes `value` as the little-endian word at `address`.
pub(crate) fn set_word(memory: &mut [u8], address: u32, value: u64) -> Result<(), Fault> {
    let start = address as usize;
    let bytes = memory.get_mut(start..start.saturating_add(8)).ok_or(Fault::Malformed)?;
    bytes.copy_from_slice(&value.to_le_bytes());
    Ok(())
}

/// Reads the little-endian `u32` at `address`.
fn half(memory: &[u8], address: u32) -> Result<u32, Fault> {
    let start = address as usize;
    let bytes = memory.get(start..start.saturating_add(4)).ok_or(Fault::Malformed)?;
    let mut half = [0; 4];
    half.copy_from_slice(bytes);
    Ok(u32::from_le_bytes(half))
}

/// Writes `value` as the little-endian `u32` at `address`.
fn set_half(memory: &mut [u8], address: u32, value: u32) -> Result<(), Fault> {
    let start = address as usize;
    let bytes = memory.get_mut(start..start.saturating_add(4)).ok_or(Fault::Malformed)?;
    bytes.copy_from_slice(&value.to_le_bytes());
    Ok(())
}

/// The running segment, as the stack window at `gc_stack_window()` shows it. Addresses are byte addresses.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Stack {
    pub(crate) base: u32,
    pub(crate) end: u32,
    pub(crate) sp: u32,
}

impl Stack {
    /// Reads the stack window at `window`.
    pub(crate) fn read(memory: &[u8], window: u32) -> Result<Self, Fault> {
        let base = half(memory, window.wrapping_add(WINDOW_BASE))?;
        let end = half(memory, window.wrapping_add(WINDOW_END))?;
        let sp = half(memory, window.wrapping_add(WINDOW_SP))?;
        if base > sp || sp > end || (sp - base) % 8 != 0 {
            return Err(Fault::Malformed);
        }
        Ok(Self { base, end, sp })
    }

    /// Returns the slots in use below `sp`.
    pub(crate) fn used(self) -> u32 {
        (self.sp - self.base) / 8
    }

    /// Returns the slots that fit in the segment.
    pub(crate) fn capacity(self) -> u32 {
        (self.end - self.base) / 8
    }

    /// Returns the address of slot `slot`.
    pub(crate) fn slot(self, slot: u32) -> u32 {
        self.base.wrapping_add(slot.wrapping_mul(8))
    }

    /// Writes `sp` as the address of slot `slot` into the window at `window`.
    pub(crate) fn set_top(self, memory: &mut [u8], window: u32, slot: u32) -> Result<(), Fault> {
        set_half(memory, window.wrapping_add(WINDOW_SP), self.slot(slot))
    }
}

/// The host's root slots, as the root window at `gc_root_window()` shows them. The table moves only when it grows.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RootTable {
    pub(crate) base: u32,
    pub(crate) len: u32,
}

impl RootTable {
    /// Reads the root window at `window`.
    pub(crate) fn read(memory: &[u8], window: u32) -> Result<Self, Fault> {
        let base = half(memory, window.wrapping_add(ROOTS_BASE))?;
        let len = half(memory, window.wrapping_add(ROOTS_LEN))?;
        Ok(Self { base, len })
    }

    /// Returns the address of slot `slot`, or fails with [`Fault::Malformed`] past the end.
    pub(crate) fn slot(self, slot: u32) -> Result<u32, Fault> {
        if slot >= self.len {
            return Err(Fault::Malformed);
        }
        Ok(self.base.wrapping_add(slot.wrapping_mul(8)))
    }
}

/// Returns whether `bits` are of an object, which a collection may free. Every other value is in its bits.
pub(crate) fn is_object(bits: u64) -> bool {
    bits & TAG_MASK == OBJECT_TAG
}

/// The values that the host holds inside a step, so that a collection inside it keeps them. See
/// `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.4.
///
/// There is always a current stack: the running coroutine's segment, or the main stack when no coroutine runs. The host
/// keeps its values on it, above `sp`, as Luau keeps the values of a C function on the current thread's stack. They wait in
/// [`Held::pending`] until the host calls an export, the only thing that can collect while the host runs, so a host call
/// that makes no export call writes nothing.
///
/// A run that the host starts goes on above the values held before it. If it pauses, its frames stay on the stack, and the
/// values held before it stay below them until it ends.
#[derive(Clone, Debug, Default)]
pub(crate) struct Held {
    /// The objects that the host holds and has not written yet.
    pub(crate) pending: Vec<u64>,
    /// The slots that the host wrote and still holds above the frames of every run: the top ones below `sp`.
    pub(crate) pushed: u32,
    /// For each run that the host started and that has not ended, the slots that the host held below it.
    pub(crate) under_runs: Vec<u32>,
    /// The slots that the host released but that are still below `sp`, because releasing writes nothing. The next write of
    /// held values or [`Held::take_owed`] lowers `sp` past them.
    pub(crate) owed: u32,
}

impl Held {
    /// Returns the place that [`Held::release`] goes back to: the values held, written or pending.
    pub(crate) fn mark(&self) -> usize {
        self.pushed as usize + self.pending.len()
    }

    /// Holds `bits` until the values are released below it. A value that is not an object needs no slot.
    pub(crate) fn hold(&mut self, bits: u64) {
        if is_object(bits) {
            self.pending.push(bits);
        }
    }

    /// Holds the objects of `values`, as [`Held::hold`] does.
    pub(crate) fn hold_all(&mut self, values: &[u64]) {
        for bits in values {
            self.hold(*bits);
        }
    }

    /// Writes the pending values at `sp` of `stack`, which must have room for all of them, and raises `sp` in the window at
    /// `window` past them.
    pub(crate) fn write_pending(&mut self, memory: &mut [u8], window: u32, stack: Stack) -> Result<(), Fault> {
        // The slots released since the last write are reused, which lowers `sp` past them at no extra cost.
        let mut slot = stack.used().checked_sub(self.owed).ok_or(Fault::Malformed)?;
        for bits in &self.pending {
            set_word(memory, stack.slot(slot), *bits)?;
            slot += 1;
        }
        stack.set_top(memory, window, slot)?;
        let written = u32::try_from(self.pending.len()).map_err(|_| Fault::Malformed)?;
        self.pushed = self.pushed.checked_add(written).ok_or(Fault::Malformed)?;
        self.pending.clear();
        self.owed = 0;
        Ok(())
    }

    /// Drops the values held since [`Held::mark`] gave `mark`. It writes nothing: the slots it frees stay below `sp` as
    /// [`Held::owed`] until the next write of held values reuses them or [`Held::take_owed`] lowers `sp`. Until then a
    /// collection keeps their values, which costs memory but no correctness.
    pub(crate) fn release(&mut self, mark: usize) {
        let pushed = self.pushed as usize;
        if mark >= pushed {
            self.pending.truncate(mark - pushed);
            return;
        }
        self.pending.clear();
        self.owed += self.pushed - mark as u32;
        self.pushed = mark as u32;
    }

    /// Returns the slots that [`Held::release`] freed below `sp`, which the caller pops now, and forgets them.
    pub(crate) fn take_owed(&mut self) -> u32 {
        std::mem::take(&mut self.owed)
    }

    /// Notes that a run starts above the values held now, which are written.
    pub(crate) fn run_starts(&mut self) {
        self.under_runs.push(self.pushed);
        self.pushed = 0;
    }

    /// Notes that the last run started has ended: its frames are gone, so the values held below it are on top again.
    pub(crate) fn run_ends(&mut self) {
        let below = self.under_runs.pop().unwrap_or(0);
        self.pushed = self.pushed.saturating_add(below);
    }

    /// Drops the values that are not below a paused run, and returns how many slots below `sp` the caller pops.
    pub(crate) fn drop_all(&mut self) -> u32 {
        self.pending.clear();
        std::mem::take(&mut self.pushed) + std::mem::take(&mut self.owed)
    }
}
