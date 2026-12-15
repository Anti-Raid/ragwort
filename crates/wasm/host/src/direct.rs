//! Reads of the runtime's memory that need no export: the stack window, the root window, and the objects whose layout the
//! constants of [`ragwort_wasm_layout`] give. The runtime is built from the same constants, which the stamp checks at load.
//!
//! Inside a step nothing moves, so an object's address stays valid until the next export call that may collect. Every
//! read is bounds-checked: a broken runtime gives [`Fault::Malformed`], never a panic.

use ragwort_common_core::Fault;
use ragwort_common_types::string::Inline;
use ragwort_wasm_layout::{
    BOXED_FLONUM, BROKEN, EXTERN_COUNTED_BITS, EXTERN_STRING, EXTERN_STRING_HASH, EXTERN_STRING_HOST, EXTERN_STRING_RANGE,
    EXTERN_TABLE, EXTERN_TABLE_FIELDS, EXTERN_TABLE_MEMO, FALSE, FLAT_CHARS_BITS, FLAT_STRING, FLAT_STRING_CHARS,
    FLAT_UNUSED_SHIFT, HINT_ABSENT, HINT_CELL_KEY, HINT_CELL_POSITION, HINT_CELL_SHAPE, IMMUTABLE_VECTOR, INDEX_MASK,
    INDEX_SHIFT, INLINE_BYTES_SHIFT, INLINE_LEN_SHIFT, INLINE_STRING_TAG, LENGTH_SHIFT, OBJECT_TAG, ObjectLayout, PAIR, PAIR_HEAD, PAIR_TAIL, ROOTS_BASE, ROOTS_LEN,
    ROPE, ROPE_LEFT, ROPE_RIGHT, SCOPE_BASE, SCOPE_LEN, SCOPE_TOP, SHAPE, TABLE, TABLE_ENTRIES, TABLE_PAIRS, TABLE_RECORD,
    TABLE_RECORD_SHAPE, TABLE_SHAPE, TAG_MASK, TYPE_MASK, TYPE_SHIFT, VECTOR, WINDOW_BASE, WINDOW_END, WINDOW_SP,
};

/// The most forwarding ropes that a read of a host's text follows before it asks the runtime. The runtime forwards a rope
/// once, to a flat copy or an interned string, so real chains are short.
const FORWARDS: usize = 8;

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

/// What a read of a table through a cell of the inline table read found. See `ABI.md`, section 4.12.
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
    /// The read gave up: the runtime answers.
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

    /// Returns where the text of the string `bits` is, as `gc_string_host_text` answers: the host's text that it is a view
    /// of, through ropes that forward to it.
    pub(crate) fn text_place(&self, memory: &[u8], bits: u64) -> Result<TextPlace, Fault> {
        let mut string = bits;
        for _ in 0..FORWARDS {
            if let Some(header) = self.checked(memory, string, EXTERN_STRING)? {
                let handle = Self::field(memory, header, EXTERN_STRING, EXTERN_STRING_HOST)?;
                if handle == 0 {
                    return Ok(TextPlace::Runtime);
                }
                let range = Self::field(memory, header, EXTERN_STRING, EXTERN_STRING_RANGE)?;
                return Ok(TextPlace::Host { handle, start: (range >> 32) as u32, len: range as u32 });
            }
            let Some(header) = self.checked(memory, string, ROPE)? else { return Ok(TextPlace::Runtime) };
            if Self::field(memory, header, ROPE, ROPE_RIGHT)? != FALSE {
                return Ok(TextPlace::Runtime);
            }
            string = Self::field(memory, header, ROPE, ROPE_LEFT)?;
        }
        Ok(TextPlace::Unknown)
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

/// The host's side of the scope at `gc_scope_window()`, where it keeps the values that it holds inside a step. See `ABI.md`,
/// section 4.13. The host writes the slots and `top` in place, and grows the slots with `gc_grow_scope`.
///
/// Values wait in [`Scope::pending`] until the host calls an export, the only thing that can collect while the host runs.
/// So a host call that makes no export call writes no slot.
#[derive(Clone, Debug, Default)]
pub(crate) struct Scope {
    /// The address of the scope window, or 0 until the first growth reads it. It never moves.
    pub(crate) window: u32,
    /// The address of slot 0, as the window showed it after the last growth.
    pub(crate) base: u32,
    /// The number of slots, as the window showed it after the last growth.
    pub(crate) len: u32,
    /// The slots in use. The `top` in memory may be higher: [`Scope::release`] leaves it to the next push, so the values
    /// above this `top` stay kept until then.
    pub(crate) top: u32,
    /// The objects that the host holds above `top` and has not written yet. The vector is reused, so holding values allocates
    /// only when it outgrows every earlier step.
    pub(crate) pending: Vec<u64>,
}

impl Scope {
    /// Reads where the slots are and how many there are, after they grew.
    pub(crate) fn read_slots(&mut self, memory: &[u8]) -> Result<(), Fault> {
        self.base = half(memory, self.window.wrapping_add(SCOPE_BASE))?;
        self.len = half(memory, self.window.wrapping_add(SCOPE_LEN))?;
        Ok(())
    }

    /// Returns whether `count` more values fit in the slots.
    pub(crate) fn fits(&self, count: usize) -> bool {
        count <= self.len.saturating_sub(self.top) as usize
    }

    /// Returns the place that [`Scope::release`] goes back to: the slots in use and the values pending.
    pub(crate) fn mark(&self) -> usize {
        self.top as usize + self.pending.len()
    }

    /// Holds `bits` until the scope is released below it. A value that is not an object needs no slot.
    pub(crate) fn hold(&mut self, bits: u64) {
        if is_object(bits) {
            self.pending.push(bits);
        }
    }

    /// Holds the objects of `values`, as [`Scope::hold`] does.
    pub(crate) fn hold_all(&mut self, values: &[u64]) {
        for bits in values {
            self.hold(*bits);
        }
    }

    /// Writes the pending values to the slots from `top`, which must have room for all of them, and writes the new `top`.
    pub(crate) fn write_pending(&mut self, memory: &mut [u8]) -> Result<(), Fault> {
        let mut top = self.top;
        for bits in &self.pending {
            set_word(memory, self.base.wrapping_add(top.wrapping_mul(8)), *bits)?;
            top += 1;
        }
        self.set_top(memory, top)?;
        self.pending.clear();
        Ok(())
    }

    /// Writes `top`, which drops the values of the slots from it up.
    fn set_top(&mut self, memory: &mut [u8], top: u32) -> Result<(), Fault> {
        set_half(memory, self.window.wrapping_add(SCOPE_TOP), top)?;
        self.top = top;
        Ok(())
    }

    /// Drops the values that the scope gained since [`Scope::mark`] gave `mark`. It writes nothing: the next push writes the lower
    /// `top`, and until then a collection keeps the values, which costs memory but no correctness. So a host call that
    /// keeps values pays for one memory access, not two.
    pub(crate) fn release(&mut self, mark: usize) {
        let top = self.top as usize;
        if mark >= top {
            self.pending.truncate(mark - top);
        } else {
            self.pending.clear();
            self.top = mark as u32;
        }
    }

    /// Empties the scope, as the runtime does when a step begins.
    pub(crate) fn clear(&mut self) {
        self.top = 0;
        self.pending.clear();
    }
}
