//! Reads of the runtime's memory that need no export: the stack window, the root window, and the objects whose layout the
//! runtime's descriptor gives. A layout that the descriptor lacks leaves its reads to the exports.
//!
//! Inside a step nothing moves, so an object's address stays valid until the next export call that may collect. Every
//! read is bounds-checked: a broken runtime gives [`Fault::Malformed`], never a panic.

use ragwort_common_core::Fault;
use ragwort_common_core::layout::{Descriptor, INDEX_SHIFT, INLINE_STRING_TAG, Key, ObjectEntry, ObjectLayout, TAG_MASK, TYPE_MASK, TYPE_SHIFT};
use ragwort_common_types::string::Inline;

/// Byte offsets in the stack window. See `ABI.md`, section 4.4.
const WINDOW_BASE: u32 = 0;
const WINDOW_END: u32 = 4;
const WINDOW_SP: u32 = 8;
/// Byte offsets in the root window. See `ABI.md`, section 4.11.
const ROOTS_BASE: u32 = 0;
const ROOTS_LEN: u32 = 4;

/// The object layouts that the host reads in place.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Layouts {
    objects: Option<Objects>,
    pair: Option<ObjectEntry>,
    /// The mutable and the immutable vector, which have the same fields.
    vectors: Option<(ObjectLayout, ObjectLayout)>,
    flat: Option<FlatString>,
}

/// How a reference finds its header, and the header its item count.
#[derive(Clone, Copy, Debug)]
struct Objects {
    heap_base: u32,
    index_mask: u32,
    length_shift: u32,
}

/// The layout of a flat string.
#[derive(Clone, Copy, Debug)]
struct FlatString {
    entry: ObjectEntry,
    chars_mask: u64,
    unused_shift: u32,
}

/// A flat string as it is in memory.
pub(crate) struct Flat<'m> {
    pub(crate) chars: usize,
    pub(crate) bytes: &'m [u8],
}

impl Layouts {
    /// Reads the layouts from the runtime's descriptor. `heap_base` is the runtime's `gc_heap_base()`.
    pub(crate) fn of(descriptor: &Descriptor, heap_base: u32) -> Self {
        let objects = Self::objects(descriptor, heap_base);
        let pair = descriptor.get(Key::Pair).map(ObjectEntry::unpack);
        let vectors = match (descriptor.get(Key::Vector), descriptor.get(Key::ImmutableVector)) {
            (Some(mutable), Some(immutable)) => Some((ObjectEntry::unpack(mutable).layout, ObjectEntry::unpack(immutable).layout)),
            _ => None,
        };
        let flat = match (descriptor.get(Key::FlatString), descriptor.get(Key::FlatStringCounts)) {
            (Some(entry), Some(counts)) if counts & 0xFF < 64 && counts >> 8 < 61 => Some(FlatString {
                entry: ObjectEntry::unpack(entry),
                chars_mask: (1 << (counts & 0xFF)) - 1,
                unused_shift: (counts >> 8) as u32,
            }),
            _ => None,
        };
        Self { objects, pair, vectors, flat }
    }

    fn objects(descriptor: &Descriptor, heap_base: u32) -> Option<Objects> {
        if descriptor.get(Key::Objects)? != 1 {
            return None;
        }
        let index_mask = u32::try_from(descriptor.get(Key::IndexMask)?).ok().filter(|mask| *mask <= u32::MAX >> 3)?;
        let length_shift = u32::try_from(descriptor.get(Key::LengthShift)?).ok().filter(|shift| (32..64).contains(shift))?;
        Some(Objects { heap_base, index_mask, length_shift })
    }

    /// Returns the address of the header of the object `bits` refers to, if it refers to one of layout `layout`.
    fn header(&self, bits: u64, layout: ObjectLayout) -> Option<u32> {
        let objects = self.objects?;
        if bits & (TAG_MASK | TYPE_MASK << TYPE_SHIFT) != layout.reference_bits() {
            return None;
        }
        let index = (bits >> INDEX_SHIFT) as u32 & objects.index_mask;
        Some(objects.heap_base.wrapping_add(index << 3))
    }

    /// Returns the item count in the header at `header`.
    fn items(&self, memory: &[u8], header: u32) -> Result<u32, Fault> {
        let length_shift = self.objects.map_or(63, |objects| objects.length_shift);
        Ok((word(memory, header)? >> length_shift) as u32)
    }

    /// Returns the head (`tail` false) or the tail of the pair `bits`, or `None` if `bits` is no pair whose layout is known.
    pub(crate) fn pair_field(&self, memory: &[u8], bits: u64, tail: bool) -> Result<Option<u64>, Fault> {
        let Some(pair) = self.pair else { return Ok(None) };
        let Some(header) = self.header(bits, pair.layout) else { return Ok(None) };
        let field = if tail {
            pair.second
        } else {
            pair.first
        };
        Ok(Some(word(memory, header.wrapping_add(pair.layout.field_offset(field)))?))
    }

    /// Returns the header of the vector `bits`, mutable or not, or `None` if it is no vector whose layout is known.
    fn vector(&self, bits: u64) -> Option<(u32, ObjectLayout)> {
        let (mutable, immutable) = self.vectors?;
        if let Some(header) = self.header(bits, mutable) {
            return Some((header, mutable));
        }
        Some((self.header(bits, immutable)?, immutable))
    }

    /// Returns the length of the vector `bits`, or `None` if it is no vector whose layout is known.
    pub(crate) fn vector_len(&self, memory: &[u8], bits: u64) -> Result<Option<usize>, Fault> {
        let Some((header, _)) = self.vector(bits) else { return Ok(None) };
        Ok(Some(self.items(memory, header)? as usize))
    }

    /// Returns item `index` of the vector `bits`, or `None` if it is no vector whose layout is known. An index past the end
    /// fails with [`Fault::OutOfRange`], as `gc_vector_ref` does.
    pub(crate) fn vector_ref(&self, memory: &[u8], bits: u64, index: usize) -> Result<Option<u64>, Fault> {
        let Some((header, layout)) = self.vector(bits) else { return Ok(None) };
        if index >= self.items(memory, header)? as usize {
            return Err(Fault::OutOfRange);
        }
        let offset = layout.items_offset().wrapping_add((index as u32).wrapping_mul(8));
        Ok(Some(word(memory, header.wrapping_add(offset))?))
    }

    /// Returns the flat string `bits`, or `None` if it is no flat string whose layout is known.
    pub(crate) fn flat<'m>(&self, memory: &'m [u8], bits: u64) -> Result<Option<Flat<'m>>, Fault> {
        let Some(flat) = self.flat else { return Ok(None) };
        let Some(header) = self.header(bits, flat.entry.layout) else { return Ok(None) };
        let items = self.items(memory, header)? as usize;
        let counts = word(memory, header.wrapping_add(flat.entry.layout.field_offset(flat.entry.first)))?;
        let len = (items * 8).saturating_sub((counts >> flat.unused_shift & 7) as usize);
        let start = header.wrapping_add(flat.entry.layout.items_offset()) as usize;
        let bytes = memory.get(start..start.saturating_add(len)).ok_or(Fault::Malformed)?;
        Ok(Some(Flat { chars: (counts & flat.chars_mask) as usize, bytes }))
    }
}

/// Returns the bytes of the inline string `bits`, or `None` if it is none. They are in the value itself: the length in bits
/// 4 to 7, the bytes from bit 8.
pub(crate) fn inline_string(bits: u64) -> Option<Inline> {
    if bits & TAG_MASK != INLINE_STRING_TAG {
        return None;
    }
    Some(Inline::new(bits >> 8, (bits >> 4 & 0xF) as usize))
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
