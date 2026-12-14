//! Layout facts for compiled code that reads arena memory directly, and the [`Descriptor`] that publishes them. The
//! value encoding and the base types come from [`ragwort_common_types::layout`]; this module adds the VM's own objects.
//!
//! The runtime publishes its descriptor, and a compiler builds fast paths from it instead of from these constants. So a
//! compiler from another version still produces correct code: a fast path whose facts are missing or unknown becomes a
//! runtime call. A compiled module embeds the descriptor's [`stamp`](Descriptor::stamp), so a runtime with other facts is noticed when the
//! module is loaded.

pub use ragwort_common_types::layout::*;

use ragwort_common_types::gc::Value;

use crate::kind::Kind;
use crate::objects;

/// A mutable cell that holds one value.
pub const BOX: ObjectLayout = ObjectLayout::of::<objects::Box>();
pub const BOX_VALUE: usize = objects::Box::VALUE.index();
/// A struct instance: its type in field 0, then its field values as items.
pub const STRUCT: ObjectLayout = ObjectLayout::of::<objects::Struct>();
/// The field of a struct instance that holds the word index of its type.
pub const STRUCT_KIND: usize = objects::Struct::KIND.index();
pub const STRUCT_TYPE: ObjectLayout = ObjectLayout::of::<objects::StructType>();

/// Every constant id from this one up, below the character bit, has this one's kind.
pub const KIND_CONSTANTS: u32 = 32;

/// Values whose kind depends only on their tag.
/// Their numbers appear in the descriptor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    Fixnum = 0,
    Flonum = 1,
    Char = 2,
    InlineString = 3,
    Cursor = 4,
}

impl Class {
    pub const ALL: [Class; 5] = [Class::Fixnum, Class::Flonum, Class::Char, Class::InlineString, Class::Cursor];

    /// Returns the kind of every value of the class.
    pub fn kind(self) -> Kind {
        let example = match self {
            Class::Fixnum => 0,
            Class::Flonum => FLONUM_MASK,
            Class::Char => CHAR_BIT | CONSTANT_TAG,
            Class::InlineString => INLINE_STRING_TAG,
            Class::Cursor => CURSOR_TAG,
        };
        // No class holds objects, so no back end's object kinds are needed.
        Kind::of_in(Value::from_bits(example), &[])
    }
}

/// Returns the kind of an object of type `number` in a back end whose object kinds are `objects`. See [`Kind::of_in`].
pub fn kind_of_type_in(number: u16, objects: &[Kind]) -> Kind {
    Kind::of_in(Value::from_bits(1 << INDEX_SHIFT | u64::from(number) << TYPE_SHIFT | OBJECT_TAG), objects)
}

/// Returns the first type number whose kind is that of every number above it, in a back end whose object kinds are `objects`.
pub fn kind_types_in(objects: &[Kind]) -> u16 {
    let count = u16::try_from(objects.len()).unwrap_or(u16::MAX);
    objects::Common::BASE.saturating_add(count)
}

/// Returns the kind of the constant with id `id`, which must not have the character bit.
pub fn kind_of_constant(id: u32) -> Kind {
    Kind::of_in(Value::from_bits(u64::from(id) << CONSTANT_SHIFT | CONSTANT_TAG), &[])
}

#[cfg(test)]
#[path = "tests/layout.rs"]
mod tests;

/// Name of the custom section that carries the descriptor in the runtime's module.
pub const SECTION: &str = "ragwort.layout";
const MAGIC: [u8; 4] = *b"rgly";
/// Version of the byte format. New facts get new keys, so it changes only if the format itself does.
const FORMAT: u32 = 1;
/// Bytes per entry: a `u32` key and a `u64` value.
const ENTRY: usize = 12;

/// A fact in the descriptor. A key's meaning never changes and a retired number is never reused: a new meaning gets a
/// new key. A reader ignores keys it does not know.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum Key {
    // The value encoding and the kind numbers. Compiled code depends on all of them, so a compiler refuses a runtime
    // whose values differ from its own.
    TagMask = 1,
    ObjectTag = 2,
    TypeShift = 3,
    TypeMask = 4,
    IndexShift = 5,
    FixnumMask = 6,
    FlonumMask = 7,
    InlineStringTag = 8,
    CursorTag = 9,
    ConstantTag = 10,
    ConstantShift = 11,
    CharBit = 12,
    False = 13,
    FalseIds = 14,
    /// FNV-1a hash of the kind names in the order of their numbers, each followed by a zero byte.
    KindNames = 15,

    /// 1: a header holds its type number in its low 16 bits and its item count from bit `LengthShift`. The fields
    /// follow the header and the items follow the fields. A reference's index, masked with `IndexMask`, is the word
    /// of its header.
    Objects = 32,
    IndexMask = 33,
    LengthShift = 34,

    // Object layouts, packed by `ObjectEntry::pack`. Each key says what its first and second field numbers name.
    /// First: the head. Second: the tail.
    Pair = 64,
    Vector = 65,
    ImmutableVector = 66,
    /// First: the value.
    Box = 67,
    /// First: the field that holds the word index of the instance's type.
    Struct = 68,
    StructType = 69,
    /// First: the field that packs the character count and the unused bytes of the last item. The bytes are the items.
    FlatString = 70,
    /// `chars_bits | unused_shift << 8`: the character count is the low `chars_bits` bits of the field, and the count of
    /// unused bytes in the last item is the 3 bits from `unused_shift`.
    FlatStringCounts = 71,

    /// Repeated, once per class: `class << 8 | kind`.
    KindOfClass = 96,
    /// Repeated, in increasing order: `first << 8 | kind` gives the kind of the type numbers from `first` up to the
    /// next entry's `first`, or up to `TypeMask` for the last entry.
    KindOfTypes = 97,
    /// Repeated like `KindOfTypes`, for constant ids up to the character bit.
    KindOfConstants = 98,

    /// 1: a store of an object into a marked object needs `gc_write_barrier`, unless no major collection marks and
    /// the slot's card is already dirty. The mark bits and the cards are in the page records.
    Barrier = 128,
    PageShift = 129,
    RecordWords = 130,
    MarksOffset = 131,
    CardsOffset = 132,
    CardShift = 133,

    /// The FNV-1a hash of the runtime's `ragwort_common_intrinsics::IntrinsicIndex`. Code that calls
    /// `gc_intrinsic` names operations by their numbers, so they must not move.
    Intrinsics = 160,
}

/// An object layout with up to two field numbers, as a descriptor entry holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ObjectEntry {
    pub layout: ObjectLayout,
    pub first: usize,
    pub second: usize,
}

impl ObjectEntry {
    /// Returns `number | fields << 16 | items << 32 | first << 40 | second << 48`.
    pub fn pack(self) -> u64 {
        u64::from(self.layout.number)
            | u64::from(self.layout.fields & 0xFFFF) << 16
            | u64::from(self.layout.items) << 32
            | (self.first as u64 & 0xFF) << 40
            | (self.second as u64 & 0xFF) << 48
    }

    pub fn unpack(value: u64) -> Self {
        let layout = ObjectLayout {
            number: (value & 0xFFFF) as u16,
            fields: (value >> 16 & 0xFFFF) as u32,
            items: value >> 32 & 1 == 1,
        };
        Self { layout, first: (value >> 40 & 0xFF) as usize, second: (value >> 48 & 0xFF) as usize }
    }
}

/// The facts that compiled code may rely on, as a list of keys and values.
///
/// In bytes it is the magic `rgly`, the format and the entry count as little-endian `u32`s, then each entry as a
/// little-endian `u32` key and `u64` value. A key may repeat where [`Key`] says so.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Descriptor {
    entries: Vec<(u32, u64)>,
}

impl Descriptor {
    /// Returns the facts of this build, with `objects` as the kinds of the object types from
    /// [`Common::BASE`](objects::Common::BASE) up. See [`Kind::of_in`].
    pub fn with_kinds(objects: &[Kind]) -> Self {
        let mut descriptor = Self::default();
        for (key, value) in [
            (Key::TagMask, TAG_MASK),
            (Key::ObjectTag, OBJECT_TAG),
            (Key::TypeShift, u64::from(TYPE_SHIFT)),
            (Key::TypeMask, TYPE_MASK),
            (Key::IndexShift, u64::from(INDEX_SHIFT)),
            (Key::FixnumMask, FIXNUM_MASK),
            (Key::FlonumMask, FLONUM_MASK),
            (Key::InlineStringTag, INLINE_STRING_TAG),
            (Key::CursorTag, CURSOR_TAG),
            (Key::ConstantTag, CONSTANT_TAG),
            (Key::ConstantShift, u64::from(CONSTANT_SHIFT)),
            (Key::CharBit, CHAR_BIT),
            (Key::False, FALSE),
            (Key::FalseIds, FALSE_IDS),
            (Key::KindNames, kind_names()),
            (Key::Objects, 1),
            (Key::IndexMask, INDEX_MASK),
            (Key::LengthShift, u64::from(LENGTH_SHIFT)),
            (Key::Pair, ObjectEntry { layout: PAIR, first: PAIR_HEAD, second: PAIR_TAIL }.pack()),
            (Key::Vector, ObjectEntry { layout: VECTOR, first: 0, second: 0 }.pack()),
            (Key::ImmutableVector, ObjectEntry { layout: IMMUTABLE_VECTOR, first: 0, second: 0 }.pack()),
            (Key::Box, ObjectEntry { layout: BOX, first: BOX_VALUE, second: 0 }.pack()),
            (Key::Struct, ObjectEntry { layout: STRUCT, first: STRUCT_KIND, second: 0 }.pack()),
            (Key::StructType, ObjectEntry { layout: STRUCT_TYPE, first: 0, second: 0 }.pack()),
            (Key::Barrier, 1),
            (Key::PageShift, u64::from(PAGE.trailing_zeros())),
            (Key::RecordWords, RECORD_WORDS),
            (Key::MarksOffset, MARKS_OFFSET),
            (Key::CardsOffset, CARDS_OFFSET),
            (Key::CardShift, u64::from(CARD.trailing_zeros())),
        ] {
            descriptor.push(key as u32, value);
        }
        for class in Class::ALL {
            descriptor.push(Key::KindOfClass as u32, (class as u64) << 8 | u64::from(class.kind().number()));
        }
        // The last number scanned stands for every number above it, so a run starts wherever the kind changes.
        let mut previous = None;
        for number in 0..=kind_types_in(objects) {
            let kind = kind_of_type_in(number, objects);
            if previous != Some(kind) {
                descriptor.push(Key::KindOfTypes as u32, u64::from(number) << 8 | u64::from(kind.number()));
                previous = Some(kind);
            }
        }
        let mut previous = None;
        for id in 0..=KIND_CONSTANTS {
            let kind = kind_of_constant(id);
            if previous != Some(kind) {
                descriptor.push(Key::KindOfConstants as u32, u64::from(id) << 8 | u64::from(kind.number()));
                previous = Some(kind);
            }
        }
        descriptor
    }

    /// Adds an entry. `key` may be a number that [`Key`] does not have.
    pub fn push(&mut self, key: u32, value: u64) {
        self.entries.push((key, value));
    }

    /// Removes every entry with `key`.
    pub fn remove(&mut self, key: Key) {
        self.entries.retain(|entry| entry.0 != key as u32);
    }

    /// Returns the value of the first entry with `key`.
    pub fn get(&self, key: Key) -> Option<u64> {
        for &(entry, value) in &self.entries {
            if entry == key as u32 {
                return Some(value);
            }
        }
        None
    }

    /// Returns the values of every entry with `key`, in order.
    pub fn all(&self, key: Key) -> Vec<u64> {
        let mut values = Vec::new();
        for &(entry, value) in &self.entries {
            if entry == key as u32 {
                values.push(value);
            }
        }
        values
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(12 + ENTRY * self.entries.len());
        bytes.extend(MAGIC);
        bytes.extend(FORMAT.to_le_bytes());
        bytes.extend((self.entries.len() as u32).to_le_bytes());
        for &(key, value) in &self.entries {
            bytes.extend(key.to_le_bytes());
            bytes.extend(value.to_le_bytes());
        }
        bytes
    }

    /// Reads a descriptor from its bytes. Returns `None` for another magic or format, or for a wrong length.
    pub fn parse(bytes: &[u8]) -> Option<Self> {
        let (head, body) = bytes.split_at_checked(12)?;
        if head[..4] != MAGIC || read_u32(&head[4..8])? != FORMAT {
            return None;
        }
        let count = read_u32(&head[8..12])? as usize;
        if body.len() != count.checked_mul(ENTRY)? {
            return None;
        }
        let mut entries = Vec::with_capacity(count);
        for entry in body.as_chunks::<ENTRY>().0 {
            let value = u64::from_le_bytes(entry[4..12].try_into().ok()?);
            entries.push((read_u32(&entry[..4])?, value));
        }
        Some(Self { entries })
    }

    /// Returns the FNV-1a hash of the descriptor's bytes. A compiled module embeds the stamp of the descriptor it was
    /// built from and checks it against the runtime's.
    pub fn stamp(&self) -> u64 {
        Self::hash(&self.to_bytes())
    }

    /// Returns the FNV-1a hash of `bytes`.
    pub fn hash(bytes: &[u8]) -> u64 {
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        for &byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
        hash
    }

    /// Reads the descriptor from the [`SECTION`] custom section of a Wasm module. Returns `None` if the module is
    /// malformed, has no such section, or the section does not parse.
    pub fn from_module(module: &[u8]) -> Option<Self> {
        Self::parse(custom_section(module, SECTION)?)
    }

    /// Appends the descriptor to a Wasm module as its [`SECTION`] custom section.
    pub fn append_to(&self, module: &mut Vec<u8>) {
        append_custom_section(module, SECTION, &self.to_bytes());
    }
}

/// Returns the content of the first custom section named `name` of a Wasm module, or `None` if the module is malformed
/// or has none.
pub fn custom_section<'a>(module: &'a [u8], name: &str) -> Option<&'a [u8]> {
    let mut rest = module.strip_prefix(b"\0asm\x01\0\0\0")?;
    while let Some((&id, after)) = rest.split_first() {
        let (size, after) = read_leb(after)?;
        let (payload, after) = after.split_at_checked(size as usize)?;
        rest = after;
        if id != 0 {
            continue;
        }
        let (length, named) = read_leb(payload)?;
        let (found, content) = named.split_at_checked(length as usize)?;
        if found == name.as_bytes() {
            return Some(content);
        }
    }
    None
}

/// Appends `content` to a Wasm module as a custom section named `name`.
pub fn append_custom_section(module: &mut Vec<u8>, name: &str, content: &[u8]) {
    let mut section = Vec::new();
    write_leb(&mut section, name.len() as u32);
    section.extend(name.as_bytes());
    section.extend(content);
    module.push(0);
    write_leb(module, section.len() as u32);
    module.extend(section);
}

fn read_u32(bytes: &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.try_into().ok()?))
}

/// Reads an unsigned LEB128 `u32`. Returns it and the bytes after it.
fn read_leb(bytes: &[u8]) -> Option<(u32, &[u8])> {
    let mut value = 0_u32;
    for (position, &byte) in bytes.iter().enumerate().take(5) {
        // The fifth byte holds bits 28 to 31, so a larger one does not fit in a `u32`.
        if position == 4 && byte > 0x0F {
            return None;
        }
        value |= u32::from(byte & 0x7F) << (7 * position);
        if byte & 0x80 == 0 {
            return Some((value, &bytes[position + 1..]));
        }
    }
    None
}

fn write_leb(bytes: &mut Vec<u8>, mut value: u32) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        if value == 0 {
            bytes.push(byte);
            return;
        }
        bytes.push(byte | 0x80);
    }
}

/// Returns [`Key::KindNames`]: the FNV-1a hash of the kind names in order, each followed by a zero byte.
pub fn kind_names() -> u64 {
    let mut bytes = Vec::new();
    for kind in Kind::ALL {
        bytes.extend(kind.name().as_bytes());
        bytes.push(0);
    }
    Descriptor::hash(&bytes)
}

