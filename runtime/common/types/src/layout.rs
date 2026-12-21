//! Value encodings and object layouts for code that reads arena memory directly, such as compiled Wasm that reads a pair
//! without calling the runtime. Each constant comes from the definitions the collector itself uses.
//!
//! An object reference is `index << INDEX_SHIFT | type << TYPE_SHIFT | OBJECT_TAG`. Word `index` of the region is the
//! object's header: its type number in the low 16 bits and its item count from bit [`LENGTH_SHIFT`]. The fields follow
//! the header, and the items follow the fields.

use crate::gc::{Items, Object, Value};
use crate::objects;

#[cfg(test)]
#[path = "tests/layout.rs"]
mod tests;

/// Bits that hold a value's tag.
pub const TAG_MASK: u64 = crate::gc::TAG;
/// Tag of an object reference.
pub const OBJECT_TAG: u64 = crate::gc::OBJECT;
/// Position of the type number in an object reference.
pub const TYPE_SHIFT: u32 = 16;
/// Bits of a type number once shifted down.
pub const TYPE_MASK: u64 = crate::gc::TYPE_BITS;
/// Position of the header's word index in an object reference.
pub const INDEX_SHIFT: u32 = 32;
/// Mask the collector applies to a word index before it reads the region, so a read never leaves it.
pub const INDEX_MASK: u64 = crate::gc::WORDS as u64 - 1;
/// Position of the item count in a header.
pub const LENGTH_SHIFT: u32 = 32;
/// Bit that is clear in a fixnum. The number is the value shifted right by one.
pub const FIXNUM_MASK: u64 = 1;
/// Bits that are both set in an inline flonum.
pub const FLONUM_MASK: u64 = crate::gc::FLONUM;
/// Bits by which an inline flonum's word is the `f64`'s bits rotated left, before the tag replaces its low bits.
pub const FLONUM_ROTATE: u32 = crate::gc::FLONUM_ROTATE;
/// The `f64` bits of the special doubles (zeros, infinities, default NaNs), which encode inline outside the usual range.
pub const FLONUM_SPECIALS: [u64; 6] = crate::gc::SPECIALS;
/// The inline word of `FLONUM_SPECIALS[0]`. Entry `n` is `FLONUM_SPECIAL_BASE + n * FLONUM_SPECIAL_STEP`.
pub const FLONUM_SPECIAL_BASE: u64 = crate::gc::ZERO;
/// Step between the inline words of the special doubles.
pub const FLONUM_SPECIAL_STEP: u64 = crate::gc::SPECIAL_STEP;
/// Tag of an inline string.
pub const INLINE_STRING_TAG: u64 = crate::gc::INLINE_STRING;
/// Tag of a string cursor.
pub const CURSOR_TAG: u64 = crate::gc::CURSOR;
/// Tag of a constant, such as `#t` or the empty list, and of a character.
pub const CONSTANT_TAG: u64 = crate::gc::CONSTANT;
/// Position of a constant's id. The bits between the tag and the id are not read.
pub const CONSTANT_SHIFT: u32 = 32;
/// Bit of a constant that makes it a character.
pub const CHAR_BIT: u64 = crate::gc::CHAR << CONSTANT_SHIFT;
/// The value `#f`.
pub const FALSE: u64 = Value::FALSE.to_bits();
/// Bits in which the three false values (`#f`, `#nil`, `#none`) differ.
pub const FALSE_IDS: u64 = crate::gc::FALSE_IDS;

/// Words per page of the region. A power of two.
pub const PAGE: u64 = crate::gc::PAGE as u64;
/// Words per page record. Records follow each other from the records base, one per page.
pub const RECORD_WORDS: u64 = crate::gc::PAGE_WORDS as u64;
/// Word offset of the object-start bitmap in a record: one bit per word of the page, set at the header of each allocated object.
pub const STARTS_OFFSET: u64 = crate::gc::STARTS_OFFSET as u64;
/// Word offset of the mark bitmap in a record: one bit per word of the page, set at the header of each marked object.
/// The write barrier does nothing for an object whose bit is clear.
pub const MARKS_OFFSET: u64 = crate::gc::MARKS_OFFSET as u64;
/// Word offset of the dirty-card bits in a record: bit `n` covers words `n * CARD..(n + 1) * CARD` of the page. While no
/// major collection marks, a store into a marked object whose card is dirty needs no write barrier.
pub const CARDS_OFFSET: u64 = crate::gc::CARDS_OFFSET as u64;
/// Words per card. A power of two.
pub const CARD: u64 = crate::gc::CARD as u64;

/// Where an object type keeps its fields and items.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ObjectLayout {
    /// The type number in references to the type.
    pub number: u16,
    /// Number of fields, each one word.
    pub fields: u32,
    /// Whether items follow the fields.
    pub items: bool,
}

impl ObjectLayout {
    /// Returns the layout of `T`, which must have a fixed type number, as every `objects!` type has.
    pub const fn of<T: Object>() -> Self {
        let number = match T::DESC.number {
            Some(number) => number,
            None => panic!("only a type with a fixed number has a layout"),
        };
        Self { number, fields: T::DESC.fields, items: !matches!(T::DESC.items, Items::None) }
    }

    /// Byte offset of field `field` from the header.
    pub const fn field_offset(self, field: usize) -> u32 {
        8 * (1 + field as u32)
    }

    /// Byte offset of the first item from the header.
    pub const fn items_offset(self) -> u32 {
        8 * (1 + self.fields)
    }

    /// The bits of a reference to this type under `TAG_MASK | TYPE_MASK << TYPE_SHIFT`.
    pub const fn reference_bits(self) -> u64 {
        (self.number as u64) << TYPE_SHIFT | OBJECT_TAG
    }
}

/// A flat string: its UTF-8 bytes packed little-endian, 8 to an item, after one field that packs its character count and the
/// count of unused bytes in its last item.
pub const FLAT_STRING: ObjectLayout = ObjectLayout::of::<crate::string::Flat>();
/// The field of a flat string that packs its counts.
pub const FLAT_STRING_CHARS: usize = crate::string::Flat::CHARS.index();
/// Bits of the character count, at the bottom of the counts field.
pub const FLAT_CHARS_BITS: u32 = crate::string::COUNT.count_ones();
/// Bit shift of the 3-bit count of unused bytes in the last item.
pub const FLAT_UNUSED_SHIFT: u32 = crate::string::UNUSED_SHIFT;
/// Bit shift of an inline string's byte count, a 4-bit field above its tag.
pub const INLINE_LEN_SHIFT: u32 = crate::string::INLINE_LEN_SHIFT;
/// Bit shift of an inline string's bytes, little-endian above its byte count.
pub const INLINE_BYTES_SHIFT: u32 = crate::string::INLINE_BYTES_SHIFT;
/// A view of text outside the arena: of the host's text, or of a long string's bytes.
pub const EXTERN_STRING: ObjectLayout = ObjectLayout::of::<crate::string::Extern>();
/// The field of a view that packs its character count plus one at the bottom, or 0 if they are not counted yet.
pub const EXTERN_STRING_HASH: usize = crate::string::Extern::HASH.index();
/// Bits of the character count plus one, at the bottom of the hash field.
pub const EXTERN_COUNTED_BITS: u32 = crate::string::COUNTED.count_ones();
/// The field of a view that packs its byte range in the text: `start << 32 | len`.
pub const EXTERN_STRING_RANGE: usize = crate::string::Extern::RANGE.index();
/// The field of a view that holds the number that the host gave its text, or 0 for text that the host did not give.
pub const EXTERN_STRING_HOST: usize = crate::string::Extern::HOST.index();
/// A boxed flonum: the `f64`'s bits in field 0.
pub const BOXED_FLONUM: ObjectLayout = ObjectLayout::of::<crate::gc::Boxed>();

pub const PAIR: ObjectLayout = ObjectLayout::of::<objects::Pair>();
pub const PAIR_HEAD: usize = objects::Pair::HEAD.index();
pub const PAIR_TAIL: usize = objects::Pair::TAIL.index();
pub const PAIR_LENGTH: usize = objects::Pair::LENGTH.index();
/// A mutable vector: values as items, no fields.
pub const VECTOR: ObjectLayout = ObjectLayout::of::<objects::Vector>();
/// An immutable vector, laid out as [`VECTOR`].
pub const IMMUTABLE_VECTOR: ObjectLayout = ObjectLayout::of::<objects::ImmutableVector>();

/// A table that may grow. With a shape, its entries array holds one value per key of the shape; without one, it holds
/// `(key, value)` pairs in insertion order.
pub const TABLE: ObjectLayout = ObjectLayout::of::<objects::Table>();
/// The field of a table that holds the word index of its shape, or 0 if it has none.
pub const TABLE_SHAPE: usize = objects::Table::SHAPE.index();
/// The field of a table that holds the word index of its entries array, or 0 before the first entry.
pub const TABLE_PAIRS: usize = objects::Table::PAIRS.index();
/// A compact table of one shape: one value per key of the shape, as items.
pub const TABLE_RECORD: ObjectLayout = ObjectLayout::of::<objects::TableRecord>();
/// The field of a compact table that holds the word index of its shape, or 0 once it grew past it.
pub const TABLE_RECORD_SHAPE: usize = objects::TableRecord::SHAPE.index();
/// The shape of a table, which is a value of its own.
pub const SHAPE: ObjectLayout = ObjectLayout::of::<objects::TableShape>();
/// The entries array of a table: values, or `(key, value)` pairs, as items.
pub const TABLE_ENTRIES: ObjectLayout = ObjectLayout::of::<objects::TableEntries>();
/// A table that the host keeps. The values it read are cached in a compact table or in a table without a shape.
pub const EXTERN_TABLE: ObjectLayout = ObjectLayout::of::<objects::ExternTable>();
/// The field of a host table that holds the word index of its cache without a shape, or 0.
pub const EXTERN_TABLE_MEMO: usize = objects::ExternTable::MEMO.index();
/// The field of a host table that holds the word index of its compact cache, or 0. A table with one uses no other.
pub const EXTERN_TABLE_FIELDS: usize = objects::ExternTable::FIELDS.index();
/// The word of an absent value in a table's values, and of a removed key.
pub const BROKEN: u64 = Value::BROKEN.to_bits();
