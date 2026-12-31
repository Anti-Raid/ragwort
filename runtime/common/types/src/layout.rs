//! Value encodings and object layouts for code that reads arena memory directly, such as compiled Wasm that reads a pair
//! without calling the runtime. Each constant comes from the definitions the collector itself uses.
//!
//! An object reference is `index << INDEX_SHIFT | type << TYPE_SHIFT | OBJECT_TAG`. Word `index` of the region is the
//! object's header: its type number in the low 16 bits and its item count from bit [`LENGTH_SHIFT`]. The fields follow
//! the header, and the items follow the fields. Some types keep small fields in the rest of the header: see [`HeaderPart`].

use crate::gc::slot::Described;
use crate::gc::{Items, Object, Value};
use crate::objects;

pub use crate::gc::slot::{FieldLayout, FieldType, HeaderLayout, HeaderPart};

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
/// Position of the smaller header field, below the item count.
pub const HEADER_BITS_SHIFT: u32 = crate::gc::slot::HeaderPart::Bits.shift();
/// The smaller header field's bits, once shifted down.
pub const HEADER_BITS_MASK: u64 = (1 << crate::gc::slot::HeaderPart::Bits.bits()) - 1;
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
/// Position of a cursor's byte offset, which ends below [`CURSOR_TEXT_SHIFT`].
pub const CURSOR_OFFSET_SHIFT: u32 = 4;
/// Position of the 32-bit hash of the text that a cursor was made for.
pub const CURSOR_TEXT_SHIFT: u32 = 32;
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
    /// Returns the layout of `T`, which must have a fixed type number, as every type in an object group has.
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

/// An FNV-1a hash that runs at compile time.
#[derive(Clone, Copy)]
pub struct ConstHash(u64);

impl ConstHash {
    pub const START: Self = Self(0xcbf2_9ce4_8422_2325);

    pub const fn finish(self) -> u64 {
        self.0
    }

    pub const fn number(mut self, number: u64) -> Self {
        let mut shift = 0;
        while shift < 64 {
            self = self.byte((number >> shift) as u8);
            shift += 8;
        }
        self
    }

    /// Hashes `text` and a zero byte.
    pub const fn text(mut self, text: &str) -> Self {
        let bytes = text.as_bytes();
        let mut position = 0;
        while position < bytes.len() {
            self = self.byte(bytes[position]);
            position += 1;
        }
        self.byte(0)
    }

    const fn byte(self, byte: u8) -> Self {
        Self((self.0 ^ byte as u64).wrapping_mul(0x0100_0000_01b3))
    }
}

/// An object type with the names and types of its fields, for the layout JSON. The runtime holds only a hash of it, so none
/// of the names are compiled into it.
#[derive(Clone, Copy, Debug)]
pub struct ObjectDescription {
    /// Its key in the layout JSON.
    pub name: &'static str,
    pub layout: ObjectLayout,
    pub fields: &'static [FieldLayout],
    /// The fields that the header holds.
    pub header: &'static [HeaderLayout],
    pub items: Option<FieldType>,
}

impl ObjectDescription {
    pub const fn of<T: Described>(name: &'static str) -> Self {
        Self { name, layout: ObjectLayout::of::<T>(), fields: T::FIELDS, header: T::HEADER, items: T::ITEMS }
    }

    /// Adds everything that the layout JSON says of the type to `hash`.
    pub const fn hash(&self, hash: ConstHash) -> ConstHash {
        let mut hash = hash.text(self.name).number(self.layout.number as u64).number(self.layout.fields as u64);
        let mut position = 0;
        while position < self.fields.len() {
            let field = self.fields[position];
            hash = Self::hash_type(field.ty, hash.text(field.name).number(field.index as u64));
            position += 1;
        }
        let mut position = 0;
        while position < self.header.len() {
            let field = self.header[position];
            hash = hash.text(field.name).number(field.part.shift() as u64).number(field.part.bits() as u64);
            position += 1;
        }
        match self.items {
            Some(items) => Self::hash_type(items, hash.number(1)),
            None => hash.number(0),
        }
    }

    const fn hash_type(ty: FieldType, hash: ConstHash) -> ConstHash {
        match ty {
            FieldType::Value => hash.number(0),
            FieldType::Reference(target) => Self::hash_target(target, hash.number(1)),
            FieldType::Weak(target) => Self::hash_target(target, hash.number(2)),
            FieldType::Word(name) => hash.number(3).text(name),
            FieldType::Private => hash.number(4),
        }
    }

    const fn hash_target(target: Option<u16>, hash: ConstHash) -> ConstHash {
        match target {
            Some(number) => hash.number(number as u64),
            None => hash.number(u64::MAX),
        }
    }
}

/// The object types of this crate that the layout JSON describes: those that a host or compiled code reads, and every type
/// that their fields refer to.
pub const DATA_OBJECTS: &[ObjectDescription] = &[
    ObjectDescription::of::<objects::Pair>("pair"),
    ObjectDescription::of::<objects::Sym>("symbol"),
    ObjectDescription::of::<objects::Vector>("vector"),
    ObjectDescription::of::<objects::ImmutableVector>("immutable_vector"),
    ObjectDescription::of::<crate::string::Flat>("flat_string"),
    ObjectDescription::of::<crate::string::Extern>("extern_string"),
    ObjectDescription::of::<crate::gc::Boxed>("boxed_flonum"),
    ObjectDescription::of::<objects::External>("external"),
    ObjectDescription::of::<objects::Table>("table"),
    ObjectDescription::of::<objects::TableRecord>("table_record"),
    ObjectDescription::of::<objects::TableIndex>("table_index"),
    ObjectDescription::of::<objects::TableEntries>("table_entries"),
    ObjectDescription::of::<objects::TableShape>("shape"),
    ObjectDescription::of::<objects::ShapeChildren>("shape_children"),
];

/// A flat string: its UTF-8 bytes packed little-endian, 8 to an item, after one field that packs its character count and the
/// count of unused bytes in its last item.
pub const FLAT_STRING: ObjectLayout = ObjectLayout::of::<crate::string::Flat>();
/// The field of a flat string that packs its counts.
pub const FLAT_STRING_CHARS: usize = crate::string::Flat::CHARS.index();
/// Bits of the character count, at the bottom of the counts field.
pub const FLAT_CHARS_BITS: u32 = crate::string::COUNT.count_ones();
/// Bit shift of the 3-bit count of unused bytes in the last item.
pub const FLAT_UNUSED_SHIFT: u32 = crate::string::UNUSED_SHIFT;
/// Bit shift of the text's hash in the counts field, or 0 there if it is not computed yet.
pub const FLAT_HASH_SHIFT: u32 = crate::string::HASH_SHIFT;
/// Bit of the counts field of an interned string. It has its hash, and no other string has its text.
pub const FLAT_INTERNED: u64 = crate::string::INTERNED;
/// Bit shift of an inline string's byte count, a 4-bit field above its tag.
pub const INLINE_LEN_SHIFT: u32 = crate::string::INLINE_LEN_SHIFT;
/// Bit shift of an inline string's bytes, little-endian above its byte count.
pub const INLINE_BYTES_SHIFT: u32 = crate::string::INLINE_BYTES_SHIFT;
/// A view of text outside the arena: of a long string's bytes.
pub const EXTERN_STRING: ObjectLayout = ObjectLayout::of::<crate::string::Extern>();
/// The field of a view that packs its character count plus one at the bottom, or 0 if they are not counted yet.
pub const EXTERN_STRING_HASH: usize = crate::string::Extern::HASH.index();
/// Bits of the character count plus one, at the bottom of the hash field.
pub const EXTERN_COUNTED_BITS: u32 = crate::string::COUNTED.count_ones();
/// The field of a view that packs its byte range in the text: `start << 32 | len`.
pub const EXTERN_STRING_RANGE: usize = crate::string::Extern::RANGE.index();
/// A boxed flonum: the `f64`'s bits in field 0.
pub const BOXED_FLONUM: ObjectLayout = ObjectLayout::of::<crate::gc::Boxed>();

pub const PAIR: ObjectLayout = ObjectLayout::of::<objects::Pair>();
pub const PAIR_HEAD: usize = objects::Pair::HEAD.index();
pub const PAIR_TAIL: usize = objects::Pair::TAIL.index();
/// A mutable vector: values as items, no fields.
pub const VECTOR: ObjectLayout = ObjectLayout::of::<objects::Vector>();
/// An immutable vector, laid out as [`VECTOR`].
pub const IMMUTABLE_VECTOR: ObjectLayout = ObjectLayout::of::<objects::ImmutableVector>();

/// A table that may grow. With a shape, its entries array holds one value per key of the shape; without one, it holds
/// `(key, value)` pairs in insertion order.
pub const TABLE: ObjectLayout = ObjectLayout::of::<objects::Table>();
/// The field of a table that holds the word index of its shape, or 0 if it has none.
pub const TABLE_SHAPE: usize = objects::Table::SHAPE.index();
/// The word of the epoch of a table that no moving collection makes stale.
pub const TABLE_STILL: u64 = crate::table::STILL;
/// The number of values that the first entries array of a table with a shape has room for.
pub const TABLE_SHAPED_ROOM: usize = crate::table::SHAPED_ROOM;
/// The field of a table that holds its meta table, or `#f`.
pub const TABLE_META: usize = objects::Table::META.index();
/// The field of a table that holds the word index of its entries array, or 0 before the first entry.
pub const TABLE_PAIRS: usize = objects::Table::PAIRS.index();
/// A compact table of one shape: one value per key of the shape, as items.
pub const TABLE_RECORD: ObjectLayout = ObjectLayout::of::<objects::TableRecord>();
/// The field of a compact table that holds the word index of its shape, or 0 once it grew past it.
pub const TABLE_RECORD_SHAPE: usize = objects::TableRecord::SHAPE.index();
/// The field of a compact table that holds the word index of the table that it grew into.
pub const TABLE_RECORD_OWN: usize = objects::TableRecord::OWN.index();
/// The field of a table that holds the word index of its index, or 0 before the first entry.
pub const TABLE_INDEX_ARRAY: usize = objects::Table::INDEX.index();
/// The field of a table that says whether its index is current.
pub const TABLE_EPOCH: usize = objects::Table::EPOCH.index();
/// The epoch of a table whose index is only part built. For any other, the index finds every key that is hashed by its value.
pub const TABLE_UNLINKED: u64 = crate::table::UNLINKED;
/// The index of a table or a shape: words as items, whose number is a power of two. A word of 0 ends a search. Any other has the upper half
/// of the key's hash in its upper half, and the number of the entry plus one in its lower.
pub const TABLE_INDEX: ObjectLayout = ObjectLayout::of::<objects::TableIndex>();
/// The bits of an index word that hold the number of the entry plus one.
pub const TABLE_INDEX_ENTRY: u64 = crate::table::ENTRY;
/// Index words that compiled code reads before it leaves a search to the runtime, which charges long ones.
pub const TABLE_PROBES: u32 = crate::table::PROBES as u32;
/// The multiplier of the hash of table keys.
pub const TABLE_HASH_MULTIPLIER: u64 = crate::table::MULTIPLIER;
/// Constant that sets the hash of a symbol key apart.
pub const TABLE_HASH_SYMBOL: u64 = crate::table::SYMBOL;
/// Constant that sets the hash of a string key apart.
pub const TABLE_HASH_STRING: u64 = crate::table::STRING;
/// A symbol.
pub const SYMBOL: ObjectLayout = ObjectLayout::of::<objects::Sym>();
/// The field of a symbol that holds its hash.
pub const SYMBOL_HASH: usize = objects::Sym::HASH.index();
/// The field of a shape that holds the word index of its index, or 0 if it has no keys.
pub const SHAPE_INDEX: usize = objects::TableShape::INDEX.index();
/// The field of a shape that holds the word index of its keys, laid out as the entries of a table.
pub const SHAPE_PAIRS: usize = objects::TableShape::PAIRS.index();
/// The field of a shape that counts its keys. The arrays may hold more, of the shapes made from it.
pub const SHAPE_COUNT: usize = objects::TableShape::COUNT.index();
/// The field of a shape that is not 0 if the shape is one of frozen tables.
pub const SHAPE_THAWED: usize = objects::TableShape::THAWED.index();
/// The field of a shape that holds the meta table of compact tables of the shape, or `#f`. For a frozen shape, the thawed one has it.
pub const SHAPE_META: usize = objects::TableShape::META.index();
/// The field of a shape that holds the word index of its parent, or 0. The parent of the type of an enum's variant is the enum.
pub const SHAPE_PARENT: usize = objects::TableShape::PARENT.index();
/// The field of a shape that holds the word index of the shape that it is a twin of, or 0.
pub const SHAPE_PLAIN: usize = objects::TableShape::PLAIN.index();
/// The bit of `props` in a shape that is a table type, or a twin of one.
pub const SHAPE_TYPED: u32 = crate::table::TYPED;
/// The bit of `props` in a shape whose tables only `make-checked-table` may make.
pub const SHAPE_CHECKED: u32 = crate::table::CHECKED;
/// The bit of the header of a table without a shape, or of a shape, that says that reading an absent key is an error.
pub const TABLE_STRICT: u64 = (crate::table::STRICT as u64) << HEADER_BITS_SHIFT;
/// The field of a shape with one bit for each read-only key: bit `n` is for the key at position `n`.
pub const SHAPE_LOCKED: usize = objects::TableShape::LOCKED.index();
/// The shape of a table, which is a value of its own.
pub const SHAPE: ObjectLayout = ObjectLayout::of::<objects::TableShape>();
/// The entries array of a table: values, or `(key, value)` pairs, as items.
pub const TABLE_ENTRIES: ObjectLayout = ObjectLayout::of::<objects::TableEntries>();
/// The word of an absent value in a table's values, and of a removed key.
pub const BROKEN: u64 = Value::BROKEN.to_bits();
