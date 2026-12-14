//! Layout facts for compiled code that reads arena memory directly, and the stamp that checks them. The value encoding
//! and the base types come from [`ragwort_types::layout`]; this module adds the VM's own objects.
//!
//! A compiled module embeds [`stamp`] and the runtime exports it, so code built against other layouts fails when it is
//! loaded, not when it reads a wrong offset.

pub use ragwort_types::layout::*;

use ragwort_types::gc::Value;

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

/// Every type number from this one up has this one's kind: the VM's own types end below it.
pub const KIND_TYPES: u16 = objects::Vm::END;
/// Every constant id from this one up, below the character bit, has this one's kind.
pub const KIND_CONSTANTS: u32 = 32;

/// Values whose kind depends only on their tag.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    Fixnum,
    Flonum,
    Char,
    InlineString,
    Cursor,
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
        Kind::of(Value::from_bits(example))
    }
}

/// Returns the kind of an object of type `number`.
pub fn kind_of_type(number: u16) -> Kind {
    Kind::of(Value::from_bits(1 << INDEX_SHIFT | u64::from(number) << TYPE_SHIFT | OBJECT_TAG))
}

/// Returns the kind of the constant with id `id`, which must not have the character bit.
pub fn kind_of_constant(id: u32) -> Kind {
    Kind::of(Value::from_bits(u64::from(id) << CONSTANT_SHIFT | CONSTANT_TAG))
}

/// Changes when the meaning of a fact changes without its number changing.
const FORMAT: u64 = 1;

/// Every fact that compiled code relies on. Add a fact here when a fast path starts to use it.
const FACTS: &[u64] = &[
    FORMAT,
    TAG_MASK,
    OBJECT_TAG,
    TYPE_SHIFT as u64,
    TYPE_MASK,
    INDEX_SHIFT as u64,
    INDEX_MASK,
    LENGTH_SHIFT as u64,
    FIXNUM_MASK,
    FLONUM_MASK,
    INLINE_STRING_TAG,
    CURSOR_TAG,
    CONSTANT_TAG,
    CONSTANT_SHIFT as u64,
    CHAR_BIT,
    FALSE,
    FALSE_IDS,
    PAGE,
    RECORD_WORDS,
    MARKS_OFFSET,
    CARDS_OFFSET,
    CARD,
    PAIR.number as u64,
    PAIR.fields as u64,
    PAIR.items as u64,
    PAIR_HEAD as u64,
    PAIR_TAIL as u64,
    VECTOR.number as u64,
    VECTOR.fields as u64,
    VECTOR.items as u64,
    IMMUTABLE_VECTOR.number as u64,
    IMMUTABLE_VECTOR.fields as u64,
    IMMUTABLE_VECTOR.items as u64,
    BOX.number as u64,
    BOX.fields as u64,
    BOX.items as u64,
    BOX_VALUE as u64,
    STRUCT.number as u64,
    STRUCT.fields as u64,
    STRUCT.items as u64,
    STRUCT_KIND as u64,
    STRUCT_TYPE.number as u64,
    STRUCT_TYPE.fields as u64,
    STRUCT_TYPE.items as u64,
    KIND_TYPES as u64,
    KIND_CONSTANTS as u64,
];

/// Returns an FNV-1a hash of every fact that compiled code relies on, including the kind of each class, type number and
/// constant id.
pub fn stamp() -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for &fact in FACTS {
        hash = mix(hash, fact);
    }
    for class in Class::ALL {
        hash = mix(hash, u64::from(class.kind().number()));
    }
    for number in 0..=KIND_TYPES {
        hash = mix(hash, u64::from(kind_of_type(number).number()));
    }
    for id in 0..=KIND_CONSTANTS {
        hash = mix(hash, u64::from(kind_of_constant(id).number()));
    }
    hash
}

fn mix(mut hash: u64, fact: u64) -> u64 {
    for byte in 0..8 {
        hash ^= fact >> (8 * byte) & 0xFF;
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}
