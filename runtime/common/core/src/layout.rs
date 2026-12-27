//! Layout facts for compiled code that reads arena memory directly. The
//! value encoding and the base types come from [`ragwort_common_types::layout`]; this module adds the VM's own objects.
//!
//! The wasm runtime, its compiler and its host use these constants directly, built from the same sources; a stamp over
//! them (`ragwort_wasm_layout::stamp`) catches a runtime from another build.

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
/// The field of a struct type that holds the number of fields of its instances.
pub const STRUCT_TYPE_FIELDS: usize = objects::StructType::FIELDS.index();
/// The field of a struct type that holds its number, which no other type has had.
pub const STRUCT_TYPE_NUMBER: usize = objects::StructType::NUMBER.index();
/// A module: its variables are its items.
pub const MODULE: ObjectLayout = ObjectLayout::of::<objects::Module>();

/// The object types of this crate that the layout JSON describes. See [`DATA_OBJECTS`].
pub const COMMON_OBJECTS: &[ObjectDescription] = &[
    ObjectDescription::of::<objects::Box>("box"),
    ObjectDescription::of::<objects::Struct>("struct"),
    ObjectDescription::of::<objects::StructType>("struct_type"),
    ObjectDescription::of::<objects::Module>("module"),
];

/// Every constant id from this one up, below the character bit, has this one's kind.
pub const KIND_CONSTANTS: u32 = 32;

/// Values whose kind depends only on their tag.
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

/// Returns the FNV-1a hash of `bytes`.
pub fn hash(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

/// Returns the FNV-1a hash of the kind names in order, each followed by a zero byte.
pub fn kind_names() -> u64 {
    let mut bytes = Vec::new();
    for kind in Kind::ALL {
        bytes.extend(kind.name().as_bytes());
        bytes.push(0);
    }
    hash(&bytes)
}

