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
/// A module: its variables are its items.
pub const MODULE: ObjectLayout = ObjectLayout::of::<objects::Module>();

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

/// Returns the FNV-1a hash of the kind names in order, each followed by a zero byte.
pub fn kind_names() -> u64 {
    let mut bytes = Vec::new();
    for kind in Kind::ALL {
        bytes.extend(kind.name().as_bytes());
        bytes.push(0);
    }
    hash(&bytes)
}

