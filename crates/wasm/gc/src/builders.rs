//! String builders and string buffers, as in the VM. The operations are vm-core's [`Builders`].

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_core::builder::{Builders, Meter};
use ragwort_common_core::objects::{self, StringBufferFields, StringBuilderFields};
use ragwort_common_core::Fault;

use crate::control::type_tag_of;
use crate::{ERR_OUT_OF_BOUNDS, OK, SMALL, code, room, with_mutation_i32, with_mutation_u64};

/// Charges work to the arena's shared allowance.
struct ArenaWork;

impl Meter for ArenaWork {
    fn spend_work(&mut self, mc: &Mutation<'_>, work: u64) -> Result<(), Fault> {
        Ok(mc.spend_work(work)?)
    }
}

/// Returns the type tag of string builders.
pub fn tag_string_builder() -> i32 {
    type_tag_of::<objects::StringBuilder>()
}

/// Returns the type tag of string buffers.
pub fn tag_string_buffer() -> i32 {
    type_tag_of::<objects::StringBuffer>()
}

/// Returns a new empty string builder with room for `bytes` bytes.
pub fn make_string_builder(bytes: u32) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, bytes as usize + SMALL)?;
        Ok(Value::object(mc, Builders(mc).make_builder(bytes as usize).map_err(code)?))
    })
}

/// Appends character or string `added` to the first `length` bytes of `builder`. Returns the builder that holds the
/// result: `builder` itself if `length` is all it holds and it has room, or else a new one. So the first `length` bytes
/// of a builder never change.
pub fn string_builder_add(builder: u64, length: u32, added: u64) -> u64 {
    with_mutation_u64(|mc| {
        let builders = Builders(mc);
        let builder = builders.builder_of(Value::from_bits(builder)).map_err(code)?;
        let length = builders.length_in(builder, length as usize).map_err(code)?;
        let added = Value::from_bits(added);
        // A new builder has room for at least twice the old one.
        room(mc, builder.items(mc).len().saturating_mul(16) + builders.bytes_of(added).map_err(code)? + SMALL)?;
        let target = builders.add(builder, length, added, &mut ArenaWork).map_err(code)?.unwrap_or(builder);
        Ok(Value::object(mc, target))
    })
}

/// Returns `length` plus the UTF-8 bytes of character or string `added`: the length after `added` is appended.
pub fn string_builder_length_after(length: u32, added: u64) -> i32 {
    with_mutation_i32(|mc| {
        let added = Builders(mc).bytes_of(Value::from_bits(added)).map_err(code)?;
        i32::try_from(length as usize + added).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Returns the string of the first `length` bytes of `builder`.
pub fn string_builder_to_string(builder: u64, length: u32) -> u64 {
    with_mutation_u64(|mc| {
        let builders = Builders(mc);
        let builder = builders.builder_of(Value::from_bits(builder)).map_err(code)?;
        let length = builders.length_in(builder, length as usize).map_err(code)?;
        room(mc, length + SMALL)?;
        builders.builder_to_string(builder, length, &mut ArenaWork).map_err(code)
    })
}

/// Returns a new empty string buffer with room for `bytes` bytes.
pub fn make_string_buffer(bytes: u32) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, bytes as usize + SMALL)?;
        Ok(Value::object(mc, Builders(mc).make_buffer(bytes as usize).map_err(code)?))
    })
}

/// Appends character or string `added` to `buffer` in place.
pub fn string_buffer_add(buffer: u64, added: u64) -> i32 {
    with_mutation_i32(|mc| {
        let builders = Builders(mc);
        let buffer = builders.buffer_of(Value::from_bits(buffer)).map_err(code)?;
        let added = Value::from_bits(added);
        let held = buffer.builder(mc).map_or(0, |builder| builder.items(mc).len());
        // A new builder has room for at least twice the old one.
        room(mc, held.saturating_mul(16) + builders.bytes_of(added).map_err(code)? + SMALL)?;
        builders.buffer_add(buffer, added, &mut ArenaWork).map_err(code)?;
        Ok(OK)
    })
}

/// Returns the number of characters in `buffer`.
pub fn string_buffer_len(buffer: u64) -> i32 {
    with_mutation_i32(|mc| {
        let buffer = Builders(mc).buffer_of(Value::from_bits(buffer)).map_err(code)?;
        i32::try_from(buffer.chars(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Returns the string of the characters in `buffer`. Adding to the buffer later does not change the string.
pub fn string_buffer_to_string(buffer: u64) -> u64 {
    with_mutation_u64(|mc| {
        let builders = Builders(mc);
        let buffer = builders.buffer_of(Value::from_bits(buffer)).map_err(code)?;
        room(mc, buffer.bytes(mc) as usize + SMALL)?;
        builders.buffer_to_string(buffer, &mut ArenaWork).map_err(code)
    })
}
