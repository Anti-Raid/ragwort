//! String builders. A loop that makes a string, such as the one of `string-map`, appends to a builder instead of making a
//! list of characters.
//!
//! A loop carries a builder and a length: the number of the builder's bytes that belong to the string so far.
//!
//! - Appending at the end of what the builder holds writes in place.
//! - Appending anywhere else copies the first `length` bytes to a new builder first. This happens when a continuation enters the
//!   loop again.
//!
//! So the first `length` bytes of a builder never change. Each pass of a loop that a continuation enters again builds its own string.
//!
//! A string buffer is a builder that keeps its length itself. Adding to a buffer changes it in place, so code that only appends
//! needs nothing else.

use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::string::{self, FLAT_MAX, Host, Packed, PackedMut, StrError, Strings, Units, UnitsMut};
use ragwort_vm_core::HostContext;

use crate::objects::{StringBuffer, StringBufferFields, StringBuilder, StringBuilderFields};
use crate::op::Fuel;
use crate::{Fault, equal};

use super::{CoreIntrinsic, Operands, Argument};

/// The intrinsics of this area.
pub(super) trait BuilderOps {
    fn builder<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl BuilderOps for CoreIntrinsic {
    /// Evaluates a string builder intrinsic on `operands`.
    #[inline(never)]
    fn builder<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::MakeStringBuilder => {
                let bytes = operands.get(0).as_index()?.min(FLAT_MAX);
                fuel.made(mc, Value::object(mc, StringBuilder::new(mc, 0, bytes.div_ceil(8).max(1), 0)?))
            }
            CoreIntrinsic::IsStringBuilder => Value::boolean(operands.get(0).downcast::<StringBuilder>(mc).is_some()),
            CoreIntrinsic::StringBuilderLengthAfter => {
                let length = operands.get(0).as_index()?;
                Value::fixnum((length + BuilderGroup::bytes_of(mc, operands.get(1))?) as i64).ok_or(Fault::OutOfRange)?
            }
            CoreIntrinsic::MakeStringBuffer => {
                let bytes = operands.get(0).as_index()?.min(FLAT_MAX);
                let builder = StringBuilder::new(mc, 0, bytes.div_ceil(8).max(1), 0)?;
                fuel.made(mc, Value::object(mc, StringBuffer::new(mc, Some(builder), 0, 0)?))
            }
            CoreIntrinsic::IsStringBuffer => Value::boolean(operands.get(0).downcast::<StringBuffer>(mc).is_some()),
            _ => unreachable!("{self:?} isn't a string builder procedure"),
        })
    }
}

impl BuilderGroup {
    /// Appends character or string `added` to the first `length` bytes of `builder`. Returns `None` if the result is in `builder`, because
    /// `length` is all it holds and it has room. Returns the new builder that holds the result otherwise.
    fn add<'gc>(mc: &Mutation<'gc>, builder: Gc<'gc, StringBuilder>, length: usize, added: Value<'gc>, fuel: &mut Fuel) -> Result<Option<Gc<'gc, StringBuilder>>, Fault> {
        let end = length + BuilderGroup::bytes_of(mc, added)?;
        if end > FLAT_MAX {
            return Err(Fault::Str(StrError::TooLong));
        }
        let fresh = if length == builder.written(mc) as usize && end <= 8 * builder.items(mc).len() {
            None
        } else {
            Some(BuilderGroup::grown(mc, builder, length, end, fuel)?)
        };
        let target = fresh.unwrap_or(builder);
        BuilderGroup::append(mc, target, length, end, added);
        target.set_written(mc, end as u64);
        Ok(fresh)
    }

    /// Returns the string of the first `length` bytes of `builder`, which are `chars` characters.
    fn finished<'gc>(mc: &Mutation<'gc>, builder: Gc<'gc, StringBuilder>, length: usize, chars: usize, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        fuel.spend(length as u64 / equal::PER_FUEL)?;
        let units = Units::Packed(Packed::new(builder.items(mc).words(), length));
        Ok(Strings::new(mc).flat(length, chars, |mut out| out.copy_from(units))?.value())
    }

    /// Returns `value` as a string buffer, and its builder.
    fn buffer_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<(Gc<'gc, StringBuffer>, Gc<'gc, StringBuilder>), Fault> {
        let buffer = value.downcast::<StringBuffer>(mc).ok_or(Fault::WrongType)?;
        Ok((buffer, buffer.builder(mc).ok_or(Fault::Malformed)?))
    }

    /// Returns the number of characters of character or string `value`.
    fn chars_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<usize, Fault> {
        if value.as_char().is_some() {
            return Ok(1);
        }
        let strings = Strings::new(mc);
        let text = strings.string(value).ok_or(Fault::WrongType)?;
        Ok(string::len(&strings, text))
    }

    /// Returns `value` as a string builder.
    fn builder_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Gc<'gc, StringBuilder>, Fault> {
        value.downcast::<StringBuilder>(mc).ok_or(Fault::WrongType)
    }

    /// Returns the length `value`, which must be at most the number of bytes that `builder` holds, and at the start of a character.
    fn length_in<'gc>(mc: &Mutation<'gc>, builder: Gc<'gc, StringBuilder>, value: Value<'gc>) -> Result<usize, Fault> {
        let length = value.as_index()?;
        let written = builder.written(mc) as usize;
        if length > written {
            return Err(Fault::OutOfRange);
        }
        // A length inside a character would cut the character in two, and the text would not be UTF-8.
        if length < written {
            let word = builder.items(mc).words().get(length >> 3).ok_or(Fault::Malformed)?.get();
            let byte = (word >> ((length & 7) * 8)) as u8;
            if byte & 0xC0 == 0x80 {
                return Err(Fault::OutOfRange);
            }
        }
        Ok(length)
    }

    /// Returns the number of UTF-8 bytes of character or string `value`.
    fn bytes_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<usize, Fault> {
        if let Some(character) = value.as_char() {
            return Ok(character.len_utf8());
        }
        let strings = Strings::new(mc);
        let text = strings.string(value).ok_or(Fault::WrongType)?;
        Ok(string::byte_len(&strings, text))
    }

    /// Returns a new builder with room for at least `end` bytes, which holds the first `length` bytes of `builder`.
    fn grown<'gc>(mc: &Mutation<'gc>, builder: Gc<'gc, StringBuilder>, length: usize, end: usize, fuel: &mut Fuel) -> Result<Gc<'gc, StringBuilder>, Fault> {
        let room = end.max(2 * 8 * builder.items(mc).len()).min(FLAT_MAX);
        fuel.spend(length as u64 / equal::PER_FUEL)?;
        let fresh = StringBuilder::new(mc, 0, room.div_ceil(8), 0)?;
        let (from, to) = (builder.items(mc).words(), fresh.items(mc).words());
        for (source, target) in from.iter().zip(to).take(length.div_ceil(8)) {
            target.set(source.get());
        }
        Ok(fresh)
    }

    /// Writes character or string `value` to the bytes of `builder` from `length` up to `end`. `builder` has room for them.
    fn append<'gc>(mc: &Mutation<'gc>, builder: Gc<'gc, StringBuilder>, length: usize, end: usize, value: Value<'gc>) {
        let words = builder.items(mc).words();
        if let Some(character) = value.as_char() {
            let mut encoded = [0; 4];
            for (offset, &byte) in character.encode_utf8(&mut encoded).as_bytes().iter().enumerate() {
                let (word, shift) = (&words[(length + offset) / 8], (length + offset) % 8 * 8);
                word.set(word.get() & !(0xFF << shift) | u64::from(byte) << shift);
            }
            return;
        }
        let mut out = UnitsMut::Packed(PackedMut::new(words, end));
        let strings = Strings::new(mc);
        let Some(text) = strings.string(value) else { return };
        let mut at = length;
        for chunk in string::chunks(&strings, text) {
            out.write(at, chunk);
            at += chunk.len();
        }
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `builder`.
    pub enum BuilderGroup in "builder" calls BuilderGroup::dispatch {
        /// `(string-builder-add! builder length x)`: appends character or string `x` to the first `length` bytes of `builder`.
        /// Returns the builder that holds the result: `builder` itself if `length` is all it holds and it has room, or else a new one.
        /// So the first `length` bytes of a builder never change, and a loop that a continuation enters again builds the right string.
        StringBuilderAdd = value("string-builder-add!", 3, TRUTHY),
        /// `(string-builder->string builder length)`: returns the string of the first `length` bytes of `builder`.
        StringBuilderToString = value("string-builder->string", 2, TRUTHY),
        /// `(string-buffer-add! buffer x)`: appends character or string `x` to string buffer `buffer`.
        StringBufferAdd = value("string-buffer-add!", 2, TRUTHY),
        /// `(string-buffer-length buffer)`: returns the number of characters in string buffer `buffer`.
        StringBufferLength = value("string-buffer-length", 1, REORDER | TRUTHY),
        /// `(string-buffer->string buffer)`: returns the string of the characters in string buffer `buffer`. The buffer can still be
        /// added to. That does not change the string.
        StringBufferToString = value("string-buffer->string", 1, TRUTHY),
    }
}

impl BuilderGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        self.run_builder(cx.mc, operands, &mut *cx.fuel)
    }

    /// Evaluates a string builder intrinsic on `operands`.
    #[inline(always)]
    fn run_builder<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            BuilderGroup::StringBuilderAdd => {
                let builder = BuilderGroup::builder_of(mc, operands.get(0))?;
                let length = BuilderGroup::length_in(mc, builder, operands.get(1))?;
                let target = BuilderGroup::add(mc, builder, length, operands.get(2), fuel)?.unwrap_or(builder);
                fuel.made(mc, Value::object(mc, target))
            }
            BuilderGroup::StringBuilderToString => {
                let builder = BuilderGroup::builder_of(mc, operands.get(0))?;
                let length = BuilderGroup::length_in(mc, builder, operands.get(1))?;
                let units = Units::Packed(Packed::new(builder.items(mc).words(), length));
                let string = BuilderGroup::finished(mc, builder, length, units.count_chars(), fuel)?;
                fuel.made(mc, string)
            }
            BuilderGroup::StringBufferAdd => {
                let (buffer, builder) = BuilderGroup::buffer_of(mc, operands.get(0))?;
                let (added, length) = (operands.get(1), buffer.bytes(mc) as usize);
                let chars = BuilderGroup::chars_of(mc, added)?;
                let target = match BuilderGroup::add(mc, builder, length, added, fuel)? {
                    Some(fresh) => {
                        buffer.set_builder(mc, Some(fresh));
                        fresh
                    }
                    None => builder,
                };
                buffer.set_bytes(mc, target.written(mc));
                buffer.set_chars(mc, buffer.chars(mc) + chars as u64);
                fuel.made(mc, Value::VOID)
            }
            BuilderGroup::StringBufferLength => {
                let (buffer, _) = BuilderGroup::buffer_of(mc, operands.get(0))?;
                Value::fixnum(buffer.chars(mc) as i64).expect("lengths are fixnums")
            }
            BuilderGroup::StringBufferToString => {
                let (buffer, builder) = BuilderGroup::buffer_of(mc, operands.get(0))?;
                let string = BuilderGroup::finished(mc, builder, buffer.bytes(mc) as usize, buffer.chars(mc) as usize, fuel)?;
                fuel.made(mc, string)
            }
        })
    }
}
