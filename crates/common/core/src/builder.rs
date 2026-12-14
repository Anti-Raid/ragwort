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
//!
//! The VM's intrinsics and the Wasm runtime both use these operations. Each charges work through its own [`Meter`].

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::string::{self, FLAT_MAX, Host, Packed, PackedMut, StrError, Strings, Units, UnitsMut};

use crate::objects::{StringBuffer, StringBufferFields, StringBuilder, StringBuilderFields};
use crate::{Fault, Fuel};

/// Charges for work that grows with the input, such as copying a builder.
pub trait Meter {
    /// Charges `work` units, or fails once the allowance is spent.
    fn spend_work(&mut self, mc: &Mutation<'_>, work: u64) -> Result<(), Fault>;
}

impl Meter for Fuel {
    #[inline]
    fn spend_work(&mut self, mc: &Mutation<'_>, work: u64) -> Result<(), Fault> {
        Fuel::spend_work(self, mc, work)
    }
}

/// String builder and string buffer operations: `Builders(mc).add(...)`.
#[derive(Clone, Copy)]
pub struct Builders<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Builders<'_, 'gc> {
    /// Returns a new empty builder with room for `bytes` bytes, at most [`FLAT_MAX`].
    #[inline]
    pub fn make_builder(self, bytes: usize) -> Result<Gc<'gc, StringBuilder>, Fault> {
        let bytes = bytes.min(FLAT_MAX);
        Ok(StringBuilder::new(self.0, 0, bytes.div_ceil(8).max(1), 0)?)
    }

    /// Returns a new empty buffer with room for `bytes` bytes, at most [`FLAT_MAX`].
    #[inline]
    pub fn make_buffer(self, bytes: usize) -> Result<Gc<'gc, StringBuffer>, Fault> {
        let builder = self.make_builder(bytes)?;
        Ok(StringBuffer::new(self.0, Some(builder), 0, 0)?)
    }

    /// Appends character or string `added` to the first `length` bytes of `builder`. Returns `None` if the result is in `builder`, because
    /// `length` is all it holds and it has room. Returns the new builder that holds the result otherwise.
    #[inline]
    pub fn add<M: Meter>(self, builder: Gc<'gc, StringBuilder>, length: usize, added: Value<'gc>, meter: &mut M) -> Result<Option<Gc<'gc, StringBuilder>>, Fault> {
        let mc = self.0;
        let end = length + self.bytes_of(added)?;
        if end > FLAT_MAX {
            return Err(Fault::Str(StrError::TooLong));
        }
        let fresh = if length == builder.written(mc) as usize && end <= 8 * builder.items(mc).len() {
            None
        } else {
            Some(self.grown(builder, length, end, meter)?)
        };
        let target = fresh.unwrap_or(builder);
        self.append(target, length, end, added);
        target.set_written(mc, end as u64);
        Ok(fresh)
    }

    /// Returns the string of the first `length` bytes of `builder`, which are `chars` characters.
    #[inline]
    pub fn finished<M: Meter>(self, builder: Gc<'gc, StringBuilder>, length: usize, chars: usize, meter: &mut M) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        meter.spend_work(mc, length as u64)?;
        let units = Units::Packed(Packed::new(builder.items(mc).words(), length));
        Ok(Strings::new(mc).flat(length, chars, |mut out| out.copy_from(units))?.value())
    }

    /// Returns the string of the first `length` bytes of `builder`.
    #[inline]
    pub fn builder_to_string<M: Meter>(self, builder: Gc<'gc, StringBuilder>, length: usize, meter: &mut M) -> Result<Value<'gc>, Fault> {
        let units = Units::Packed(Packed::new(builder.items(self.0).words(), length));
        self.finished(builder, length, units.count_chars(), meter)
    }

    /// Appends character or string `added` to `buffer`.
    #[inline]
    pub fn buffer_add<M: Meter>(self, buffer: Gc<'gc, StringBuffer>, added: Value<'gc>, meter: &mut M) -> Result<(), Fault> {
        let mc = self.0;
        let builder = buffer.builder(mc).ok_or(Fault::Malformed)?;
        let length = buffer.bytes(mc) as usize;
        let chars = self.chars_of(added)?;
        let target = match self.add(builder, length, added, meter)? {
            Some(fresh) => {
                buffer.set_builder(mc, Some(fresh));
                fresh
            }
            None => builder,
        };
        buffer.set_bytes(mc, target.written(mc));
        buffer.set_chars(mc, buffer.chars(mc) + chars as u64);
        Ok(())
    }

    /// Returns the string of the characters in `buffer`. The buffer can still be added to. That does not change the string.
    #[inline]
    pub fn buffer_to_string<M: Meter>(self, buffer: Gc<'gc, StringBuffer>, meter: &mut M) -> Result<Value<'gc>, Fault> {
        let builder = buffer.builder(self.0).ok_or(Fault::Malformed)?;
        self.finished(builder, buffer.bytes(self.0) as usize, buffer.chars(self.0) as usize, meter)
    }

    /// Returns `value` as a string buffer.
    #[inline]
    pub fn buffer_of(self, value: Value<'gc>) -> Result<Gc<'gc, StringBuffer>, Fault> {
        value.downcast::<StringBuffer>(self.0).ok_or(Fault::WrongType)
    }

    /// Returns the number of characters of character or string `value`.
    #[inline]
    pub fn chars_of(self, value: Value<'gc>) -> Result<usize, Fault> {
        if value.as_char().is_some() {
            return Ok(1);
        }
        let strings = Strings::new(self.0);
        let text = strings.string(value).ok_or(Fault::WrongType)?;
        Ok(string::len(&strings, text))
    }

    /// Returns `value` as a string builder.
    #[inline]
    pub fn builder_of(self, value: Value<'gc>) -> Result<Gc<'gc, StringBuilder>, Fault> {
        value.downcast::<StringBuilder>(self.0).ok_or(Fault::WrongType)
    }

    /// Returns `length`, which must be at most the number of bytes that `builder` holds, and at the start of a character.
    #[inline]
    pub fn length_in(self, builder: Gc<'gc, StringBuilder>, length: usize) -> Result<usize, Fault> {
        let mc = self.0;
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
    #[inline]
    pub fn bytes_of(self, value: Value<'gc>) -> Result<usize, Fault> {
        if let Some(character) = value.as_char() {
            return Ok(character.len_utf8());
        }
        let strings = Strings::new(self.0);
        let text = strings.string(value).ok_or(Fault::WrongType)?;
        Ok(string::byte_len(&strings, text))
    }

    /// Returns a new builder with room for at least `end` bytes, which holds the first `length` bytes of `builder`.
    fn grown<M: Meter>(self, builder: Gc<'gc, StringBuilder>, length: usize, end: usize, meter: &mut M) -> Result<Gc<'gc, StringBuilder>, Fault> {
        let mc = self.0;
        let room = end.max(2 * 8 * builder.items(mc).len()).min(FLAT_MAX);
        meter.spend_work(mc, length as u64)?;
        let fresh = StringBuilder::new(mc, 0, room.div_ceil(8), 0)?;
        let (from, to) = (builder.items(mc).words(), fresh.items(mc).words());
        for (source, target) in from.iter().zip(to).take(length.div_ceil(8)) {
            target.set(source.get());
        }
        Ok(fresh)
    }

    /// Writes character or string `value` to the bytes of `builder` from `length` up to `end`. `builder` has room for them.
    #[inline]
    fn append(self, builder: Gc<'gc, StringBuilder>, length: usize, end: usize, value: Value<'gc>) {
        let mc = self.0;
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
