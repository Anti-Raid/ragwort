//! A plain binary format for values kept as bytes outside the arena, such as the shapes of
//! `syntax-case` patterns.
//!
//! A type that can be serialized implements [`Wire`]. `#[derive(Wire)]` generates the
//! implementation for a struct or an enum whose fields all implement [`Wire`]:
//!
//! ```text
//! #[derive(Wire)]
//! enum Capture {
//!     Register(u8),
//!     Spill { spill: u8, slot: u32 },
//! }
//! ```
//!
//! # The form
//!
//! - A number is written as its bytes, least significant first.
//! - A struct is written as its fields in order.
//! - An enum is written as the index of its variant, as a `u16`, then the variant's fields.
//! - A sequence or a string is written as its length, as a `u32`, then its elements or bytes.
//!
//! The format is not self-describing: the bytes do not record their type. A reader must read
//! the same types that were written, and the same build must have written them. To check this,
//! [`Wire::SHAPE`] changes when a type's fields change, so bytes can be stamped with the shapes
//! of the types they hold. A derived shape mixes in the shapes of its field types transitively.
//! It skips a field whose type names the type itself, which would otherwise be a cycle in const
//! evaluation.

#[cfg(test)]
#[path = "tests/wire.rs"]
mod tests;

use std::any::Any;
use std::ops::Range;

/// The maximum nesting depth of the values that a reader accepts. The limit keeps malformed
/// bytes from overflowing the reader's stack.
const DEPTH: u32 = 512;

/// The error for bytes that are not a valid encoding of the type being read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;

#[derive(Default)]
pub struct Writer {
    bytes: Vec<u8>,
}

impl Writer {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    pub fn u16(&mut self, value: u16) {
        self.bytes.extend(value.to_le_bytes());
    }

    pub fn u32(&mut self, value: u32) {
        self.bytes.extend(value.to_le_bytes());
    }

    pub fn u64(&mut self, value: u64) {
        self.bytes.extend(value.to_le_bytes());
    }

    /// Writes the length of `bytes`, then `bytes`.
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.length(bytes.len());
        self.bytes.extend(bytes);
    }

    /// Writes the length of a sequence, as a `u32`.
    ///
    /// # Panics
    ///
    /// Panics if `len` is more than `u32::MAX`. No sequence that an arena holds is that long.
    pub fn length(&mut self, len: usize) {
        self.u32(u32::try_from(len).expect("a sequence shorter than 2^32"));
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    pub fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

/// A cursor over the bytes being read, with a context value for the types that need one to be
/// read. For example, a host function is looked up by its name in a table in the context.
pub struct Reader<'a> {
    bytes: &'a [u8],
    context: &'a dyn Any,
    depth: u32,
}

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8], context: &'a dyn Any) -> Self {
        Self { bytes, context, depth: 0 }
    }

    fn take<const N: usize>(&mut self) -> Result<[u8; N], Malformed> {
        let (taken, rest) = self.bytes.split_first_chunk::<N>().ok_or(Malformed)?;
        self.bytes = rest;
        Ok(*taken)
    }

    pub fn u8(&mut self) -> Result<u8, Malformed> {
        Ok(u8::from_le_bytes(self.take()?))
    }

    pub fn u16(&mut self) -> Result<u16, Malformed> {
        Ok(u16::from_le_bytes(self.take()?))
    }

    pub fn u32(&mut self) -> Result<u32, Malformed> {
        Ok(u32::from_le_bytes(self.take()?))
    }

    pub fn u64(&mut self) -> Result<u64, Malformed> {
        Ok(u64::from_le_bytes(self.take()?))
    }

    /// Reads the bytes that [`Writer::bytes`] wrote.
    pub fn bytes(&mut self) -> Result<&'a [u8], Malformed> {
        let len = self.u32()? as usize;
        let (taken, rest) = self.bytes.split_at_checked(len).ok_or(Malformed)?;
        self.bytes = rest;
        Ok(taken)
    }

    /// Reads the length of a sequence. Fails if the length is greater than the number of bytes left, because the remaining bytes could not hold that many elements.
    pub fn length(&mut self) -> Result<usize, Malformed> {
        let len = self.u32()? as usize;
        if len > self.bytes.len() {
            return Err(Malformed);
        }
        Ok(len)
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Returns the number of bytes not read yet.
    pub fn remaining(&self) -> usize {
        self.bytes.len()
    }

    /// Returns the context that the reader was created with. Fails if the context is not a `T`.
    pub fn context<T: Any>(&self) -> Result<&'a T, Malformed> {
        self.context.downcast_ref().ok_or(Malformed)
    }

    /// Reads a value that is nested inside another value, by calling `read`. Fails if the nesting exceeds the reader's depth limit.
    pub fn inner<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T, Malformed>) -> Result<T, Malformed> {
        if self.depth == DEPTH {
            return Err(Malformed);
        }
        self.depth += 1;
        let value = read(self);
        self.depth -= 1;
        value
    }
}

/// Returns the 64-bit FNV-1a hash of `text`, for [`Wire::SHAPE`].
pub const fn shape_of(text: &str) -> u64 {
    let bytes = text.as_bytes();
    let mut hash = 0xCBF2_9CE4_8422_2325u64;
    let mut i = 0;
    while i < bytes.len() {
        hash = (hash ^ bytes[i] as u64).wrapping_mul(0x0000_0100_0000_01B3);
        i += 1;
    }
    hash
}

/// Combines two 64-bit hashes into one. The result changes if either input changes.
pub const fn mix(left: u64, right: u64) -> u64 {
    (left.rotate_left(23) ^ right).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// A type whose values can be serialized in the binary format of this module.
pub trait Wire: Sized {
    /// A hash that identifies the binary format of the type. It changes when the format changes.
    const SHAPE: u64;

    fn write(&self, out: &mut Writer);

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed>;
}

macro_rules! numbers {
    ($($ty:ident as $as:ident),*) => {$(
        impl Wire for $ty {
            const SHAPE: u64 = shape_of(stringify!($ty));

            fn write(&self, out: &mut Writer) {
                out.$as(*self as $as);
            }

            fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
                Ok(input.$as()? as $ty)
            }
        }
    )*};
}

numbers!(u8 as u8, u16 as u16, u32 as u32, u64 as u64, i8 as u8, i16 as u16, i32 as u32, i64 as u64);

impl Wire for bool {
    const SHAPE: u64 = shape_of("bool");

    fn write(&self, out: &mut Writer) {
        out.u8(u8::from(*self));
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        match input.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Malformed),
        }
    }
}

impl Wire for String {
    const SHAPE: u64 = shape_of("String");

    fn write(&self, out: &mut Writer) {
        out.bytes(self.as_bytes());
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok(std::str::from_utf8(input.bytes()?).map_err(|_| Malformed)?.to_string())
    }
}

impl Wire for Box<str> {
    const SHAPE: u64 = shape_of("Box<str>");

    fn write(&self, out: &mut Writer) {
        out.bytes(self.as_bytes());
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok(String::read(input)?.into_boxed_str())
    }
}

impl<T: Wire> Wire for Option<T> {
    const SHAPE: u64 = mix(shape_of("Option"), T::SHAPE);

    fn write(&self, out: &mut Writer) {
        match self {
            None => out.u8(0),
            Some(value) => {
                out.u8(1);
                value.write(out);
            }
        }
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        match input.u8()? {
            0 => Ok(None),
            1 => Ok(Some(T::read(input)?)),
            _ => Err(Malformed),
        }
    }
}

impl<T: Wire> Wire for Vec<T> {
    const SHAPE: u64 = mix(shape_of("Vec"), T::SHAPE);

    fn write(&self, out: &mut Writer) {
        out.length(self.len());
        self.iter().for_each(|item| item.write(out));
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        let len = input.length()?;
        let mut items = Vec::with_capacity(len);
        for _ in 0..len {
            items.push(input.inner(T::read)?);
        }
        Ok(items)
    }
}

impl<T: Wire> Wire for Box<[T]> {
    const SHAPE: u64 = mix(shape_of("Box<[]>"), T::SHAPE);

    fn write(&self, out: &mut Writer) {
        out.length(self.len());
        self.iter().for_each(|item| item.write(out));
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok(Vec::read(input)?.into_boxed_slice())
    }
}

impl<T: Wire> Wire for Box<T> {
    const SHAPE: u64 = mix(shape_of("Box"), T::SHAPE);

    fn write(&self, out: &mut Writer) {
        (**self).write(out);
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok(Box::new(input.inner(T::read)?))
    }
}

impl<T: Wire, const N: usize> Wire for [T; N] {
    const SHAPE: u64 = mix(mix(shape_of("array"), N as u64), T::SHAPE);

    fn write(&self, out: &mut Writer) {
        self.iter().for_each(|item| item.write(out));
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        let mut items = Vec::with_capacity(N);
        for _ in 0..N {
            items.push(input.inner(T::read)?);
        }
        items.try_into().map_err(|_| Malformed)
    }
}

impl<T: Wire> Wire for Range<T> {
    const SHAPE: u64 = mix(shape_of("Range"), T::SHAPE);

    fn write(&self, out: &mut Writer) {
        self.start.write(out);
        self.end.write(out);
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok(T::read(input)?..T::read(input)?)
    }
}

impl<A: Wire, B: Wire> Wire for (A, B) {
    const SHAPE: u64 = mix(shape_of("pair"), mix(A::SHAPE, B::SHAPE));

    fn write(&self, out: &mut Writer) {
        self.0.write(out);
        self.1.write(out);
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok((A::read(input)?, B::read(input)?))
    }
}

/// An immediate, which is a value that refers to no object, is written as its value word.
impl Wire for crate::gc::Immediate {
    const SHAPE: u64 = shape_of("Immediate");

    fn write(&self, out: &mut Writer) {
        out.u64(self.value().to_bits());
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        crate::gc::Value::from_bits(input.u64()?).immediate().ok_or(Malformed)
    }
}

impl Wire for () {
    const SHAPE: u64 = shape_of("()");

    fn write(&self, _: &mut Writer) {}

    fn read(_: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok(())
    }
}

macro_rules! places {
    ($ty:ty: $($variant:ident),*) => {
        impl Wire for $ty {
            const SHAPE: u64 = shape_of(stringify!($ty $($variant)*));

            fn write(&self, out: &mut Writer) {
                let places = [$(Self::$variant),*];
                let place = places.iter().position(|place| place == self).expect("every variant is listed");
                out.u8(place as u8);
            }

            fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
                [$(Self::$variant),*].get(usize::from(input.u8()?)).copied().ok_or(Malformed)
            }
        }
    };
}

places!(ragwort_common_num::NumError: DivideByZero, NoExactValue, NotInteger);
places!(ragwort_common_string::StrError: OutOfRange, TooLong, NotUtf8);
places!(ragwort_common_shared::Expected: Boolean, Char, Integer, I8, I16, I32, I64, I128, U8, U16, U32, U64, U128, Real, Number, String,
    Symbol, Keyword, List, Pair, Vector, Table, Struct, Procedure, Bytevector, Coroutine, Box, StringCursor, StringBuilder, StringBuffer,
    Error, Syntax, StructType, WeakRef, EphemeronTable, External, Other);

// The shared crate depends on no crate of Ragwort, so the shared types that images store are written here.

impl Wire for ragwort_common_shared::Argument {
    const SHAPE: u64 = mix(shape_of("Argument position expected element"), ragwort_common_shared::Expected::SHAPE);

    fn write(&self, out: &mut Writer) {
        out.u8(self.position);
        self.expected.write(out);
        self.element.write(out);
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        let position = input.u8()?;
        let expected = Wire::read(input)?;
        let element = Wire::read(input)?;
        Ok(Self { position, expected, element })
    }
}

impl Wire for ragwort_common_shared::ExpectedArity {
    const SHAPE: u64 = shape_of("ExpectedArity Exactly Range AtLeast Even OneOf");

    fn write(&self, out: &mut Writer) {
        use ragwort_common_shared::ExpectedArity;
        match *self {
            ExpectedArity::Exactly(count) => {
                out.u8(0);
                count.write(out);
            }
            ExpectedArity::Range { min, max } => {
                out.u8(1);
                min.write(out);
                max.write(out);
            }
            ExpectedArity::AtLeast(min) => {
                out.u8(2);
                min.write(out);
            }
            ExpectedArity::Even => out.u8(3),
            ExpectedArity::OneOf { counts, at_least } => {
                out.u8(4);
                counts.write(out);
                at_least.write(out);
            }
        }
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        use ragwort_common_shared::ExpectedArity;
        Ok(match input.u8()? {
            0 => ExpectedArity::Exactly(Wire::read(input)?),
            1 => ExpectedArity::Range { min: Wire::read(input)?, max: Wire::read(input)? },
            2 => ExpectedArity::AtLeast(Wire::read(input)?),
            3 => ExpectedArity::Even,
            4 => ExpectedArity::OneOf { counts: Wire::read(input)?, at_least: Wire::read(input)? },
            _ => return Err(Malformed),
        })
    }
}

/// The faults that carry no data, by their tags. The four that carry data take the tags after them.
const PLAIN_FAULTS: [ragwort_common_shared::Fault; 22] = {
    use ragwort_common_shared::Fault::*;
    [
        Malformed, OutOfMemory, WrongType, OutOfRange, Immutable, Arity, NotProcedure, Unbound, Finished, OutOfFuel, Error, NotPending,
        Syntax, ValueCount, ContinuationUsed, NoField, NoCoroutine, Cancelled, CheckedField, NotBuilt, NeedsCollection, ImproperList,
    ]
};

/// The tags of the faults that carry data.
const NUM_FAULT: u8 = PLAIN_FAULTS.len() as u8;
const STR_FAULT: u8 = NUM_FAULT + 1;
const WRONG_ARGUMENT_FAULT: u8 = NUM_FAULT + 2;
const ARGUMENT_OUT_OF_RANGE_FAULT: u8 = NUM_FAULT + 3;

impl Wire for ragwort_common_shared::Fault {
    const SHAPE: u64 = mix(
        shape_of(
            "Fault Malformed OutOfMemory WrongType OutOfRange Immutable Arity NotProcedure Unbound Finished OutOfFuel Error NotPending \
             Syntax ValueCount ContinuationUsed NoField NoCoroutine Cancelled CheckedField NotBuilt NeedsCollection ImproperList \
             Num Str WrongArgument ArgumentOutOfRange",
        ),
        mix(ragwort_common_shared::Argument::SHAPE, mix(ragwort_common_num::NumError::SHAPE, ragwort_common_string::StrError::SHAPE)),
    );

    fn write(&self, out: &mut Writer) {
        use ragwort_common_shared::Fault;
        match *self {
            Fault::Num(error) => {
                out.u8(NUM_FAULT);
                error.write(out);
            }
            Fault::Str(error) => {
                out.u8(STR_FAULT);
                error.write(out);
            }
            Fault::WrongArgument(argument) => {
                out.u8(WRONG_ARGUMENT_FAULT);
                argument.write(out);
            }
            Fault::ArgumentOutOfRange(argument) => {
                out.u8(ARGUMENT_OUT_OF_RANGE_FAULT);
                argument.write(out);
            }
            // The match lists every fault, so a new one cannot be missed here. A test checks it against `PLAIN_FAULTS`.
            Fault::Malformed => out.u8(0),
            Fault::OutOfMemory => out.u8(1),
            Fault::WrongType => out.u8(2),
            Fault::OutOfRange => out.u8(3),
            Fault::Immutable => out.u8(4),
            Fault::Arity => out.u8(5),
            Fault::NotProcedure => out.u8(6),
            Fault::Unbound => out.u8(7),
            Fault::Finished => out.u8(8),
            Fault::OutOfFuel => out.u8(9),
            Fault::Error => out.u8(10),
            Fault::NotPending => out.u8(11),
            Fault::Syntax => out.u8(12),
            Fault::ValueCount => out.u8(13),
            Fault::ContinuationUsed => out.u8(14),
            Fault::NoField => out.u8(15),
            Fault::NoCoroutine => out.u8(16),
            Fault::Cancelled => out.u8(17),
            Fault::CheckedField => out.u8(18),
            Fault::NotBuilt => out.u8(19),
            Fault::NeedsCollection => out.u8(20),
            Fault::ImproperList => out.u8(21),
        }
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        use ragwort_common_shared::Fault;
        let tag = input.u8()?;
        if let Some(plain) = PLAIN_FAULTS.get(usize::from(tag)) {
            return Ok(*plain);
        }
        Ok(match tag {
            NUM_FAULT => Fault::Num(Wire::read(input)?),
            STR_FAULT => Fault::Str(Wire::read(input)?),
            WRONG_ARGUMENT_FAULT => Fault::WrongArgument(Wire::read(input)?),
            ARGUMENT_OUT_OF_RANGE_FAULT => Fault::ArgumentOutOfRange(Wire::read(input)?),
            _ => return Err(Malformed),
        })
    }
}

/// A prebuilt module stores the flags of the host calls that it calls.
impl Wire for ragwort_common_shared::HostFlags {
    const SHAPE: u64 = shape_of("HostFlags");

    fn write(&self, out: &mut Writer) {
        out.u8(self.bits());
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        ragwort_common_shared::HostFlags::from_bits(input.u8()?).ok_or(Malformed)
    }
}
