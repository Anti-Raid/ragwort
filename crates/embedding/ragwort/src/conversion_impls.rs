//! [`FromValue`] and [`IntoValue`] for Rust's own types.
//!
//! - `bool`: only `#t` and `#f` convert. No other value counts as true or false here.
//! - `i8` to `i128` and `u8` to `u128`: only an exact integer converts, and one outside the range of the type is refused. `2.0` is
//!   not an exact integer.
//! - `f32` and `f64`: every real number converts, exact or not, to the nearest value of the type. A finite number that is too
//!   large for the type is refused.
//! - The handle types, such as [`Pair`] and [`Table`]: a value of the handle's kind converts, with nothing copied. A [`Number`]
//!   takes every number and an [`Other`] takes every value.
//! - [`Value`] itself: every value converts, as it is.
//! - `String` and `&str`: text converts to a string, which holds a copy of it. Only a string converts to a `String`, which
//!   is a copy of its text. No value converts to a `&str`: [`RagwortString::text`] borrows the text of a string.
//!
//! No conversion here counts as work of the run it happens in. [`Charged`](crate::Charged) is what charges for one.

use ragwort_static_types::{
    BoxRef, Bytevector, Coroutine, EphemeronTable, ErrorObject, External, Keyword, Number, Other, Pair, Procedure, PromptTag, RagwortString, StringBuffer, StringBuilder,
    StringCursor, Struct, StructType, Symbol, Syntax, Table, Value, Vector, WeakRef,
};
use ragwort_types::gc::Handle;
use ragwort_types::num::bigint::{DIGIT_BITS, Digit, Digits};
use ragwort_types::num::{Host, IntView, Ints, Nums, Reals};
use ragwort_types::string::{self as text, Strings};
use ragwort_vm::{Expected, Fault};

use crate::gc::{self, Mutation};
use crate::{Chargeable, ConversionContext, ConversionError, Error, FromValue, IntoValue, Ragwort};

#[cfg(test)]
#[path = "tests/conversion_impls.rs"]
mod tests;

impl FromValue for bool {
    fn from_value(value: Value, _: &Ragwort) -> Result<Self, Error> {
        match value {
            Value::Boolean(flag) => Ok(flag),
            _ => Err(ConversionError::wrong_type(Expected::Boolean).into()),
        }
    }

    fn from_gc_value<'gc>(_: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        if value == gc::Value::TRUE {
            Ok(true)
        } else if value == gc::Value::FALSE {
            Ok(false)
        } else {
            Err(ConversionError::wrong_type(Expected::Boolean))
        }
    }
}

impl IntoValue for bool {
    fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
        Ok(Value::Boolean(self))
    }

    fn into_gc_value<'gc>(self, _: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        if self {
            Ok(gc::Value::TRUE)
        } else {
            Ok(gc::Value::FALSE)
        }
    }
}

/// An exact integer on its way between a value and a type of Rust, as a sign and a magnitude. It holds every value of an `i128`
/// and of a `u128`.
#[derive(Clone, Copy)]
struct IntBuilder {
    negative: bool,
    magnitude: u128,
}

impl IntBuilder {
    fn signed(integer: i128) -> Self {
        IntBuilder { negative: integer < 0, magnitude: integer.unsigned_abs() }
    }

    fn unsigned(integer: u128) -> Self {
        IntBuilder { negative: false, magnitude: integer }
    }

    /// Returns the exact integer `value`. An integer whose magnitude takes more than 128 bits is out of the range `expected`.
    fn of<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>, expected: Expected) -> Result<Self, ConversionError> {
        if let Some(integer) = value.as_fixnum() {
            return Ok(Self::signed(i128::from(integer)));
        }
        let nums = Nums::unmetered(mc);
        let Some(integer) = nums.integer(value) else { return Err(ConversionError::wrong_type(expected)) };
        match nums.view(integer) {
            IntView::Small(small) => Ok(Self::signed(i128::from(small))),
            IntView::Big { negative, digits } => match digits.len() {
                1 => Ok(IntBuilder { negative, magnitude: u128::from(digits.at(0)) }),
                2 => Ok(IntBuilder { negative, magnitude: u128::from(digits.at(0)) | u128::from(digits.at(1)) << DIGIT_BITS }),
                _ => Err(ConversionError::out_of_range(expected)),
            },
        }
    }

    /// Returns the exact integer of a static value. See [`IntBuilder::of`].
    fn of_static(value: &Value, ragwort: &Ragwort, expected: Expected) -> Result<Self, Error> {
        match value {
            Value::Integer(integer) => Ok(Self::signed(i128::from(*integer))),
            // An integer outside the range of an `i64` is a number object.
            Value::Number(number) => ragwort.raw().step(|mc| {
                let value = number.value(mc)?;
                Ok(IntBuilder::of(mc, value, expected)?)
            })?,
            _ => Err(ConversionError::wrong_type(expected).into()),
        }
    }

    /// Returns the integer as a type of Rust, or the error of an integer outside the range `expected`.
    fn fit<Integer: TryFrom<i128> + TryFrom<u128>>(self, expected: Expected) -> Result<Integer, ConversionError> {
        let fitted = if self.negative {
            match 0_i128.checked_sub_unsigned(self.magnitude) {
                Some(signed) => Integer::try_from(signed).ok(),
                None => None,
            }
        } else {
            Integer::try_from(self.magnitude).ok()
        };
        match fitted {
            Some(fitted) => Ok(fitted),
            None => Err(ConversionError::out_of_range(expected)),
        }
    }

    /// Returns the integer as an `i64`, if it fits.
    fn small(self) -> Option<i64> {
        let magnitude = u64::try_from(self.magnitude).ok()?;
        if self.negative {
            0_i64.checked_sub_unsigned(magnitude)
        } else {
            i64::try_from(magnitude).ok()
        }
    }

    /// Returns the integer as a value of the arena. An integer outside the fixnum range is allocated.
    fn value<'gc>(self, mc: &Mutation<'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        if let Some(small) = self.small()
            && let Some(value) = gc::Value::fixnum(small)
        {
            return Ok(value);
        }
        let mut digits = [self.magnitude as Digit, (self.magnitude >> DIGIT_BITS) as Digit];
        match Ints(&Nums::unmetered(mc)).from_digits(self.negative, Digits::of_mut(&mut digits)) {
            Ok(made) => Ok(made.value()),
            Err(_) => Err(Fault::OutOfMemory.into()),
        }
    }

    /// Returns the integer as a static value. An integer outside the range of an `i64` becomes a number object.
    fn static_value(self, ragwort: &Ragwort) -> Result<Value, Error> {
        if let Some(small) = self.small() {
            return Ok(Value::Integer(small));
        }
        ragwort.raw().step(|mc| {
            let value = self.value(mc)?;
            Ok(Value::from_gc(mc, value)?)
        })?
    }
}

macro_rules! integers {
    ($($integer:ty => $expected:ident from $made:ident,)*) => {$(
        impl FromValue for $integer {
            fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error> {
                let integer = IntBuilder::of_static(&value, ragwort, Expected::$expected)?;
                Ok(integer.fit(Expected::$expected)?)
            }

            fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
                IntBuilder::of(context.mc(), value, Expected::$expected)?.fit(Expected::$expected)
            }
        }

        impl IntoValue for $integer {
            fn into_value(self, ragwort: &Ragwort) -> Result<Value, Error> {
                IntBuilder::$made(self.into()).static_value(ragwort)
            }

            fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
                IntBuilder::$made(self.into()).value(context.mc())
            }
        }
    )*};
}

integers! {
    i8 => I8 from signed,
    i16 => I16 from signed,
    i32 => I32 from signed,
    i64 => I64 from signed,
    i128 => I128 from signed,
    u8 => U8 from unsigned,
    u16 => U16 from unsigned,
    u32 => U32 from unsigned,
    u64 => U64 from unsigned,
    u128 => U128 from unsigned,
}

/// Real numbers as an `f64`.
struct FloatBuilder;

impl FloatBuilder {
    /// Returns the `f64` of an exact number, which is finite. An infinity means that the number is too large for an `f64`.
    fn finite(float: f64) -> Result<f64, ConversionError> {
        if float.is_infinite() {
            Err(ConversionError::out_of_range(Expected::Real))
        } else {
            Ok(float)
        }
    }

    /// Returns the `f64` nearest to the real number `value`.
    fn of<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<f64, ConversionError> {
        if let Some(float) = value.as_flonum(mc) {
            return Ok(float);
        }
        if let Some(integer) = value.as_fixnum() {
            return Ok(integer as f64);
        }
        // A long fraction takes a division. The run does not pay for it.
        let nums = Nums::unmetered(mc);
        let Some(real) = nums.real(value) else { return Err(ConversionError::wrong_type(Expected::Real)) };
        match Reals(&nums).to_f64(real) {
            Ok(float) => FloatBuilder::finite(float),
            Err(_) => Err(Fault::OutOfMemory.into()),
        }
    }

    /// Returns the `f64` nearest to the real number of a static value.
    fn of_static(value: &Value, ragwort: &Ragwort) -> Result<f64, Error> {
        match value {
            Value::Float(float) => Ok(*float),
            Value::Integer(integer) => Ok(*integer as f64),
            Value::Number(number) => ragwort.raw().step(|mc| {
                let value = number.value(mc)?;
                Ok(FloatBuilder::of(mc, value)?)
            })?,
            _ => Err(ConversionError::wrong_type(Expected::Real).into()),
        }
    }

    /// Returns the `f32` nearest to `float`. A finite number that is too large for an `f32` is out of range.
    fn narrow(float: f64) -> Result<f32, ConversionError> {
        let narrow = float as f32;
        if narrow.is_infinite() && float.is_finite() {
            Err(ConversionError::out_of_range(Expected::Real))
        } else {
            Ok(narrow)
        }
    }

    /// Returns `float` as a value of the arena. A flonum that does not fit in a value word is allocated.
    fn value<'gc>(mc: &Mutation<'gc>, float: f64) -> Result<gc::Value<'gc>, ConversionError> {
        match gc::Value::flonum(mc, float) {
            Ok(value) => Ok(value),
            Err(_) => Err(Fault::OutOfMemory.into()),
        }
    }
}

impl FromValue for f64 {
    fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error> {
        FloatBuilder::of_static(&value, ragwort)
    }

    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        FloatBuilder::of(context.mc(), value)
    }
}

impl IntoValue for f64 {
    fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
        Ok(Value::Float(self))
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        FloatBuilder::value(context.mc(), self)
    }
}

impl FromValue for f32 {
    fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error> {
        Ok(FloatBuilder::narrow(FloatBuilder::of_static(&value, ragwort)?)?)
    }

    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        FloatBuilder::narrow(FloatBuilder::of(context.mc(), value)?)
    }
}

impl IntoValue for f32 {
    fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
        Ok(Value::Float(f64::from(self)))
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        FloatBuilder::value(context.mc(), f64::from(self))
    }
}

// identity
impl FromValue for Value {
    fn from_value(value: Value, _: &Ragwort) -> Result<Self, Error> {
        Ok(value)
    }

    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        match Value::from_gc(context.mc(), value) {
            Ok(value) => Ok(value),
            Err(_) => Err(Fault::OutOfMemory.into()),
        }
    }
}

// identity
impl IntoValue for Value {
    fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
        Ok(self)
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        match self.to_gc(context.mc()) {
            Ok(value) => Ok(value),
            Err(error) => Err(Error::from(error).into()),
        }
    }
}

/// The steps that the conversions of text need.
struct TextBuilder;

impl TextBuilder {
    /// Returns a copy of the text of `value`, which must be a string.
    fn copied<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<String, ConversionError> {
        let strings = Strings::unmetered(mc);
        let Some(string) = strings.string(value) else {
            return Err(ConversionError::wrong_type(Expected::String));
        };
        Ok(text::to_string(&strings, string))
    }

    /// Returns a string of the arena that holds a copy of `contents`.
    fn value<'gc>(mc: &Mutation<'gc>, contents: &str) -> Result<gc::Value<'gc>, ConversionError> {
        match text::from_str(&Strings::unmetered(mc), contents) {
            Ok(string) => Ok(string.value()),
            Err(_) => Err(Fault::OutOfMemory.into()),
        }
    }

    /// Returns a string of `ragwort` that holds a copy of `contents`.
    fn static_value(ragwort: &Ragwort, contents: &str) -> Result<Value, Error> {
        ragwort.raw().step(|mc| Ok(Value::String(RagwortString::new(mc, contents)?)))?
    }
}

impl FromValue for String {
    fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error> {
        match value {
            Value::String(string) => ragwort.raw().step(|mc| {
                let value = string.value(mc)?;
                Ok(TextBuilder::copied(mc, value)?)
            })?,
            _ => Err(ConversionError::wrong_type(Expected::String).into()),
        }
    }

    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        TextBuilder::copied(context.mc(), value)
    }
}

impl Chargeable for String {
    fn work(&self) -> u64 {
        self.len() as u64
    }
}

impl IntoValue for String {
    fn into_value(self, ragwort: &Ragwort) -> Result<Value, Error> {
        TextBuilder::static_value(ragwort, &self)
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        TextBuilder::value(context.mc(), &self)
    }
}

impl IntoValue for &str {
    fn into_value(self, ragwort: &Ragwort) -> Result<Value, Error> {
        TextBuilder::static_value(ragwort, self)
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        TextBuilder::value(context.mc(), self)
    }
}

/// The steps that the conversions of handles need.
struct HandleBuilder;

impl HandleBuilder {
    /// Converts a static value inside a step, with the hidden method of `Converted`.
    fn of_static<Converted: FromValue>(value: &Value, ragwort: &Ragwort) -> Result<Converted, Error> {
        ragwort.raw().step(|mc| {
            let value = value.to_gc(mc)?;
            Ok(Converted::from_gc_value(&ConversionContext::new(mc, ragwort), value)?)
        })?
    }

    /// Returns the value of `handle` as a static value, in the variant of its kind.
    fn static_value(handle: &Handle, ragwort: &Ragwort) -> Result<Value, Error> {
        ragwort.raw().step(|mc| {
            let value = handle.get(mc)?;
            Ok(Value::from_gc(mc, value)?)
        })?
    }

    /// Returns the value of `handle` inside a step. Fails for a handle of an object of another arena.
    fn value<'gc>(handle: &Handle, mc: &Mutation<'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        match handle.get(mc) {
            Ok(value) => Ok(value),
            Err(foreign) => Err(Error::from(foreign).into()),
        }
    }
}

/// Each entry gives a handle type, its variant of [`Value`], and its kind in a message.
macro_rules! handles {
    ($($handle:ident => $variant:ident, $expected:ident;)*) => {$(
        impl FromValue for $handle {
            fn from_value(value: Value, _: &Ragwort) -> Result<Self, Error> {
                match value {
                    Value::$variant(handle) => Ok(handle),
                    _ => Err(ConversionError::wrong_type(Expected::$expected).into()),
                }
            }

            fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
                match $handle::of(context.mc(), value) {
                    Ok(Some(handle)) => Ok(handle),
                    Ok(None) => Err(ConversionError::wrong_type(Expected::$expected)),
                    Err(_) => Err(Fault::OutOfMemory.into()),
                }
            }
        }

        impl IntoValue for $handle {
            fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
                Ok(Value::$variant(self))
            }

            fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
                HandleBuilder::value(self.handle(), context.mc())
            }
        }
    )*};
}

handles! {
    RagwortString => String, String;
    Symbol => Symbol, Symbol;
    Keyword => Keyword, Keyword;
    Bytevector => Bytevector, Bytevector;
    Pair => Pair, Pair;
    Vector => Vector, Vector;
    Table => Table, Table;
    Struct => Struct, Struct;
    Procedure => Procedure, Procedure;
    Coroutine => Coroutine, Coroutine;
    External => External, External;
    BoxRef => Box, Box;
    StringBuilder => StringBuilder, StringBuilder;
    StringBuffer => StringBuffer, StringBuffer;
    PromptTag => PromptTag, PromptTag;
    ErrorObject => Error, Error;
    Syntax => Syntax, Syntax;
    StructType => StructType, StructType;
    WeakRef => WeakRef, WeakRef;
    EphemeronTable => EphemeronTable, EphemeronTable;
}

/// A [`Number`] takes every number. An integer that fits an `i64` and a flonum are plain data in a [`Value`], so their handle is
/// made in a step, and a `Number` goes back to the variant of its number.
impl FromValue for Number {
    fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error> {
        match value {
            Value::Number(number) => Ok(number),
            Value::Integer(_) | Value::Float(_) => HandleBuilder::of_static(&value, ragwort),
            _ => Err(ConversionError::wrong_type(Expected::Number).into()),
        }
    }

    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        match Number::of(context.mc(), value) {
            Ok(Some(number)) => Ok(number),
            Ok(None) => Err(ConversionError::wrong_type(Expected::Number)),
            Err(_) => Err(Fault::OutOfMemory.into()),
        }
    }
}

/// A handle of a number copies no digit, so its conversion did no work, however long the number is.
impl Chargeable for Number {
    fn work(&self) -> u64 {
        0
    }
}

impl IntoValue for Number {
    fn into_value(self, ragwort: &Ragwort) -> Result<Value, Error> {
        HandleBuilder::static_value(self.handle(), ragwort)
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        HandleBuilder::value(self.handle(), context.mc())
    }
}

/// An [`Other`] takes every value, and goes back to the variant of its value.
impl FromValue for Other {
    fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error> {
        match value {
            Value::Other(other) => Ok(other),
            _ => HandleBuilder::of_static(&value, ragwort),
        }
    }

    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        match Other::of(context.mc(), value) {
            Ok(Some(other)) => Ok(other),
            Ok(None) => Err(ConversionError::wrong_type(Expected::Other)),
            Err(_) => Err(Fault::OutOfMemory.into()),
        }
    }
}

impl IntoValue for Other {
    fn into_value(self, ragwort: &Ragwort) -> Result<Value, Error> {
        HandleBuilder::static_value(self.handle(), ragwort)
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        HandleBuilder::value(self.handle(), context.mc())
    }
}

/// A string cursor is plain data, so it needs no step.
impl FromValue for StringCursor {
    fn from_value(value: Value, _: &Ragwort) -> Result<Self, Error> {
        match value {
            Value::StringCursor(cursor) => Ok(cursor),
            _ => Err(ConversionError::wrong_type(Expected::StringCursor).into()),
        }
    }

    fn from_gc_value<'gc>(_: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        match StringCursor::of(value) {
            Some(cursor) => Ok(cursor),
            None => Err(ConversionError::wrong_type(Expected::StringCursor)),
        }
    }
}

impl IntoValue for StringCursor {
    fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
        Ok(Value::StringCursor(self))
    }

    fn into_gc_value<'gc>(self, _: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        Ok(self.value())
    }
}
