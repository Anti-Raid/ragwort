//! The conversions between Rust values and the values of a [`Ragwort`].

use std::borrow::Borrow;
use std::fmt;

use ragwort_static_types::Value;
use ragwort_vm::{Equality, Expected, Fault};

use crate::gc::{self, Mutation};
use crate::{Error, HandleError, Ragwort};

/// A Rust type that a [`Value`] converts to.
pub trait FromValue: Sized {
    /// Converts `value`, a value of `ragwort`.
    fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error>;

    /// Converts a value of the arena inside a step. The default makes a [`Value`], which costs a handle for an object.
    #[doc(hidden)]
    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        let value = Value::from_gc(context.mc(), value).map_err(|_| ConversionError::from(Fault::OutOfMemory))?;
        Self::from_value(value, context.ragwort()).map_err(ConversionError::from)
    }
}

/// A Rust type that converts to a [`Value`].
pub trait IntoValue: Sized {
    /// Converts the value to a value of `ragwort`.
    fn into_value(self, ragwort: &Ragwort) -> Result<Value, Error>;

    /// Converts to a value of the arena inside a step. The default goes through a [`Value`].
    #[doc(hidden)]
    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        let value = self.into_value(context.ragwort())?;
        Ok(value.to_gc(context.mc()).map_err(Error::from)?)
    }
}

/// A Rust type whose conversion from a value does work that grows with the value, such as the copy of a string's text.
///
/// A conversion charges no fuel by itself, in either direction. [`Charged`] charges what this trait says.
pub trait Chargeable {
    /// Returns the work of converting `self` from or to a value, in units of work: about one for each byte that is copied.
    /// 1,024 units are one unit of fuel.
    fn work(&self) -> u64;
}

/// A `T` whose conversion from or to a value counts against the fuel of the run it happens in.
///
/// A script can pass a long string to a host function again and again. Each call copies the text, at the price of one call. A
/// host function that takes a `Charged<String>` makes the script pay for each copy. The conversion fails with
/// [`Error::OutOfFuel`] when the run's fuel cannot pay. A value is converted to a `T` first, so the last such conversion of a
/// run can go over the fuel by its own work. A `T` is paid for before it is converted to a value.
///
/// A comparison of a charged value counts in the same way. See [`Charged::equal`] and [`Ragwort::equal`].
///
/// Nothing is charged while no run is in progress.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Charged<T>(pub T);

impl<T: Borrow<Value>> Charged<T> {
    /// Compares as [`Value::eqv`] does, and counts the comparison as work of the run in progress. Fails with
    /// [`HandleError::OutOfFuel`] when the run's fuel cannot pay.
    pub fn eqv(&self, mc: &Mutation<'_>, other: &Value) -> Result<bool, HandleError> {
        ChargedComparison::Eqv.of(mc, self.0.borrow(), other)
    }

    /// Compares as [`Value::equal`] does, and counts the comparison as work of the run in progress. Fails with
    /// [`HandleError::OutOfFuel`] when the run's fuel cannot pay.
    pub fn equal(&self, mc: &Mutation<'_>, other: &Value) -> Result<bool, HandleError> {
        ChargedComparison::Equal.of(mc, self.0.borrow(), other)
    }
}

/// A value that [`Ragwort::eqv`] and [`Ragwort::equal`] compare: a [`Value`], or a [`Charged`] one.
pub trait Compared {
    /// Returns the value to compare.
    fn value(&self) -> &Value;

    /// Returns whether the comparison counts as work of the run in progress.
    fn is_charged(&self) -> bool;
}

impl Compared for Value {
    fn value(&self) -> &Value {
        self
    }

    fn is_charged(&self) -> bool {
        false
    }
}

impl<T: Borrow<Value>> Compared for Charged<T> {
    fn value(&self) -> &Value {
        self.0.borrow()
    }

    fn is_charged(&self) -> bool {
        true
    }
}

/// A comparison of two values that counts as work of the run in progress.
#[derive(Clone, Copy)]
pub(crate) enum ChargedComparison {
    Eqv,
    Equal,
}

impl ChargedComparison {
    /// Compares the two values inside a step. Fails once the work allowance of the run is spent.
    pub(crate) fn of(self, mc: &Mutation<'_>, first: &Value, second: &Value) -> Result<bool, HandleError> {
        let first = first.to_gc(mc)?;
        let second = second.to_gc(mc)?;
        let compared = match self {
            Self::Eqv => Equality(mc).eqv_charged(first, second),
            Self::Equal => Self::equal(mc, first, second),
        };
        match compared {
            Ok(same) => Ok(same),
            Err(Fault::OutOfMemory) => Err(HandleError::OutOfMemory),
            Err(Fault::OutOfFuel) => Err(HandleError::OutOfFuel),
            Err(fault) => Err(HandleError::Fault(fault)),
        }
    }

    /// Runs `equal?` with the work that is left, and counts the comparisons that it made.
    fn equal<'gc>(mc: &Mutation<'gc>, first: gc::Value<'gc>, second: gc::Value<'gc>) -> Result<bool, Fault> {
        let (same, compared) = Equality(mc).equal(first, second, mc.work_left())?;
        mc.spend_work(compared)?;
        Ok(same)
    }
}

impl<T: FromValue + Chargeable> FromValue for Charged<T> {
    fn from_value(value: Value, ragwort: &Ragwort) -> Result<Self, Error> {
        let converted = T::from_value(value, ragwort)?;
        let work = converted.work();
        if ragwort.raw().step(|mc| mc.spend_work(work).is_err())? {
            return Err(Error::OutOfFuel);
        }
        Ok(Self(converted))
    }

    fn from_gc_value<'gc>(context: &ConversionContext<'_, 'gc>, value: gc::Value<'gc>) -> Result<Self, ConversionError> {
        let converted = T::from_gc_value(context, value)?;
        if context.mc().spend_work(converted.work()).is_err() {
            return Err(Fault::OutOfFuel.into());
        }
        Ok(Self(converted))
    }
}

impl<T: IntoValue + Chargeable> IntoValue for Charged<T> {
    fn into_value(self, ragwort: &Ragwort) -> Result<Value, Error> {
        let work = self.0.work();
        if ragwort.raw().step(|mc| mc.spend_work(work).is_err())? {
            return Err(Error::OutOfFuel);
        }
        self.0.into_value(ragwort)
    }

    fn into_gc_value<'gc>(self, context: &ConversionContext<'_, 'gc>) -> Result<gc::Value<'gc>, ConversionError> {
        if context.mc().spend_work(self.0.work()).is_err() {
            return Err(Fault::OutOfFuel.into());
        }
        self.0.into_gc_value(context)
    }
}

/// What the conversions of one call share: the step they run in, and the runtime of its arena.
pub struct ConversionContext<'a, 'gc> {
    mc: &'a Mutation<'gc>,
    ragwort: &'a Ragwort,
}

impl<'a, 'gc> ConversionContext<'a, 'gc> {
    /// Returns the context of conversions in the step of `mc`, which must be a step of `ragwort`.
    pub fn new(mc: &'a Mutation<'gc>, ragwort: &'a Ragwort) -> Self {
        Self { mc, ragwort }
    }

    /// Returns the step that the conversions run in.
    pub fn mc(&self) -> &'a Mutation<'gc> {
        self.mc
    }

    /// Returns the runtime whose values are converted.
    pub fn ragwort(&self) -> &'a Ragwort {
        self.ragwort
    }
}

/// The reason why a value did not convert.
///
/// It does not say which argument the value was. The call that converts its arguments adds that.
#[derive(Debug)]
pub struct ConversionError {
    reason: Reason,
    /// Whether the value was an element of the converted value, such as an item of a vector.
    element: bool,
}

#[derive(Debug)]
enum Reason {
    WrongType(Expected),
    /// A wrong type whose expected kind [`Expected`] has no name for, with the name as a message says it.
    WrongTypeNamed(&'static str),
    OutOfRange(Expected),
    Fault(Fault),
    Message(String),
    /// An error of the API that is none of the above, such as a value that a conversion's own code raised.
    Failed(Box<Error>),
}

impl ConversionError {
    fn of(reason: Reason) -> Self {
        Self { reason, element: false }
    }

    /// Returns the error of a value that is not of the kind `expected`.
    pub fn wrong_type(expected: Expected) -> Self {
        Self::of(Reason::WrongType(expected))
    }

    /// Returns the error of a value that is not of a type of the host, which [`Expected`] has no name for. `expected` names the
    /// type as a message says it, such as `a player`.
    pub fn wrong_type_named(expected: &'static str) -> Self {
        Self::of(Reason::WrongTypeNamed(expected))
    }

    /// Returns the error of a value of the right kind that is outside the range `expected`.
    pub fn out_of_range(expected: Expected) -> Self {
        Self::of(Reason::OutOfRange(expected))
    }

    /// Returns an error with a message of its own, for a type that [`Expected`] has no name for.
    pub fn message(message: impl Into<String>) -> Self {
        Self::of(Reason::Message(message.into()))
    }

    /// Returns the same error, for an element of the converted value.
    pub fn in_element(self) -> Self {
        Self { element: true, ..self }
    }

    /// Writes the message of a wrong type. `expected` is the description of the kind that was expected.
    fn write_wrong_type(&self, formatter: &mut fmt::Formatter<'_>, expected: &str) -> fmt::Result {
        let problem = if self.element {
            "wrong type of an element"
        } else {
            "wrong type"
        };
        write!(formatter, "{problem} (expected {expected})")
    }
}

impl From<Fault> for ConversionError {
    fn from(fault: Fault) -> Self {
        Self::of(Reason::Fault(fault))
    }
}

impl From<Error> for ConversionError {
    fn from(error: Error) -> Self {
        match error {
            Error::Conversion(error) => error,
            Error::Fault(fault) => fault.into(),
            Error::OutOfMemory => Fault::OutOfMemory.into(),
            Error::OutOfFuel => Fault::OutOfFuel.into(),
            error => Self::of(Reason::Failed(Box::new(error))),
        }
    }
}

impl From<ConversionError> for Error {
    fn from(error: ConversionError) -> Self {
        match error.reason {
            Reason::Fault(Fault::OutOfMemory) => Self::OutOfMemory,
            Reason::Fault(Fault::OutOfFuel) => Self::OutOfFuel,
            Reason::Fault(fault) => Self::Fault(fault),
            Reason::Failed(error) => *error,
            _ => Self::Conversion(error),
        }
    }
}

impl fmt::Display for ConversionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.reason {
            Reason::WrongType(expected) => self.write_wrong_type(formatter, expected.describe()),
            Reason::WrongTypeNamed(expected) => self.write_wrong_type(formatter, expected),
            Reason::OutOfRange(expected) => {
                let problem = if self.element {
                    "out of range: an element"
                } else {
                    "out of range"
                };
                write!(formatter, "{problem} (expected {})", expected.describe())
            }
            Reason::Fault(fault) => write!(formatter, "{}", fault.describe()),
            Reason::Message(message) => formatter.write_str(message),
            Reason::Failed(error) => write!(formatter, "{error}"),
        }
    }
}

impl std::error::Error for ConversionError {}

#[cfg(test)]
#[path = "tests/conversion.rs"]
mod tests;
