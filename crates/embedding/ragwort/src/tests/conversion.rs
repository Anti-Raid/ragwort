use std::rc::Rc;

use super::*;
use crate::{Bundle, Limits, ModuleBuilder, RagwortString, SCHEME};

thread_local! {
    /// Scheme's prebuilt modules, built once for the tests of a thread.
    static BUNDLE: Rc<Bundle> = Rc::new(Ragwort::build_bundle(&[&SCHEME], 64 << 20).expect("Scheme's bundle builds"));
}

fn ragwort() -> Ragwort {
    let limits = Limits { heap: 16 << 20, fuel: 1_000_000, cleanup_fuel: 10_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
    Ragwort::new(BUNDLE.with(Rc::clone), limits).expect("a runtime starts")
}

/// The value of a module of `text`.
fn value_of(ragwort: &Ragwort, text: &'static str) -> Value {
    ModuleBuilder::new("main").file("main.rg", text).run(ragwort).expect("the module runs").1
}

/// A type with the two required methods only, as an embedder writes it.
#[derive(Debug, PartialEq)]
struct Celsius(i64);

impl FromValue for Celsius {
    fn from_value(value: Value, _: &Ragwort) -> Result<Self, Error> {
        match value {
            Value::Integer(degrees) if degrees < -273 => Err(ConversionError::message("colder than absolute zero").into()),
            Value::Integer(degrees) => Ok(Celsius(degrees)),
            _ => Err(ConversionError::wrong_type(Expected::Integer).into()),
        }
    }
}

impl IntoValue for Celsius {
    fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
        Ok(Value::Integer(self.0))
    }
}

/// A type that keeps an object by its handle.
struct Name(RagwortString);

impl FromValue for Name {
    fn from_value(value: Value, _: &Ragwort) -> Result<Self, Error> {
        match value {
            Value::String(string) => Ok(Name(string)),
            _ => Err(ConversionError::wrong_type(Expected::String).into()),
        }
    }
}

impl IntoValue for Name {
    fn into_value(self, _: &Ragwort) -> Result<Value, Error> {
        Ok(Value::String(self.0))
    }
}

/// Converts `value` to a [`Celsius`] in a step, through the hidden method.
fn celsius_in_step(ragwort: &Ragwort, value: &Value) -> Result<Celsius, ConversionError> {
    let converted = ragwort.raw().step(|mc| {
        let context = ConversionContext::new(mc, ragwort);
        let value = value.to_gc(mc).map_err(Error::from)?;
        Celsius::from_gc_value(&context, value)
    });
    converted.expect("a step runs")
}

/// The default hidden methods convert through a [`Value`]: a type with only the required methods converts in a step.
#[test]
fn a_type_with_the_required_methods_converts_in_a_step() {
    let ragwort = ragwort();
    assert_eq!(celsius_in_step(&ragwort, &Value::Integer(21)).unwrap(), Celsius(21));
    let back = ragwort.raw().step(|mc| {
        let context = ConversionContext::new(mc, &ragwort);
        let value = Celsius(-5).into_gc_value(&context)?;
        Ok::<_, ConversionError>(value.as_fixnum())
    });
    assert_eq!(back.unwrap().unwrap(), Some(-5));
}

/// An error of the required method comes out of the hidden one as it was made.
#[test]
fn an_error_of_a_conversion_keeps_its_reason() {
    let ragwort = ragwort();
    let text = value_of(&ragwort, "\"warm\"");
    assert_eq!(celsius_in_step(&ragwort, &text).unwrap_err().to_string(), "wrong type (expected an exact integer)");
    assert_eq!(celsius_in_step(&ragwort, &Value::Integer(-300)).unwrap_err().to_string(), "colder than absolute zero");
}

/// An object goes through its handle and comes back as the same object.
#[test]
fn an_object_converts_through_its_handle() {
    let ragwort = ragwort();
    let text = value_of(&ragwort, "(require scheme) (string-append \"wa\" \"rm\")");
    let same = ragwort.raw().step(|mc| {
        let context = ConversionContext::new(mc, &ragwort);
        let value: gc::Value<'_> = text.to_gc(mc).map_err(Error::from)?;
        let name = Name::from_gc_value(&context, value)?;
        Ok::<_, ConversionError>(name.into_gc_value(&context)? == value)
    });
    assert!(same.unwrap().unwrap());
    let refused = ragwort.raw().step(|mc| Name::from_gc_value(&ConversionContext::new(mc, &ragwort), gc::Value::VOID).map(|_| ()));
    assert_eq!(refused.unwrap().unwrap_err().to_string(), "wrong type (expected a string)");
}

/// The messages name what was expected, and say when the value was an element.
#[test]
fn a_conversion_error_describes_itself() {
    assert_eq!(ConversionError::out_of_range(Expected::U8).to_string(), "out of range (expected an exact integer from 0 to 255)");
    assert_eq!(ConversionError::wrong_type(Expected::String).in_element().to_string(), "wrong type of an element (expected a string)");
    assert_eq!(ConversionError::out_of_range(Expected::U8).in_element().to_string(), "out of range: an element (expected an exact integer from 0 to 255)");
    assert_eq!(ConversionError::from(Fault::OutOfFuel).to_string(), Fault::OutOfFuel.describe().to_string());
    assert_eq!(ConversionError::wrong_type_named("a player").to_string(), "wrong type (expected a player)");
    assert_eq!(ConversionError::wrong_type_named("a player").in_element().to_string(), "wrong type of an element (expected a player)");
    assert_eq!(Error::from(ConversionError::wrong_type_named("a player")).to_string(), "wrong type (expected a player)");
}

/// An error of the API becomes a conversion error and comes back as the same error.
#[test]
fn errors_convert_both_ways() {
    assert!(matches!(Error::from(ConversionError::from(Error::OutOfFuel)), Error::OutOfFuel));
    assert!(matches!(Error::from(ConversionError::from(Error::OutOfMemory)), Error::OutOfMemory));
    assert!(matches!(Error::from(ConversionError::from(Error::Fault(Fault::Arity))), Error::Fault(Fault::Arity)));
    assert!(matches!(Error::from(ConversionError::from(Error::TooDeep)), Error::TooDeep));
    assert!(matches!(Error::from(ConversionError::wrong_type(Expected::Table)), Error::Conversion(_)));
    assert_eq!(Error::from(ConversionError::wrong_type(Expected::Table)).to_string(), "wrong type (expected a table)");
}
