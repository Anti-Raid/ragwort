use std::fmt::Debug;
use std::rc::Rc;

use super::*;
use crate::{Bundle, Charged, HandleError, Limits, ModuleBuilder, SCHEME};

thread_local! {
    /// Scheme's prebuilt modules, built once for the tests of a thread.
    static BUNDLE: Rc<Bundle> = Rc::new(Ragwort::build_bundle(&[&SCHEME], 16 << 20).expect("Scheme's bundle builds"));
}

fn ragwort() -> Ragwort {
    let limits = Limits { heap: 16 << 20, fuel: 100_000, cleanup_fuel: 10_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
    Ragwort::new(BUNDLE.with(Rc::clone), limits).expect("a runtime starts")
}

/// The value of a module of `text`.
fn value_of(ragwort: &Ragwort, text: &'static str) -> Value {
    ModuleBuilder::new("main").file("main.rg", text).run(ragwort).expect("the module runs").1
}

/// Converts `value` with the public method and, inside a step, with the hidden one. Both must agree. Returns the converted
/// value, or the message of the error.
fn converted<Converted: FromValue + PartialEq + Debug>(ragwort: &Ragwort, value: &Value) -> Result<Converted, String> {
    let public = Converted::from_value(value.clone(), ragwort).map_err(|error| error.to_string());
    let hidden = ragwort
        .raw()
        .step(|mc| {
            let value = value.to_gc(mc).expect("a value of this arena");
            Converted::from_gc_value(&ConversionContext::new(mc, ragwort), value).map_err(|error| error.to_string())
        })
        .expect("a step");
    assert_eq!(public, hidden, "{value:?}");
    public
}

/// Converts `rust` to a value with the public method and, inside a step, with the hidden one. Both must agree.
fn made<Converted: IntoValue + Clone>(ragwort: &Ragwort, rust: Converted) -> Value {
    let public = rust.clone().into_value(ragwort).expect("a value");
    let hidden = ragwort
        .raw()
        .step(|mc| {
            let value = rust.into_gc_value(&ConversionContext::new(mc, ragwort)).expect("a value of the arena");
            Value::from_gc(mc, value).expect("room for a handle")
        })
        .expect("a step");
    match (&public, &hidden) {
        // Two number objects are two handles. Their digits are compared below, where a test reads them back.
        (Value::Number(_), Value::Number(_)) => {}
        // Two long strings made from the same text are two objects with the same text.
        (Value::String(first), Value::String(second)) if first != second => {
            let texts = ragwort.raw().step(|mc| (first.to_text(mc), second.to_text(mc))).expect("a step");
            assert_eq!(texts.0, texts.1);
        }
        _ => assert_eq!(public, hidden),
    }
    public
}

macro_rules! round_trips {
    ($ragwort:expr, $($integer:ty),*) => {$(
        for edge in [<$integer>::MIN, <$integer>::MAX, 0, 1] {
            let value = made(&$ragwort, edge);
            assert_eq!(converted::<$integer>(&$ragwort, &value), Ok(edge));
        }
    )*};
}

/// Every value at the ends of an integer type's range converts both ways, in a step and outside one.
#[test]
fn integers_convert_both_ways() {
    let ragwort = ragwort();
    round_trips!(ragwort, i8, i16, i32, i64, i128, u8, u16, u32, u64, u128);
    assert_eq!(made(&ragwort, 7_u8), Value::Integer(7));
    assert!(matches!(made(&ragwort, u64::MAX), Value::Number(_)));
    assert_eq!(made(&ragwort, -7_i128), Value::Integer(-7));
    assert_eq!(converted::<i128>(&ragwort, &value_of(&ragwort, "(require scheme) (- (expt 2 100))")), Ok(-(1_i128 << 100)));
}

/// An exact integer outside the range of the type is refused, and so is a number that is no exact integer.
#[test]
fn integers_refuse_what_does_not_fit() {
    let ragwort = ragwort();
    assert_eq!(converted::<u8>(&ragwort, &Value::Integer(256)), Err("out of range (expected an exact integer from 0 to 255)".to_owned()));
    assert_eq!(converted::<i8>(&ragwort, &Value::Integer(-129)), Err("out of range (expected an exact integer from -128 to 127)".to_owned()));
    assert!(converted::<u64>(&ragwort, &Value::Integer(-1)).is_err());
    assert!(converted::<i64>(&ragwort, &made(&ragwort, u64::MAX)).unwrap_err().starts_with("out of range"));
    assert!(converted::<u64>(&ragwort, &value_of(&ragwort, "(require scheme) (expt 2 64)")).unwrap_err().starts_with("out of range"));
    assert!(converted::<i128>(&ragwort, &made(&ragwort, u128::MAX)).unwrap_err().starts_with("out of range"));
    assert!(converted::<u128>(&ragwort, &made(&ragwort, i128::MIN)).unwrap_err().starts_with("out of range"));
    let above = value_of(&ragwort, "(require scheme) (expt 2 128)");
    assert_eq!(converted::<u128>(&ragwort, &above), Err("out of range (expected an exact integer from 0 to 340282366920938463463374607431768211455)".to_owned()));
    assert!(converted::<i128>(&ragwort, &value_of(&ragwort, "(require scheme) (- (expt 2 200))")).unwrap_err().starts_with("out of range"));
    assert!(converted::<i32>(&ragwort, &Value::Float(2.0)).unwrap_err().starts_with("wrong type"));
    assert!(converted::<i32>(&ragwort, &value_of(&ragwort, "(require scheme) (/ 1 2)")).unwrap_err().starts_with("wrong type"));
    assert!(converted::<i32>(&ragwort, &Value::Boolean(true)).unwrap_err().starts_with("wrong type"));
}

/// Every real number converts to a float, exact or not. A number that is not real is refused, and so is an exact number too large
/// for the type.
#[test]
fn floats_take_every_real_number() {
    let ragwort = ragwort();
    assert_eq!(converted::<f64>(&ragwort, &Value::Float(1.5)), Ok(1.5));
    assert_eq!(converted::<f64>(&ragwort, &Value::Integer(3)), Ok(3.0));
    assert_eq!(converted::<f64>(&ragwort, &value_of(&ragwort, "(require scheme) (/ 1 4)")), Ok(0.25));
    assert_eq!(converted::<f64>(&ragwort, &value_of(&ragwort, "(require scheme) (expt 2 70)")), Ok(1_180_591_620_717_411_303_424.0));
    assert_eq!(converted::<f64>(&ragwort, &Value::Float(f64::INFINITY)), Ok(f64::INFINITY));
    assert_eq!(converted::<f64>(&ragwort, &value_of(&ragwort, "(require scheme) (expt 10 400)")), Err("out of range (expected a real number)".to_owned()));
    assert_eq!(converted::<f64>(&ragwort, &value_of(&ragwort, "(require scheme) (sqrt -4)")), Err("wrong type (expected a real number)".to_owned()));
    assert!(converted::<f64>(&ragwort, &Value::Boolean(false)).is_err());
    assert_eq!(made(&ragwort, 0.5_f64), Value::Float(0.5));
}

/// An `f32` is the nearest one to the number. A finite number too large for it is refused.
#[test]
fn a_narrow_float_rounds_and_refuses_what_is_too_large() {
    let ragwort = ragwort();
    assert_eq!(converted::<f32>(&ragwort, &Value::Float(0.1)), Ok(0.1_f32));
    assert_eq!(converted::<f32>(&ragwort, &Value::Integer(-2)), Ok(-2.0_f32));
    assert_eq!(converted::<f32>(&ragwort, &Value::Float(f64::NEG_INFINITY)), Ok(f32::NEG_INFINITY));
    assert_eq!(converted::<f32>(&ragwort, &Value::Float(1e300)), Err("out of range (expected a real number)".to_owned()));
    assert_eq!(made(&ragwort, 0.25_f32), Value::Float(0.25));
    let not_a_number = f32::from_value(Value::Float(f64::NAN), &ragwort).expect("a float");
    assert!(not_a_number.is_nan());
}

/// Only `#t` and `#f` are booleans. A value that a test would count as true or false is refused.
#[test]
fn only_the_two_booleans_convert() {
    let ragwort = ragwort();
    assert_eq!(converted::<bool>(&ragwort, &Value::Boolean(true)), Ok(true));
    assert_eq!(converted::<bool>(&ragwort, &Value::Boolean(false)), Ok(false));
    assert_eq!(converted::<bool>(&ragwort, &Value::Nil), Err("wrong type (expected a boolean)".to_owned()));
    assert!(converted::<bool>(&ragwort, &Value::Integer(0)).is_err());
    assert_eq!(made(&ragwort, true), Value::Boolean(true));
    assert_eq!(made(&ragwort, false), Value::Boolean(false));
}

/// A handle type takes a value of its kind and no other, and gives the same value back.
#[test]
fn a_handle_takes_a_value_of_its_kind() {
    let ragwort = ragwort();
    let pair = value_of(&ragwort, "(require scheme) (cons 1 2)");
    let handle = converted::<Pair>(&ragwort, &pair).expect("a pair");
    assert_eq!(made(&ragwort, handle), pair);
    let text = value_of(&ragwort, "(require scheme) (string-append \"a string \" \"of two parts\")");
    assert_eq!(made(&ragwort, converted::<RagwortString>(&ragwort, &text).expect("a string")), text);
    let procedure = value_of(&ragwort, "(require scheme) (lambda (x) x)");
    assert_eq!(made(&ragwort, converted::<Procedure>(&ragwort, &procedure).expect("a procedure")), procedure);
    let boxed = value_of(&ragwort, "(require scheme) (box 1)");
    assert_eq!(made(&ragwort, converted::<BoxRef>(&ragwort, &boxed).expect("a box")), boxed);
    assert_eq!(converted::<Pair>(&ragwort, &Value::Integer(1)), Err("wrong type (expected a pair)".to_owned()));
    assert_eq!(converted::<BoxRef>(&ragwort, &pair), Err("wrong type (expected a box)".to_owned()));
    assert_eq!(converted::<Vector>(&ragwort, &text), Err("wrong type (expected a vector)".to_owned()));
}

/// A `Number` takes every number, and an `Other` every value. Both go back to the variant of their value.
#[test]
fn a_number_and_an_other_take_more_than_their_variant() {
    let ragwort = ragwort();
    for number in [Value::Integer(5), Value::Float(1.5), made(&ragwort, u64::MAX), value_of(&ragwort, "(require scheme) (/ 1 3)")] {
        let handle = converted::<Number>(&ragwort, &number).expect("a number");
        match (made(&ragwort, handle), &number) {
            (Value::Number(_), Value::Number(_)) => {}
            (back, _) => assert_eq!(&back, &number),
        }
    }
    assert_eq!(converted::<Number>(&ragwort, &Value::Boolean(true)), Err("wrong type (expected a number)".to_owned()));
    // A charged number converts as a number does. A handle copies nothing, so there is nothing to pay.
    let big = made(&ragwort, u128::MAX);
    let charged = converted::<Charged<Number, 0>>(&ragwort, &big).expect("a number");
    assert_eq!((charged.0.work(), Value::Number(charged.0)), (0, big));
    let pair = value_of(&ragwort, "(require scheme) (cons 1 2)");
    for value in [Value::Integer(5), Value::Nil, pair] {
        let handle = converted::<Other>(&ragwort, &value).expect("any value");
        assert_eq!(made(&ragwort, handle), value);
    }
}

/// A string cursor converts as the plain data that it is.
#[test]
fn a_string_cursor_converts_without_a_handle() {
    let ragwort = ragwort();
    let cursor = ragwort.raw().step(|mc| Value::from_gc(mc, gc::Value::cursor(3, 7).expect("a cursor")).expect("plain data")).expect("a step");
    let converted = converted::<StringCursor>(&ragwort, &cursor).expect("a cursor");
    assert_eq!(converted.offset(), 3);
    assert_eq!(made(&ragwort, converted), cursor);
    assert_eq!(super::tests::converted::<StringCursor>(&ragwort, &Value::Integer(3)), Err("wrong type (expected a string cursor)".to_owned()));
}

/// A handle of one runtime does not convert to a value of another.
#[test]
fn a_handle_of_another_runtime_is_refused() {
    let (first, second) = (ragwort(), ragwort());
    let pair = Pair::from_value(value_of(&first, "(require scheme) (cons 1 2)"), &first).expect("a pair");
    let refused = second.raw().step(|mc| pair.into_gc_value(&ConversionContext::new(mc, &second)).map(|_| ())).expect("a step");
    assert!(matches!(refused.map_err(Error::from), Err(Error::Foreign)));
}

/// A `Value` converts as it is: plain data and a handle alike.
#[test]
fn a_value_converts_as_itself() {
    let ragwort = ragwort();
    let pair = value_of(&ragwort, "(require scheme) (cons 1 2)");
    for value in [Value::Integer(5), Value::Float(1.5), Value::Boolean(false), Value::Nil, Value::Void, pair] {
        assert_eq!(converted::<Value>(&ragwort, &value), Ok(value.clone()));
        assert_eq!(made(&ragwort, value.clone()), value);
    }
}

/// Text converts both ways in every form that the arena keeps it in, from a `String` and from a `&str`.
#[test]
fn text_converts_both_ways() {
    let ragwort = ragwort();
    let long = "wörd ".repeat(400);
    for contents in ["", "héllo", "a string that is longer than a value word", long.as_str()] {
        let borrowed = made(&ragwort, contents);
        assert!(matches!(borrowed, Value::String(_)));
        assert_eq!(converted::<String>(&ragwort, &made(&ragwort, contents.to_owned())), Ok(contents.to_owned()));
        assert_eq!(converted::<String>(&ragwort, &borrowed), Ok(contents.to_owned()));
    }
    // A rope is copied piece by piece, and stays a rope.
    let rope = value_of(&ragwort, "(require scheme) (string-append (make-string 600 #\\a) (make-string 600 #\\b))");
    assert_eq!(converted::<String>(&ragwort, &rope), Ok(format!("{}{}", "a".repeat(600), "b".repeat(600))));
    let Value::String(string) = &rope else { panic!("a string") };
    assert_eq!(ragwort.raw().step(|mc| string.is_rope(mc)).expect("a step"), Ok(true));
}

/// Only a string converts to a `String`. A symbol, a keyword, a character and a number are refused.
#[test]
fn only_a_string_converts_to_text() {
    let ragwort = ragwort();
    for source in ["(require scheme) 'name", "(require scheme) '#:name", "(require scheme) #\\a", "(require scheme) (list \"a\")"] {
        assert_eq!(converted::<String>(&ragwort, &value_of(&ragwort, source)), Err("wrong type (expected a string)".to_owned()), "{source}");
    }
    assert_eq!(converted::<String>(&ragwort, &Value::Integer(12)), Err("wrong type (expected a string)".to_owned()));
}

/// No conversion is work of the run it happens in, whatever it copies or computes. A `Charged` one has a limit of its own, in
/// both directions, and takes nothing from a run either. Text that the heap has no room for is out of memory, and the runtime
/// goes on.
#[test]
fn a_charged_conversion_has_a_limit_of_its_own() {
    let ragwort = ragwort();
    let long = "ab".repeat(2000);
    let value = made(&ragwort, long.as_str());
    // A fraction of two long integers, whose conversion to a float takes a division.
    let fraction = value_of(&ragwort, "(require scheme) (/ (expt 3 20000) (expt 7 20000))");
    let (left, from, into) = ragwort
        .raw()
        .step(|mc| {
            let context = ConversionContext::new(mc, &ragwort);
            let string = value.to_gc(mc).expect("a value of this arena");
            let fraction = fraction.to_gc(mc).expect("a value of this arena");
            let outer = mc.begin_work(100);
            assert_eq!(String::from_gc_value(&context, string).map_err(|error| error.to_string()), Ok(long.clone()));
            assert!("cd".repeat(2000).into_gc_value(&context).is_ok());
            assert!("cd".repeat(2000).as_str().into_gc_value(&context).is_ok());
            assert_eq!(f64::from_gc_value(&context, fraction).map_err(|error| error.to_string()), Ok(0.0));
            assert!(u128::MAX.into_gc_value(&context).is_ok());
            // The text is 4,000 bytes. Three units of fuel pay for 3,072, and four for 4,096.
            let from = Charged::<String, 3>::from_gc_value(&context, string).map(drop);
            let into = Charged::<_, 3>("cd".repeat(2000)).into_gc_value(&context).map(drop);
            assert!(Charged::<String, 4>::from_gc_value(&context, string).is_ok());
            assert!(Charged::<_, 4>("cd".repeat(2000)).into_gc_value(&context).is_ok());
            let left = mc.work_left();
            let _ = mc.end_work(outer);
            (left, from, into)
        })
        .expect("a step");
    assert_eq!(left, 100);
    assert!(matches!(from.map_err(Error::from), Err(Error::OutOfFuel)));
    assert!(matches!(into.map_err(Error::from), Err(Error::OutOfFuel)));
    let huge = "x".repeat(32 << 20);
    assert!(matches!(huge.as_str().into_value(&ragwort), Err(Error::OutOfMemory)));
    assert!(matches!(huge.into_value(&ragwort), Err(Error::OutOfMemory)));
    assert_eq!(converted::<String>(&ragwort, &made(&ragwort, "still running")), Ok("still running".to_owned()));
    // The limit holds with no run in progress. Within it, a charged conversion gives the same text and refuses the same values.
    assert_eq!(converted::<Charged<String, 3>>(&ragwort, &value), Err("out of fuel".to_owned()));
    assert!(matches!(Charged::<_, 3>(long.clone()).into_value(&ragwort), Err(Error::OutOfFuel)));
    assert_eq!(converted::<Charged<String, 4>>(&ragwort, &value), Ok(Charged(long.clone())));
    assert_eq!(converted::<Charged<String, 4>>(&ragwort, &Value::Integer(1)), Err("wrong type (expected a string)".to_owned()));
    assert_eq!(converted::<String>(&ragwort, &made(&ragwort, Charged::<_, 4>(long.clone()))), Ok(long));
}

/// A comparison is no work of the run it happens in. One of a `Charged` value has a limit of its own, as a method and through
/// the runtime, and takes nothing from a run either.
#[test]
fn a_charged_comparison_has_a_limit_of_its_own() {
    let ragwort = ragwort();
    let text = "ab".repeat(2000);
    let first = made(&ragwort, text.as_str());
    let second = made(&ragwort, text.as_str());
    let big = value_of(&ragwort, "(require scheme) (expt 3 20000)");
    let twin = value_of(&ragwort, "(require scheme) (expt 3 20000)");
    let (left, method, runtime, numbers) = ragwort
        .raw()
        .step(|mc| {
            let outer = mc.begin_work(100);
            assert!(matches!(ragwort.equal(&first, &second), Ok(true)));
            assert!(matches!(ragwort.eqv(&big, &twin), Ok(true)));
            assert_eq!((first.equal(mc, &second), big.eqv(mc, &twin)), (Ok(true), Ok(true)));
            let method = Charged::<_, 0>(&first).equal(mc, &second);
            let runtime = ragwort.equal(&first, &Charged::<_, 0>(second.clone()));
            let numbers = (Charged::<_, 0>(&big).eqv(mc, &twin), ragwort.eqv(&Charged::<_, 0>(&big), &twin));
            assert_eq!(Charged::<_, 64>(&first).equal(mc, &second), Ok(true));
            let left = mc.work_left();
            let _ = mc.end_work(outer);
            (left, method, runtime, numbers)
        })
        .expect("a step");
    assert_eq!((left, method, numbers.0), (100, Err(HandleError::OutOfFuel), Err(HandleError::OutOfFuel)));
    assert!(matches!(runtime, Err(Error::OutOfFuel)));
    assert!(matches!(numbers.1, Err(Error::OutOfFuel)));
    // The limit holds with no run in progress. Within it, a charged comparison gives the same answers.
    assert!(matches!(ragwort.equal(&Charged::<_, 0>(&first), &second), Err(Error::OutOfFuel)));
    assert!(matches!(ragwort.equal(&Charged::<_, 64>(&first), &second), Ok(true)));
    assert!(matches!(ragwort.eqv(&Charged::<_, 64>(&first), &second), Ok(false)));
    assert!(matches!(ragwort.eqv(&Charged::<_, 64>(&big), &Charged::<_, 64>(&twin)), Ok(true)));
    // The smaller limit of two counts.
    assert!(matches!(ragwort.eqv(&Charged::<_, 64>(&big), &Charged::<_, 0>(&twin)), Err(Error::OutOfFuel)));
}
