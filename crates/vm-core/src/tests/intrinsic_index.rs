use super::{IntrinsicIndex, SECTION};
use crate::layout::{Descriptor, append_custom_section};
use crate::{IntrinsicOp, IntrinsicTable, Traits, ValueFns};
use crate::core_intrinsic::{Needs, Test};
use crate::frame::Shape;
use crate::kind::{Kind, Kinds};
use crate::{CoreIntrinsic, Fault, Fuel};
use ragwort_types::gc::{Gc, Mutation, Value};
use crate::objects::Task;

fn refuse<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: &[Value<'gc>]) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}
fn refuse_one<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}
fn refuse_two<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}
fn refuse_three<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
    *fault = Fault::Malformed;
    Value::VALUES
}

const FNS: ValueFns = ValueFns { slice: refuse, one: refuse_one, two: refuse_two, three: refuse_three };

static FIRST: [IntrinsicOp; 2] = [
    IntrinsicOp::value("car", 1, Traits::FOLD, FNS).with_needs(Needs::First(Kinds::of(Kind::Pair))),
    IntrinsicOp::value("pair?", 1, Traits::PREDICATE, FNS)
        .with_returns(Kinds::of(Kind::Boolean))
        .with_test(Test { sure: Kinds::of(Kind::Pair), maybe: Kinds::NONE, within: Some(CoreIntrinsic::IsList) }),
];
static SECOND: [IntrinsicOp; 2] = [
    IntrinsicOp::value("table", Shape::EVEN, Traits::TRUTHY, FNS).with_kind(Kind::Table),
    IntrinsicOp::value("+", -1, Traits::empty(), FNS).with_needs(Needs::All(Kinds::of(Kind::Number))),
];
static TABLES: [&IntrinsicTable; 2] = [
    &IntrinsicTable { name: "first", ops: &FIRST, structs: &[] },
    &IntrinsicTable { name: "second", ops: &SECOND, structs: &[] },
];

#[test]
fn an_index_reads_back_what_it_wrote() {
    let index = IntrinsicIndex::of(&TABLES);
    let parsed = IntrinsicIndex::parse(&index.to_bytes()).expect("parses");
    assert_eq!(parsed, index);
    assert_eq!(index.find("second", "+"), Some((1, 1)));
    assert_eq!(index.find("first", "table"), None);
    let pair = &parsed.groups[0].ops[1];
    assert_eq!(pair.test.and_then(|test| test.within), Some(CoreIntrinsic::IsList));
    assert_eq!(parsed.groups[1].ops[0].arity, Shape::EVEN);
    assert_eq!(parsed.groups[1].ops[0].makes, Some(Kind::Table));
}

#[test]
fn other_bytes_are_refused() {
    let bytes = IntrinsicIndex::of(&TABLES).to_bytes();
    let mut magic = bytes.clone();
    magic[0] = b'x';
    assert_eq!(IntrinsicIndex::parse(&magic), None);
    let mut format = bytes.clone();
    format[4] = 2;
    assert_eq!(IntrinsicIndex::parse(&format), None);
    for end in 0..bytes.len() {
        assert_eq!(IntrinsicIndex::parse(&bytes[..end]), None, "{end}");
    }
    let mut longer = bytes;
    longer.push(0);
    assert_eq!(IntrinsicIndex::parse(&longer), None);
}

#[test]
fn the_index_is_found_among_other_sections() {
    let index = IntrinsicIndex::of(&TABLES);
    let mut module = b"\0asm\x01\0\0\0".to_vec();
    append_custom_section(&mut module, "other", b"abc");
    Descriptor::current().append_to(&mut module);
    index.append_to(&mut module);
    assert_eq!(IntrinsicIndex::from_module(&module), Some(index));
    assert_eq!(Descriptor::from_module(&module), Some(Descriptor::current()));
    let mut without = b"\0asm\x01\0\0\0".to_vec();
    append_custom_section(&mut without, SECTION.trim_end_matches('s'), b"abc");
    assert_eq!(IntrinsicIndex::from_module(&without), None);
}

#[test]
fn an_even_arity_takes_only_even_counts() {
    let table = &SECOND[0];
    assert_eq!(table.expected_arity(), crate::ExpectedArity::Even);
    for count in 0..8 {
        assert_eq!(table.takes(count), count % 2 == 0, "{count}");
        assert_eq!(ValueFns::accepts(Shape::EVEN, count as u64), count % 2 == 0, "{count}");
    }
    // Code that does not check for the bit reads it as any count, never fewer.
    let shape = Shape::of(Shape::EVEN);
    assert!((0..8).all(|count| shape.takes(count)));
    // Other encodings decode as before.
    assert!(FIRST[0].takes(1) && !FIRST[0].takes(2));
    assert!(SECOND[1].takes(0) && SECOND[1].takes(5));
    assert_eq!(SECOND[1].expected_arity(), crate::ExpectedArity::from(Shape::of(-1)));
}
