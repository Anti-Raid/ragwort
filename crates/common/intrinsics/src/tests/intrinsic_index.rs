use super::{IntrinsicIndex, SECTION};
use crate::{Intrinsic, ValueFns};
use ragwort_common_core::arity::{ExpectedArity, Shape};
use ragwort_common_core::kind::Kind;

/// Returns the index of three intrinsics, small enough to try every cut of its bytes.
fn small() -> IntrinsicIndex {
    let mut index = IntrinsicIndex::current();
    let mut kept = Vec::new();
    for intrinsic in [Intrinsic::Car, Intrinsic::IsPair, Intrinsic::MakeTableOf] {
        kept.push(index.ops[usize::from(intrinsic.to_u16())].clone());
    }
    index.ops = kept;
    index
}

#[test]
fn an_index_reads_back_what_it_wrote() {
    let index = IntrinsicIndex::current();
    let parsed = IntrinsicIndex::parse(&index.to_bytes()).expect("parses");
    assert_eq!(parsed, index);
    assert_eq!(index.find("+"), Some(Intrinsic::Add.to_u16()));
    assert_eq!(index.find("no-such-op"), None);
    let integer = &parsed.ops[usize::from(Intrinsic::IsExactInteger.to_u16())];
    assert_eq!(integer.test.and_then(|test| test.within), Some(Intrinsic::IsInteger.to_u16()));
    let table = &parsed.ops[usize::from(Intrinsic::MakeTableOf.to_u16())];
    assert_eq!(table.arity, Shape::EVEN);
}

#[test]
fn other_bytes_are_refused() {
    let bytes = small().to_bytes();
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

/// Appends a custom section named `name` holding `content`. The runtime's sections are written by `ragwort-wasm-tools`.
fn append_custom_section(module: &mut Vec<u8>, name: &str, content: &[u8]) {
    let mut section = Vec::new();
    leb(&mut section, name.len() as u32);
    section.extend(name.as_bytes());
    section.extend(content);
    module.push(0);
    leb(module, section.len() as u32);
    module.extend(section);
}

fn leb(bytes: &mut Vec<u8>, mut value: u32) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        if value == 0 {
            bytes.push(byte);
            return;
        }
        bytes.push(byte | 0x80);
    }
}

#[test]
fn the_index_is_found_among_other_sections() {
    let index = small();
    let mut module = b"\0asm\x01\0\0\0".to_vec();
    append_custom_section(&mut module, "other", b"abc");
    append_custom_section(&mut module, SECTION, &index.to_bytes());
    assert_eq!(IntrinsicIndex::from_module(&module), Some(index));
    let mut without = b"\0asm\x01\0\0\0".to_vec();
    append_custom_section(&mut without, SECTION.trim_end_matches('s'), b"abc");
    assert_eq!(IntrinsicIndex::from_module(&without), None);
}

#[test]
fn an_even_arity_takes_only_even_counts() {
    let table = Intrinsic::MakeTableOf.def();
    assert_eq!(table.expected_arity(), ExpectedArity::Even);
    for count in 0..8 {
        assert_eq!(table.takes(count), count % 2 == 0, "{count}");
        assert_eq!(ValueFns::accepts(Shape::EVEN, count as u64), count % 2 == 0, "{count}");
    }
    // Code that does not check for the bit reads it as any count, never fewer.
    let shape = Shape::of(Shape::EVEN);
    assert!((0..8).all(|count| shape.takes(count)));
    // Other encodings decode as before.
    assert!(Intrinsic::Car.def().takes(1) && !Intrinsic::Car.def().takes(2));
    assert!(Intrinsic::Add.def().takes(0) && Intrinsic::Add.def().takes(5));
    assert_eq!(Intrinsic::Add.def().expected_arity(), ExpectedArity::from(Shape::of(-1)));
    assert_eq!(Intrinsic::MakeTableOf.def().makes, None);
    assert_eq!(Intrinsic::Cons.def().makes, Some(Kind::Pair));
}
