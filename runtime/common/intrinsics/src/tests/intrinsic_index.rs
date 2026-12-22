use crate::{Def, Intrinsic, ValueFns};
use ragwort_common_core::arity::{ExpectedArity, Shape};
use ragwort_common_core::kind::Kind;

/// Returns the bytes that the hash covers for `def`.
fn bytes_of(def: &Def) -> Vec<u8> {
    let mut bytes = Vec::new();
    def.write(&mut bytes);
    bytes
}

#[test]
fn the_hashed_bytes_tell_the_intrinsics_apart() {
    let mut seen = std::collections::HashSet::new();
    for intrinsic in Intrinsic::ALL {
        assert!(seen.insert(bytes_of(intrinsic.def())), "{}", intrinsic.def().name);
    }
    // The predicate that `exact-integer?` is within comes last, by its number.
    let integer = bytes_of(Intrinsic::IsExactInteger.def());
    assert!(integer.ends_with(&Intrinsic::IsInteger.to_u16().to_le_bytes()));
    let table = bytes_of(Intrinsic::MakeTableOf.def());
    let name = Intrinsic::MakeTableOf.def().name;
    assert_eq!(table[4 + name.len()..][..8], Shape::EVEN.to_le_bytes());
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
