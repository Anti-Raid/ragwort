use super::*;
use crate::gc::{Arena, Value};
use crate::pair::Pairs;
use crate::vector::Vectors;

/// Returns the word at byte offset `offset` from the header of the object `value` refers to.
fn word_at(mc: &crate::gc::Mutation<'_>, value: Value<'_>, offset: u32) -> u64 {
    let index = (value.to_bits() >> INDEX_SHIFT & INDEX_MASK) as usize;
    mc.region_word(index + offset as usize / 8)
}

#[test]
fn a_pair_reads_as_its_layout_says() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let (head, tail) = (Value::fixnum(7).expect("fixnum"), Value::TRUE);
        let pair = Pairs::new(mc).cons(head, tail).expect("room").value(mc);
        assert_eq!(pair.to_bits() & (TAG_MASK | TYPE_MASK << TYPE_SHIFT), PAIR.reference_bits());
        assert_eq!(word_at(mc, pair, 0) & TYPE_MASK, u64::from(PAIR.number));
        assert_eq!(word_at(mc, pair, PAIR.field_offset(PAIR_HEAD)), head.to_bits());
        assert_eq!(word_at(mc, pair, PAIR.field_offset(PAIR_TAIL)), tail.to_bits());
    });
}

#[test]
fn a_vector_header_holds_its_length_and_its_items_follow() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let vector = Vectors::new(mc).make(3, Value::NULL).expect("room");
        vector.items(mc).set(mc, 2, Value::TRUE);
        let value = vector.value(mc);
        assert_eq!(value.to_bits() & (TAG_MASK | TYPE_MASK << TYPE_SHIFT), VECTOR.reference_bits());
        assert_eq!(word_at(mc, value, 0) >> LENGTH_SHIFT, 3);
        assert_eq!(word_at(mc, value, VECTOR.items_offset() + 16), Value::TRUE.to_bits());
        assert_eq!(IMMUTABLE_VECTOR.fields, VECTOR.fields);
    });
}

#[test]
fn fixnums_and_object_parts_agree_with_the_shifts() {
    assert_eq!(Value::fixnum(-3).expect("fixnum").to_bits() & FIXNUM_MASK, 0);
    let bits = 5 << INDEX_SHIFT | u64::from(PAIR.number) << TYPE_SHIFT | OBJECT_TAG;
    assert_eq!(Value::from_bits(bits).object_parts(), Some((PAIR.number, 5)));
}

#[test]
fn the_tags_and_the_false_values_agree_with_the_value_methods() {
    assert_eq!(Value::char('a').to_bits() & (CHAR_BIT | TAG_MASK), CHAR_BIT | CONSTANT_TAG);
    assert_eq!(Value::NULL.to_bits() >> CONSTANT_SHIFT, u64::from(Value::NULL.constant_id()));
    assert_eq!(Value::NULL.to_bits() & TAG_MASK, CONSTANT_TAG);
    assert_eq!(Value::cursor(3, 9).expect("cursor").to_bits() & TAG_MASK, CURSOR_TAG);
    for false_value in [Value::FALSE, Value::NIL, Value::NONE] {
        assert_eq!(false_value.to_bits() & !FALSE_IDS, FALSE);
    }
}

/// A string of the host's text that compiled code or a host reads in place: its range, its counted characters and the
/// host's number for the text.
#[test]
fn a_view_of_host_text_holds_its_range_count_and_host_number() {
    struct Text(String);
    impl ragwort_common_string::External for Text {
        fn text(&self) -> &str {
            &self.0
        }
    }
    Arena::new(4 << 20, 1).mutate(|mc| {
        let strings = crate::string::Strings::new(mc);
        let text = strings.external_counted(Text("\u{e9}".repeat(40)), 40, 9).expect("room").value();
        assert_eq!(text.to_bits() & (TAG_MASK | TYPE_MASK << TYPE_SHIFT), EXTERN_STRING.reference_bits());
        assert_eq!(word_at(mc, text, EXTERN_STRING.field_offset(EXTERN_STRING_HOST)), 9);
        assert_eq!(word_at(mc, text, EXTERN_STRING.field_offset(EXTERN_STRING_RANGE)), 80);
        let counted = word_at(mc, text, EXTERN_STRING.field_offset(EXTERN_STRING_HASH)) & ((1 << EXTERN_COUNTED_BITS) - 1);
        assert_eq!(counted, 41);
    });
}

#[test]
fn a_boxed_flonum_holds_its_bits_in_its_field() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let boxed = Value::flonum(mc, 1e300).expect("room");
        assert_eq!(boxed.to_bits() & (TAG_MASK | TYPE_MASK << TYPE_SHIFT), BOXED_FLONUM.reference_bits());
        assert_eq!(word_at(mc, boxed, BOXED_FLONUM.field_offset(0)), 1e300_f64.to_bits());
    });
}
