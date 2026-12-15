use super::*;

#[test]
fn every_type_number_from_kind_types_up_has_its_kind() {
    let last = kind_of_type(KIND_TYPES);
    for number in [KIND_TYPES + 1, KIND_TYPES + 100, u16::MAX] {
        assert_eq!(kind_of_type(number), last, "type {number}");
    }
}
