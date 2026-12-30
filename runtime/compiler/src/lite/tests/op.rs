use ragwort_common_core::packed::{I24, Packed};

use super::Op;

#[test]
fn an_operation_keeps_its_fields_when_it_is_packed() {
    let far = I24::new(-8_388_608).expect("the lowest offset");
    let near = I24::new(8_388_607).expect("the highest offset");
    let ops = [
        Op::Move { to: 255, from: 1 },
        Op::Small { to: 3, value: -32_768 },
        Op::Constant { to: 0, index: 65_535 },
        Op::Loop { offset: far },
        Op::Jump { offset: near },
        Op::JumpIfFalse { test: 9, offset: -1 },
        Op::Call { base: 255, count: 250, want: 255 },
        Op::AddSmall { to: 1, left: 2, right: -128 },
        Op::VectorSet { vector: 1, index: 2, from: 3 },
        Op::SetBox { target: 254, from: 253 },
        Op::KeyedSet { table: 1, key: 2, from: 3 },
        Op::AddSmallAndLoop { to: 1, left: 2, right: -128 },
    ];
    for op in ops {
        assert_eq!(Op::unpack(op.pack()), Some(op));
    }
}

#[test]
fn an_offset_that_does_not_fit_is_refused() {
    assert_eq!(I24::new(8_388_608), None);
    assert_eq!(I24::new(-8_388_609), None);
}

#[test]
fn an_unknown_operation_number_is_refused() {
    assert_eq!(Op::unpack(255), None);
}
