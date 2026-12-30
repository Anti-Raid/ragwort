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
        Op::StepGreaterEqSmall { at: 1, by: -128, limit: -3 },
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
fn a_step_takes_the_test_of_its_loop() {
    let step = Op::Step { at: 7, by: -2 };
    let tests = [
        (Op::TestNumEq { left: 7, right: 9 }, Op::StepNumEq { at: 7, by: -2, limit: 9 }),
        (Op::TestLess { left: 7, right: 9 }, Op::StepLess { at: 7, by: -2, limit: 9 }),
        (Op::TestLessEq { left: 7, right: 9 }, Op::StepLessEq { at: 7, by: -2, limit: 9 }),
        (Op::TestGreater { left: 7, right: 9 }, Op::StepGreater { at: 7, by: -2, limit: 9 }),
        (Op::TestGreaterEq { left: 7, right: 9 }, Op::StepGreaterEq { at: 7, by: -2, limit: 9 }),
        (Op::TestNumEqSmall { left: 7, right: -128 }, Op::StepNumEqSmall { at: 7, by: -2, limit: -128 }),
        (Op::TestLessSmall { left: 7, right: 127 }, Op::StepLessSmall { at: 7, by: -2, limit: 127 }),
        (Op::TestLessEqSmall { left: 7, right: 0 }, Op::StepLessEqSmall { at: 7, by: -2, limit: 0 }),
        (Op::TestGreaterSmall { left: 7, right: 0 }, Op::StepGreaterSmall { at: 7, by: -2, limit: 0 }),
        (Op::TestGreaterEqSmall { left: 7, right: 0 }, Op::StepGreaterEqSmall { at: 7, by: -2, limit: 0 }),
    ];
    for (test, combined) in tests {
        assert_eq!(step.before(test), combined);
        assert_eq!(Op::Step { at: 8, by: -2 }.before(test), Op::Step { at: 8, by: -2 }, "{test:?} compares another register");
    }
    // The limit is the counter itself, does not fit, or there is no comparison.
    for test in [Op::TestLess { left: 7, right: 7 }, Op::TestLessSmall { left: 7, right: 128 }, Op::TestNull { from: 7 }] {
        assert_eq!(step.before(test), step);
    }
    assert_eq!(Op::AddSmall { to: 1, left: 1, right: 127 }.as_step(), Some(Op::Step { at: 1, by: 127 }));
    assert_eq!(Op::SubSmall { to: 1, left: 1, right: 127 }.as_step(), Some(Op::Step { at: 1, by: -127 }));
    // A step names its operator by its sign.
    for op in [Op::AddSmall { to: 1, left: 1, right: -1 }, Op::SubSmall { to: 1, left: 1, right: -1 }, Op::AddSmall { to: 1, left: 2, right: 1 }, Op::SubSmall { to: 1, left: 1, right: 0 }] {
        assert_eq!(op.as_step(), None);
    }
}

#[test]
fn an_unknown_operation_number_is_refused() {
    assert_eq!(Op::unpack(255), None);
}
