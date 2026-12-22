use super::*;

#[test]
fn inline_flonums_round_trip_and_large_doubles_are_boxed() {
    let inline = [0.0, -0.0, 1.0, -2.5, 1e-70, 1e70, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, std::f64::consts::E];
    for real in inline {
        let Some(bits) = inline_flonum(real) else { panic!("{real:e} is inline") };
        assert!(is_flonum(bits), "{real:e}");
        assert_eq!(kind_of(bits), KIND_OF_CLASS_FLONUM, "{real:e}");
        let read = as_inline_flonum(bits).map(f64::to_bits);
        assert_eq!(read, Some(real.to_bits()), "{real:e}");
    }
    assert_eq!(inline_flonum(1.0), Some(1.0f64.to_bits().rotate_left(FLONUM_ROTATE) | FLONUM_MASK));
    assert_eq!(inline_flonum(0.0), Some(FLONUM_SPECIAL_BASE));
    for boxed in [1e300, -1e-300, 5e-324, f64::MAX, f64::from_bits(0x7FF8_0000_0000_0001)] {
        assert_eq!(inline_flonum(boxed), None, "{boxed:e}");
    }
    assert_eq!(as_inline_flonum(fixnum(3).expect("a fixnum")), None);
    assert_eq!(as_inline_flonum(VALUE_TRUE), None);
}
