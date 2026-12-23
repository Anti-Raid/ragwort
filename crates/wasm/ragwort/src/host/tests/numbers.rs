use crate::host::support::{Loader, runtime};

use super::*;

/// Integers around the limits of a value word, and those of an `i64`.
const INTEGERS: [i64; 11] = [0, 1, -1, 1 << 32, (1 << 62) - 1, 1 << 62, -(1 << 62), -(1 << 62) - 1, i64::MAX, i64::MIN, i64::MIN + 1];

const REALS: [f64; 14] = [
    0.0, -0.0, 1.0, -1.5, 0.1, 1e10, 1e100, -1e-100, 1e300, 1e-300, f64::MAX, f64::MIN_POSITIVE, f64::INFINITY, f64::NEG_INFINITY,
];

#[test]
fn numbers_and_booleans_come_back_as_they_went() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    for number in INTEGERS {
        let slot = host.push_integer(number).unwrap();
        assert_eq!(host.read_integer(slot), Ok(number));
        assert_eq!(host.print(slot, PrintMode::Write).unwrap(), number.to_string());
        assert_eq!(host.read_real(slot), Ok(number as f64));
    }
    for real in REALS {
        let slot = host.push_real(real).unwrap();
        assert_eq!(host.read_real(slot).unwrap().to_bits(), real.to_bits());
        assert_eq!(host.read_integer(slot), Err(Fault::WrongType), "{real} is no exact integer");
    }
    for truth in [true, false] {
        let slot = host.push_boolean(truth).unwrap();
        assert_eq!(host.read_boolean(slot), Ok(truth));
        assert_eq!((host.read_integer(slot), host.read_real(slot)), (Err(Fault::WrongType), Err(Fault::WrongType)));
    }
    let void = host.push_void().unwrap();
    assert_eq!(host.read_boolean(void), Err(Fault::WrongType));
}

/// A word that Rust makes is the one that the runtime makes for the same number.
#[test]
fn the_words_of_numbers_are_those_of_the_runtime() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    for number in INTEGERS {
        let made = host.base_mut().call_value(Export::NumFromI64, &[number as u64]).unwrap().word();
        match Word::from_i64(number) {
            Some(word) => assert_eq!(word, made, "{number}"),
            None => assert_eq!(made.as_fixnum(), None, "{number}"),
        }
    }
    // Every exponent, with several mantissas: the words of the special doubles must stay free.
    for exponent in 0..2048_u64 {
        for mantissa in [0, 1, 2, 3, 4, 5, 0x8_0000_0000_0000, 0xF_FFFF_FFFF_FFFF] {
            for sign in [0, 1] {
                let bits = sign << 63 | exponent << 52 | mantissa;
                let made = host.base_mut().call_value(Export::Flonum, &[bits]).unwrap().word();
                match Word::from_f64(f64::from_bits(bits)) {
                    Some(word) => {
                        assert_eq!(word, made, "{bits:#x}");
                        assert_eq!(word.as_f64().map(f64::to_bits), Some(bits));
                    }
                    None => assert_eq!(made.as_f64(), None, "{bits:#x}"),
                }
            }
        }
    }
}

#[test]
fn a_number_of_a_program_is_read_as_what_it_is() {
    let mut loader = Loader::scheme(16 << 20);
    for (source, integer, real) in [
        ("(* 4611686018427387904 2)", Err(Fault::OutOfRange), Ok(9223372036854775808.0)),
        ("(- (* 4611686018427387904 4))", Err(Fault::OutOfRange), Ok(-18446744073709551616.0)),
        ("(/ 1 4)", Err(Fault::WrongType), Err(Fault::WrongType)),
        ("(inexact (/ 1 4))", Err(Fault::WrongType), Ok(0.25)),
        ("(make-rectangular 1 2)", Err(Fault::WrongType), Err(Fault::WrongType)),
        ("\"12\"", Err(Fault::WrongType), Err(Fault::WrongType)),
        ("'()", Err(Fault::WrongType), Err(Fault::WrongType)),
    ] {
        let root = loader.last(&format!("(require scheme)\n{source}\n"));
        let mut step = loader.runtime.step().unwrap();
        let mut host = step.host().unwrap();
        let slot = host.push_root(&root).unwrap();
        assert_eq!((host.read_integer(slot), host.read_real(slot)), (integer, real), "{source}");
    }
}
