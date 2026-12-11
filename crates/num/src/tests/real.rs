use std::cmp::Ordering;

use crate::int::NumError;
use crate::rational::Round;
use crate::real::*;
use crate::testing::{Oracle, ROUNDS, Rng, TestError, TestHost, TestInt, TestRational, TestReal, WIDTHS, error_token};
use crate::{Ints, Rationals};

type Op = fn(&TestHost, TestReal, TestReal) -> Result<TestReal, TestError>;

fn show(h: &TestHost, x: Result<TestReal, TestError>) -> String {
    x.map_or_else(error_token, |x| h.show_real(x))
}

fn binary(seed: u64, ops: &[(&str, Op)]) {
    let (mut rng, mut oracle) = (Rng(seed), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, y) = (h.random_real(&mut rng, 2), h.random_real(&mut rng, 2));
            for (name, op) in ops {
                oracle.case(name, &[h.show_real(x), h.show_real(y)], show(&h, op(&h, x, y)));
            }
        }
    }
    oracle.check();
}

#[test]
fn arithmetic() {
    binary(41, &[("xadd", |h, x, y| Reals(h).add(x, y)), ("xsub", |h, x, y| Reals(h).sub(x, y)), ("xmul", |h, x, y| Reals(h).mul(x, y)), ("xdiv", |h, x, y| Reals(h).div(x, y))]);
}

#[test]
fn extremes() {
    binary(42, &[("xmax", |h, x, y| Reals(h).max(x, y)), ("xmin", |h, x, y| Reals(h).min(x, y))]);
}

#[test]
fn comparisons_are_exact() {
    let (mut rng, mut oracle) = (Rng(43), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, y) = (h.random_real(&mut rng, 2), h.random_real(&mut rng, 2));
            let ours = Reals(&h).compare(x, y).unwrap().map_or("nan".to_string(), |o| (o as i8).to_string());
            oracle.case("xcmp", &[h.show_real(x), h.show_real(y)], ours);
        }
        // Integers next to `2^k` for `k` from 53 to 62, compared with the `f64` values they round to.
        for k in 53..63 {
            for n in [(1i64 << k) + 1, -(1i64 << k) - 1, (1i64 << k) - 1] {
                let (x, y) = (Reals(&h).from_i64(n).unwrap(), flo(n as f64));
                let ours = Reals(&h).compare(x, y).unwrap().map_or("nan".to_string(), |o| (o as i8).to_string());
                oracle.case("xcmp", &[h.show_real(x), h.show_real(y)], ours);
            }
        }
    }
    oracle.check();
}

#[test]
fn rounding_parts_and_exactness() {
    let (mut rng, mut oracle) = (Rng(44), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let x = h.random_real(&mut rng, 2);
            let xs = std::slice::from_ref(&h.show_real(x)).to_vec();
            for (name, mode) in [("xfloor", Round::Floor), ("xceiling", Round::Ceiling), ("xtruncate", Round::Truncate), ("xround", Round::Nearest)] {
                oracle.case(name, &xs, show(&h, Reals(&h).round(x, mode)));
            }
            oracle.case("xnumerator", &xs, show(&h, Reals(&h).numerator(x)));
            oracle.case("xdenominator", &xs, show(&h, Reals(&h).denominator(x)));
            oracle.case("xinexact", &xs, show(&h, Reals(&h).inexact(x)));
            oracle.case("xexact", &xs, show(&h, Reals(&h).exact(x)));
        }
    }
    oracle.check();
}

/// Returns a random real. Most are integers, exact or inexact, and a few are not integers.
fn random_integer(h: &TestHost, rng: &mut Rng) -> TestReal {
    match rng.below(5) {
        0 => TestReal::Exact(TestRational::Int(h.random(rng, 2))),
        1 => {
            let sign = if rng.bool() {
                1.0
            } else {
                -1.0
            };
            TestReal::Flonum((rng.below(41) as f64 - 20.0).copysign(sign))
        }
        2 => TestReal::Flonum([1e300, -2f64.powi(63), 2f64.powi(53) + 2.0, 4503599627370497.0][rng.below(4) as usize]),
        3 => TestReal::Flonum(h.random_flonum(rng)),
        _ => h.random_real(rng, 2),
    }
}

#[test]
fn integer_division_of_inexact_integers() {
    let (mut rng, mut oracle) = (Rng(45), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, y) = (random_integer(&h, &mut rng), random_integer(&h, &mut rng));
            let args = [h.show_real(x), h.show_real(y)];
            oracle.case("xquotient", &args, show(&h, Reals(&h).quotient(x, y)));
            oracle.case("xremainder", &args, show(&h, Reals(&h).remainder(x, y)));
            oracle.case("xmodulo", &args, show(&h, Reals(&h).modulo(x, y)));
        }
    }
    oracle.check();
}

fn ratio(h: &TestHost, n: i64, d: i64) -> TestReal {
    let r = Rationals(h).from_parts(Ints(h).from_i64(n).unwrap(), Ints(h).from_i64(d).unwrap()).unwrap();
    TestReal::Exact(r)
}

fn flo(f: f64) -> TestReal {
    TestReal::Flonum(f)
}

/// The cases that the Racket reference lists explicitly.
#[test]
fn exact_zero_stays_exact_where_racket_says() {
    let h = TestHost::new(64);
    let zero = ratio(&h, 0, 1);
    assert!(Reals(&h).is_exact_zero(Reals(&h).mul(zero, flo(f64::INFINITY)).unwrap()));
    assert!(Reals(&h).is_exact_zero(Reals(&h).mul(flo(f64::NAN), zero).unwrap()));
    assert!(Reals(&h).is_exact_zero(Reals(&h).div(zero, flo(0.0)).unwrap()));
    assert_eq!(Reals(&h).div(flo(1.0), zero).unwrap_err(), TestError::Num(NumError::DivideByZero));
    assert_eq!(h.show_real(Reals(&h).div(flo(1.0), flo(0.0)).unwrap()), h.show_real(flo(f64::INFINITY)));
    assert_eq!(h.show_real(Reals(&h).add(zero, flo(1.5)).unwrap()), h.show_real(flo(1.5)));
    let three = Reals(&h).max(Reals(&h).max(ratio(&h, 1, 1), ratio(&h, 3, 1)).unwrap(), flo(2.0)).unwrap();
    assert_eq!(h.show_real(three), h.show_real(flo(3.0)));
    assert_eq!(h.show_real(Reals(&h).quotient(flo(-10.0), ratio(&h, 3, 1)).unwrap()), h.show_real(flo(-3.0)));
    assert_eq!(Reals(&h).quotient(flo(1.5), ratio(&h, 1, 1)).unwrap_err(), TestError::Num(NumError::NotInteger));
    assert_eq!(h.show_real(Reals(&h).numerator(flo(2.3)).unwrap()), h.show_real(flo(2589569785738035.0)));
    assert_eq!(h.show_real(Reals(&h).denominator(flo(2.3)).unwrap()), h.show_real(flo(1125899906842624.0)));
    assert_eq!(h.show_real(Reals(&h).round(flo(2.5), Round::Nearest).unwrap()), h.show_real(flo(2.0)));
    assert_eq!(Reals(&h).compare(ratio(&h, 1, 3), flo(1.0 / 3.0)).unwrap(), Some(Ordering::Greater));
    assert_eq!(Reals(&h).compare(flo(f64::NAN), flo(f64::NAN)).unwrap(), None);
    assert_eq!(Reals(&h).compare(flo(0.0), flo(-0.0)).unwrap(), Some(Ordering::Equal));
}

#[test]
fn eqv_tells_exactness_and_zero_signs_apart() {
    let h = TestHost::new(64);
    let other_nan = flo(f64::from_bits(f64::NAN.to_bits() ^ 1));
    assert!(Reals(&h).eqv(flo(f64::NAN), other_nan) && hash_of_in(&h, flo(f64::NAN)) == hash_of_in(&h, other_nan));
    assert!(Reals(&h).eqv(flo(f64::NAN), flo(-f64::NAN)));
    assert!(!Reals(&h).eqv(flo(0.0), flo(-0.0)));
    assert!(!Reals(&h).eqv(ratio(&h, 1, 1), flo(1.0)));
    assert!(Reals(&h).eqv(ratio(&h, 6, 4), ratio(&h, 3, 2)));
    assert!(!Reals(&h).eqv(ratio(&h, 1, 2), ratio(&h, 1, 3)));
    let mut rng = Rng(46);
    let hosts = WIDTHS.map(TestHost::new);
    for _ in 0..ROUNDS / 4 {
        let x = hosts[0].random_real(&mut rng, 3);
        assert!(Reals(&hosts[0]).eqv(x, x));
        // An exact number rebuilt in a narrower host takes other code paths but must hash the same.
        let text = hosts[0].show_real(x);
        for other in &hosts[1..] {
            let y = match x {
                TestReal::Flonum(f) => flo(f),
                TestReal::Exact(r) => {
                    let (n, d) = (Rationals(&hosts[0]).numerator(r), Rationals(&hosts[0]).denominator(r).unwrap());
                    TestReal::Exact(Rationals(other).from_parts(rebuild(&hosts[0], other, n), rebuild(&hosts[0], other, d)).unwrap())
                }
            };
            assert_eq!(hash_of_in(other, y), hash_of_in(&hosts[0], x), "{text}");
        }
    }
}

/// Rebuilds the integer `n` of host `from` in host `to`.
fn rebuild(from: &TestHost, to: &TestHost, n: TestInt) -> TestInt {
    let text = Ints(from).to_string(n, 16).unwrap();
    let (negative, digits) = text.strip_prefix('-').map_or((false, text.as_str()), |rest| (true, rest));
    Ints(to).parse(digits.as_bytes(), 16, negative).unwrap().unwrap()
}

fn hash_of_in(h: &TestHost, x: TestReal) -> u64 {
    let mut state = std::hash::DefaultHasher::new();
    Reals(h).hash(x, &mut state);
    std::hash::Hasher::finish(&state)
}

/// In a power-of-two radix, an inexact number is written exactly. The value of the text
/// equals the value of the `f64`.
#[test]
fn flonums_write_exactly_in_powers_of_two() {
    let h = TestHost::new(WIDTHS[0]);
    let mut rng = Rng(77);
    let specials = [0.5, 1.0, 1.5, 0.1, 6.0, f64::MIN_POSITIVE, 5e-324, f64::MAX, 1e21, 123.456];
    let randoms = (0..2000).map(|_| f64::from_bits(rng.u64())).filter(|f| f.is_finite());
    for f in specials.into_iter().chain(randoms) {
        for radix in [2u32, 8, 16, 32] {
            let text = Reals(&h).to_string(h.flonum(f).unwrap(), radix).unwrap();
            let (negative, unsigned) = text.strip_prefix('-').map_or((false, &*text), |t| (true, t));
            assert_eq!(negative, f.is_sign_negative(), "{text}");
            let (whole, fraction) = unsigned.split_once('.').expect("a point");
            assert!(!fraction.is_empty() && (fraction == "0" || !fraction.ends_with('0')), "{text}");
            let digits = format!("{whole}{fraction}");
            let n = Ints(&h).parse(digits.as_bytes(), radix, false).unwrap().expect("digits");
            let scale = Ints(&h).expt(Ints(&h).from_i64(radix as i64).unwrap(), fraction.len() as u64).unwrap();
            // Compare `n / scale` with `|f| = num / den` by cross-multiplication.
            let q = Rationals(&h).from_f64(f.abs()).unwrap();
            let (num, den) = (Rationals(&h).numerator(q), Rationals(&h).denominator(q).unwrap());
            assert_eq!(Ints(&h).compare(Ints(&h).mul(n, den).unwrap(), Ints(&h).mul(num, scale).unwrap()), Ordering::Equal, "{f:e} in {radix}: {text}");
        }
    }
}
