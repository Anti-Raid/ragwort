use std::cmp::Ordering;

use crate::bigint::Digits;
use crate::int::*;
use crate::testing::{Oracle, ROUNDS, Rng, TestError, TestHost, TestInt, WIDTHS, cells, hex_i64};

fn binary(oracle_op: &str, seed: u64, max_len: usize, op: fn(&TestHost, TestInt, TestInt) -> Result<TestInt, TestError>) {
    let (mut rng, mut oracle) = (Rng(seed), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, y) = (h.random(&mut rng, max_len), h.random(&mut rng, max_len));
            match op(&h, x, y) {
                Ok(z) => oracle.case(oracle_op, &[h.show(x), h.show(y)], h.show(z)),
                Err(TestError::Num(NumError::DivideByZero)) => assert_eq!(Ints(&h).sign(y), Ordering::Equal),
                Err(e) => panic!("{e:?}"),
            }
        }
    }
    oracle.check();
}

#[test]
fn addition() {
    binary("add", 11, 4, |h, x, y| Ints(h).add(x, y));
}

#[test]
fn subtraction() {
    binary("sub", 12, 4, |h, x, y| Ints(h).sub(x, y));
}

/// Subtracts long operands whose difference has only a few digits or is a small integer.
#[test]
fn cancelling_subtraction() {
    let (mut rng, mut oracle) = (Rng(23), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, d) = (h.random(&mut rng, 8), h.random(&mut rng, 2));
            let y = Ints(&h).add(x, d).unwrap();
            oracle.case("sub", &[h.show(y), h.show(x)], h.show(Ints(&h).sub(y, x).unwrap()));
        }
    }
    oracle.check();
}

#[test]
fn multiplication() {
    binary("mul", 13, 4, |h, x, y| Ints(h).mul(x, y));
}

/// Zero times an integer too long for the stack is the small zero, in either order. Dividing by it is a division by zero.
#[test]
fn zero_times_long() {
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        let ints = Ints(&h);
        let zero = ints.from_i64(0).expect("zero");
        let long = ints.arithmetic_shift(ints.from_i64(-3).expect("small"), 400).expect("shift");
        for product in [ints.mul(zero, long), ints.mul(long, zero)] {
            let product = product.expect("product");
            assert_eq!(h.show(product), h.show(zero));
            assert_eq!(ints.sign(product), Ordering::Equal);
            assert!(matches!(ints.quotient(long, product), Err(TestError::Num(NumError::DivideByZero))));
        }
    }
}

#[test]
fn quotients() {
    binary("quot", 14, 6, |h, x, y| Ints(h).quotient(x, y));
}

#[test]
fn remainders() {
    binary("rem", 15, 6, |h, x, y| Ints(h).remainder(x, y));
}

#[test]
fn moduli() {
    binary("mod", 16, 6, |h, x, y| Ints(h).modulo(x, y));
}

#[test]
fn floor_quotients() {
    binary("fquot", 17, 6, |h, x, y| Ints(h).floor_quotient(x, y));
}

#[test]
fn gcds() {
    binary("gcd", 18, 6, |h, x, y| Ints(h).gcd(x, y));
}

#[test]
fn lcms() {
    binary("lcm", 19, 4, |h, x, y| Ints(h).lcm(x, y));
}

#[test]
fn bitwise_and_or_xor() {
    binary("and", 20, 4, |h, x, y| Ints(h).bitwise_and(x, y));
    binary("or", 21, 4, |h, x, y| Ints(h).bitwise_or(x, y));
    binary("xor", 22, 4, |h, x, y| Ints(h).bitwise_xor(x, y));
}

#[test]
fn quotient_and_remainder_together_match_apart() {
    let mut rng = Rng(23);
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, y) = (h.random(&mut rng, 6), h.random(&mut rng, 6));
            if Ints(&h).sign(y) == Ordering::Equal {
                assert_eq!(Ints(&h).quotient_remainder(x, y).unwrap_err(), TestError::Num(NumError::DivideByZero));
                continue;
            }
            let (q, r) = Ints(&h).quotient_remainder(x, y).unwrap();
            assert_eq!(h.show(q), h.show(Ints(&h).quotient(x, y).unwrap()));
            assert_eq!(h.show(r), h.show(Ints(&h).remainder(x, y).unwrap()));
        }
    }
}

#[test]
fn comparisons_and_predicates() {
    let (mut rng, mut oracle) = (Rng(24), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, y) = (h.random(&mut rng, 3), h.random(&mut rng, 3));
            let (xs, ys) = (h.show(x), h.show(y));
            oracle.case("cmp", &[xs.clone(), ys], (Ints(&h).compare(x, y) as i8).to_string());
            oracle.case("cmp", &[xs.clone(), "0".into()], (Ints(&h).sign(x) as i8).to_string());
            oracle.case("even", std::slice::from_ref(&xs), (Ints(&h).is_even(x) as u8).to_string());
            oracle.case("ilen", std::slice::from_ref(&xs), format!("{:x}", Ints(&h).integer_length(x)));
            oracle.case("f64", std::slice::from_ref(&xs), format!("{:x}", Ints(&h).to_f64(x).to_bits()));
            oracle.case("neg", std::slice::from_ref(&xs), h.show(Ints(&h).neg(x).unwrap()));
            oracle.case("abs", std::slice::from_ref(&xs), h.show(Ints(&h).abs(x).unwrap()));
            oracle.case("not", std::slice::from_ref(&xs), h.show(Ints(&h).bitwise_not(x).unwrap()));
            let small = Ints(&h).to_i64(x).map_or("none".into(), hex_i64);
            oracle.case("i64", &[xs], small);
        }
    }
    oracle.check();
}

fn hash_of(h: &TestHost, x: TestInt) -> u64 {
    let mut state = std::hash::DefaultHasher::new();
    Ints(h).hash(x, &mut state);
    std::hash::Hasher::finish(&state)
}

#[test]
fn equal_integers_hash_the_same_however_they_are_held() {
    let mut rng = Rng(29);
    let hosts = WIDTHS.map(TestHost::new);
    let mut seen = std::collections::HashMap::new();
    for _ in 0..ROUNDS {
        let x = hosts[0].random(&mut rng, 4);
        let text = Ints(&hosts[0]).to_string(x, 16).unwrap();
        let (negative, digits) = text.strip_prefix('-').map_or((false, text.as_str()), |rest| (true, rest));
        let want = hash_of(&hosts[0], x);
        for h in &hosts[1..] {
            let same = Ints(h).parse(digits.as_bytes(), 16, negative).unwrap().unwrap();
            assert_eq!(hash_of(h, same), want, "{text}");
        }
        // Different values should practically never collide.
        if let Some(other) = seen.insert(want, text.clone()) {
            assert_eq!(other, text, "hash collision");
        }
    }
    // Values of one to four digits, in either sign. The top digit is 1 and every lower digit is 0, 1 or `u64::MAX`. All of them must hash differently.
    let h = &hosts[2];
    let (mut values, mut hashes) = (std::collections::HashSet::new(), std::collections::HashSet::new());
    for len in 0..4 {
        for digit in [0, 1, u64::MAX] {
            for negative in [false, true] {
                let mut digits = vec![digit; len];
                digits.push(1);
                if values.insert((negative, digits.clone())) {
                    let x = Ints(h).from_digits(negative, Digits::new(&cells(&digits))).unwrap();
                    assert!(hashes.insert(hash_of(h, x)), "{negative} {digits:?}");
                }
            }
        }
    }
}

#[test]
fn bit_counts_tests_and_fields() {
    let (mut rng, mut oracle) = (Rng(26), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let (x, y) = (h.random(&mut rng, 4), h.random(&mut rng, 4));
            let (xs, ys) = (h.show(x), h.show(y));
            let (index, start) = (rng.below(300), rng.below(150));
            let end = start + rng.below(150);
            oracle.case("popcount", std::slice::from_ref(&xs), format!("{:x}", Ints(&h).bit_count(x).unwrap()));
            oracle.case("bitset", &[hex_i64(index as i64), xs.clone()], u8::from(Ints(&h).bit_set(x, index)).to_string());
            oracle.case("bitfield", &[xs.clone(), hex_i64(start as i64), hex_i64(end as i64)], h.show(Ints(&h).bit_field(x, start, end).unwrap()));
            oracle.case("bfreplace", &[xs, ys, hex_i64(start as i64), hex_i64(end as i64)], h.show(Ints(&h).bit_field_replace(x, y, start, end).unwrap()));
        }
    }
    oracle.check();
}

#[test]
fn shifts() {
    let (mut rng, mut oracle) = (Rng(25), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let x = h.random(&mut rng, 4);
            let shift = rng.below(400) as i64 - 200;
            let ours = h.show(Ints(&h).arithmetic_shift(x, shift).unwrap());
            oracle.case("ash", &[h.show(x), hex_i64(shift)], ours);
        }
        // A left shift whose result is too big to allocate, and right shifts past every bit.
        let x = Ints(&h).from_i64(-5).unwrap();
        assert_eq!(Ints(&h).arithmetic_shift(x, i64::MAX).unwrap_err(), TestError::TooBig);
        assert_eq!(h.show(Ints(&h).arithmetic_shift(x, i64::MIN).unwrap()), "-1");
        let zero = Ints(&h).from_i64(0).unwrap();
        assert_eq!(h.show(Ints(&h).arithmetic_shift(zero, i64::MAX).unwrap()), "0");
    }
    oracle.check();
}

#[test]
fn powers() {
    let (mut rng, mut oracle) = (Rng(26), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() / 4 {
            let x = h.random(&mut rng, 2);
            let e = rng.below(40);
            oracle.case("expt", &[h.show(x), format!("{e:x}")], h.show(Ints(&h).expt(x, e).unwrap()));
        }
    }
    oracle.check();
}

#[test]
fn doubles_convert_exactly() {
    let (mut rng, mut oracle) = (Rng(27), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        let mut edges = vec![0.0, -0.0, 1.0, -1.0, 9.223_372_036_854_776e18, -9.223_372_036_854_776e18, f64::MAX, -f64::MAX];
        edges.extend((0..ROUNDS / WIDTHS.len()).map(|_| f64::from_bits(rng.u64()).trunc()).filter(|f| f.is_finite()));
        for f in edges {
            let x = Ints(&h).from_integral_f64(f).unwrap();
            oracle.case("fromf64", &[format!("{:x}", f.to_bits())], h.show(x));
            assert_eq!(Ints(&h).to_f64(x), f);
        }
    }
    oracle.check();
}

#[test]
fn strings_round_trip() {
    let (mut rng, mut oracle) = (Rng(28), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let x = h.random(&mut rng, 5);
            let radix = rng.below(35) as u32 + 2;
            let text = Ints(&h).to_string(x, radix).unwrap();
            oracle.case("radix", &[h.show(x), format!("{radix:x}")], text.clone());
            let (negative, digits) = match text.strip_prefix('-') {
                Some(rest) => (true, rest),
                None => (false, text.as_str()),
            };
            let back = Ints(&h).parse(digits.as_bytes(), radix, negative).unwrap().unwrap();
            assert_eq!(Ints(&h).compare(back, x), Ordering::Equal);
            h.show(back);
        }
        assert!(Ints(&h).parse(b"", 10, false).unwrap().is_none());
        assert!(Ints(&h).parse(b"12a", 10, false).unwrap().is_none());
        assert!(Ints(&h).parse(b"-1", 10, false).unwrap().is_none());
        assert_eq!(h.show(Ints(&h).parse(b"0000", 10, true).unwrap().unwrap()), "0");
    }
    oracle.check();
}

/// Integer square roots of perfect squares, of their neighbours, and of arbitrary values.
#[test]
fn square_roots() {
    let (mut rng, mut oracle) = (Rng(24), Oracle::default());
    for bits in WIDTHS {
        let h = TestHost::new(bits);
        for _ in 0..ROUNDS / WIDTHS.len() {
            let s = Ints(&h).abs(h.random(&mut rng, 6)).unwrap();
            let square = Ints(&h).mul(s, s).unwrap();
            let one = Ints(&h).from_i64(1).unwrap();
            let below = if Ints(&h).sign(square) == Ordering::Greater {
                Ints(&h).sub(square, one).unwrap()
            } else {
                square
            };
            for x in [square, below, Ints(&h).add(square, one).unwrap(), Ints(&h).abs(h.random(&mut rng, 8)).unwrap()] {
                oracle.case("isqrt", &[h.show(x)], h.show(Ints(&h).isqrt(x).unwrap()));
            }
        }
    }
    oracle.check();
}
