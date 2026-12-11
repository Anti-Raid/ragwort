use super::*;
use crate::gc::{Arena, GcVec, slot};

fn root<'gc>(mc: &Mutation<'gc>) -> GcVec<'gc> {
    GcVec::of(mc.root(0).downcast(mc).unwrap())
}

fn arena(limit: usize) -> Arena {
    let mut arena = Arena::new(limit, 1);
    arena.mutate(|mc| {
        let v = GcVec::<slot::Value>::new(mc).unwrap();
        mc.set_root(0, Value::object(mc, v.head()));
    });
    arena
}

fn parse<'gc>(h: &Nums<'_, 'gc>, text: &str) -> Integer<'gc> {
    let (negative, digits) = text.strip_prefix('-').map_or((false, text), |rest| (true, rest));
    Ints(h).parse(digits.as_bytes(), 10, negative).unwrap().unwrap()
}

#[test]
fn arithmetic_crosses_the_fixnum_edge() {
    let mut arena = arena(4 << 20);
    arena.mutate(|mc| {
        let h = Nums::new(mc);
        let max = Ints(&h).from_i64(Value::MAX_FIXNUM).unwrap();
        let one = Ints(&h).from_i64(1).unwrap();
        let past = Ints(&h).add(max, one).unwrap();
        assert!(!past.value().is_fixnum(), "the first bignum");
        assert_eq!(Ints(&h).to_string(past, 10).unwrap(), "4611686018427387904");
        let back = Ints(&h).sub(past, one).unwrap();
        assert!(back.value().is_fixnum(), "results in range are fixnums");
        assert_eq!(back, max);
        let min = Ints(&h).from_i64(Value::MIN_FIXNUM).unwrap();
        assert!(min.value().is_fixnum());
        assert!(!Ints(&h).neg(min).unwrap().value().is_fixnum());
        let big = parse(&h, "-340282366920938463463374607431768211456");
        let two = Ints(&h).from_i64(2).unwrap();
        assert_eq!(Ints(&h).compare(Ints(&h).neg(Ints(&h).expt(two, 128).unwrap()).unwrap(), big), std::cmp::Ordering::Equal);
        assert_eq!(Ints(&h).quotient(two, Ints(&h).from_i64(0).unwrap()), Err(Error::Num(NumError::DivideByZero)));
        assert_eq!(h.integer(Value::TRUE), None);
        assert_eq!(h.integer(big.value()), Some(big));
    });
}

#[test]
fn bignums_survive_collections_that_move_them() {
    let mut arena = arena(16 << 20);
    arena.set_evacuate_all(true);
    let expected: Vec<String> = arena.mutate(|mc| {
        let root = root(mc);
        let h = Nums::new(mc);
        let mut x = parse(&h, "-12345678901234567890123456789");
        (0..200)
            .map(|i| {
                let k = Ints(&h).from_i64(1_000_003 * i + 7).unwrap();
                x = Ints(&h).add(Ints(&h).mul(x, k).unwrap(), k).unwrap();
                // Allocate garbage between the values that survive.
                Ints(&h).expt(k, 9).unwrap();
                root.push(mc, x.value()).unwrap();
                Ints(&h).to_string(x, 10).unwrap()
            })
            .collect()
    });
    arena.collect();
    arena.collect();
    arena.mutate(|mc| {
        let root = root(mc);
        let h = Nums::new(mc);
        for (i, want) in expected.iter().enumerate() {
            let x = h.integer(root.get(mc, i).unwrap()).unwrap();
            assert_eq!(&Ints(&h).to_string(x, 10).unwrap(), want);
        }
    });
}

#[test]
fn ratios_live_in_the_arena() {
    let mut arena = arena(4 << 20);
    arena.set_evacuate_all(true);
    let expected = arena.mutate(|mc| {
        let root = root(mc);
        let h = Nums::new(mc);
        let (one, three) = (Ints(&h).from_i64(1).unwrap(), Ints(&h).from_i64(3).unwrap());
        let third = Rationals(&h).from_parts(one, three).unwrap();
        let half = Rationals(&h).from_parts(one, Ints(&h).from_i64(2).unwrap()).unwrap();
        let sum = Rationals(&h).add(third, half).unwrap();
        assert_eq!(Rationals(&h).to_string(sum, 10).unwrap(), "5/6");
        let whole = Rationals(&h).add(sum, Rationals(&h).from_parts(one, Ints(&h).from_i64(6).unwrap()).unwrap()).unwrap();
        assert!(whole.value().is_fixnum(), "5/6 + 1/6 is the fixnum 1");
        // A ratio of bignums.
        let big = Ints(&h).expt(three, 100).unwrap();
        let x = Rationals(&h).from_parts(big, Ints(&h).expt(Ints(&h).from_i64(2).unwrap(), 100).unwrap()).unwrap();
        assert_eq!(h.rational(x.value()), Some(x));
        assert_eq!(h.integer(x.value()), None);
        root.push(mc, sum.value()).unwrap();
        root.push(mc, x.value()).unwrap();
        [Rationals(&h).to_string(sum, 10).unwrap(), Rationals(&h).to_string(x, 10).unwrap()]
    });
    arena.collect();
    arena.mutate(|mc| {
        let root = root(mc);
        let h = Nums::new(mc);
        for (i, want) in expected.iter().enumerate() {
            let x = h.rational(root.get(mc, i).unwrap()).unwrap();
            assert_eq!(&Rationals(&h).to_string(x, 10).unwrap(), want);
        }
    });
}

#[test]
fn running_out_of_memory_is_an_error() {
    let mut arena = arena(1 << 20);
    arena.mutate(|mc| {
        let h = Nums::new(mc);
        let two = Ints(&h).from_i64(2).unwrap();
        assert_eq!(Ints(&h).expt(two, 1 << 24), Err(Error::OutOfMemory));
        assert_eq!(Ints(&h).arithmetic_shift(two, i64::MAX), Err(Error::OutOfMemory));
        let ten = Ints(&h).from_i64(10).unwrap();
        let x = Ints(&h).expt(ten, 20_000).unwrap();
        let y = Ints(&h).add(x, two).unwrap();
        Ints(&h).gcd(x, y).unwrap();
    });
}

fn number<'gc>(h: &Nums<'_, 'gc>, re: f64, im: f64) -> Number<'gc> {
    Complexes(h).rectangular(h.flonum(re).unwrap(), h.flonum(im).unwrap()).unwrap()
}

fn exact<'gc>(h: &Nums<'_, 'gc>, n: i64) -> Number<'gc> {
    h.of_real(Reals(h).from_i64(n).unwrap())
}

fn parts<'gc>(h: &Nums<'_, 'gc>, z: Number<'gc>) -> (String, String) {
    fn show<'gc>(h: &Nums<'_, 'gc>, x: Real<'gc>) -> String {
        match h.real_view(x) {
            RealView::Exact(r) => Rationals(h).to_string(r, 10).unwrap(),
            RealView::Flonum(f) => format!("{f:?}"),
        }
    }
    (show(h, Complexes(h).real_part(z)), show(h, Complexes(h).imag_part(z).unwrap()))
}

#[test]
fn flonums_and_complex_numbers_live_in_the_arena() {
    let mut arena = arena(4 << 20);
    arena.set_evacuate_all(true);
    let expected = arena.mutate(|mc| {
        let root = root(mc);
        let h = Nums::new(mc);
        let root_i = exact(&h, -4);
        let two_i = Complexes(&h).sqrt(root_i).unwrap();
        assert!(Complexes(&h).is_exact(two_i), "(sqrt -4) is exact");
        assert_eq!(parts(&h, two_i), ("0".into(), "2".into()));
        let squared = Complexes(&h).mul(two_i, two_i).unwrap();
        assert!(squared.value().is_fixnum(), "(* +2i +2i) is the fixnum -4");
        // 1e300 does not fit in the value word, so the real part is a boxed flonum.
        let huge = number(&h, 1e300, -0.5);
        let ComplexView::Complex { re, .. } = h.complex_view(huge) else { panic!() };
        assert!(Value::inline_flonum(1e300).is_none() && re.value().is_flonum());
        let sum = Complexes(&h).add(huge, exact(&h, 3)).unwrap();
        let w = Complexes(&h).exp(number(&h, 2.0, 3.0)).unwrap();
        assert_eq!(parts(&h, w), ("-7.315110094901103".into(), "1.0427436562359045".into()));
        let half = Complexes(&h).div(exact(&h, 1), exact(&h, 2)).unwrap();
        assert_eq!(h.number(half.value()), Some(half));
        assert_eq!(h.real(two_i.value()), None);
        assert_eq!(h.number(Value::TRUE), None);
        assert!(h.real(Value::inline_flonum(0.5).unwrap()).is_some());
        let kept = [two_i, sum, w];
        for z in kept {
            root.push(mc, z.value()).unwrap();
        }
        kept.map(|z| parts(&h, z))
    });
    arena.collect();
    arena.collect();
    arena.mutate(|mc| {
        let root = root(mc);
        let h = Nums::new(mc);
        for (i, want) in expected.iter().enumerate() {
            let z = h.number(root.get(mc, i).unwrap()).unwrap();
            assert_eq!(&parts(&h, z), want);
        }
    });
}
