//! Test helpers. Results are checked against Python. Each test runs its cases and then
//! has `oracle.py` compute the expected results for all of them in one batch. Under Miri the cases still run, but the results are not checked.

use std::cell::{Cell, OnceCell};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

use crate::bigint::{Digit, Digits, RWDigits};
use crate::int::*;
use crate::{Complexes, Rationals, Reals};

pub const ROUNDS: usize = if cfg!(miri) {
    30
} else {
    4000
};

/// A SplitMix64 random number generator.
pub struct Rng(pub u64);

impl Rng {
    pub fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.u64() % n
    }

    pub fn bool(&mut self) -> bool {
        self.u64() & 1 == 1
    }

    /// Returns up to `max_len` random digits. Many digits are edge values: zero, all ones, or only the top bit set. The top digit is never zero.
    pub fn digits(&mut self, max_len: usize) -> Vec<Cell<Digit>> {
        let len = self.below(max_len as u64 + 1) as usize;
        let mut x: Vec<Digit> = (0..len)
            .map(|_| match self.below(6) {
                0 => 0,
                1 => Digit::MAX,
                2 => 1 << 63,
                3 => self.below(4),
                _ => self.u64(),
            })
            .collect();
        if let Some(top) = x.last_mut()
            && *top == 0
        {
            *top = self.u64().max(1);
        }
        cells(&x)
    }

    pub fn nonzero(&mut self, max_len: usize) -> Vec<Cell<Digit>> {
        loop {
            let x = self.digits(max_len);
            if !x.is_empty() {
                return x;
            }
        }
    }
}

/// Returns `x` as cells, for use with [`Digits::new`].
pub fn cells(x: &[Digit]) -> Vec<Cell<Digit>> {
    x.iter().copied().map(Cell::new).collect()
}

pub fn hex(x: Digits<'_>) -> String {
    let x = x.normalize();
    let mut text = format!("{:x}", x.msd());
    for i in (0..x.len().saturating_sub(1)).rev() {
        write!(text, "{:016x}", x.at(i)).unwrap();
    }
    text
}

pub fn signed(x: Digits<'_>, negative: bool) -> String {
    if negative && !x.is_zero() {
        format!("-{}", hex(x))
    } else {
        hex(x)
    }
}

#[derive(Default)]
pub struct Oracle {
    input: String,
    ours: Vec<String>,
}

impl Oracle {
    pub fn case(&mut self, op: &str, args: &[String], ours: String) {
        writeln!(self.input, "{op} {}", args.join(" ")).unwrap();
        self.ours.push(ours);
    }

    pub fn check(self) {
        if cfg!(miri) {
            return;
        }
        let mut child = Command::new("python3")
            .args(["-I", "-c", include_str!("oracle.py")])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("the bigint tests check their answers with python3");
        let mut stdin = child.stdin.take().unwrap();
        let input = self.input.clone();
        let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
        let output = child.wait_with_output().unwrap();
        let written = writer.join().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        written.unwrap();
        let expected = String::from_utf8(output.stdout).unwrap();
        assert_eq!(expected.lines().count(), self.ours.len());
        for ((case, want), ours) in self.input.lines().zip(expected.lines()).zip(&self.ours) {
            assert_eq!(ours, want, "{case}");
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum TestInt {
    Small(i64),
    Big { negative: bool, at: usize },
}

#[derive(Debug, PartialEq)]
pub enum TestError {
    Num(NumError),
    TooBig,
}

impl From<NumError> for TestError {
    fn from(error: NumError) -> Self {
        Self::Num(error)
    }
}

/// Digits in cells, in the form that a host lends out for writing.
type Cells = Box<[Cell<Digit>]>;

/// A test host. It holds small integers in `bits` bits, so a narrow host takes the big-integer paths more often. Big
/// integers are written in place, as in an arena. Each one is stored in a cell that is set once, so views can
/// borrow existing integers while new ones are added.
pub struct TestHost {
    bits: u32,
    /// The digits of each big integer, including the digits that were allocated but not kept.
    bigs: Box<[OnceCell<Cells>]>,
    /// The number of digits that each big integer kept.
    kept: Box<[Cell<usize>]>,
    used: Cell<usize>,
}

pub const CAPACITY: usize = if cfg!(miri) {
    1 << 12
} else {
    1 << 16
};

impl TestHost {
    pub fn new(bits: u32) -> Self {
        let bigs = (0..CAPACITY).map(|_| OnceCell::new()).collect();
        Self { bits, bigs, kept: (0..CAPACITY).map(|_| Cell::new(0)).collect(), used: Cell::new(0) }
    }

    pub fn digits(&self, at: usize) -> &[Cell<Digit>] {
        &self.bigs[at].get().expect("made by this host")[..self.kept[at].get()]
    }
}

impl Host for TestHost {
    type Int = TestInt;
    type Error = TestError;

    fn view(&self, x: TestInt) -> IntView<'_> {
        match x {
            TestInt::Small(n) => IntView::Small(n),
            TestInt::Big { negative, at } => IntView::Big { negative, digits: Digits::new(self.digits(at)) },
        }
    }

    fn small(&self, n: i64) -> Option<TestInt> {
        let fits = self.bits >= 64 || (-(1i64 << (self.bits - 1))..1i64 << (self.bits - 1)).contains(&n);
        if fits {
            Some(TestInt::Small(n))
        } else {
            None
        }
    }

    fn big(&self, negative: bool, len: usize, init: impl FnOnce(RWDigits<'_>) -> usize) -> Result<TestInt, TestError> {
        if len > 1 << 12 {
            return Err(TestError::TooBig);
        }
        let at = self.used.get();
        let slot = self.bigs.get(at).expect("test host is full");
        slot.set(cells(&vec![0; len]).into_boxed_slice()).expect("cells are set once");
        self.used.set(at + 1);
        let kept = init(RWDigits::of_cells(slot.get().expect("just set"))).min(len);
        self.kept[at].set(kept);
        Ok(TestInt::Big { negative, at })
    }
}

pub const WIDTHS: [u32; 4] = [64, 63, 9, 2];

pub fn hex_i64(n: i64) -> String {
    let sign = if n < 0 {
        "-"
    } else {
        ""
    };
    format!("{sign}{:x}", n.unsigned_abs())
}

impl TestHost {
    /// Asserts that `x` is normalized, that its allocation holds at most twice the digits it kept, and that the digits
    /// past the kept ones are zero. Returns `x` as hexadecimal text, which the oracle reads.
    pub fn show(&self, x: TestInt) -> String {
        if let TestInt::Big { negative, at } = x {
            let digits = self.digits(at);
            assert!(!digits.is_empty() && digits.last().unwrap().get() != 0, "big zero or high zero digits");
            let all = self.bigs[at].get().expect("made by this host");
            assert!(all.len() <= 2 * digits.len(), "{} digits kept of {}", digits.len(), all.len());
            assert!(all[digits.len()..].iter().all(|digit| digit.get() == 0), "digits left past those kept");
            let value = if digits.len() == 1 {
                let small = if negative {
                    (digits[0].get() as i64).wrapping_neg()
                } else {
                    digits[0].get() as i64
                };
                Some(small)
            } else {
                None
            };
            let small = value.filter(|&number| (number < 0) == negative && number != 0).and_then(|number| self.small(number));
            assert!(small.is_none(), "{x:?} should be small");
        }
        Ints(self).to_string(x, 16).unwrap()
    }

    /// Returns a random integer. Many results are near the limits of the small range or near digit boundaries.
    pub fn random(&self, rng: &mut Rng, max_len: usize) -> TestInt {
        let edges = [0, 1, -1, i64::MAX, i64::MIN, 1 << 62, -(1 << 62), (1 << 62) - 1, 255, 256, -256, -257, 2, -2];
        match rng.below(4) {
            0 => {
                let n = edges[rng.below(edges.len() as u64) as usize];
                let n = n.wrapping_add(rng.below(3) as i64 - 1);
                let narrowed = if self.bits < 64 && rng.bool() {
                    n >> (64 - self.bits)
                } else {
                    n
                };
                Ints(self).from_i64(narrowed).unwrap()
            }
            1 => Ints(self).from_i64(rng.u64() as i64 >> rng.below(64)).unwrap(),
            _ => Ints(self).from_digits(rng.bool(), Digits::new(&rng.digits(max_len))).unwrap(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum TestRational {
    Int(TestInt),
    Ratio(TestInt, TestInt),
}

impl crate::RationalHost for TestHost {
    type Rational = TestRational;

    fn rational_view(&self, x: TestRational) -> crate::RationalView<TestInt> {
        match x {
            TestRational::Int(n) => crate::RationalView::Integer(n),
            TestRational::Ratio(num, den) => crate::RationalView::Ratio { num, den },
        }
    }

    fn of_int(&self, x: TestInt) -> TestRational {
        TestRational::Int(x)
    }

    fn ratio(&self, num: TestInt, den: TestInt) -> Result<TestRational, TestError> {
        let one = Ints(self).from_i64(1).unwrap();
        assert_eq!(Ints(self).compare(den, one), std::cmp::Ordering::Greater, "denominator {}", self.show(den));
        let divisor = Ints(self).gcd(num, den).unwrap();
        assert_eq!(Ints(self).compare(divisor, one), std::cmp::Ordering::Equal, "{}/{} isn't reduced", self.show(num), self.show(den));
        Ok(TestRational::Ratio(num, den))
    }
}

impl TestHost {
    /// Returns a rational as text that the oracle reads. Each part is checked by `show`.
    pub fn show_rational(&self, x: TestRational) -> String {
        match x {
            TestRational::Int(n) => self.show(n),
            TestRational::Ratio(num, den) => format!("{}/{}", self.show(num), self.show(den)),
        }
    }

    pub fn random_rational(&self, rng: &mut Rng, max_len: usize) -> TestRational {
        if rng.below(4) == 0 {
            return TestRational::Int(self.random(rng, max_len));
        }
        let num = self.random(rng, max_len);
        let den = loop {
            let den = self.random(rng, max_len);
            if Ints(self).sign(den) != std::cmp::Ordering::Equal {
                break den;
            }
        };
        Rationals(self).from_parts(num, den).unwrap()
    }
}

#[derive(Clone, Copy, Debug)]
pub enum TestReal {
    Exact(TestRational),
    Flonum(f64),
}

#[derive(Clone, Copy, Debug)]
pub enum TestNumber {
    Real(TestReal),
    Complex(TestReal, TestReal),
}

impl crate::RealHost for TestHost {
    type Real = TestReal;

    fn real_view(&self, x: TestReal) -> crate::RealView<TestRational> {
        match x {
            TestReal::Exact(fraction) => crate::RealView::Exact(fraction),
            TestReal::Flonum(float) => crate::RealView::Flonum(float),
        }
    }

    fn of_rational(&self, x: TestRational) -> TestReal {
        TestReal::Exact(x)
    }

    fn flonum(&self, value: f64) -> Result<TestReal, TestError> {
        Ok(TestReal::Flonum(value))
    }
}

impl crate::ComplexHost for TestHost {
    type Number = TestNumber;

    fn complex_view(&self, x: TestNumber) -> crate::ComplexView<TestReal> {
        match x {
            TestNumber::Real(real) => crate::ComplexView::Real(real),
            TestNumber::Complex(re, im) => crate::ComplexView::Complex { re, im },
        }
    }

    fn of_real(&self, x: TestReal) -> TestNumber {
        TestNumber::Real(x)
    }

    fn complex(&self, re: TestReal, im: TestReal) -> Result<TestNumber, TestError> {
        assert!(!Reals(self).is_exact_zero(im), "complex with an exact zero imaginary part");
        let shape = Reals(self).is_exact(re) == Reals(self).is_exact(im) || Reals(self).is_exact_zero(re) && !Reals(self).is_exact(im);
        assert!(shape, "complex of mixed exactness: {} {}", self.show_real(re), self.show_real(im));
        Ok(TestNumber::Complex(re, im))
    }
}

/// Edge-case `f64` values: zeros, infinities, NaN, the ends of the range, values near the powers of
/// two where integers stop being exact, and fractions that are exact in binary.
const FLONUM_EDGES: [f64; 22] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    0.5,
    -2.5,
    3.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    f64::MAX,
    -f64::MAX,
    f64::MIN_POSITIVE,
    5e-324,
    9007199254740992.0,
    9007199254740993.0,
    -9223372036854775808.0,
    1e300,
    1e-300,
    0.1,
    -7.0,
    1.25,
];

impl TestHost {
    pub fn show_real(&self, x: TestReal) -> String {
        match x {
            TestReal::Exact(fraction) => self.show_rational(fraction),
            // A NaN's sign and payload depend on the CPU (x86 makes 0/0 negative), and ragwort
            // treats every NaN as the same number.
            TestReal::Flonum(float) => {
                let canonical = if float.is_nan() {
                    f64::NAN
                } else {
                    float
                };
                format!("fl{:x}", canonical.to_bits())
            }
        }
    }

    pub fn show_number(&self, x: TestNumber) -> String {
        match x {
            TestNumber::Real(real) => self.show_real(real),
            TestNumber::Complex(re, im) => format!("cx{}|{}", self.show_real(re), self.show_real(im)),
        }
    }

    pub fn random_flonum(&self, rng: &mut Rng) -> f64 {
        match rng.below(4) {
            0 => FLONUM_EDGES[rng.below(FLONUM_EDGES.len() as u64) as usize],
            1 => f64::from_bits(rng.u64()),
            // Small integers and half-integers. These often equal exact numbers and each other.
            2 => (rng.below(41) as f64 - 20.0) / if rng.bool() {
                1.0
            } else {
                2.0
            },
            _ => (rng.u64() as i64 >> rng.below(64)) as f64 * if rng.bool() {
                1.0
            } else {
                1e-3
            },
        }
    }

    pub fn random_real(&self, rng: &mut Rng, max_len: usize) -> TestReal {
        match rng.below(3) {
            0 => TestReal::Flonum(self.random_flonum(rng)),
            // The `f64` nearest to an exact number, which makes comparisons between flonums and exact numbers close.
            1 if rng.bool() => {
                let fraction = self.random_rational(rng, max_len);
                TestReal::Flonum(Rationals(self).to_f64(fraction).unwrap())
            }
            _ => TestReal::Exact(self.random_rational(rng, max_len)),
        }
    }

    /// Returns a random number: a real, or a complex number in one of the three forms that Racket allows.
    pub fn random_number(&self, rng: &mut Rng, max_len: usize) -> TestNumber {
        let (re, im) = match rng.below(4) {
            0 => return TestNumber::Real(self.random_real(rng, max_len)),
            1 => (TestReal::Exact(self.random_rational(rng, max_len)), TestReal::Exact(self.random_rational(rng, max_len))),
            2 => (TestReal::Flonum(self.random_flonum(rng)), TestReal::Flonum(self.random_flonum(rng))),
            _ => (TestReal::Exact(TestRational::Int(TestInt::Small(0))), TestReal::Flonum(self.random_flonum(rng))),
        };
        Complexes(self).rectangular(re, im).unwrap()
    }
}

/// Returns the oracle's name for `error`.
pub fn error_token(error: TestError) -> String {
    match error {
        TestError::Num(NumError::DivideByZero) => "div0",
        TestError::Num(NumError::NoExactValue) => "noexact",
        TestError::Num(NumError::NotInteger) => "notint",
        TestError::TooBig => "toobig",
    }
    .to_string()
}
