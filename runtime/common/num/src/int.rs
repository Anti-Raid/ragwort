//! Exact integers with Racket's semantics, on any heap that implements [`Host`].
//!
//! Results are normalized. An integer that the host can hold as a small integer is never a big integer, and a big integer
//! never has high-order zero digits. Every function is generic over the host, so a host's small-integer path compiles down
//! to plain `i64` arithmetic.

use std::cmp::Ordering;
use std::hash::Hasher;

use crate::bigint::{DIGIT_BITS, Digit, Digits, RWDigits};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NumError {
    DivideByZero,
    /// An infinity or a NaN was converted to an exact number. Neither has an exact value.
    NoExactValue,
    /// An integer operation received a number that is not an integer, such as `1.5`.
    NotInteger,
}

/// An integer in the representation that the host stores.
#[derive(Clone, Copy, Debug)]
pub enum IntView<'a> {
    Small(i64),
    /// The magnitude of a value that [`Host::small`] cannot hold. The digits have no high-order zeros.
    Big { negative: bool, digits: Digits<'a> },
}

/// The heap that stores integers. The library reads integers through [`Host::view`] and creates them with
/// [`Host::small`] and [`Host::big`]. The library keeps results normalized.
pub trait Host {
    type Int: Copy;
    type Error: From<NumError>;

    fn view(&self, x: Self::Int) -> IntView<'_>;

    /// Returns `n` as a small integer, or `None` if the host can hold `n` only as a big integer.
    fn small(&self, n: i64) -> Option<Self::Int>;

    /// Allocates a big integer with `len` zeroed digits and calls `init` to fill them in. `init` returns the number of
    /// digits to keep. Views of other integers stay valid while `init` runs.
    fn big(&self, negative: bool, len: usize, init: impl FnOnce(RWDigits<'_>) -> usize) -> Result<Self::Int, Self::Error>;

    /// Called before the library performs about `work` digit operations. Returning an error aborts the operation.
    #[inline]
    fn charge(&self, work: u64) -> Result<(), Self::Error> {
        let _ = work;
        Ok(())
    }

    /// Called before the library allocates `digits` digits of temporary memory. The memory is freed before the
    /// operation returns.
    #[inline]
    fn scratch(&self, digits: usize) -> Result<(), Self::Error> {
        let _ = digits;
        Ok(())
    }

    /// Returns `x + y` if the host can compute it directly on its small representation, or `None` to
    /// take the general path.
    #[inline]
    fn small_add(&self, x: Self::Int, y: Self::Int) -> Option<Self::Int> {
        let _ = (x, y);
        None
    }

    #[inline]
    fn small_sub(&self, x: Self::Int, y: Self::Int) -> Option<Self::Int> {
        let _ = (x, y);
        None
    }

    #[inline]
    fn small_mul(&self, x: Self::Int, y: Self::Int) -> Option<Self::Int> {
        let _ = (x, y);
        None
    }
}

/// The integer operations of a [`Host`]: `Ints(&host).add(x, y)`.
pub struct Ints<'h, H>(pub &'h H);

impl<H> Clone for Ints<'_, H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H> Copy for Ints<'_, H> {}

pub(crate) type Res<H> = Result<<H as Host>::Int, <H as Host>::Error>;
type Both<H> = Result<(Option<<H as Host>::Int>, Option<<H as Host>::Int>), <H as Host>::Error>;

/// An integer as a sign and a magnitude. The magnitude of a small integer is stored in a one-digit buffer that the caller provides.
#[derive(Clone, Copy)]
struct Signed<'a> {
    negative: bool,
    digits: Digits<'a>,
}

impl<'a> Signed<'a> {
    #[inline]
    fn new(view: IntView<'a>, buf: &'a mut [Digit; 1]) -> Self {
        match view {
            IntView::Small(n) => {
                buf[0] = n.unsigned_abs();
                Self { negative: n < 0, digits: Digits::of_mut(buf).normalize() }
            }
            IntView::Big { negative, digits } => {
                debug_assert_eq!(digits.normalize().len(), digits.len(), "big integers have no high zero digits");
                Self { negative, digits }
            }
        }
    }

    fn neg(self) -> Self {
        Self { negative: !self.negative && !self.digits.is_zero(), ..self }
    }
}

/// Results of at most this many digits are computed on the stack. So a result that turns out to be
/// small never allocates.
const STACK: usize = 4;

/// The digit operations that one division step of a conversion to text is charged as.
const DIVIDE_WORK: u64 = 8;

impl<H: Host> Ints<'_, H> {
    /// Returns the integer that `init` computes into a buffer of `len` digits. The result is normalized.
    #[inline]
    fn make(self, negative: bool, len: usize, init: impl FnOnce(RWDigits<'_>)) -> Res<H> {
        if len <= STACK {
            let mut buf = [0; STACK];
            init(RWDigits::new(&mut buf[..len]));
            return self.from_digits(negative, Digits::of_mut(&mut buf[..len]));
        }
        // A result computed in many digits can still be short, for example when subtracting nearly equal numbers.
        let (mut short, mut kept) = (None, 0);
        let x = self.0.big(negative, len, |mut z| {
            init(z.reborrow());
            let digits = z.read().normalize();
            (short, kept) = (Self::to_small(negative, digits), digits.len());
            kept
        })?;
        match short.and_then(|n| self.0.small(n)) {
            Some(small) => Ok(small),
            // Fewer than half of the digits were kept. Copy the result into an allocation of its own size. Otherwise the unused rest of
            // this allocation, up to a whole run of pages, would stay allocated with it. The copy costs less than computing the result did.
            None if kept * 2 < len => match self.0.view(x) {
                IntView::Big { negative, digits } => self.from_digits(negative, digits),
                IntView::Small(_) => Ok(x),
            },
            None => Ok(x),
        }
    }

    /// Like [`make`], for results that keep at least `len - 1` digits. A result that needs the heap
    /// then never fits a small integer, so the check for a small result is skipped.
    #[inline]
    fn make_long(self, negative: bool, len: usize, init: impl FnOnce(RWDigits<'_>)) -> Res<H> {
        if len <= STACK {
            return self.make(negative, len, init);
        }
        self.0.big(negative, len, |mut z| {
            init(z.reborrow());
            let kept = z.read().normalize().len();
            debug_assert!(kept + 1 >= len, "{kept} digits of {len} kept");
            kept
        })
    }

    /// Returns the value as an `i64` if it fits. `digits` must be normalized.
    #[inline]
    fn to_small(negative: bool, digits: Digits<'_>) -> Option<i64> {
        debug_assert_eq!(digits.normalize().len(), digits.len());
        match digits.len() {
            0 => Some(0),
            1 if negative => if digits.at(0) <= 1 << 63 {
                Some((digits.at(0) as i64).wrapping_neg())
            } else {
                None
            },
            1 => i64::try_from(digits.at(0)).ok(),
            _ => None,
        }
    }

    pub fn from_digits(self, negative: bool, digits: Digits<'_>) -> Res<H> {
        let digits = digits.normalize();
        if let Some(n) = Self::to_small(negative, digits)
            && let Some(x) = self.0.small(n)
        {
            return Ok(x);
        }
        self.0.big(negative && !digits.is_zero(), digits.len(), |mut z| {
            z.copy_from(digits);
            digits.len()
        })
    }

    #[inline]
    pub fn from_i64(self, n: i64) -> Res<H> {
        match self.0.small(n) {
            Some(x) => Ok(x),
            None => self.from_digits(n < 0, Digits::of_mut(&mut [n.unsigned_abs()])),
        }
    }

    #[inline]
    pub fn from_u64(self, n: u64) -> Res<H> {
        match i64::try_from(n).ok().and_then(|n| self.0.small(n)) {
            Some(x) => Ok(x),
            None => self.from_digits(false, Digits::of_mut(&mut [n])),
        }
    }

    #[inline]
    pub fn from_i128(self, n: i128) -> Res<H> {
        if let Ok(small) = i64::try_from(n)
            && let Some(x) = self.0.small(small)
        {
            return Ok(x);
        }
        let magnitude = n.unsigned_abs();
        self.from_digits(n < 0, Digits::of_mut(&mut [magnitude as Digit, (magnitude >> DIGIT_BITS) as Digit]))
    }

    pub fn to_u64(self, x: H::Int) -> Option<u64> {
        match self.0.view(x) {
            IntView::Small(n) => u64::try_from(n).ok(),
            IntView::Big { negative, digits } => if !negative && digits.len() == 1 {
                Some(digits.at(0))
            } else {
                None
            },
        }
    }

    pub fn to_i64(self, x: H::Int) -> Option<i64> {
        match self.0.view(x) {
            IntView::Small(n) => Some(n),
            IntView::Big { negative, digits } => Self::to_small(negative, digits),
        }
    }

    /// Returns the exact integer value of `value`, which must be finite and integral.
    pub fn from_integral_f64(self, value: f64) -> Res<H> {
        debug_assert!(value.is_finite() && value.fract() == 0.0, "{value} isn't an integer");
        if value.abs() < -(i64::MIN as f64) {
            return self.from_i64(value as i64);
        }
        let bits = value.to_bits();
        let mantissa = bits & ((1 << 52) - 1) | 1 << 52;
        let shift = ((bits >> 52) & 0x7ff) as usize - 1075;
        self.make_long(value < 0.0, shift / DIGIT_BITS + 2, |z| z.left_shift(Digits::of_mut(&mut [mantissa]), shift))
    }

    /// Returns the `f64` nearest to `x`, with ties to even.
    pub fn to_f64(self, x: H::Int) -> f64 {
        match self.0.view(x) {
            IntView::Small(n) => n as f64,
            IntView::Big { negative, digits } => {
                let value = digits.to_f64();
                if negative {
                    -value
                } else {
                    value
                }
            }
        }
    }

    pub fn compare(self, x: H::Int, y: H::Int) -> Ordering {
        let (mut bx, mut by) = ([0], [0]);
        match (self.0.view(x), self.0.view(y)) {
            (IntView::Small(a), IntView::Small(b)) => a.cmp(&b),
            (x, y) => Self::compare_signed(Signed::new(x, &mut bx), Signed::new(y, &mut by)),
        }
    }

    fn compare_signed(x: Signed<'_>, y: Signed<'_>) -> Ordering {
        match (x.negative, y.negative) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => x.digits.compare(y.digits),
            (true, true) => y.digits.compare(x.digits),
        }
    }

    /// Feeds the value of `x` to `state`. Equal integers hash the same in either representation.
    /// The hasher receives every digit, so a keyed hasher keeps collisions unpredictable.
    #[inline]
    pub fn hash<S: Hasher>(self, x: H::Int, state: &mut S) {
        match self.0.view(x) {
            IntView::Small(n) => state.write_i64(n),
            IntView::Big { negative, digits } => match Self::to_small(negative, digits) {
                Some(n) => state.write_i64(n),
                None => {
                    for i in 0..digits.len() {
                        state.write_u64(digits.at(i));
                    }
                    state.write_u8(negative as u8);
                    state.write_usize(digits.len());
                }
            },
        }
    }

    /// Returns the ordering of `x` relative to zero.
    pub fn sign(self, x: H::Int) -> Ordering {
        match self.0.view(x) {
            IntView::Small(n) => n.cmp(&0),
            IntView::Big { negative: true, .. } => Ordering::Less,
            IntView::Big { negative: false, .. } => Ordering::Greater,
        }
    }

    pub fn is_even(self, x: H::Int) -> bool {
        match self.0.view(x) {
            IntView::Small(n) => n & 1 == 0,
            IntView::Big { digits, .. } => digits.get(0) & 1 == 0,
        }
    }

    #[inline]
    pub fn add(self, x: H::Int, y: H::Int) -> Res<H> {
        if let Some(z) = self.0.small_add(x, y) {
            return Ok(z);
        }
        self.add_slow(x, y)
    }

    fn add_slow(self, x: H::Int, y: H::Int) -> Res<H> {
        let (mut bx, mut by) = ([0], [0]);
        match (self.0.view(x), self.0.view(y)) {
            (IntView::Small(a), IntView::Small(b)) => self.from_i128(a as i128 + b as i128),
            (x, y) => self.add_signed(Signed::new(x, &mut bx), Signed::new(y, &mut by)),
        }
    }

    #[inline]
    pub fn sub(self, x: H::Int, y: H::Int) -> Res<H> {
        if let Some(z) = self.0.small_sub(x, y) {
            return Ok(z);
        }
        self.sub_slow(x, y)
    }

    fn sub_slow(self, x: H::Int, y: H::Int) -> Res<H> {
        let (mut bx, mut by) = ([0], [0]);
        match (self.0.view(x), self.0.view(y)) {
            (IntView::Small(a), IntView::Small(b)) => self.from_i128(a as i128 - b as i128),
            (x, y) => self.add_signed(Signed::new(x, &mut bx), Signed::new(y, &mut by).neg()),
        }
    }

    fn add_signed(self, x: Signed<'_>, y: Signed<'_>) -> Res<H> {
        let (xd, yd) = (x.digits, y.digits);
        self.0.charge(xd.len().max(yd.len()) as u64)?;
        if x.negative == y.negative {
            return self.make_long(x.negative, xd.len().max(yd.len()) + 1, |z| z.add(xd, yd));
        }
        match xd.compare(yd) {
            Ordering::Less => self.make(y.negative, yd.len(), |z| z.subtract(yd, xd)),
            _ => self.make(x.negative, xd.len(), |z| z.subtract(xd, yd)),
        }
    }

    #[inline]
    pub fn mul(self, x: H::Int, y: H::Int) -> Res<H> {
        if let Some(z) = self.0.small_mul(x, y) {
            return Ok(z);
        }
        self.mul_slow(x, y)
    }

    fn mul_slow(self, x: H::Int, y: H::Int) -> Res<H> {
        let (mut bx, mut by) = ([0], [0]);
        match (self.0.view(x), self.0.view(y)) {
            (IntView::Small(a), IntView::Small(b)) => self.from_i128(a as i128 * b as i128),
            // A zero product keeps no digits, which `make_long` does not allow.
            (IntView::Small(0), _) | (_, IntView::Small(0)) => self.from_i64(0),
            (x, y) => {
                let (x, y) = (Signed::new(x, &mut bx), Signed::new(y, &mut by));
                self.0.charge(x.digits.len() as u64 * y.digits.len() as u64)?;
                let len = x.digits.len() + y.digits.len();
                self.make_long(x.negative != y.negative, len, |z| z.multiply(x.digits, y.digits))
            }
        }
    }

    pub fn neg(self, x: H::Int) -> Res<H> {
        match self.0.view(x) {
            IntView::Small(n) => self.from_i128(-(n as i128)),
            IntView::Big { negative, digits } => {
                self.0.charge(digits.len() as u64)?;
                self.from_digits(!negative, digits)
            }
        }
    }

    pub fn abs(self, x: H::Int) -> Res<H> {
        match self.sign(x) {
            Ordering::Less => self.neg(x),
            _ => Ok(x),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rounding {
    /// Rounds the quotient toward zero, as `quotient` and `remainder` do. The remainder has the sign of the dividend.
    Truncate,
    /// Rounds the quotient down, as `floor/` does. The remainder is `modulo`, which has the sign of the divisor.
    Floor,
}

impl<H: Host> Ints<'_, H> {
    /// Returns the quotient and the remainder of `x / y`. The quotient is computed only if `want_q` is set and the remainder only if `want_r` is set. The other is `None`.
    pub fn divide(
        self,
        x: H::Int,
        y: H::Int,
        rounding: Rounding,
        want_q: bool,
        want_r: bool,
    ) -> Both<H> {
        let floor = rounding == Rounding::Floor;
        let (mut bx, mut by) = ([0], [0]);
        let (xs, ys) = match (self.0.view(x), self.0.view(y)) {
            (_, IntView::Small(0)) => return Err(NumError::DivideByZero.into()),
            (IntView::Small(a), IntView::Small(b)) => {
                let (a, b) = (a as i128, b as i128);
                let (mut quotient, mut remainder) = (a / b, a % b);
                if floor && remainder != 0 && (remainder < 0) != (b < 0) {
                    quotient -= 1;
                    remainder += b;
                }
                let quotient = if want_q {
                    Some(self.from_i128(quotient)?)
                } else {
                    None
                };
                let remainder = if want_r {
                    Some(self.from_i128(remainder)?)
                } else {
                    None
                };
                return Ok((quotient, remainder));
            }
            (xv, yv) => (Signed::new(xv, &mut bx), Signed::new(yv, &mut by)),
        };
        let (xd, yd) = (xs.digits, ys.digits);
        if yd.is_zero() {
            return Err(NumError::DivideByZero.into());
        }
        let q_negative = xs.negative != ys.negative;
        // Flooring needs an adjustment when the remainder is nonzero and the signs of the operands differ. The quotient is one less than
        // the truncated quotient, and the remainder becomes `|y| - |remainder|` with the sign of `y`.
        let adjust = floor && q_negative;
        self.0.charge((xd.len().saturating_sub(yd.len()) as u64 + 1) * yd.len() as u64)?;

        if xd.compare(yd) == Ordering::Less {
            let (quotient, remainder) = if !adjust || xd.is_zero() {
                (self.from_i64(0)?, x)
            } else {
                (self.from_i64(-1)?, self.make(ys.negative, yd.len(), |z| z.subtract(yd, xd))?)
            };
            let kept_quotient = if want_q {
                Some(quotient)
            } else {
                None
            };
            let kept_remainder = if want_r {
                Some(remainder)
            } else {
                None
            };
            return Ok((kept_quotient, kept_remainder));
        }

        if yd.len() == 1 {
            let divisor = yd.at(0);
            let mut rem = 0;
            let quotient = if want_q {
                Some(self.make(q_negative, xd.len(), |mut z| {
                    rem = xd.divide_single(Some(z.reborrow()), divisor);
                    if adjust && rem != 0 {
                        z.add_digit(1);
                    }
                })?)
            } else {
                rem = xd.divide_single(None, divisor);
                None
            };
            let remainder = match (want_r, adjust && rem != 0) {
                (false, _) => None,
                (true, true) => Some(self.from_digits(ys.negative, Digits::of_mut(&mut [divisor - rem]))?),
                (true, false) => Some(self.from_digits(xs.negative, Digits::of_mut(&mut [rem]))?),
            };
            return Ok((quotient, remainder));
        }

        // Reserve one more quotient digit than the division needs, to hold the carry from the adjustment.
        let (q_len, r_len) = (xd.len() - yd.len() + 2, yd.len());
        let len = q_len + r_len + xd.divide_scratch(yd);
        self.0.scratch(len)?;
        let mut buf = vec![0; len];
        let (quotient_digits, rest) = buf.split_at_mut(q_len);
        let (remainder_digits, scratch) = rest.split_at_mut(r_len);
        let q_out = if want_q {
            Some(RWDigits::new(&mut quotient_digits[..q_len - 1]))
        } else {
            None
        };
        xd.divide(q_out, Some(RWDigits::new(remainder_digits)), yd, RWDigits::new(scratch));
        let adjust = adjust && !Digits::of_mut(remainder_digits).is_zero();
        let quotient = if want_q {
            if adjust {
                RWDigits::new(quotient_digits).add_digit(1);
            }
            Some(self.from_digits(q_negative, Digits::of_mut(quotient_digits))?)
        } else {
            None
        };
        let remainder = match (want_r, adjust) {
            (false, _) => None,
            (true, true) => Some(self.make(ys.negative, r_len, |z| z.subtract(yd, Digits::of_mut(remainder_digits)))?),
            (true, false) => Some(self.from_digits(xs.negative, Digits::of_mut(remainder_digits))?),
        };
        Ok((quotient, remainder))
    }

    pub fn quotient(self, x: H::Int, y: H::Int) -> Res<H> {
        Ok(self.divide(x, y, Rounding::Truncate, true, false)?.0.expect("asked for the quotient"))
    }

    pub fn remainder(self, x: H::Int, y: H::Int) -> Res<H> {
        Ok(self.divide(x, y, Rounding::Truncate, false, true)?.1.expect("asked for the remainder"))
    }

    pub fn modulo(self, x: H::Int, y: H::Int) -> Res<H> {
        Ok(self.divide(x, y, Rounding::Floor, false, true)?.1.expect("asked for the remainder"))
    }

    pub fn quotient_remainder(self, x: H::Int, y: H::Int) -> Result<(H::Int, H::Int), H::Error> {
        let (quotient, remainder) = self.divide(x, y, Rounding::Truncate, true, true)?;
        Ok((quotient.expect("asked for the quotient"), remainder.expect("asked for the remainder")))
    }

    pub fn floor_quotient(self, x: H::Int, y: H::Int) -> Res<H> {
        Ok(self.divide(x, y, Rounding::Floor, true, false)?.0.expect("asked for the quotient"))
    }

    fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
        if a == 0 || b == 0 {
            return a | b;
        }
        let shift = (a | b).trailing_zeros();
        a >>= a.trailing_zeros();
        loop {
            b >>= b.trailing_zeros();
            if a > b {
                (a, b) = (b, a);
            }
            b -= a;
            if b == 0 {
                return a << shift;
            }
        }
    }

    /// Returns the greatest common divisor of `x` and `y`, which is never negative.
    pub fn gcd(self, x: H::Int, y: H::Int) -> Res<H> {
        let (mut bx, mut by) = ([0], [0]);
        let (x, y) = match (self.0.view(x), self.0.view(y)) {
            (IntView::Small(a), IntView::Small(b)) => return self.from_u64(Self::gcd_u64(a.unsigned_abs(), b.unsigned_abs())),
            (xv, yv) => (Signed::new(xv, &mut bx).digits, Signed::new(yv, &mut by).digits),
        };
        let (x, y) = if x.compare(y) == Ordering::Less {
            (y, x)
        } else {
            (x, y)
        };
        if y.is_zero() {
            return self.from_digits(false, x);
        }
        // Euclid's algorithm. Three buffers rotate through the roles of `a`, `b` and `a mod b`.
        let len = x.len() + 1;
        self.0.scratch(3 * len + x.divide_scratch(y))?;
        let (mut a, mut b, mut remainder) = (x.iter().collect::<Vec<_>>(), y.iter().collect::<Vec<_>>(), vec![0; len]);
        let mut scratch = vec![0; x.divide_scratch(y)];
        loop {
            let (ad, bd) = (Digits::of_mut(&mut a).normalize(), Digits::of_mut(&mut b).normalize());
            if bd.is_zero() {
                return self.from_digits(false, ad);
            }
            if ad.len() == 1 {
                return self.from_u64(Self::gcd_u64(ad.at(0), bd.get(0)));
            }
            self.0.charge(ad.divide_cost(bd))?;
            let bn = bd.len();
            ad.divide(None, Some(RWDigits::new(&mut remainder[..bn])), bd, RWDigits::new(&mut scratch));
            remainder[bn..].fill(0);
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut b, &mut remainder);
        }
    }

    /// Returns the least common multiple of `x` and `y`, which is never negative.
    pub fn lcm(self, x: H::Int, y: H::Int) -> Res<H> {
        if self.sign(x) == Ordering::Equal || self.sign(y) == Ordering::Equal {
            return self.from_i64(0);
        }
        let divisor = self.gcd(x, y)?;
        let x = self.quotient(x, divisor)?;
        self.abs(self.mul(x, y)?)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Bitwise {
    And,
    Or,
    Xor,
}

impl<H: Host> Ints<'_, H> {
    pub fn bitwise_and(self, x: H::Int, y: H::Int) -> Res<H> {
        self.bitwise(x, y, Bitwise::And)
    }

    pub fn bitwise_or(self, x: H::Int, y: H::Int) -> Res<H> {
        self.bitwise(x, y, Bitwise::Or)
    }

    pub fn bitwise_xor(self, x: H::Int, y: H::Int) -> Res<H> {
        self.bitwise(x, y, Bitwise::Xor)
    }

    /// Applies `op` to `x` and `y` as two's-complement integers of unlimited width.
    fn bitwise(self, x: H::Int, y: H::Int, op: Bitwise) -> Res<H> {
        let (mut bx, mut by) = ([0], [0]);
        let (x, y) = match (self.0.view(x), self.0.view(y)) {
            (IntView::Small(a), IntView::Small(b)) => {
                return self.from_i64(match op {
                    Bitwise::And => a & b,
                    Bitwise::Or => a | b,
                    Bitwise::Xor => a ^ b,
                });
            }
            (xv, yv) => (Signed::new(xv, &mut bx), Signed::new(yv, &mut by)),
        };
        // The digit functions take the positive operand first.
        let (x, y) = if x.negative && !y.negative {
            (y, x)
        } else {
            (x, y)
        };
        let (xd, yd) = (x.digits, y.digits);
        self.0.charge(xd.len().max(yd.len()) as u64)?;
        type Op = fn(RWDigits<'_>, Digits<'_>, Digits<'_>);
        type Len = fn(Digits<'_>, Digits<'_>) -> usize;
        let (function, len, negative): (Op, Len, bool) = match (op, x.negative, y.negative) {
            (Bitwise::And, false, false) => (|z, x, y| z.and_pos_pos(x, y), |x, y| x.and_pos_pos_len(y), false),
            (Bitwise::And, false, true) => (|z, x, y| z.and_pos_neg(x, y), |x, y| x.and_pos_neg_len(y), false),
            (Bitwise::And, _, _) => (|z, x, y| z.and_neg_neg(x, y), |x, y| x.and_neg_neg_len(y), true),
            (Bitwise::Or, false, false) => (|z, x, y| z.or_pos_pos(x, y), |x, y| x.or_pos_pos_len(y), false),
            (Bitwise::Or, false, true) => (|z, x, y| z.or_pos_neg(x, y), |x, y| x.or_pos_neg_len(y), true),
            (Bitwise::Or, _, _) => (|z, x, y| z.or_neg_neg(x, y), |x, y| x.or_neg_neg_len(y), true),
            (Bitwise::Xor, false, false) => (|z, x, y| z.xor_pos_pos(x, y), |x, y| x.xor_pos_pos_len(y), false),
            (Bitwise::Xor, false, true) => (|z, x, y| z.xor_pos_neg(x, y), |x, y| x.xor_pos_neg_len(y), true),
            (Bitwise::Xor, _, _) => (|z, x, y| z.xor_neg_neg(x, y), |x, y| x.xor_neg_neg_len(y), false),
        };
        self.make(negative, len(xd, yd), |z| function(z, xd, yd))
    }

    /// Returns the bitwise complement of `x`, which is `-x - 1`.
    pub fn bitwise_not(self, x: H::Int) -> Res<H> {
        match self.0.view(x) {
            IntView::Small(n) => self.from_i64(!n),
            IntView::Big { negative: true, digits } => self.make(false, digits.len(), |z| z.subtract_one(digits)),
            IntView::Big { negative: false, digits } => self.make_long(true, digits.len() + 1, |z| z.add_one(digits)),
        }
    }

    /// Returns `x * 2^shift`. A negative `shift` shifts right and rounds toward negative infinity.
    pub fn arithmetic_shift(self, x: H::Int, shift: i64) -> Res<H> {
        let mut bx = [0];
        let x = match self.0.view(x) {
            IntView::Small(n) if shift < 0 => return self.from_i64(n >> shift.unsigned_abs().min(63)),
            IntView::Small(n) if shift < 64 => return self.from_i128((n as i128) << shift),
            _ if shift == 0 => return Ok(x),
            view => Signed::new(view, &mut bx),
        };
        let xd = x.digits;
        if xd.is_zero() {
            return self.from_i64(0);
        }
        if shift > 0 {
            let shift = usize::try_from(shift).unwrap_or(usize::MAX);
            let len = (shift / DIGIT_BITS).saturating_add(xd.len() + 1);
            self.0.charge(len as u64)?;
            return self.make_long(x.negative, len, |z| z.left_shift(xd, shift));
        }
        let shift = usize::try_from(shift.unsigned_abs()).unwrap_or(usize::MAX);
        if shift / DIGIT_BITS >= xd.len() {
            let fill = if x.negative {
                -1
            } else {
                0
            };
            return self.from_i64(fill);
        }
        self.0.charge(xd.len() as u64)?;
        let round = x.negative && xd.shifts_out_ones(shift);
        self.make(x.negative, xd.len() - shift / DIGIT_BITS + 1, |mut z| {
            z.reborrow().right_shift(xd, shift);
            if round {
                z.add_digit(1);
            }
        })
    }

    /// Returns the number of bits needed to represent `x` in two's complement, not counting the sign bit.
    pub fn integer_length(self, x: H::Int) -> u64 {
        match self.0.view(x) {
            IntView::Small(n) => {
                let magnitude = if n < 0 {
                    !n
                } else {
                    n
                };
                (64 - magnitude.leading_zeros()) as u64
            }
            IntView::Big { negative, digits } => {
                let bits = digits.bit_len() as u64;
                // `-m` needs as many bits as `m - 1`. That is one fewer than `m` needs when `m` is a power of two, and the same number otherwise.
                let power_of_two = digits.msd().is_power_of_two() && digits.slice(0, digits.len() - 1).is_zero();
                bits - (negative && power_of_two) as u64
            }
        }
    }

    /// Returns the number of one bits in `x` if `x` is not negative, or the number of zero bits if `x` is negative.
    pub fn bit_count(self, x: H::Int) -> Result<u64, H::Error> {
        Ok(match self.0.view(x) {
            IntView::Small(n) => {
                let magnitude = if n < 0 {
                    !n
                } else {
                    n
                };
                u64::from(magnitude.count_ones())
            }
            IntView::Big { negative, digits } => {
                self.0.charge(digits.len() as u64)?;
                // `-m` is `!(m - 1)`, so its zero bits are the one bits of `m - 1`. `m - 1` is `m` with its lowest one bit cleared
                // and the zero bits below it set.
                if negative {
                    Self::count_ones(digits) - 1 + Self::trailing_zeros(digits)
                } else {
                    Self::count_ones(digits)
                }
            }
        })
    }

    #[inline(always)]
    fn count_ones(digits: Digits<'_>) -> u64 {
        digits.iter().map(|digit| u64::from(digit.count_ones())).sum::<u64>()
    }

    /// Returns whether bit `index` of `x` is set, in two's complement.
    pub fn bit_set(self, x: H::Int, index: u64) -> bool {
        match self.0.view(x) {
            IntView::Small(n) => n >> index.min(63) & 1 == 1,
            IntView::Big { negative, digits } => {
                let at = usize::try_from(index / DIGIT_BITS as u64).unwrap_or(usize::MAX);
                let bit = digits.get(at) >> (index % DIGIT_BITS as u64) & 1 == 1;
                if !negative {
                    return bit;
                }
                // The value is `-m`, which is `!(m - 1)`. Below the lowest one bit of `m`, `m - 1` has ones. At that bit it has a zero.
                // Above that bit it has the bits of `m`.
                match index.cmp(&Self::trailing_zeros(digits)) {
                    Ordering::Less => false,
                    Ordering::Equal => true,
                    Ordering::Greater => !bit,
                }
            }
        }
    }

    /// Returns bits `start..end` of `x` as a non-negative integer. `start` must be at most `end`.
    pub fn bit_field(self, x: H::Int, start: u64, end: u64) -> Res<H> {
        let width = end - start;
        if let IntView::Small(n) = self.0.view(x)
            && width < 63
        {
            return self.from_i64(n >> start.min(63) & ((1 << width) - 1));
        }
        let low = self.arithmetic_shift(x, -Self::shift_count(start))?;
        // A non-negative `x` has only zero bits at and above its `integer_length`, so no mask is needed.
        if self.sign(x) != Ordering::Less && self.integer_length(x) <= end {
            return Ok(low);
        }
        self.bitwise_and(low, self.ones(width)?)
    }

    /// Returns `dest` with bits `start..end` replaced by the low bits of `source`. `start` must be at most `end`.
    pub fn bit_field_replace(self, dest: H::Int, source: H::Int, start: u64, end: u64) -> Res<H> {
        let width = end - start;
        if let (IntView::Small(small_dest), IntView::Small(small_source)) = (self.0.view(dest), self.0.view(source))
            && end < 63
        {
            let low = (1 << width) - 1;
            return self.from_i64(small_dest & !(low << start) | (small_source & low) << start);
        }
        // Build the result from the bits of `dest` below `start`, the bits of `dest` from `end` up, and the field. This needs no mask wider than the result.
        let low = self.bit_field(dest, 0, start)?;
        let high = self.arithmetic_shift(self.arithmetic_shift(dest, -Self::shift_count(end))?, Self::shift_count(end))?;
        let field = self.arithmetic_shift(self.bit_field(source, 0, width)?, Self::shift_count(start))?;
        self.bitwise_or(self.bitwise_or(low, high)?, field)
    }

    /// Returns `2^width - 1`.
    fn ones(self, width: u64) -> Res<H> {
        let one = self.from_i64(1)?;
        self.sub(self.arithmetic_shift(one, Self::shift_count(width))?, one)
    }

    /// Converts a bit position to a shift count. A position too large for an `i64` saturates at `i64::MAX`.
    fn shift_count(bits: u64) -> i64 {
        i64::try_from(bits).unwrap_or(i64::MAX)
    }

    /// Returns the number of zero bits below the lowest one bit of `digits`, which must not be zero.
    fn trailing_zeros(digits: Digits<'_>) -> u64 {
        let zeros = digits.iter().take_while(|&digit| digit == 0).count();
        (zeros * DIGIT_BITS) as u64 + u64::from(digits.get(zeros).trailing_zeros())
    }

    /// Returns the host's error for an integer that is too large for any memory. The error is obtained by asking the host for `usize::MAX` digits.
    pub(crate) fn too_big(self) -> H::Error {
        match self.0.big(false, usize::MAX, |_| 0) {
            Err(error) => error,
            Ok(_) => panic!("the host made an integer of usize::MAX digits"),
        }
    }

    /// Returns `x^exponent`, by repeated squaring.
    pub fn expt(self, x: H::Int, mut exponent: u64) -> Res<H> {
        let mut result = self.from_i64(1)?;
        let mut base = x;
        while exponent != 0 {
            if exponent & 1 == 1 {
                result = self.mul(result, base)?;
            }
            exponent >>= 1;
            if exponent != 0 {
                base = self.mul(base, base)?;
            }
        }
        Ok(result)
    }

    /// Returns `⌊√x⌋`. `x` must not be negative.
    pub fn isqrt(self, x: H::Int) -> Res<H> {
        assert!(self.sign(x) != Ordering::Less, "square root of a negative integer");
        if let Some(n) = self.to_i64(x) {
            let n = n as u64;
            // The `f64` square root can be off by one in either direction, so correct it.
            let mut root = (n as f64).sqrt() as u64;
            while root * root > n {
                root -= 1;
            }
            while (root + 1) * (root + 1) <= n {
                root += 1;
            }
            return self.from_u64(root);
        }
        // Newton's method. From a start above the root, the iterates decrease to `⌊√x⌋` and then stop decreasing. The start is a little
        // above the root. It comes from the `f64` square root of the top 100 or so bits of `x`, which has a relative error within 2^-50.
        let shift = (self.integer_length(x).saturating_sub(100) / 2) as i64;
        let top = self.to_f64(self.arithmetic_shift(x, -2 * shift)?);
        let mut root = self.arithmetic_shift(self.from_u64(top.sqrt() as u64 + 2)?, shift)?;
        loop {
            let next = self.arithmetic_shift(self.add(root, self.quotient(x, root)?)?, -1)?;
            if self.compare(next, root) != Ordering::Less {
                return Ok(root);
            }
            root = next;
        }
    }

    /// Parses `text` as unsigned digits in `radix` and returns the integer, negated if `negative`. Returns `None` if `text` is empty
    /// or contains a character that is not a digit in `radix`.
    pub fn parse(self, text: &[u8], radix: u32, negative: bool) -> Result<Option<H::Int>, H::Error> {
        assert!((2..=36).contains(&radix), "radix out of range");
        if text.is_empty() || !text.iter().all(|&byte| (byte as char).is_digit(radix)) {
            return Ok(None);
        }
        let len = RWDigits::from_string_len(text.len(), radix);
        self.0.charge((len as u64).saturating_mul(len as u64))?;
        let x = self.make(negative, len, |z| {
            RWDigits::from_string(z, text, radix).expect("digits were checked");
        })?;
        Ok(Some(x))
    }

    /// Returns `x` written in `radix`, with a leading `-` if `x` is negative.
    pub fn to_string(self, x: H::Int, radix: u32) -> Result<String, H::Error> {
        let mut bx = [0];
        let x = Signed::new(self.0.view(x), &mut bx);
        let chars = x.digits.to_string_len(radix);
        // Each step is a division, which is slower than the multiplication that other charges count.
        self.0.charge((x.digits.len() as u64).saturating_mul(x.digits.len() as u64).saturating_mul(DIVIDE_WORK))?;
        self.0.scratch(x.digits.len() + chars.div_ceil(size_of::<Digit>()))?;
        let mut out = vec![0; chars + 1];
        let mut scratch = vec![0; x.digits.len()];
        let mut start = x.digits.to_string(radix, RWDigits::new(&mut scratch), &mut out);
        if x.negative {
            start -= 1;
            out[start] = b'-';
        }
        out.drain(..start);
        Ok(String::from_utf8(out).expect("digits are ascii"))
    }
}
