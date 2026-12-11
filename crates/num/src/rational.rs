//! Exact rationals with Racket's semantics. A rational is an integer or a ratio. A ratio is in lowest terms, and its
//! denominator is greater than one. So a ratio never has an integer value, and a ratio and an integer never compare equal.

use std::cmp::Ordering;
use std::hash::Hasher;

use crate::int::{Host, NumError, Rounding};
use crate::Ints;

/// A rational in the representation that the host stores.
#[derive(Clone, Copy, Debug)]
pub enum RationalView<I> {
    Integer(I),
    /// A ratio in lowest terms, with `den > 1`.
    Ratio { num: I, den: I },
}

/// A host that also stores ratios.
pub trait RationalHost: Host {
    /// An integer or a ratio.
    type Rational: Copy;

    fn rational_view(&self, x: Self::Rational) -> RationalView<Self::Int>;

    fn of_int(&self, x: Self::Int) -> Self::Rational;

    /// Creates the ratio `num / den`. The library has already reduced it: `den > 1`, and `num` and `den` share no factor.
    fn ratio(&self, num: Self::Int, den: Self::Int) -> Result<Self::Rational, Self::Error>;
}

/// The rational operations of a [`RationalHost`]: `Rationals(&host).add(x, y)`.
pub struct Rationals<'h, H>(pub &'h H);

impl<H> Clone for Rationals<'_, H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H> Copy for Rationals<'_, H> {}

type Res<H> = Result<<H as RationalHost>::Rational, <H as Host>::Error>;
type IntRes<H> = Result<<H as Host>::Int, <H as Host>::Error>;

impl<H: Host> Ints<'_, H> {
    fn is_one(self, x: H::Int) -> bool {
        self.to_i64(x) == Some(1)
    }

    fn is_zero(self, x: H::Int) -> bool {
        self.sign(x) == Ordering::Equal
    }

    /// Returns `x / divisor`. `divisor` must divide `x` exactly.
    fn exact_div(self, x: H::Int, divisor: H::Int) -> IntRes<H> {
        if self.is_one(divisor) {
            Ok(x)
        } else {
            self.quotient(x, divisor)
        }
    }
}

impl<H: RationalHost> Rationals<'_, H> {
    /// Returns the rational `num / den`. `den` must be positive, and `num` and `den` must share no factor.
    fn reduced(self, num: H::Int, den: H::Int) -> Res<H> {
        if Ints(self.0).is_one(den) || Ints(self.0).is_zero(num) {
            Ok(self.0.of_int(num))
        } else {
            self.0.ratio(num, den)
        }
    }

    /// Returns `num / den` in lowest terms, or [`NumError::DivideByZero`] if `den` is zero.
    pub fn from_parts(self, num: H::Int, den: H::Int) -> Res<H> {
        let (num, den) = match Ints(self.0).sign(den) {
            Ordering::Equal => return Err(NumError::DivideByZero.into()),
            Ordering::Less => (Ints(self.0).neg(num)?, Ints(self.0).neg(den)?),
            Ordering::Greater => (num, den),
        };
        let divisor = Ints(self.0).gcd(num, den)?;
        self.reduced(Ints(self.0).exact_div(num, divisor)?, Ints(self.0).exact_div(den, divisor)?)
    }

    /// Returns the numerator and the denominator of `x`. The denominator of an integer is 1.
    fn parts(self, x: H::Rational) -> Result<(H::Int, H::Int), H::Error> {
        match self.0.rational_view(x) {
            RationalView::Integer(n) => Ok((n, Ints(self.0).from_i64(1)?)),
            RationalView::Ratio { num, den } => Ok((num, den)),
        }
    }

    pub fn numerator(self, x: H::Rational) -> H::Int {
        match self.0.rational_view(x) {
            RationalView::Integer(n) | RationalView::Ratio { num: n, .. } => n,
        }
    }

    pub fn denominator(self, x: H::Rational) -> IntRes<H> {
        match self.0.rational_view(x) {
            RationalView::Integer(_) => Ints(self.0).from_i64(1),
            RationalView::Ratio { den, .. } => Ok(den),
        }
    }

    pub fn is_integer(self, x: H::Rational) -> bool {
        matches!(self.0.rational_view(x), RationalView::Integer(_))
    }

    /// Returns the ordering of `x` relative to zero.
    pub fn sign(self, x: H::Rational) -> Ordering {
        Ints(self.0).sign(self.numerator(x))
    }

    pub fn compare(self, x: H::Rational, y: H::Rational) -> Result<Ordering, H::Error> {
        if let (RationalView::Integer(a), RationalView::Integer(b)) = (self.0.rational_view(x), self.0.rational_view(y)) {
            return Ok(Ints(self.0).compare(a, b));
        }
        let (sx, sy) = (self.sign(x), self.sign(y));
        if sx != sy {
            return Ok(sx.cmp(&sy));
        }
        // The signs are equal. `a/b` compares with `other_num/other_den` as `a·other_den` compares with `other_num·b`, because the denominators are positive.
        let ((a, b), (other_num, other_den)) = (self.parts(x)?, self.parts(y)?);
        Ok(Ints(self.0).compare(Ints(self.0).mul(a, other_den)?, Ints(self.0).mul(other_num, b)?))
    }

    /// Returns whether `x` and `y` are the same rational. Ratios are in lowest terms, so it is enough to compare the numerators and the denominators.
    pub fn eqv(self, x: H::Rational, y: H::Rational) -> bool {
        match (self.0.rational_view(x), self.0.rational_view(y)) {
            (RationalView::Integer(a), RationalView::Integer(b)) => Ints(self.0).compare(a, b) == Ordering::Equal,
            (RationalView::Ratio { num: a, den: b }, RationalView::Ratio { num: other_num, den: other_den }) => {
                Ints(self.0).compare(a, other_num) == Ordering::Equal && Ints(self.0).compare(b, other_den) == Ordering::Equal
            }
            _ => false,
        }
    }

    /// Feeds the value of `x` to `state`. An integer hashes as [`Ints::hash`] hashes it.
    pub fn hash<S: Hasher>(self, x: H::Rational, state: &mut S) {
        match self.0.rational_view(x) {
            RationalView::Integer(n) => Ints(self.0).hash(n, state),
            RationalView::Ratio { num, den } => {
                Ints(self.0).hash(num, state);
                Ints(self.0).hash(den, state);
            }
        }
    }

    pub fn neg(self, x: H::Rational) -> Res<H> {
        match self.0.rational_view(x) {
            RationalView::Integer(n) => Ok(self.0.of_int(Ints(self.0).neg(n)?)),
            RationalView::Ratio { num, den } => self.0.ratio(Ints(self.0).neg(num)?, den),
        }
    }

    pub fn abs(self, x: H::Rational) -> Res<H> {
        if self.sign(x) == Ordering::Less {
            self.neg(x)
        } else {
            Ok(x)
        }
    }

    pub fn add(self, x: H::Rational, y: H::Rational) -> Res<H> {
        if let (RationalView::Integer(a), RationalView::Integer(b)) = (self.0.rational_view(x), self.0.rational_view(y)) {
            return Ok(self.0.of_int(Ints(self.0).add(a, b)?));
        }
        let ((a, b), (other_num, other_den)) = (self.parts(x)?, self.parts(y)?);
        self.add_parts(a, b, other_num, other_den)
    }

    pub fn sub(self, x: H::Rational, y: H::Rational) -> Res<H> {
        if let (RationalView::Integer(a), RationalView::Integer(b)) = (self.0.rational_view(x), self.0.rational_view(y)) {
            return Ok(self.0.of_int(Ints(self.0).sub(a, b)?));
        }
        let ((a, b), (other_num, other_den)) = (self.parts(x)?, self.parts(y)?);
        self.add_parts(a, b, Ints(self.0).neg(other_num)?, other_den)
    }

    /// Returns `a/b + other_num/other_den` for fractions in lowest terms. The common factor of the denominators is divided out before
    /// multiplying, as in Knuth 4.5.1.
    fn add_parts(self, a: H::Int, b: H::Int, other_num: H::Int, other_den: H::Int) -> Res<H> {
        let common = Ints(self.0).gcd(b, other_den)?;
        if Ints(self.0).is_one(common) {
            // The denominators share no factor, so `(a·other_den + other_num·b) / (b·other_den)` is already in lowest terms.
            let num = Ints(self.0).add(Ints(self.0).mul(a, other_den)?, Ints(self.0).mul(other_num, b)?)?;
            return self.reduced(num, Ints(self.0).mul(b, other_den)?);
        }
        let (b1, d1) = (Ints(self.0).quotient(b, common)?, Ints(self.0).quotient(other_den, common)?);
        let sum = Ints(self.0).add(Ints(self.0).mul(a, d1)?, Ints(self.0).mul(other_num, b1)?)?;
        // Only factors of `common` can remain in common between `sum` and `b1 * other_den`.
        let g2 = Ints(self.0).gcd(sum, common)?;
        self.reduced(Ints(self.0).exact_div(sum, g2)?, Ints(self.0).mul(b1, Ints(self.0).exact_div(other_den, g2)?)?)
    }

    pub fn mul(self, x: H::Rational, y: H::Rational) -> Res<H> {
        if let (RationalView::Integer(a), RationalView::Integer(b)) = (self.0.rational_view(x), self.0.rational_view(y)) {
            return Ok(self.0.of_int(Ints(self.0).mul(a, b)?));
        }
        let ((a, b), (other_num, other_den)) = (self.parts(x)?, self.parts(y)?);
        self.mul_parts(a, b, other_num, other_den)
    }

    pub fn div(self, x: H::Rational, y: H::Rational) -> Res<H> {
        let ((a, b), (other_num, other_den)) = (self.parts(x)?, self.parts(y)?);
        // `a/b ÷ c/d` is `a/b × d/c`, where `c/d` is `other_num/other_den`. If `c` is negative, both `d` and `c` are negated, so that the denominator stays positive.
        match Ints(self.0).sign(other_num) {
            Ordering::Equal => Err(NumError::DivideByZero.into()),
            Ordering::Less => self.mul_parts(a, b, Ints(self.0).neg(other_den)?, Ints(self.0).neg(other_num)?),
            Ordering::Greater => self.mul_parts(a, b, other_den, other_num),
        }
    }

    /// Returns `a/b × other_num/other_den` for fractions in lowest terms. Each numerator is reduced against the denominator of the other fraction before multiplying.
    fn mul_parts(self, a: H::Int, b: H::Int, other_num: H::Int, other_den: H::Int) -> Res<H> {
        let (g1, g2) = (Ints(self.0).gcd(a, other_den)?, Ints(self.0).gcd(other_num, b)?);
        let num = Ints(self.0).mul(Ints(self.0).exact_div(a, g1)?, Ints(self.0).exact_div(other_num, g2)?)?;
        let den = Ints(self.0).mul(Ints(self.0).exact_div(b, g2)?, Ints(self.0).exact_div(other_den, g1)?)?;
        self.reduced(num, den)
    }

    /// Returns `x^exponent`. A negative power of zero is a [`NumError::DivideByZero`] error.
    pub fn expt(self, x: H::Rational, exponent: i64) -> Res<H> {
        let (num, den) = self.parts(x)?;
        let n = exponent.unsigned_abs();
        let (num, den) = (Ints(self.0).expt(num, n)?, Ints(self.0).expt(den, n)?);
        if exponent >= 0 {
            return self.reduced(num, den);
        }
        match Ints(self.0).sign(num) {
            Ordering::Equal => Err(NumError::DivideByZero.into()),
            Ordering::Less => self.reduced(Ints(self.0).neg(den)?, Ints(self.0).neg(num)?),
            Ordering::Greater => self.reduced(den, num),
        }
    }

    /// Rounds `x` to an integer in the direction that `mode` selects. The modes are `floor`, `ceiling`, `truncate` and `round`,
    /// which rounds ties to even.
    pub fn round(self, x: H::Rational, mode: Round) -> IntRes<H> {
        let (num, den) = match self.0.rational_view(x) {
            RationalView::Integer(n) => return Ok(n),
            RationalView::Ratio { num, den } => (num, den),
        };
        match mode {
            Round::Floor => Ints(self.0).floor_quotient(num, den),
            Round::Ceiling => Ints(self.0).neg(Ints(self.0).floor_quotient(Ints(self.0).neg(num)?, den)?),
            Round::Truncate => Ints(self.0).quotient(num, den),
            Round::Nearest => {
                let (quotient, remainder) = Ints(self.0).divide(num, den, Rounding::Floor, true, true)?;
                let (quotient, remainder) = (quotient.expect("asked for the quotient"), remainder.expect("asked for the remainder"));
                // `0 <= remainder < den`, and the fractional part is `remainder / den`.
                let twice = Ints(self.0).arithmetic_shift(remainder, 1)?;
                let up = match Ints(self.0).compare(twice, den) {
                    Ordering::Less => false,
                    Ordering::Greater => true,
                    Ordering::Equal => !Ints(self.0).is_even(quotient),
                };
                if up {
                    Ints(self.0).add(quotient, Ints(self.0).from_i64(1)?)
                } else {
                    Ok(quotient)
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Round {
    Floor,
    Ceiling,
    Truncate,
    /// Rounds to the nearest integer, with ties to even.
    Nearest,
}

impl<H: RationalHost> Rationals<'_, H> {
    /// Returns the `f64` nearest to `x`, with ties to even. The exact value is rounded only once.
    pub fn to_f64(self, x: H::Rational) -> Result<f64, H::Error> {
        let (num, den) = match self.0.rational_view(x) {
            RationalView::Integer(n) => return Ok(Ints(self.0).to_f64(n)),
            RationalView::Ratio { num, den } => (num, den),
        };
        // Both parts are exact as `f64`, so the one division rounds once.
        if let (Some(small_num), Some(small_den)) = (Ints(self.0).to_i64(num), Ints(self.0).to_i64(den))
            && small_num.unsigned_abs() <= 1 << 53
            && small_den <= 1 << 53
        {
            return Ok(small_num as f64 / small_den as f64);
        }
        let negative = Ints(self.0).sign(num) == Ordering::Less;
        let num = Ints(self.0).abs(num)?;
        let value = Ints(self.0).ratio_to_f64(num, den)?;
        let signed = if negative {
            -value
        } else {
            value
        };
        Ok(signed)
    }
}

impl<H: Host> Ints<'_, H> {
    /// Returns the `f64` nearest to `num / den`, with ties to even. `num` and `den` must be positive.
    fn ratio_to_f64(self, num: H::Int, den: H::Int) -> Result<f64, H::Error> {
        // n / d is in [2^(bn - bd - 1), 2^(bn - bd + 1)), so scaling by 2^shift puts the quotient
        // in [2^54, 2^56): enough bits for 53, a rounding bit and one to spare.
        let (bn, bd) = (self.integer_length(num) as i64, self.integer_length(den) as i64);
        let shift = 55 - (bn - bd);
        // Bits shifted or divided away only matter as one sticky bit below the rounding bit.
        let (quotient, remainder, lost) = if shift >= 0 {
            let (quotient, remainder) = self.quotient_remainder(self.arithmetic_shift(num, shift)?, den)?;
            (quotient, remainder, false)
        } else {
            let shifted = self.arithmetic_shift(num, shift)?;
            let lost = self.compare(self.arithmetic_shift(shifted, -shift)?, num) != Ordering::Equal;
            let (quotient, remainder) = self.quotient_remainder(shifted, den)?;
            (quotient, remainder, lost)
        };
        let sticky = lost || !self.is_zero(remainder);
        let quotient = self.to_i64(quotient).expect("the quotient has at most 56 bits") as u64;
        let len = 64 - quotient.leading_zeros() as i64;
        // The value is in [2^exponent, 2^(exponent + 1)).
        let exponent = len - 1 - shift;
        if exponent > 1023 {
            return Ok(f64::INFINITY);
        }
        // Below the normal range, fewer bits are left for the significand.
        let precision = if exponent >= -1022 {
            53
        } else {
            exponent + 1075
        };
        let drop = len - precision;
        if drop > len {
            return Ok(0.0);
        }
        let kept = quotient >> drop;
        let half = (quotient >> (drop - 1)) & 1 == 1;
        let below = quotient & ((1 << (drop - 1)) - 1) != 0 || sticky;
        let kept = kept + (half && (below || kept & 1 == 1)) as u64;
        Ok(Self::scale(kept as f64, exponent + 1 - precision))
    }

    /// Returns `x * 2^exponent`. The exact result must be representable, or else so large that it overflows to infinity.
    fn scale(mut x: f64, mut exponent: i64) -> f64 {
        if exponent < -1022 {
            x *= f64::from_bits(1 << 52);
            exponent += 1022;
        }
        x * f64::from_bits(((exponent + 1023) as u64) << 52)
    }
}

impl<H: RationalHost> Rationals<'_, H> {
    /// Returns the exact value of `value`, or [`NumError::NoExactValue`] if `value` is not finite.
    pub fn from_f64(self, value: f64) -> Res<H> {
        if !value.is_finite() {
            return Err(NumError::NoExactValue.into());
        }
        if value.fract() == 0.0 {
            return Ok(self.0.of_int(Ints(self.0).from_integral_f64(value)?));
        }
        let bits = value.to_bits();
        let (exponent, fraction) = ((bits >> 52) & 0x7ff, bits & ((1 << 52) - 1));
        let (mut significand, mut shift) = match exponent {
            0 => (fraction, -1074),
            _ => (fraction | 1 << 52, exponent as i64 - 1075),
        };
        // `value` is not an integer, so `shift` is negative and the denominator is a power of two greater than one.
        let tz = (significand.trailing_zeros() as i64).min(-shift);
        significand >>= tz;
        shift += tz;
        let signed = if value < 0.0 {
            -(significand as i64)
        } else {
            significand as i64
        };
        let num = Ints(self.0).from_i64(signed)?;
        let den = Ints(self.0).arithmetic_shift(Ints(self.0).from_i64(1)?, -shift)?;
        self.0.ratio(num, den)
    }

    /// Returns `x` written in `radix`. A ratio is written as `num/den`.
    pub fn to_string(self, x: H::Rational, radix: u32) -> Result<String, H::Error> {
        match self.0.rational_view(x) {
            RationalView::Integer(n) => Ints(self.0).to_string(n, radix),
            RationalView::Ratio { num, den } => Ok(format!("{}/{}", Ints(self.0).to_string(num, radix)?, Ints(self.0).to_string(den, radix)?)),
        }
    }
}
