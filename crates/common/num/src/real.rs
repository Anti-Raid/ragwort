//! Real numbers with Racket's semantics: exact rationals and flonums. Arithmetic with a
//! flonum gives a flonum. The exception is an exact zero, which stays exact where Racket specifies it, as in
//! `(* 0 +inf.0)`. An exact number and a flonum are compared by their exact values.

use std::cmp::Ordering;
use std::hash::Hasher;

use crate::int::{self, Host, NumError};
use crate::rational::{RationalHost, RationalView, Round};
use crate::{Ints, Rationals};

/// A real number in the representation that the host stores.
#[derive(Clone, Copy, Debug)]
pub enum RealView<R> {
    Exact(R),
    Flonum(f64),
}

/// A host that also stores flonums.
pub trait RealHost: RationalHost {
    /// A rational or a flonum.
    type Real: Copy;

    fn real_view(&self, x: Self::Real) -> RealView<Self::Rational>;

    fn of_rational(&self, x: Self::Rational) -> Self::Real;

    fn flonum(&self, value: f64) -> Result<Self::Real, Self::Error>;
}

/// The real operations of a [`RealHost`]: `Reals(&host).add(x, y)`.
pub struct Reals<'h, H>(pub &'h H);

impl<H> Clone for Reals<'_, H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H> Copy for Reals<'_, H> {}

type Res<H> = Result<<H as RealHost>::Real, <H as Host>::Error>;

impl<H: RealHost> Reals<'_, H> {
    pub fn from_i64(self, n: i64) -> Res<H> {
        Ok(self.0.of_rational(self.0.of_int(Ints(self.0).from_i64(n)?)))
    }

    pub fn is_exact(self, x: H::Real) -> bool {
        matches!(self.0.real_view(x), RealView::Exact(_))
    }

    fn is_zero(self, x: H::Rational) -> bool {
        Rationals(self.0).sign(x) == Ordering::Equal
    }

    /// Returns whether `x` is exact zero. Racket keeps an exact zero exact through `*` and `/`.
    pub fn is_exact_zero(self, x: H::Real) -> bool {
        matches!(self.0.real_view(x), RealView::Exact(fraction) if self.is_zero(fraction))
    }

    pub fn is_integer(self, x: H::Real) -> bool {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Rationals(self.0).is_integer(fraction),
            RealView::Flonum(float) => float.is_finite() && float.fract() == 0.0,
        }
    }

    /// Returns the `f64` nearest to `x`.
    pub fn to_f64(self, x: H::Real) -> Result<f64, H::Error> {
        self.view_f64(self.0.real_view(x))
    }

    fn view_f64(self, x: RealView<H::Rational>) -> Result<f64, H::Error> {
        match x {
            RealView::Exact(fraction) => Rationals(self.0).to_f64(fraction),
            RealView::Flonum(float) => Ok(float),
        }
    }

    /// Converts `x` to a flonum, as `exact->inexact` does.
    pub fn inexact(self, x: H::Real) -> Res<H> {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => self.0.flonum(Rationals(self.0).to_f64(fraction)?),
            RealView::Flonum(_) => Ok(x),
        }
    }

    /// Converts `x` to an exact number, as `inexact->exact` does. An infinity or a NaN has no exact value and gives [`NumError::NoExactValue`].
    pub fn exact(self, x: H::Real) -> Res<H> {
        match self.0.real_view(x) {
            RealView::Exact(_) => Ok(x),
            RealView::Flonum(float) => Ok(self.0.of_rational(Rationals(self.0).from_f64(float)?)),
        }
    }

    /// Returns the ordering of `x` relative to zero, or `None` if `x` is NaN. Both `0.0` and `-0.0` compare equal to zero.
    pub fn sign(self, x: H::Real) -> Option<Ordering> {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Some(Rationals(self.0).sign(fraction)),
            RealView::Flonum(float) => float.partial_cmp(&0.0),
        }
    }

    /// Compares `x` and `y` by value. Returns `None` if either is NaN.
    pub fn compare(self, x: H::Real, y: H::Real) -> Result<Option<Ordering>, H::Error> {
        Ok(match (self.0.real_view(x), self.0.real_view(y)) {
            (RealView::Exact(a), RealView::Exact(b)) => Some(Rationals(self.0).compare(a, b)?),
            (RealView::Flonum(a), RealView::Flonum(b)) => a.partial_cmp(&b),
            (RealView::Exact(a), RealView::Flonum(b)) => self.compare_exact(a, b)?,
            (RealView::Flonum(a), RealView::Exact(b)) => self.compare_exact(b, a)?.map(Ordering::reverse),
        })
    }

    /// Compares `fraction` with `float` by their exact values. Returns `None` if `float` is NaN.
    fn compare_exact(self, fraction: H::Rational, float: f64) -> Result<Option<Ordering>, H::Error> {
        if float.is_nan() {
            return Ok(None);
        }
        if float.is_infinite() {
            let order = if float > 0.0 {
                Ordering::Less
            } else {
                Ordering::Greater
            };
            return Ok(Some(order));
        }
        // An integer of magnitude up to 2^53 is exact as an `f64`.
        if let RationalView::Integer(n) = self.0.rational_view(fraction)
            && let Some(n) = Ints(self.0).to_i64(n)
            && n.unsigned_abs() <= 1 << 53
        {
            return Ok((n as f64).partial_cmp(&float));
        }
        Ok(Some(Rationals(self.0).compare(fraction, Rationals(self.0).from_f64(float)?)?))
    }

    /// Implements `eqv?`. Two reals are equivalent if they have the same exactness and the same value. `0.0` and `-0.0` differ,
    /// and all NaNs are equivalent.
    pub fn eqv(self, x: H::Real, y: H::Real) -> bool {
        match (self.0.real_view(x), self.0.real_view(y)) {
            (RealView::Exact(a), RealView::Exact(b)) => Rationals(self.0).eqv(a, b),
            (RealView::Flonum(a), RealView::Flonum(b)) => a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan(),
            _ => false,
        }
    }

    /// Feeds `x` to `state`, so that reals that are [`eqv`](Self::eqv) hash the same. An exact real hashes as
    /// [`Rationals::hash`] hashes it.
    pub fn hash<S: Hasher>(self, x: H::Real, state: &mut S) {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Rationals(self.0).hash(fraction, state),
            RealView::Flonum(float) => {
                let bits = if float.is_nan() {
                    f64::NAN.to_bits()
                } else {
                    float.to_bits()
                };
                state.write_u64(bits)
            }
        }
    }

    pub fn neg(self, x: H::Real) -> Res<H> {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Ok(self.0.of_rational(Rationals(self.0).neg(fraction)?)),
            RealView::Flonum(float) => self.0.flonum(-float),
        }
    }

    pub fn abs(self, x: H::Real) -> Res<H> {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Ok(self.0.of_rational(Rationals(self.0).abs(fraction)?)),
            RealView::Flonum(float) => self.0.flonum(float.abs()),
        }
    }

    pub fn add(self, x: H::Real, y: H::Real) -> Res<H> {
        match (self.0.real_view(x), self.0.real_view(y)) {
            (RealView::Exact(a), RealView::Exact(b)) => Ok(self.0.of_rational(Rationals(self.0).add(a, b)?)),
            (a, b) => self.0.flonum(self.view_f64(a)? + self.view_f64(b)?),
        }
    }

    pub fn sub(self, x: H::Real, y: H::Real) -> Res<H> {
        match (self.0.real_view(x), self.0.real_view(y)) {
            (RealView::Exact(a), RealView::Exact(b)) => Ok(self.0.of_rational(Rationals(self.0).sub(a, b)?)),
            (a, b) => self.0.flonum(self.view_f64(a)? - self.view_f64(b)?),
        }
    }

    /// Returns `x * y`. Exact zero times any number is exact zero.
    pub fn mul(self, x: H::Real, y: H::Real) -> Res<H> {
        match (self.0.real_view(x), self.0.real_view(y)) {
            (RealView::Exact(a), RealView::Exact(b)) => Ok(self.0.of_rational(Rationals(self.0).mul(a, b)?)),
            (RealView::Exact(a), _) if self.is_zero(a) => Ok(x),
            (_, RealView::Exact(b)) if self.is_zero(b) => Ok(y),
            (a, b) => self.0.flonum(self.view_f64(a)? * self.view_f64(b)?),
        }
    }

    /// Returns `x / y`. Division by exact zero is an error. Exact zero divided by any other number is exact zero.
    pub fn div(self, x: H::Real, y: H::Real) -> Res<H> {
        match (self.0.real_view(x), self.0.real_view(y)) {
            (_, RealView::Exact(b)) if self.is_zero(b) => Err(NumError::DivideByZero.into()),
            (RealView::Exact(a), RealView::Exact(b)) => Ok(self.0.of_rational(Rationals(self.0).div(a, b)?)),
            (RealView::Exact(a), _) if self.is_zero(a) => Ok(x),
            (a, b) => self.0.flonum(self.view_f64(a)? / self.view_f64(b)?),
        }
    }

    /// Returns the larger of `x` and `y`. The result is inexact if either operand is inexact, and NaN if either operand is NaN.
    pub fn max(self, x: H::Real, y: H::Real) -> Res<H> {
        self.extreme(x, y, Ordering::Greater)
    }

    /// Returns the smaller of `x` and `y`. The result is inexact if either operand is inexact, and NaN if either operand is NaN.
    pub fn min(self, x: H::Real, y: H::Real) -> Res<H> {
        self.extreme(x, y, Ordering::Less)
    }

    fn extreme(self, x: H::Real, y: H::Real, want: Ordering) -> Res<H> {
        let pick = match self.compare(y, x)? {
            None => return self.0.flonum(f64::NAN),
            Some(order) if order == want => y,
            Some(_) => x,
        };
        if self.is_exact(x) && self.is_exact(y) {
            Ok(pick)
        } else {
            self.inexact(pick)
        }
    }

    /// Rounds `x` in the direction that `mode` selects: `floor`, `ceiling`, `truncate` or `round`, which rounds ties to even.
    /// A flonum stays a flonum, and infinities and NaN round to themselves.
    pub fn round(self, x: H::Real, mode: Round) -> Res<H> {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Ok(self.0.of_rational(self.0.of_int(Rationals(self.0).round(fraction, mode)?))),
            RealView::Flonum(float) => self.0.flonum(match mode {
                Round::Floor => float.floor(),
                Round::Ceiling => float.ceil(),
                Round::Truncate => float.trunc(),
                Round::Nearest => float.round_ties_even(),
            }),
        }
    }

    /// Returns the numerator of `x` in lowest terms, with the exactness of `x`.
    pub fn numerator(self, x: H::Real) -> Res<H> {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Ok(self.0.of_rational(self.0.of_int(Rationals(self.0).numerator(fraction)))),
            RealView::Flonum(float) if float.fract() == 0.0 => Ok(x),
            RealView::Flonum(float) => {
                let num = Rationals(self.0).numerator(Rationals(self.0).from_f64(float)?);
                self.0.flonum(Ints(self.0).to_f64(num))
            }
        }
    }

    /// Returns the positive denominator of `x` in lowest terms, with the exactness of `x`.
    pub fn denominator(self, x: H::Real) -> Res<H> {
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Ok(self.0.of_rational(self.0.of_int(Rationals(self.0).denominator(fraction)?))),
            RealView::Flonum(float) if float.fract() == 0.0 => self.0.flonum(1.0),
            RealView::Flonum(float) => {
                let den = Rationals(self.0).denominator(Rationals(self.0).from_f64(float)?)?;
                self.0.flonum(Ints(self.0).to_f64(den))
            }
        }
    }

    /// Implements `quotient`, which truncates. An inexact zero quotient is `-0.0` when the signs of the operands differ.
    pub fn quotient(self, x: H::Real, y: H::Real) -> Res<H> {
        self.integer_op(x, y, |ints, x, y| ints.quotient(x, y), |x, y| x.is_sign_negative() != y.is_sign_negative())
    }

    /// Implements `remainder`. The result has the sign of the dividend.
    pub fn remainder(self, x: H::Real, y: H::Real) -> Res<H> {
        self.integer_op(x, y, |ints, x, y| ints.remainder(x, y), |x, _| x.is_sign_negative())
    }

    /// Implements `modulo`. The result has the sign of the divisor.
    pub fn modulo(self, x: H::Real, y: H::Real) -> Res<H> {
        self.integer_op(x, y, |ints, x, y| ints.modulo(x, y), |_, y| y.is_sign_negative())
    }

    /// Implements `floor-quotient`, which rounds down. An inexact zero quotient is `-0.0` when the signs of the operands differ.
    pub fn floor_quotient(self, x: H::Real, y: H::Real) -> Res<H> {
        self.integer_op(x, y, |ints, x, y| ints.floor_quotient(x, y), |x, y| x.is_sign_negative() != y.is_sign_negative())
    }

    #[inline(always)]
    fn integer(self, view: RealView<H::Rational>) -> int::Res<H> {
        match view {
            RealView::Exact(fraction) => match self.0.rational_view(fraction) {
                RationalView::Integer(n) => Ok(n),
                RationalView::Ratio { .. } => Err(NumError::NotInteger.into()),
            },
            RealView::Flonum(float) if float.is_finite() && float.fract() == 0.0 => Ints(self.0).from_integral_f64(float),
            RealView::Flonum(_) => Err(NumError::NotInteger.into()),
        }
    }

    /// Applies the integer division `op` to `x` and `y`, which must be integers, exact or inexact. With an inexact operand, the division is done on exact integers
    /// and the result is rounded once to a flonum. `negative_zero` receives the operands as `f64` and returns whether a zero result is `-0.0`.
    fn integer_op(
        self,
        x: H::Real,
        y: H::Real,
        op: fn(Ints<'_, H>, H::Int, H::Int) -> int::Res<H>,
        negative_zero: fn(f64, f64) -> bool,
    ) -> Res<H> {
        let (vx, vy) = (self.0.real_view(x), self.0.real_view(y));
        let n = op(Ints(self.0), self.integer(vx)?, self.integer(vy)?)?;
        if let (RealView::Exact(_), RealView::Exact(_)) = (vx, vy) {
            return Ok(self.0.of_rational(self.0.of_int(n)));
        }
        let float = Ints(self.0).to_f64(n);
        let signed = if float == 0.0 && negative_zero(self.view_f64(vx)?, self.view_f64(vy)?) {
            -0.0
        } else {
            float
        };
        self.0.flonum(signed)
    }

    /// Returns `x` written in `radix`, in a form that a reader reads back as the same number. `radix` must be 10 or a power of two.
    /// In radix 10, a flonum is written with the shortest digits that round-trip. In a power-of-two radix, a flonum is written exactly,
    /// because a binary fraction terminates in such a radix.
    pub fn to_string(self, x: H::Real, radix: u32) -> Result<String, H::Error> {
        assert!(radix == 10 || radix.is_power_of_two() && (2..=32).contains(&radix), "radix 10 or a power of two");
        match self.0.real_view(x) {
            RealView::Exact(fraction) => Rationals(self.0).to_string(fraction, radix),
            RealView::Flonum(float) if float.is_nan() => Ok("+nan.0".into()),
            RealView::Flonum(float) if float.is_infinite() => {
                let text = if float > 0.0 {
                    "+inf.0"
                } else {
                    "-inf.0"
                };
                Ok(text.into())
            }
            RealView::Flonum(float) if radix == 10 => Ok(format!("{float:?}")),
            RealView::Flonum(float) => self.flonum_in_radix(float, radix),
        }
    }

    /// Returns the exact digits of `float` in `radix`. `float` must be finite, and `radix` must be a power of two.
    fn flonum_in_radix(self, float: f64, radix: u32) -> Result<String, H::Error> {
        let sign = if float.is_sign_negative() {
            "-"
        } else {
            ""
        };
        let bits = float.abs().to_bits();
        let (exponent, fraction) = ((bits >> 52) as i64, bits & ((1 << 52) - 1));
        // `|float|` is `mantissa · 2^scale`.
        let (mantissa, scale) = if exponent == 0 {
            (fraction, -1074)
        } else {
            (fraction | 1 << 52, exponent - 1075)
        };
        if mantissa == 0 {
            return Ok(format!("{sign}0.0"));
        }
        if scale >= 0 {
            let n = Ints(self.0).arithmetic_shift(Ints(self.0).from_u64(mantissa)?, scale)?;
            return Ok(format!("{sign}{}.0", Ints(self.0).to_string(n, radix)?));
        }
        // The radix point is `places` digits from the right, and each digit holds `log` bits.
        let log = radix.trailing_zeros() as i64;
        let places = (-scale + log - 1) / log;
        let n = Ints(self.0).arithmetic_shift(Ints(self.0).from_u64(mantissa)?, places * log + scale)?;
        let digits = Ints(self.0).to_string(n, radix)?;
        let digits = format!("{}{digits}", "0".repeat((places as usize + 1).saturating_sub(digits.len())));
        let (whole, fraction) = digits.split_at(digits.len() - places as usize);
        let fraction = fraction.trim_end_matches('0');
        let shown = if fraction.is_empty() {
            "0"
        } else {
            fraction
        };
        Ok(format!("{sign}{whole}.{}", shown))
    }
}
