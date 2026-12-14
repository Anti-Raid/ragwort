//! The full numeric tower with Racket's semantics: reals and complex numbers. The two parts of a complex number are both
//! exact, both flonums, or an exact zero real part with a flonum imaginary part. An example of the last form is `(sqrt -4.0)`, which is `+2.0i`.
//! A number with an exact zero imaginary part is a real. A number with a `0.0` imaginary part stays complex.

use std::cmp::Ordering;
use std::f64::consts::{LN_2, PI};
use std::hash::Hasher;

use crate::cfloat::C;
use crate::int::{Host, NumError};
use crate::rational::RationalView;
use crate::real::{RealHost, RealView};
use crate::{Ints, Rationals, Reals};

/// A number in the representation that the host stores.
#[derive(Clone, Copy, Debug)]
pub enum ComplexView<R> {
    Real(R),
    /// A complex number, with the invariants that [`ComplexHost::complex`] documents.
    Complex { re: R, im: R },
}

/// A host that also stores complex numbers.
pub trait ComplexHost: RealHost {
    /// Any number.
    type Number: Copy;

    fn complex_view(&self, x: Self::Number) -> ComplexView<Self::Real>;

    fn of_real(&self, x: Self::Real) -> Self::Number;

    /// Creates the complex number `re + im·i`. The library guarantees the following: `im` is not exact zero, and the parts are both
    /// exact, both flonums, or an exact zero `re` with a flonum `im`.
    fn complex(&self, re: Self::Real, im: Self::Real) -> Result<Self::Number, Self::Error>;
}

/// The complex operations of a [`ComplexHost`]: `Complexes(&host).add(x, y)`.
pub struct Complexes<'h, H>(pub &'h H);

impl<H> Clone for Complexes<'_, H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H> Copy for Complexes<'_, H> {}

type Res<H> = Result<<H as ComplexHost>::Number, <H as Host>::Error>;
type RealRes<H> = Result<<H as RealHost>::Real, <H as Host>::Error>;

impl<H: ComplexHost> Complexes<'_, H> {
    fn exact_int(self, n: i64) -> Res<H> {
        Ok(self.0.of_real(Reals(self.0).from_i64(n)?))
    }

    fn flonum(self, value: f64) -> Res<H> {
        Ok(self.0.of_real(self.0.flonum(value)?))
    }

    fn of_c(self, z: C) -> Res<H> {
        self.0.complex(self.0.flonum(z.re)?, self.0.flonum(z.im)?)
    }

    fn to_c(self, z: H::Number) -> Result<C, H::Error> {
        let (re, im) = self.parts(z)?;
        Ok(C { re: Reals(self.0).to_f64(re)?, im: Reals(self.0).to_f64(im)? })
    }

    /// Returns the real and imaginary parts of `z`. The imaginary part of a real is exact zero.
    fn parts(self, z: H::Number) -> Result<(H::Real, H::Real), H::Error> {
        match self.0.complex_view(z) {
            ComplexView::Real(x) => Ok((x, Reals(self.0).from_i64(0)?)),
            ComplexView::Complex { re, im } => Ok((re, im)),
        }
    }

    pub fn real_part(self, z: H::Number) -> H::Real {
        match self.0.complex_view(z) {
            ComplexView::Real(x) | ComplexView::Complex { re: x, .. } => x,
        }
    }

    /// Returns the imaginary part of `z`. For a real, even an inexact one, this is exact zero.
    pub fn imag_part(self, z: H::Number) -> RealRes<H> {
        Ok(self.parts(z)?.1)
    }

    pub fn is_real(self, z: H::Number) -> bool {
        matches!(self.0.complex_view(z), ComplexView::Real(_))
    }

    pub fn is_exact(self, z: H::Number) -> bool {
        match self.0.complex_view(z) {
            ComplexView::Real(x) => Reals(self.0).is_exact(x),
            ComplexView::Complex { re, im } => Reals(self.0).is_exact(re) && Reals(self.0).is_exact(im),
        }
    }

    fn is_exact_zero(self, z: H::Number) -> bool {
        matches!(self.0.complex_view(z), ComplexView::Real(x) if Reals(self.0).is_exact_zero(x))
    }

    fn is_exact_one(self, z: H::Number) -> bool {
        let ComplexView::Real(x) = self.0.complex_view(z) else { return false };
        let RealView::Exact(fraction) = self.0.real_view(x) else { return false };
        matches!(self.0.rational_view(fraction), RationalView::Integer(integer) if Ints(self.0).to_i64(integer) == Some(1))
    }

    /// Implements `make-rectangular`. The result is inexact if either part is inexact, except that an exact zero real part
    /// stays exact. The result is a real when `im` is exact zero.
    pub fn rectangular(self, re: H::Real, im: H::Real) -> Res<H> {
        match (self.0.real_view(re), self.0.real_view(im)) {
            _ if Reals(self.0).is_exact_zero(im) => Ok(self.0.of_real(re)),
            (RealView::Exact(_), RealView::Exact(_)) | (RealView::Flonum(_), RealView::Flonum(_)) => self.0.complex(re, im),
            _ if Reals(self.0).is_exact_zero(re) => self.0.complex(re, im),
            _ => self.0.complex(Reals(self.0).inexact(re)?, Reals(self.0).inexact(im)?),
        }
    }

    /// Implements `make-polar`: returns `modulus·Complexes(a).cos() + modulus·Complexes(a).sin()·i`.
    pub fn polar(self, modulus: H::Real, a: H::Real) -> Res<H> {
        let float = Reals(self.0).to_f64(a)?;
        let sin = if Reals(self.0).is_exact_zero(a) {
            a
        } else {
            self.0.flonum(float.sin())?
        };
        self.rectangular(Reals(self.0).mul(modulus, self.0.flonum(float.cos())?)?, Reals(self.0).mul(modulus, sin)?)
    }

    /// Implements `=`. Returns whether `x` and `y` have the same value, regardless of exactness.
    pub fn equal(self, x: H::Number, y: H::Number) -> Result<bool, H::Error> {
        if let (ComplexView::Real(a), ComplexView::Real(b)) = (self.0.complex_view(x), self.0.complex_view(y)) {
            return self.same_real(a, b);
        }
        let ((a, b), (y_re, y_im)) = (self.parts(x)?, self.parts(y)?);
        Ok(self.same_real(a, y_re)? && self.same_real(b, y_im)?)
    }

    #[inline(always)]
    fn same_real(self, a: H::Real, b: H::Real) -> Result<bool, H::Error> {
        Ok(Reals(self.0).compare(a, b)? == Some(Ordering::Equal))
    }

    /// Returns `z` written in `radix`. A real is written as [`Reals::to_string`] writes it. A complex number is written as `a+bi`,
    /// or as `+bi` when the real part is exact zero.
    pub fn to_string(self, z: H::Number, radix: u32) -> Result<String, H::Error> {
        let (re, im) = match self.0.complex_view(z) {
            ComplexView::Real(x) => return Reals(self.0).to_string(x, radix),
            ComplexView::Complex { re, im } => (re, im),
        };
        let zero = matches!(self.0.real_view(re), RealView::Exact(value) if Rationals(self.0).sign(value).is_eq());
        let mut out = if zero {
            String::new()
        } else {
            Reals(self.0).to_string(re, radix)?
        };
        let im = Reals(self.0).to_string(im, radix)?;
        if !im.starts_with(['+', '-']) {
            out.push('+');
        }
        out.push_str(&im);
        out.push('i');
        Ok(out)
    }

    /// Implements `eqv?`. Two numbers are equivalent if their parts are [`Reals::eqv`].
    pub fn eqv(self, x: H::Number, y: H::Number) -> bool {
        match (self.0.complex_view(x), self.0.complex_view(y)) {
            (ComplexView::Real(a), ComplexView::Real(b)) => Reals(self.0).eqv(a, b),
            (ComplexView::Complex { re: a, im: b }, ComplexView::Complex { re: y_re, im: y_im }) => Reals(self.0).eqv(a, y_re) && Reals(self.0).eqv(b, y_im),
            _ => false,
        }
    }

    /// Feeds `x` to `state`, so that numbers that are [`eqv`](Self::eqv) hash the same. A real hashes as
    /// [`Reals::hash`] hashes it.
    pub fn hash<S: Hasher>(self, x: H::Number, state: &mut S) {
        match self.0.complex_view(x) {
            ComplexView::Real(a) => Reals(self.0).hash(a, state),
            ComplexView::Complex { re, im } => {
                Reals(self.0).hash(re, state);
                Reals(self.0).hash(im, state);
            }
        }
    }

    /// Converts `z` to an inexact number, as `exact->inexact` does.
    pub fn inexact(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            ComplexView::Real(x) => Ok(self.0.of_real(Reals(self.0).inexact(x)?)),
            ComplexView::Complex { re, im } => self.0.complex(Reals(self.0).inexact(re)?, Reals(self.0).inexact(im)?),
        }
    }

    /// Converts `z` to an exact number, as `inexact->exact` does. An infinity or a NaN has no exact value and gives [`NumError::NoExactValue`].
    pub fn exact(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            ComplexView::Real(x) => Ok(self.0.of_real(Reals(self.0).exact(x)?)),
            ComplexView::Complex { re, im } => self.rectangular(Reals(self.0).exact(re)?, Reals(self.0).exact(im)?),
        }
    }

    pub fn neg(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            ComplexView::Real(x) => Ok(self.0.of_real(Reals(self.0).neg(x)?)),
            ComplexView::Complex { re, im } => self.rectangular(Reals(self.0).neg(re)?, Reals(self.0).neg(im)?),
        }
    }

    pub fn add(self, x: H::Number, y: H::Number) -> Res<H> {
        match (self.0.complex_view(x), self.0.complex_view(y)) {
            (ComplexView::Real(a), ComplexView::Real(b)) => Ok(self.0.of_real(Reals(self.0).add(a, b)?)),
            (ComplexView::Real(a), ComplexView::Complex { re, im }) => self.rectangular(Reals(self.0).add(a, re)?, im),
            (ComplexView::Complex { re, im }, ComplexView::Real(b)) => self.rectangular(Reals(self.0).add(re, b)?, im),
            (ComplexView::Complex { re: a, im: b }, ComplexView::Complex { re: y_re, im: y_im }) => {
                self.rectangular(Reals(self.0).add(a, y_re)?, Reals(self.0).add(b, y_im)?)
            }
        }
    }

    pub fn sub(self, x: H::Number, y: H::Number) -> Res<H> {
        match (self.0.complex_view(x), self.0.complex_view(y)) {
            (ComplexView::Real(a), ComplexView::Real(b)) => Ok(self.0.of_real(Reals(self.0).sub(a, b)?)),
            (ComplexView::Real(a), ComplexView::Complex { re, im }) => self.rectangular(Reals(self.0).sub(a, re)?, Reals(self.0).neg(im)?),
            (ComplexView::Complex { re, im }, ComplexView::Real(b)) => self.rectangular(Reals(self.0).sub(re, b)?, im),
            (ComplexView::Complex { re: a, im: b }, ComplexView::Complex { re: y_re, im: y_im }) => {
                self.rectangular(Reals(self.0).sub(a, y_re)?, Reals(self.0).sub(b, y_im)?)
            }
        }
    }

    pub fn mul(self, x: H::Number, y: H::Number) -> Res<H> {
        match (self.0.complex_view(x), self.0.complex_view(y)) {
            (ComplexView::Real(a), ComplexView::Real(b)) => Ok(self.0.of_real(Reals(self.0).mul(a, b)?)),
            (ComplexView::Real(a), ComplexView::Complex { re, im }) | (ComplexView::Complex { re, im }, ComplexView::Real(a)) => {
                self.rectangular(Reals(self.0).mul(a, re)?, Reals(self.0).mul(a, im)?)
            }
            (ComplexView::Complex { re: a, im: b }, ComplexView::Complex { re: y_re, im: y_im }) => {
                let re = Reals(self.0).sub(Reals(self.0).mul(a, y_re)?, Reals(self.0).mul(b, y_im)?)?;
                self.rectangular(re, Reals(self.0).add(Reals(self.0).mul(a, y_im)?, Reals(self.0).mul(b, y_re)?)?)
            }
        }
    }

    /// Returns `x / y`. Division by exact zero is an error. Exact zero divided by any other number is exact zero.
    /// Inexact complex division uses Smith's method.
    pub fn div(self, x: H::Number, y: H::Number) -> Res<H> {
        match (self.0.complex_view(x), self.0.complex_view(y)) {
            (_, ComplexView::Real(b)) if Reals(self.0).is_exact_zero(b) => Err(NumError::DivideByZero.into()),
            (ComplexView::Real(a), ComplexView::Real(b)) => Ok(self.0.of_real(Reals(self.0).div(a, b)?)),
            (ComplexView::Complex { re, im }, ComplexView::Real(b)) => self.rectangular(Reals(self.0).div(re, b)?, Reals(self.0).div(im, b)?),
            _ if self.is_exact_zero(x) => Ok(x),
            _ if self.is_exact(x) && self.is_exact(y) => {
                // (a + bi) / (c + di) is ((ac + bd) + (bc - ad)i) / (c² + d²).
                let ((a, b), (y_re, y_im)) = (self.parts(x)?, self.parts(y)?);
                let den = Reals(self.0).add(Reals(self.0).mul(y_re, y_re)?, Reals(self.0).mul(y_im, y_im)?)?;
                let re = Reals(self.0).add(Reals(self.0).mul(a, y_re)?, Reals(self.0).mul(b, y_im)?)?;
                let im = Reals(self.0).sub(Reals(self.0).mul(b, y_re)?, Reals(self.0).mul(a, y_im)?)?;
                self.rectangular(Reals(self.0).div(re, den)?, Reals(self.0).div(im, den)?)
            }
            _ => self.of_c(self.to_c(x)? / self.to_c(y)?),
        }
    }
}

impl<H: RealHost> Reals<'_, H> {
    /// Returns `value · 2^scale`, exactly.
    fn times_power_of_two(self, value: H::Rational, scale: i64) -> Result<H::Rational, H::Error> {
        let power = self.0.of_int(Ints(self.0).arithmetic_shift(Ints(self.0).from_i64(1)?, scale.abs())?);
        if scale >= 0 {
            Rationals(self.0).mul(value, power)
        } else {
            Rationals(self.0).div(value, power)
        }
    }

    /// Returns an estimate of `log2 |value|` that is within one of the true value. `value` must not be zero.
    fn exponent(self, value: H::Rational) -> Result<i64, H::Error> {
        let num = Ints(self.0).integer_length(Rationals(self.0).numerator(value)) as i64;
        Ok(num - Ints(self.0).integer_length(Rationals(self.0).denominator(value)?) as i64)
    }

    /// Returns `(m, scale)` such that `value ≈ m · 2^scale`. `value` must be positive. This is for values whose `f64` would overflow or lose precision.
    fn split(self, value: H::Rational) -> Result<(f64, i64), H::Error> {
        let scale = self.exponent(value)?;
        Ok((Rationals(self.0).to_f64(self.times_power_of_two(value, -scale)?)?, scale))
    }

    /// Returns `(x, y, scale)` for exact `a` and `b`, such that `a ≈ x · 2^scale` and `b ≈ y · 2^scale`. `scale` is even.
    /// It is zero unless the `f64` of `a` or of `b` would overflow or underflow.
    fn exact_pair(self, a: H::Rational, b: H::Rational) -> Result<(f64, f64, i64), H::Error> {
        let (fa, fb) = (Rationals(self.0).to_f64(a)?, Rationals(self.0).to_f64(b)?);
        if self.fits_f64(fa, a) && self.fits_f64(fb, b) {
            return Ok((fa, fb, 0));
        }
        let mut scale = i64::MIN;
        for value in [a, b] {
            if Rationals(self.0).sign(value) != Ordering::Equal {
                scale = scale.max(self.exponent(value)?);
            }
        }
        let scale = scale + (scale & 1);
        let scaled_a = Rationals(self.0).to_f64(self.times_power_of_two(a, -scale)?)?;
        let scaled_b = Rationals(self.0).to_f64(self.times_power_of_two(b, -scale)?)?;
        Ok((scaled_a, scaled_b, scale))
    }

    #[inline(always)]
    fn fits_f64(self, double: f64, value: H::Rational) -> bool {
        double.is_normal() || Rationals(self.0).sign(value) == Ordering::Equal
    }

    /// Returns the exact square root of `value` if the root is rational, or `None` otherwise. `value` must not be negative.
    fn exact_sqrt(self, value: H::Rational) -> Result<Option<H::Rational>, H::Error> {
        let Some(num) = self.integer_root(Rationals(self.0).numerator(value))? else { return Ok(None) };
        let Some(den) = self.integer_root(Rationals(self.0).denominator(value)?)? else { return Ok(None) };
        Ok(Some(Rationals(self.0).from_parts(num, den)?))
    }

    #[inline(always)]
    fn integer_root(self, integer: H::Int) -> Result<Option<H::Int>, H::Error> {
        let candidate = Ints(self.0).isqrt(integer)?;
        let root = if Ints(self.0).compare(Ints(self.0).mul(candidate, candidate)?, integer) == Ordering::Equal {
            Some(candidate)
        } else {
            None
        };
        Ok(root)
    }

    /// Returns the square root of `x`, which must not be negative. The result is exact when `x` is exact and its root is rational.
    fn sqrt_real(self, x: H::Real) -> RealRes<H> {
        let value = match self.0.real_view(x) {
            RealView::Flonum(float) => return self.0.flonum(float.sqrt()),
            RealView::Exact(value) => value,
        };
        if let Some(root) = self.exact_sqrt(value)? {
            return Ok(self.0.of_rational(root));
        }
        let float = Rationals(self.0).to_f64(value)?;
        if float.is_normal() {
            return self.0.flonum(float.sqrt());
        }
        let (mantissa, scale) = self.split(value)?;
        let (mantissa, scale) = if scale % 2 == 0 {
            (mantissa, scale)
        } else {
            (mantissa * 2.0, scale - 1)
        };
        self.0.flonum(C::ldexp(mantissa.sqrt(), scale / 2))
    }

    /// Returns the natural logarithm of `x`, which must not be negative. The result for exact 1 is exact 0, and exact 0 gives a `DivideByZero` error.
    fn log_real(self, x: H::Real) -> RealRes<H> {
        let value = match self.0.real_view(x) {
            RealView::Flonum(float) => return self.0.flonum(float.ln()),
            RealView::Exact(value) => value,
        };
        if let RationalView::Integer(integer) = self.0.rational_view(value) {
            match Ints(self.0).to_i64(integer) {
                Some(0) => return Err(NumError::DivideByZero.into()),
                Some(1) => return self.from_i64(0),
                _ => {}
            }
        }
        let float = Rationals(self.0).to_f64(value)?;
        if float.is_normal() {
            return self.0.flonum(float.ln());
        }
        let (mantissa, scale) = self.split(value)?;
        self.0.flonum(mantissa.ln() + scale as f64 * LN_2)
    }
}

impl<H: ComplexHost> Complexes<'_, H> {
    /// Returns the angle of `z`. The angle of any positive real is exact 0, and exact 0 gives a [`NumError::DivideByZero`] error.
    pub fn angle(self, z: H::Number) -> RealRes<H> {
        let (re, im) = match self.0.complex_view(z) {
            ComplexView::Real(x) => {
                return match self.0.real_view(x) {
                    RealView::Exact(value) => match Rationals(self.0).sign(value) {
                        Ordering::Equal => Err(NumError::DivideByZero.into()),
                        Ordering::Greater => Reals(self.0).from_i64(0),
                        Ordering::Less => self.0.flonum(PI),
                    },
                    RealView::Flonum(float) if float.is_nan() => Ok(x),
                    RealView::Flonum(float) if float.is_sign_negative() => self.0.flonum(PI),
                    RealView::Flonum(_) => Reals(self.0).from_i64(0),
                };
            }
            ComplexView::Complex { re, im } => (re, im),
        };
        let (a, b) = match (self.0.real_view(re), self.0.real_view(im)) {
            (RealView::Exact(a), RealView::Exact(b)) => {
                let (x, y, _) = Reals(self.0).exact_pair(a, b)?;
                (x, y)
            }
            _ => (Reals(self.0).to_f64(re)?, Reals(self.0).to_f64(im)?),
        };
        self.0.flonum(b.atan2(a))
    }

    /// Returns the magnitude of `z`. The result is exact when both parts are exact and the magnitude is rational, as for `3+4i`.
    pub fn magnitude(self, z: H::Number) -> RealRes<H> {
        let (re, im) = match self.0.complex_view(z) {
            ComplexView::Real(x) => return Reals(self.0).abs(x),
            ComplexView::Complex { re, im } => (re, im),
        };
        match (self.0.real_view(re), self.0.real_view(im)) {
            (RealView::Exact(a), RealView::Exact(b)) => {
                let sum = Rationals(self.0).add(Rationals(self.0).mul(a, a)?, Rationals(self.0).mul(b, b)?)?;
                Reals(self.0).sqrt_real(self.0.of_rational(sum))
            }
            _ => self.0.flonum(Reals(self.0).to_f64(re)?.hypot(Reals(self.0).to_f64(im)?)),
        }
    }

    /// Returns the principal square root of `z`. The result is exact when `z` is exact and both parts of the root are rational.
    pub fn sqrt(self, z: H::Number) -> Res<H> {
        let (re, im) = match self.0.complex_view(z) {
            ComplexView::Real(x) if Reals(self.0).sign(x) == Some(Ordering::Less) => {
                return self.rectangular(Reals(self.0).from_i64(0)?, Reals(self.0).sqrt_real(Reals(self.0).neg(x)?)?);
            }
            ComplexView::Real(x) => return Ok(self.0.of_real(Reals(self.0).sqrt_real(x)?)),
            ComplexView::Complex { re, im } => (re, im),
        };
        if let (RealView::Exact(a), RealView::Exact(b)) = (self.0.real_view(re), self.0.real_view(im)) {
            // `(p + qi)² = a + bi` for `p = √((|z| + a) / 2)` and `q = ±√((|z| - a) / 2)`, where `q` takes the sign of `b`.
            let sum = Rationals(self.0).add(Rationals(self.0).mul(a, a)?, Rationals(self.0).mul(b, b)?)?;
            if let Some(modulus) = Reals(self.0).exact_sqrt(sum)? {
                let real_root = Reals(self.0).exact_sqrt(self.half(Rationals(self.0).add(modulus, a)?)?)?;
                let imag_root = Reals(self.0).exact_sqrt(self.half(Rationals(self.0).sub(modulus, a)?)?)?;
                if let (Some(real_root), Some(imag_root)) = (real_root, imag_root) {
                    let imag_root = if Rationals(self.0).sign(b) == Ordering::Less {
                        Rationals(self.0).neg(imag_root)?
                    } else {
                        imag_root
                    };
                    return self.rectangular(self.0.of_rational(real_root), self.0.of_rational(imag_root));
                }
            }
            let (x, y, scale) = Reals(self.0).exact_pair(a, b)?;
            let root = (C { re: x, im: y }).sqrt();
            return self.of_c(C { re: C::ldexp(root.re, scale / 2), im: C::ldexp(root.im, scale / 2) });
        }
        self.of_c(self.to_c(z)?.sqrt())
    }

    #[inline(always)]
    fn half(self, x: H::Rational) -> Result<H::Rational, H::Error> {
        Rationals(self.0).div(x, self.0.of_int(Ints(self.0).from_i64(2)?))
    }

    /// Returns `e^z`. The result for exact 0 is exact 1.
    pub fn exp(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            _ if self.is_exact_zero(z) => self.exact_int(1),
            ComplexView::Real(x) => self.flonum(Reals(self.0).to_f64(x)?.exp()),
            ComplexView::Complex { .. } => self.of_c(self.to_c(z)?.exp()),
        }
    }

    /// Returns the natural logarithm of `z`, which is `log |z| + Complexes(z).angle()·i`. The result for exact 1 is exact 0, and exact 0 gives a [`NumError::DivideByZero`] error.
    pub fn log(self, z: H::Number) -> Res<H> {
        if let ComplexView::Real(x) = self.0.complex_view(z)
            && Reals(self.0).sign(x) != Some(Ordering::Less)
        {
            return Ok(self.0.of_real(Reals(self.0).log_real(x)?));
        }
        if self.is_exact(z) || matches!(self.0.complex_view(z), ComplexView::Real(_)) {
            return self.rectangular(Reals(self.0).log_real(self.magnitude(z)?)?, self.angle(z)?);
        }
        self.of_c(self.to_c(z)?.log())
    }

    /// Returns the logarithm of `z` in `base`, computed as `log z / log base`.
    pub fn log_base(self, z: H::Number, base: H::Number) -> Res<H> {
        self.div(self.log(z)?, self.log(base)?)
    }

    /// Returns the sine of `z`. The result for exact 0 is exact 0.
    pub fn sin(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            _ if self.is_exact_zero(z) => Ok(z),
            ComplexView::Real(x) => self.flonum(Reals(self.0).to_f64(x)?.sin()),
            ComplexView::Complex { .. } => self.of_c(self.to_c(z)?.sin()),
        }
    }

    pub fn cos(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            ComplexView::Real(x) => self.flonum(Reals(self.0).to_f64(x)?.cos()),
            ComplexView::Complex { .. } => self.of_c(self.to_c(z)?.cos()),
        }
    }

    /// Returns the tangent of `z`. The result for exact 0 is exact 0.
    pub fn tan(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            _ if self.is_exact_zero(z) => Ok(z),
            ComplexView::Real(x) => self.flonum(Reals(self.0).to_f64(x)?.tan()),
            ComplexView::Complex { .. } => self.of_c(self.to_c(z)?.tan()),
        }
    }

    /// Returns the arcsine of `z`. The result for exact 0 is exact 0. A real outside [-1, 1] gives a complex result.
    pub fn asin(self, z: H::Number) -> Res<H> {
        if self.is_exact_zero(z) {
            return Ok(z);
        }
        self.inverse(z, f64::asin, C::asin)
    }

    /// Returns the arccosine of `z`. A real outside [-1, 1] gives a complex result.
    pub fn acos(self, z: H::Number) -> Res<H> {
        self.inverse(z, f64::acos, C::acos)
    }

    fn inverse(self, z: H::Number, real: fn(f64) -> f64, complex: fn(C) -> C) -> Res<H> {
        if let ComplexView::Real(x) = self.0.complex_view(z) {
            let float = Reals(self.0).to_f64(x)?;
            if float.abs() <= 1.0 || float.is_nan() {
                return self.flonum(real(float));
            }
        }
        self.of_c(complex(self.to_c(z)?))
    }

    /// Returns the arctangent of `z`. The result for exact 0 is exact 0. Exact `±i` gives a [`NumError::DivideByZero`] error.
    pub fn atan(self, z: H::Number) -> Res<H> {
        match self.0.complex_view(z) {
            _ if self.is_exact_zero(z) => Ok(z),
            ComplexView::Real(x) => self.flonum(Reals(self.0).to_f64(x)?.atan()),
            ComplexView::Complex { re, im } => {
                if Reals(self.0).is_exact_zero(re) && let RealView::Exact(b) = self.0.real_view(im) {
                    let one = self.0.of_int(Ints(self.0).from_i64(1)?);
                    if Rationals(self.0).eqv(Rationals(self.0).abs(b)?, one) {
                        return Err(NumError::DivideByZero.into());
                    }
                }
                self.of_c(self.to_c(z)?.atan())
            }
        }
    }
}

impl<H: RealHost> Reals<'_, H> {
    /// Returns the angle of the point `(x, y)`. The result is exact 0 when `y` is exact 0 and `x` is positive. Exact 0 for both
    /// gives a [`NumError::DivideByZero`] error.
    pub fn atan2(self, y: H::Real, x: H::Real) -> RealRes<H> {
        if self.is_exact_zero(y) {
            if self.is_exact_zero(x) {
                return Err(NumError::DivideByZero.into());
            }
            if self.sign(x) == Some(Ordering::Greater) {
                return Ok(y);
            }
        }
        let (fy, fx) = match (self.0.real_view(y), self.0.real_view(x)) {
            (RealView::Exact(a), RealView::Exact(b)) => {
                let (y, x, _) = self.exact_pair(a, b)?;
                (y, x)
            }
            _ => (self.to_f64(y)?, self.to_f64(x)?),
        };
        self.0.flonum(fy.atan2(fx))
    }
}

impl<H: ComplexHost> Complexes<'_, H> {
    /// Returns `z^power`, with the special cases that Racket specifies. An exact integer power of an exact number stays exact.
    /// An exact power of 1/2 is [`sqrt`](Self::sqrt). A real power of a real follows C's `pow`, except that a negative base with
    /// a non-integer power gives a complex result. Every other case is `Complexes(power · log z).exp()`.
    pub fn expt(self, z: H::Number, power: H::Number) -> Res<H> {
        if self.is_exact_zero(power) || self.is_exact_one(z) {
            return self.exact_int(1);
        }
        if self.is_exact_zero(z) {
            return match self.0.complex_view(power) {
                ComplexView::Real(exponent) => match self.0.real_view(exponent) {
                    RealView::Flonum(0.0) => self.flonum(1.0),
                    RealView::Flonum(float) if float.is_nan() => self.flonum(float),
                    _ if Reals(self.0).sign(exponent) == Some(Ordering::Less) => Err(NumError::DivideByZero.into()),
                    _ => Ok(z),
                },
                ComplexView::Complex { re, .. } => match Reals(self.0).sign(re) {
                    Some(Ordering::Greater) => Ok(z),
                    None => self.flonum(f64::NAN),
                    _ => Err(NumError::DivideByZero.into()),
                },
            };
        }
        let ComplexView::Real(exponent) = self.0.complex_view(power) else {
            return self.exp(self.mul(power, self.log(z)?)?);
        };
        if let RealView::Exact(fraction) = self.0.real_view(exponent) {
            match self.0.rational_view(fraction) {
                RationalView::Integer(n) => return self.integer_power(z, n),
                RationalView::Ratio { num, den } if Ints(self.0).to_i64(num) == Some(1) && Ints(self.0).to_i64(den) == Some(2) => {
                    return self.sqrt(z);
                }
                RationalView::Ratio { .. } => {}
            }
        }
        if let ComplexView::Real(b) = self.0.complex_view(z) {
            let (fb, fe) = (Reals(self.0).to_f64(b)?, Reals(self.0).to_f64(exponent)?);
            let whole = matches!(self.0.real_view(exponent), RealView::Flonum(float) if float.is_finite() && float.fract() == 0.0);
            if Reals(self.0).sign(b) != Some(Ordering::Less) || whole {
                return self.flonum(fb.powf(fe));
            }
        }
        self.exp(self.mul(power, self.log(z)?)?)
    }

    /// Returns `z^n` for an exact integer `n`, by repeated squaring.
    fn integer_power(self, z: H::Number, n: H::Int) -> Res<H> {
        if let ComplexView::Real(b) = self.0.complex_view(z) {
            let fraction = match self.0.real_view(b) {
                RealView::Flonum(float) => return self.flonum(float.powf(Ints(self.0).to_f64(n))),
                RealView::Exact(fraction) => fraction,
            };
            return match Ints(self.0).to_i64(n) {
                Some(exponent) => Ok(self.0.of_real(self.0.of_rational(Rationals(self.0).expt(fraction, exponent)?))),
                None if Reals(self.0).eqv(b, Reals(self.0).from_i64(-1)?) => {
                    let sign = if Ints(self.0).is_even(n) {
                        1
                    } else {
                        -1
                    };
                    self.exact_int(sign)
                }
                // The exponent does not fit in an `i64`, so the result for any other base needs more bits than memory can hold.
                None => Err(Ints(self.0).too_big()),
            };
        }
        let Some(exponent) = Ints(self.0).to_i64(n) else {
            if self.is_exact(z) {
                return Err(Ints(self.0).too_big());
            }
            let power = self.0.of_real(self.0.of_rational(self.0.of_int(n)));
            return self.exp(self.mul(power, self.log(z)?)?);
        };
        let (mut result, mut base, mut left) = (self.exact_int(1)?, z, exponent.unsigned_abs());
        while left != 0 {
            if left & 1 == 1 {
                result = self.mul(result, base)?;
            }
            left >>= 1;
            if left != 0 {
                base = self.mul(base, base)?;
            }
        }
        if exponent < 0 {
            self.div(self.exact_int(1)?, result)
        } else {
            Ok(result)
        }
    }
}
