//! Complex arithmetic on pairs of `f64`. The square root, the exponential and the inverse
//! functions follow CPython's `cmath`. CPython takes them from Kahan's "Branch Cuts for Complex
//! Elementary Functions". As a result, a signed zero lands on the correct side of each branch cut.

use std::f64::consts::{FRAC_PI_2, LN_2};
use std::ops::Div;

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) struct C {
    pub re: f64,
    pub im: f64,
}

impl C {
    const fn new(re: f64, im: f64) -> C {
        C { re, im }
    }

    #[inline(always)]
    fn power_of_two(exponent: i64) -> f64 {
        f64::from_bits(((exponent + 1023) as u64) << 52)
    }
}

const LARGE: f64 = f64::MAX / 4.0;
/// `ln(LARGE)`. `exp` overflows for arguments a little larger than this.
const LOG_LARGE: f64 = 708.3964185322641;
/// `LARGE.sqrt()`.
const SQRT_LARGE: f64 = 6.703903964971299e153;
/// `f64::MIN_POSITIVE.sqrt()`.
const SQRT_MIN: f64 = 1.4916681462400413e-154;

impl C {
    /// Returns `x * 2^exponent`. The result is rounded only once, unless it is far below the normal range.
    pub(crate) fn ldexp(mut x: f64, exponent: i64) -> f64 {
        let mut exponent = exponent.clamp(-2200, 2200);
        while exponent > 1023 {
            x *= C::power_of_two(1023);
            exponent -= 1023;
        }
        while exponent < -1022 {
            x *= C::power_of_two(-1022);
            exponent += 1022;
        }
        x * C::power_of_two(exponent)
    }
}

impl Div for C {
    type Output = C;

    /// Returns `a / b` by Smith's method, as CPython computes it.
    fn div(self, b: C) -> C {
        let (abs_re, abs_im) = (b.re.abs(), b.im.abs());
        if abs_re >= abs_im {
            let ratio = b.im / b.re;
            let denom = b.re + b.im * ratio;
            C::new((self.re + self.im * ratio) / denom, (self.im - self.re * ratio) / denom)
        } else if abs_im >= abs_re {
            let ratio = b.re / b.im;
            let denom = b.re * ratio + b.im;
            C::new((self.re * ratio + self.im) / denom, (self.im * ratio - self.re) / denom)
        } else {
            C::new(f64::NAN, f64::NAN)
        }
    }
}

impl C {
    /// Returns the principal square root of `z`, with the special values of C99 Annex G.
    pub(crate) fn sqrt(self) -> C {
        if self.im.is_infinite() {
            return C::new(f64::INFINITY, self.im);
        }
        if self.re.is_nan() || self.im.is_nan() {
            return if self.re == f64::INFINITY {
                C::new(self.re, f64::NAN)
            } else if self.re == f64::NEG_INFINITY {
                C::new(f64::NAN, f64::INFINITY)
            } else {
                C::new(f64::NAN, f64::NAN)
            };
        }
        if self.re.is_infinite() {
            return if self.re > 0.0 {
                C::new(self.re, 0.0f64.copysign(self.im))
            } else {
                C::new(0.0, f64::INFINITY.copysign(self.im))
            };
        }
        if self.re == 0.0 && self.im == 0.0 {
            return C::new(0.0, self.im);
        }
        let (ax, ay) = (self.re.abs(), self.im.abs());
        // `root` is `((ax + hypot(ax, ay)) / 2).sqrt()` and `quotient` is `ay / (2 * root)`. For `self.re >= 0` the result is `root + quotient·i`.
        // For `self.re < 0` the two swap places. In both cases the imaginary part takes the sign of `self.im`.
        // Each branch scales the parts first, so that `ax + hypot(ax, ay)` neither overflows nor becomes subnormal.
        // With `t = ax + hypot(ax, ay)`, dividing the parts by 8 gives `2 * (t / 8).sqrt() = (t / 2).sqrt()`.
        // Multiplying the parts by 2^53 gives `(2^53 * t).sqrt() * 2^-27 = (t / 2).sqrt()`.
        let root = if ax < f64::MIN_POSITIVE && ay < f64::MIN_POSITIVE {
            // `hypot(ax, ay)` can be subnormal here, so scale both parts up by 2^53 first.
            let ax = C::ldexp(ax, 53);
            C::ldexp((ax + ax.hypot(C::ldexp(ay, 53))).sqrt(), -27)
        } else {
            let ax = ax / 8.0;
            2.0 * (ax + ax.hypot(ay / 8.0)).sqrt()
        };
        let quotient = ay / (2.0 * root);
        if self.re >= 0.0 {
            C::new(root, quotient.copysign(self.im))
        } else {
            C::new(quotient, root.copysign(self.im))
        }
    }

    /// Returns `factor · e^x`. The result overflows only when the product itself overflows. A zero `factor` is returned unchanged, even when `e^x` overflows.
    fn times_exp(factor: f64, x: f64) -> f64 {
        if factor == 0.0 {
            factor
        } else if x <= LOG_LARGE {
            factor * x.exp()
        } else {
            let half = (x / 2.0).exp();
            factor * half * half
        }
    }

    pub(crate) fn exp(self) -> C {
        if self.im == 0.0 {
            return C::new(self.re.exp(), self.im);
        }
        if self.re.is_infinite() && !self.im.is_finite() {
            return if self.re > 0.0 {
                C::new(self.re, f64::NAN)
            } else {
                C::new(0.0, 0.0)
            };
        }
        let (sin, cos) = self.im.sin_cos();
        C::new(C::times_exp(cos, self.re), C::times_exp(sin, self.re))
    }

    /// Returns the principal natural logarithm of `z`. The real part is `ln |z|`. It scales the parts when their `hypot` would overflow
    /// or be subnormal. Near the unit circle it uses `ln_1p`, because `ln` of the magnitude would lose precision there.
    pub(crate) fn log(self) -> C {
        let (ax, ay) = (self.re.abs(), self.im.abs());
        let re = if ax > LARGE || ay > LARGE {
            // `hypot(ax, ay)` could overflow. Halve the parts first, then add `ln 2` to the logarithm.
            (ax / 2.0).hypot(ay / 2.0).ln() + LN_2
        } else if ax < f64::MIN_POSITIVE && ay < f64::MIN_POSITIVE {
            if ax == 0.0 && ay == 0.0 {
                f64::NEG_INFINITY
            } else {
                // `hypot(ax, ay)` can be subnormal. Scale the parts up by 2^53 first, then subtract `ln(2^53)` from the logarithm.
                C::ldexp(ax, 53).hypot(C::ldexp(ay, 53)).ln() - 53.0 * LN_2
            }
        } else {
            let magnitude = ax.hypot(ay);
            if (0.71..=1.73).contains(&magnitude) {
                // The magnitude is close to 1, where `ln` loses precision. Use `ln |self| = ln_1p(|self|² - 1) / 2` instead.
                // `|self|² - 1` is computed as `(big - 1)(big + 1) + small²`, which avoids the cancellation in `big² + small² - 1`.
                let (big, small) = (ax.max(ay), ax.min(ay));
                ((big - 1.0) * (big + 1.0) + small * small).ln_1p() / 2.0
            } else {
                magnitude.ln()
            }
        };
        C::new(re, self.im.atan2(self.re))
    }

    /// Returns `z.sin()`, computed as `-i·iz.sinh()`.
    pub(crate) fn sin(self) -> C {
        let rotated = C::new(-self.im, self.re).sinh();
        C::new(rotated.im, -rotated.re)
    }

    /// Returns `z.cos()`, computed as `iz.cosh()`.
    pub(crate) fn cos(self) -> C {
        C::new(-self.im, self.re).cosh()
    }

    /// Returns `z.tan()`, computed as `-i·iz.tanh()`.
    pub(crate) fn tan(self) -> C {
        let rotated = C::new(-self.im, self.re).tanh();
        C::new(rotated.im, -rotated.re)
    }

    /// Returns `factor · x.sinh()` if `odd`, or `factor · x.cosh()` otherwise. This is for `|x|` so large that `sinh` and `cosh` alone would overflow. Both are then `±e^|x| / 2`.
    fn times_half_exp(factor: f64, x: f64, odd: bool) -> f64 {
        let result = C::times_exp(factor / 2.0, x.abs());
        if odd && x < 0.0 {
            -result
        } else {
            result
        }
    }

    fn sinh(self) -> C {
        let (x, y) = (self.re, self.im);
        if !x.is_finite() || !y.is_finite() {
            return if x.is_infinite() && y.is_finite() {
                if y == 0.0 {
                    self
                } else {
                    C::new(x * y.cos(), f64::INFINITY * y.sin())
                }
            } else if x.is_infinite() || x == 0.0 || x.is_nan() && y == 0.0 {
                let imaginary = if x.is_nan() {
                    y
                } else {
                    f64::NAN
                };
                C::new(x, imaginary)
            } else {
                C::new(f64::NAN, f64::NAN)
            };
        }
        let (sin, cos) = y.sin_cos();
        if x.abs() <= LOG_LARGE {
            C::new(cos * x.sinh(), sin * x.cosh())
        } else {
            C::new(C::times_half_exp(cos, x, true), C::times_half_exp(sin, x, false))
        }
    }

    fn cosh(self) -> C {
        let (x, y) = (self.re, self.im);
        if !x.is_finite() || !y.is_finite() {
            return if x.is_infinite() && y.is_finite() {
                if y == 0.0 {
                    C::new(f64::INFINITY, y * x.signum())
                } else {
                    C::new(f64::INFINITY * y.cos(), x * y.sin())
                }
            } else if x.is_infinite() {
                C::new(f64::INFINITY, f64::NAN)
            } else if x == 0.0 || x.is_nan() && y == 0.0 {
                let imaginary = if x.is_nan() {
                    0.0
                } else {
                    x
                };
                C::new(f64::NAN, imaginary)
            } else {
                C::new(f64::NAN, f64::NAN)
            };
        }
        let (sin, cos) = y.sin_cos();
        if x.abs() <= LOG_LARGE {
            C::new(cos * x.cosh(), sin * x.sinh())
        } else {
            C::new(C::times_half_exp(cos, x, false), C::times_half_exp(sin, x, true))
        }
    }

    /// Returns `z.tanh()` by Kahan's formula. The formula stays accurate near the poles, where `sinh / cosh` would lose precision.
    fn tanh(self) -> C {
        let (x, y) = (self.re, self.im);
        if !x.is_finite() || !y.is_finite() {
            return if x.is_infinite() {
                let angle = if y.is_finite() {
                    y.sin() * y.cos()
                } else {
                    y
                };
                C::new(1.0f64.copysign(x), 0.0f64.copysign(angle))
            } else if x == 0.0 || x.is_nan() && y == 0.0 {
                let imaginary = if x.is_nan() {
                    y
                } else {
                    f64::NAN
                };
                C::new(x, imaginary)
            } else {
                C::new(f64::NAN, f64::NAN)
            };
        }
        if x.abs() > LOG_LARGE {
            return C::new(1.0f64.copysign(x), 4.0 * y.sin() * y.cos() * (-2.0 * x.abs()).exp());
        }
        let (tx, ty, cx) = (x.tanh(), y.tan(), 1.0 / x.cosh());
        let txty = tx * ty;
        let denom = 1.0 + txty * txty;
        C::new(tx * (1.0 + ty * ty) / denom, ty / denom * cx * cx)
    }

    pub(crate) fn asin(self) -> C {
        let rotated = C::new(-self.im, self.re).asinh();
        C::new(rotated.im, -rotated.re)
    }

    pub(crate) fn acos(self) -> C {
        if self.re.is_nan() || self.im.is_nan() {
            return if self.re.is_infinite() {
                C::new(f64::NAN, f64::INFINITY)
            } else if self.im.is_infinite() {
                C::new(f64::NAN, -self.im)
            } else if self.re == 0.0 {
                C::new(FRAC_PI_2, f64::NAN)
            } else {
                C::new(f64::NAN, f64::NAN)
            };
        }
        if self.re.abs() > LARGE || self.im.abs() > LARGE {
            let re = self.im.abs().atan2(self.re);
            let log_magnitude = (self.re / 2.0).hypot(self.im / 2.0).ln() + LN_2 * 2.0;
            let im = if self.re < 0.0 {
                -log_magnitude.copysign(self.im)
            } else {
                log_magnitude.copysign(-self.im)
            };
            return C::new(re, im);
        }
        let s1 = C::new(1.0 - self.re, -self.im).sqrt();
        let s2 = C::new(1.0 + self.re, self.im).sqrt();
        C::new(2.0 * s1.re.atan2(s2.re), (s2.re * s1.im - s2.im * s1.re).asinh())
    }

    pub(crate) fn atan(self) -> C {
        let rotated = C::new(-self.im, self.re).atanh();
        C::new(rotated.im, -rotated.re)
    }

    fn asinh(self) -> C {
        if self.re.is_nan() || self.im.is_nan() {
            return if self.re.is_infinite() {
                C::new(self.re, f64::NAN)
            } else if self.im.is_infinite() {
                C::new(f64::INFINITY, f64::NAN)
            } else if self.re.is_nan() && self.im == 0.0 {
                self
            } else {
                C::new(f64::NAN, f64::NAN)
            };
        }
        if self.re.abs() > LARGE || self.im.abs() > LARGE {
            let log_magnitude = (self.re / 2.0).hypot(self.im / 2.0).ln() + LN_2 * 2.0;
            let re = if self.im >= 0.0 {
                log_magnitude.copysign(self.re)
            } else {
                -log_magnitude.copysign(-self.re)
            };
            return C::new(re, self.im.atan2(self.re.abs()));
        }
        let s1 = C::new(1.0 + self.im, -self.re).sqrt();
        let s2 = C::new(1.0 - self.im, self.re).sqrt();
        C::new((s1.re * s2.im - s2.re * s1.im).asinh(), self.im.atan2(s1.re * s2.re - s1.im * s2.im))
    }

    fn atanh(self) -> C {
        if self.re.is_nan() || self.im.is_nan() {
            return if self.re.is_infinite() {
                C::new(0.0f64.copysign(self.re), f64::NAN)
            } else if self.im.is_infinite() {
                C::new(0.0, FRAC_PI_2.copysign(self.im))
            } else if self.re == 0.0 {
                C::new(self.re, f64::NAN)
            } else {
                C::new(f64::NAN, f64::NAN)
            };
        }
        if self.re < 0.0 {
            let negated = C::new(-self.re, -self.im).atanh();
            return C::new(-negated.re, -negated.im);
        }
        let ay = self.im.abs();
        if self.re > SQRT_LARGE || ay > SQRT_LARGE {
            let half_magnitude = (self.re / 2.0).hypot(self.im / 2.0);
            let re = if half_magnitude.is_infinite() {
                0.0f64.copysign(self.re)
            } else {
                self.re / 4.0 / half_magnitude / half_magnitude
            };
            return C::new(re, -FRAC_PI_2.copysign(-self.im));
        }
        if self.re == 1.0 && ay < SQRT_MIN {
            if ay == 0.0 {
                return C::new(f64::INFINITY, self.im);
            }
            return C::new(-(ay.sqrt() / ay.hypot(2.0).sqrt()).ln(), (2.0f64.atan2(-ay) / 2.0).copysign(self.im));
        }
        let re = (4.0 * self.re / ((1.0 - self.re) * (1.0 - self.re) + ay * ay)).ln_1p() / 4.0;
        let im = -(-2.0 * self.im).atan2((1.0 - self.re) * (1.0 + self.re) - ay * ay) / 2.0;
        C::new(re, im)
    }
}
