//! Number literals in R7RS syntax. The parser accepts integers and ratios in any radix, decimals, the
//! infinities and NaN, and complex numbers of these written as `a+bi`, `+bi`, `a+i` or `m@angle`.
//! A literal can start with any of the prefixes `#x`, `#b`, `#o`, `#d`, `#e` and `#i`.

use std::cmp::Ordering;

use crate::{ComplexHost, Complexes, Ints, Rationals, Reals};

/// The largest power of ten, in absolute value, by which a decimal that is read as exact can be scaled. A decimal beyond this limit is not parsed as a number.
const MAX_EXACT_SCALE: u64 = 100_000;

impl<H: ComplexHost> Complexes<'_, H> {
    /// Parses `token` as a number literal and returns the number, created in the host `nums`. Returns `None` if `token` is not a number literal.
    pub fn parse(self, token: &str) -> Result<Option<H::Number>, H::Error> {
        self.parse_in(token, 10)
    }

    /// Like [`parse`](Self::parse), but reads `token` in `radix` unless a radix prefix in `token` overrides it.
    pub fn parse_in(self, token: &str, radix: u32) -> Result<Option<H::Number>, H::Error> {
        let (mut prefixed, mut exact, mut rest) = (None, None, token);
        while let [b'#', prefix, ..] = rest.as_bytes() {
            match prefix.to_ascii_lowercase() {
                b'x' if prefixed.is_none() => prefixed = Some(16),
                b'b' if prefixed.is_none() => prefixed = Some(2),
                b'o' if prefixed.is_none() => prefixed = Some(8),
                b'd' if prefixed.is_none() => prefixed = Some(10),
                b'e' if exact.is_none() => exact = Some(true),
                b'i' if exact.is_none() => exact = Some(false),
                _ => return Ok(None),
            }
            rest = &rest[2..];
        }
        let Some(z) = self.complex_number(rest, prefixed.unwrap_or(radix), exact)? else { return Ok(None) };
        let z = match exact {
            Some(true) => self.exact(z)?,
            Some(false) => self.inexact(z)?,
            None => z,
        };
        Ok(Some(z))
    }

    fn complex_number(self, text: &str, radix: u32, exact: Option<bool>) -> Result<Option<H::Number>, H::Error> {
        if let Some((magnitude, angle)) = text.split_once('@') {
            let (Some(modulus), Some(a)) = (self.number(magnitude, radix, exact)?, self.number(angle, radix, exact)?) else { return Ok(None) };
            return Ok(Some(self.polar(modulus, a)?));
        }
        let Some(body) = text.strip_suffix(['i', 'I']) else { return Ok(self.number(text, radix, exact)?.map(|x| self.0.of_real(x))) };
        // The imaginary part starts at the last sign that is not the sign of an exponent.
        let bytes = body.as_bytes();
        let split = (1..bytes.len()).rev().find(|&index| matches!(bytes[index], b'+' | b'-') && !(radix == 10 && matches!(bytes[index - 1], b'e' | b'E')));
        let (re, im) = match split {
            Some(index) => (Some(&body[..index]), &body[index..]),
            None => (None, body),
        };
        if !im.starts_with(['+', '-']) {
            return Ok(None);
        }
        let im = match im {
            "+" => Reals(self.0).from_i64(1)?,
            "-" => Reals(self.0).from_i64(-1)?,
            _ => match self.number(im, radix, exact)? {
                Some(im) => im,
                None => return Ok(None),
            },
        };
        let re = match re {
            Some(re) => match self.number(re, radix, exact)? {
                Some(re) => re,
                None => return Ok(None),
            },
            None => Reals(self.0).from_i64(0)?,
        };
        Ok(Some(self.rectangular(re, im)?))
    }

    fn number(self, text: &str, radix: u32, exact: Option<bool>) -> Result<Option<H::Real>, H::Error> {
        let (negative, body) = match text.as_bytes().first() {
            Some(b'+') => (false, &text[1..]),
            Some(b'-') => (true, &text[1..]),
            _ => (false, text),
        };
        let sign = if negative {
            -1.0
        } else {
            1.0
        };
        if body.len() < text.len() && radix == 10 {
            match body.to_ascii_lowercase().as_str() {
                "inf.0" => return Ok(Some(self.0.flonum(sign * f64::INFINITY)?)),
                "nan.0" => return Ok(Some(self.0.flonum(f64::NAN)?)),
                _ => {}
            }
        }
        if let Some((num, den)) = body.split_once('/') {
            let num = Ints(self.0).parse(num.as_bytes(), radix, negative)?;
            let den = Ints(self.0).parse(den.as_bytes(), radix, false)?;
            let (Some(num), Some(den)) = (num, den) else { return Ok(None) };
            if Ints(self.0).sign(den) == Ordering::Equal {
                return Ok(None);
            }
            return Ok(Some(self.0.of_rational(Rationals(self.0).from_parts(num, den)?)));
        }
        if let Some(integer) = Ints(self.0).parse(body.as_bytes(), radix, negative)? {
            return Ok(Some(self.0.of_rational(self.0.of_int(integer))));
        }
        if radix == 10 {
            self.decimal(negative, body, exact)
        } else {
            Ok(None)
        }
    }

    /// Parses a decimal of the form `digits [. digits] [e [sign] digits]`. There must be a digit before or after the point.
    fn decimal(self, negative: bool, body: &str, exact: Option<bool>) -> Result<Option<H::Real>, H::Error> {
        let (mantissa, exponent) = match body.find(['e', 'E']) {
            Some(i) => (&body[..i], Some(&body[i + 1..])),
            None => (body, None),
        };
        let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        if whole.len() + fraction.len() == 0 || !Self::all_digits(whole) || !Self::all_digits(fraction) {
            return Ok(None);
        }
        let exponent = match exponent {
            None => 0,
            Some(text) if !text.is_empty() && Self::all_digits(text.strip_prefix(['+', '-']).unwrap_or(text)) => match text.parse::<i64>() {
                Ok(value) => value,
                Err(_) => return Ok(None),
            },
            Some(_) => return Ok(None),
        };
        if exact == Some(true) {
            let scale = exponent.saturating_sub(fraction.len() as i64);
            if scale.unsigned_abs() > MAX_EXACT_SCALE {
                return Ok(None);
            }
            let significand = Ints(self.0).parse(format!("{whole}{fraction}").as_bytes(), 10, negative)?.expect("checked digits");
            let power = Ints(self.0).parse(format!("1{}", "0".repeat(scale.unsigned_abs() as usize)).as_bytes(), 10, false)?.expect("digits");
            let x = if scale >= 0 {
                self.0.of_int(Ints(self.0).mul(significand, power)?)
            } else {
                Rationals(self.0).from_parts(significand, power)?
            };
            return Ok(Some(self.0.of_rational(x)));
        }
        let Ok(value) = body.parse::<f64>() else { return Ok(None) };
        let signed = if negative {
            -value
        } else {
            value
        };
        Ok(Some(self.0.flonum(signed)?))
    }

    #[inline(always)]
    fn all_digits(text: &str) -> bool {
        text.bytes().all(|byte| byte.is_ascii_digit())
    }
}
