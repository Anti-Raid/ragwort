//! The arity of procedures: the encoded form that code stores ([`Shape`]) and the form that messages describe
//! ([`ExpectedArity`]).

use std::fmt;

use ragwort_common_types::Wire;
use ragwort_common_types::gc::WINDOW;
use ragwort_common_types::wire::{Malformed, Reader, Writer, shape_of};

use crate::Fault;

#[cfg(test)]
#[path = "tests/arity.rs"]
mod tests;

/// The maximum number of arguments a call can pass directly in registers; arguments and the
/// subsequent frame link occupy the remainder of the frame window.
pub const MAX_ARGS: usize = WINDOW - 2;

/// Describes the expected number of arguments for a procedure, intrinsic, request, or host function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpectedArity {
    /// Exactly `n` arguments.
    Exactly(u32),
    /// Between `min` and `max` arguments (inclusive).
    Range { min: u32, max: u32 },
    /// At least `min` arguments.
    AtLeast(u32),
    /// An even number of arguments (e.g. key/value pairs).
    Even,
    /// Union of discrete counts (bit `n` of `counts` for `n < 32`) plus all counts `>= at_least`, used for `case-lambda`.
    OneOf { counts: u32, at_least: Option<u32> },
}

impl ExpectedArity {
    /// Returns whether `count` satisfies this expected arity.
    #[inline]
    pub fn takes(self, count: usize) -> bool {
        match self {
            ExpectedArity::Exactly(n) => count == n as usize,
            ExpectedArity::Range { min, max } => count >= min as usize && count <= max as usize,
            ExpectedArity::AtLeast(min) => count >= min as usize,
            ExpectedArity::Even => count.is_multiple_of(2),
            ExpectedArity::OneOf { counts, at_least } => (count < 32 && counts >> count & 1 == 1) || at_least.is_some_and(|least| count >= least as usize),
        }
    }
}

impl fmt::Display for ExpectedArity {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ExpectedArity::Exactly(n) => write!(formatter, "expected {n}"),
            ExpectedArity::Range { min, max } => write!(formatter, "expected {min} to {max}"),
            ExpectedArity::AtLeast(min) => write!(formatter, "expected at least {min}"),
            ExpectedArity::Even => formatter.write_str("expected an even number"),
            ExpectedArity::OneOf { counts, at_least } => {
                if counts == 0 && at_least.is_none() {
                    return formatter.write_str("takes no number of arguments");
                }
                let mut listed: Vec<String> = (0..32).filter(|count| counts >> count & 1 == 1).map(|count| count.to_string()).collect();
                listed.extend(at_least.map(|least| format!("at least {least}")));
                let last = listed.pop().unwrap_or_default();
                if listed.is_empty() {
                    write!(formatter, "expected {last}")
                } else {
                    write!(formatter, "expected {} or {last}", listed.join(", "))
                }
            }
        }
    }
}

impl Wire for ExpectedArity {
    const SHAPE: u64 = shape_of("ExpectedArity Exactly Range AtLeast Even OneOf");

    fn write(&self, out: &mut Writer) {
        match *self {
            ExpectedArity::Exactly(count) => {
                out.u8(0);
                count.write(out);
            }
            ExpectedArity::Range { min, max } => {
                out.u8(1);
                min.write(out);
                max.write(out);
            }
            ExpectedArity::AtLeast(min) => {
                out.u8(2);
                min.write(out);
            }
            ExpectedArity::Even => out.u8(3),
            ExpectedArity::OneOf { counts, at_least } => {
                out.u8(4);
                counts.write(out);
                at_least.write(out);
            }
        }
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        Ok(match input.u8()? {
            0 => ExpectedArity::Exactly(Wire::read(input)?),
            1 => ExpectedArity::Range { min: Wire::read(input)?, max: Wire::read(input)? },
            2 => ExpectedArity::AtLeast(Wire::read(input)?),
            3 => ExpectedArity::Even,
            4 => ExpectedArity::OneOf { counts: Wire::read(input)?, at_least: Wire::read(input)? },
            _ => return Err(Malformed),
        })
    }
}

/// Describes the parameter arity of a procedure: the number of `required` positional parameters, up to `optional` additional parameters (defaulting to [`Value::UNSUPPLIED`](ragwort_common_types::gc::Value::UNSUPPLIED) when omitted), and a boolean `rest` indicating whether further arguments are gathered into a rest list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub required: u64,
    pub optional: u64,
    pub rest: bool,
}

impl From<Shape> for ExpectedArity {
    #[inline]
    fn from(shape: Shape) -> Self {
        let min = u32::try_from(shape.required).unwrap_or(u32::MAX);
        if shape.rest {
            ExpectedArity::AtLeast(min)
        } else if shape.optional == 0 {
            ExpectedArity::Exactly(min)
        } else {
            let max = u32::try_from(shape.required.saturating_add(shape.optional)).unwrap_or(u32::MAX);
            ExpectedArity::Range { min, max }
        }
    }
}

/// Bit flag (bit 48) marking an encoded arity integer that contains optional parameters, with parameter counts stored in the lower bits.
const OPTIONAL: i64 = 1 << 48;

impl Shape {
    /// Computes the union of accepted argument counts across `shapes`. Counts `< 32` are stored in a bitmask and variadic tails merge into `at_least`. If any non-variadic shape accepts a count `>= 32` outside `at_least`, falls back to `AtLeast` or `Range`.
    pub fn union(shapes: &[Shape]) -> ExpectedArity {
        let run = shapes.iter().filter(|shape| shape.rest).map(|shape| shape.required).min();
        let least = shapes.iter().map(|shape| shape.required).min().unwrap_or(0);
        let most = shapes.iter().map(|shape| shape.required + shape.optional).max().unwrap_or(0);
        let unlisted = shapes.iter().any(|shape| !shape.rest && shape.required + shape.optional >= 32 && run.is_none_or(|from| shape.required.max(32) < from));
        if unlisted {
            let min = u32::try_from(least).unwrap_or(u32::MAX);
            if run.is_some() {
                return ExpectedArity::AtLeast(min);
            }
            return ExpectedArity::Range { min, max: u32::try_from(most).unwrap_or(u32::MAX) };
        }
        let mut counts = 0u32;
        for count in 0..32u64 {
            if run.is_none_or(|from| count < from) && shapes.iter().any(|shape| shape.takes(count)) {
                counts |= 1 << count;
            }
        }
        // Absorb contiguous bitmask counts immediately below `at_least` into the open-ended range.
        let mut at_least = run.map(|from| u32::try_from(from).unwrap_or(u32::MAX));
        while let Some(least) = at_least.filter(|&least| least > 0 && least <= 32 && counts >> (least - 1) & 1 == 1) {
            counts &= !(1 << (least - 1));
            at_least = Some(least - 1);
        }
        ExpectedArity::OneOf { counts, at_least }
    }

    /// Sentinel encoded arity for a zero-clause `case-lambda` that accepts no argument count.
    pub const NONE: i64 = i64::MIN;

    /// Encoded arity of an intrinsic that takes an even number of arguments. Only intrinsic tables use it. [`Shape::of`]
    /// reads it as any number of arguments, so code that does not check for it accepts more counts, never fewer.
    pub const EVEN: i64 = OPTIONAL | 1 << 32 | 1 << 33;

    /// Calculates the count of required parameters and the total number of fixed register parameters
    /// before the rest argument list.
    #[inline]
    pub fn counts(self) -> Result<(u8, u8), Fault> {
        let fixed = u8::try_from(self.required + self.optional)
            .ok()
            .filter(|&count| usize::from(count) + usize::from(self.rest) <= MAX_ARGS)
            .ok_or(Fault::Malformed)?;
        Ok((self.required as u8, fixed))
    }

    /// Encodes this parameter shape as an `i64` arity representation stored in compiled procedures. Without optional parameters, it follows Chez Scheme encoding: `n >= 0` for exactly `n` arguments, and `-(n + 1)` for at least `n` arguments with a rest list. With optional parameters, required and optional counts (16 bits each) and the rest flag are tagged with the high `OPTIONAL` bit, ensuring calls take the general arity-checking path. Returns `None` if counts exceed 16 bits.
    pub fn encode(self) -> Option<i64> {
        let required = i64::try_from(self.required).ok()?;
        Some(match (self.optional, self.rest) {
            (0, false) => required,
            (0, true) => -required - 1,
            (optional, rest) if self.required <= 0xFFFF && optional <= 0xFFFF => OPTIONAL | required | (optional as i64) << 16 | i64::from(rest) << 32,
            _ => return None,
        })
    }

    #[inline]
    pub const fn of(arity: i64) -> Self {
        if arity < 0 {
            return Self { required: (-(arity + 1)) as u64, optional: 0, rest: true };
        }
        if arity & OPTIONAL == 0 {
            return Self { required: arity as u64, optional: 0, rest: false };
        }
        Self { required: (arity & 0xFFFF) as u64, optional: (arity >> 16 & 0xFFFF) as u64, rest: arity >> 32 & 1 == 1 }
    }

    /// Returns the total number of parameter slots bound by this shape, counting the rest list parameter as a single slot if present.
    #[inline]
    pub fn slots(self) -> u64 {
        self.required + self.optional + u64::from(self.rest)
    }

    /// Returns `true` if this parameter shape accepts `count` positional arguments.
    #[inline]
    pub const fn takes(self, count: u64) -> bool {
        count >= self.required && (self.rest || count <= self.required + self.optional)
    }

    /// Encodes an arity accepting `min..=max` arguments. See [`Shape::encode`].
    pub const fn between(min: u16, max: u16) -> i64 {
        OPTIONAL | min as i64 | ((max - min) as i64) << 16
    }

    /// Encodes an arity accepting at least `min` arguments. See [`Shape::encode`].
    pub const fn at_least(min: u16) -> i64 {
        -(min as i64) - 1
    }
}
