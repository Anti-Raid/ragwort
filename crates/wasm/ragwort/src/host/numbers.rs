//! Moving integers, reals and booleans between Rust and the stack of a runtime.

use ragwort_wasm_engine::layout::{
    FIXNUM_MASK, FLONUM_MASK, FLONUM_ROTATE, FLONUM_SPECIAL, FLONUM_SPECIAL_BASE, FLONUM_SPECIAL_STEP, VALUE_FALSE, VALUE_TRUE,
    VALUE_VOID,
};

use crate::host::base::{Export, Kind, Slot, Word, objects};
use crate::host::{Fault, Host, PrintMode};

#[cfg(test)]
#[path = "tests/numbers.rs"]
mod tests;

/// Offset from `FLONUM_SPECIAL_BASE` of the last special double's word.
const FLONUM_LAST_SPECIAL: u64 = FLONUM_SPECIAL_STEP * (FLONUM_SPECIAL.len() as u64 - 1);

impl Word {
    /// Returns `number` if a value word can hold it, which leaves out about half of the `i64`s, all far from 0. Such an integer is no
    /// object, so it needs no root.
    pub const fn from_i64(number: i64) -> Option<Self> {
        let shift = FIXNUM_MASK.trailing_ones();
        let bits = number << shift;
        if bits >> shift != number {
            return None;
        }
        Some(Self::from_bits(bits as u64))
    }

    /// Returns `real` if a value word can hold it, as it can for most reals in use. See
    /// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.14.
    pub fn from_f64(real: f64) -> Option<Self> {
        let bits = real.to_bits();
        // The rotation drops the exponent's top two bits, so they must follow from the bit below them: `10` above a 0, `01` above a 1.
        let below = bits >> (63 - FLONUM_ROTATE) & 1;
        let elided = bits >> (64 - FLONUM_ROTATE) & 0b11;
        if elided == 2 - below {
            let word = bits.rotate_left(FLONUM_ROTATE) | FLONUM_MASK;
            // The words of the special doubles are taken, so the doubles that would rotate to them need an object.
            if word.wrapping_sub(FLONUM_SPECIAL_BASE) > FLONUM_LAST_SPECIAL {
                return Some(Self::from_bits(word));
            }
            return None;
        }
        for (position, special) in (0..).zip(FLONUM_SPECIAL) {
            if special == bits {
                return Some(Self::from_bits(FLONUM_SPECIAL_BASE + FLONUM_SPECIAL_STEP * position));
            }
        }
        None
    }

    /// Returns the real that this word holds, or `None` if it holds something else.
    pub fn as_f64(self) -> Option<f64> {
        let bits = self.bits();
        if bits & FLONUM_MASK != FLONUM_MASK {
            return None;
        }
        let offset = bits.wrapping_sub(FLONUM_SPECIAL_BASE);
        if offset <= FLONUM_LAST_SPECIAL {
            return Some(f64::from_bits(FLONUM_SPECIAL[(offset / FLONUM_SPECIAL_STEP) as usize]));
        }
        let below = bits >> 63;
        Some(f64::from_bits((bits & !FLONUM_MASK | (2 - below)).rotate_right(FLONUM_ROTATE)))
    }
}

impl Host<'_> {
    /// Pushes the integer `number`, and returns its slot. Calls the runtime only for a number that no value word holds, and may collect
    /// then.
    pub fn push_integer(&mut self, number: i64) -> Result<Slot, Fault> {
        let word = match Word::from_i64(number) {
            Some(word) => word,
            None => self.base.call_value(Export::NumFromI64, &[number as u64])?.word(),
        };
        self.base.push_args(&[word])
    }

    /// Pushes the inexact real `real`, and returns its slot. Calls the runtime only for a real that no value word holds, and may collect
    /// then.
    pub fn push_real(&mut self, real: f64) -> Result<Slot, Fault> {
        let word = match Word::from_f64(real) {
            Some(word) => word,
            None => self.base.call_value(Export::Flonum, &[real.to_bits()])?.word(),
        };
        self.base.push_args(&[word])
    }

    pub fn push_boolean(&mut self, truth: bool) -> Result<Slot, Fault> {
        let bits = if truth {
            VALUE_TRUE
        } else {
            VALUE_FALSE
        };
        self.base.push_args(&[Word::from_bits(bits)])
    }

    /// Pushes the value that a procedure returns if it has nothing to return.
    pub fn push_void(&mut self) -> Result<Slot, Fault> {
        self.base.push_args(&[Word::from_bits(VALUE_VOID)])
    }

    /// Returns the exact integer at `slot`. May collect if no value word holds the number.
    ///
    /// Fails with [`Fault::OutOfRange`] if it does not fit an `i64`, and with [`Fault::WrongType`] for any other value, also `1.0`.
    pub fn read_integer(&mut self, slot: Slot) -> Result<i64, Fault> {
        let value = self.base.slot(slot)?;
        if let Some(number) = value.word().as_fixnum() {
            return Ok(number);
        }
        if value.kind() != Kind::Number || value.word().as_f64().is_some() || value.view_cells::<objects::BoxedFlonum>()?.is_some() {
            return Err(Fault::WrongType);
        }
        self.digits(slot)?.parse().map_err(|_| Fault::OutOfRange)
    }

    /// Returns the digits of the large integer at `slot`, which holds a number that is no flonum. They are outside the arena, where only
    /// the runtime reads them. Fails with [`Fault::WrongType`] for a fraction or a complex number.
    fn digits(&mut self, slot: Slot) -> Result<String, Fault> {
        let text = self.print(slot, PrintMode::Write)?;
        if !text.trim_start_matches('-').bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(Fault::WrongType);
        }
        Ok(text)
    }

    /// Returns the inexact real or the integer at `slot` as the nearest `f64`. May collect if no value word holds the integer.
    ///
    /// Fails with [`Fault::WrongType`] for any other value, also a fraction such as `1/3`: a program converts it with `inexact`.
    pub fn read_real(&mut self, slot: Slot) -> Result<f64, Fault> {
        let value = self.base.slot(slot)?;
        let word = value.word();
        if let Some(real) = word.as_f64() {
            return Ok(real);
        }
        if let Some(number) = word.as_fixnum() {
            return Ok(number as f64);
        }
        if let Some(boxed) = value.view_cells::<objects::BoxedFlonum>()? {
            return Ok(boxed.value());
        }
        if value.kind() != Kind::Number {
            return Err(Fault::WrongType);
        }
        self.digits(slot)?.parse().map_err(|_| Fault::Malformed)
    }

    /// Returns whether the value at `slot` is `#t` or `#f`. Fails with [`Fault::WrongType`] if it is neither.
    pub fn read_boolean(&self, slot: Slot) -> Result<bool, Fault> {
        match self.base.slot(slot)?.word().bits() {
            VALUE_TRUE => Ok(true),
            VALUE_FALSE => Ok(false),
            _ => Err(Fault::WrongType),
        }
    }
}
