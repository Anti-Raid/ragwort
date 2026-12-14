//! Comparison, addition, subtraction and shifts, digit by digit.

use std::cmp::Ordering;

use super::{DIGIT_BITS, Digit, DigitOps, Digits, RWDigits};

impl Digits<'_> {
    pub fn compare(self, y: Digits<'_>) -> Ordering {
        let (x, y) = (self.normalize(), y.normalize());
        x.len().cmp(&y.len()).then_with(|| x.iter().rev().cmp(y.iter().rev()))
    }
}

impl RWDigits<'_> {
    /// Computes `z = x + y`. `z` needs one more digit than the longer of `x` and `y`.
    pub fn add(mut self, x: Digits<'_>, y: Digits<'_>) {
        let (x, y) = if x.len() >= y.len() {
            (x, y)
        } else {
            (y, x)
        };
        let mut carry = 0;
        for i in 0..x.len() {
            carry = self.put(i, x.at(i).add_carry(y.get(i), carry));
        }
        self.set(x.len(), carry);
        self.offset(x.len() + 1).clear();
    }

    /// Computes `z = x - y` for `x >= y`. `z` needs as many digits as the normalized `x`.
    pub fn subtract(mut self, x: Digits<'_>, y: Digits<'_>) {
        let (x, y) = (x.normalize(), y.normalize());
        let mut borrow = 0;
        for i in 0..x.len() {
            borrow = self.put(i, x.at(i).sub_borrow(y.get(i), borrow));
        }
        debug_assert_eq!(borrow, 0, "subtract needs x >= y");
        self.offset(x.len()).clear();
    }

    /// Computes `z += x` in place and returns the carry out of `z`.
    pub fn add_and_return_carry(mut self, x: Digits<'_>) -> Digit {
        let mut carry = 0;
        for i in 0..self.len() {
            if i >= x.len() && carry == 0 {
                break;
            }
            carry = self.put(i, self.at(i).add_carry(x.get(i), carry));
        }
        carry
    }

    /// Computes `z -= x` in place and returns the borrow out of `z`.
    pub fn subtract_and_return_borrow(mut self, x: Digits<'_>) -> Digit {
        let mut borrow = 0;
        for i in 0..self.len() {
            if i >= x.len() && borrow == 0 {
                break;
            }
            borrow = self.put(i, self.at(i).sub_borrow(x.get(i), borrow));
        }
        borrow
    }

    /// Computes `z += digit` in place and returns the carry.
    pub fn add_digit(self, digit: Digit) -> Digit {
        self.add_and_return_carry(Digits::of_mut(&mut [digit]))
    }

    /// Computes `z = x + 1`. `z` needs one more digit than `x`.
    pub fn add_one(mut self, x: Digits<'_>) {
        let mut carry = 1;
        for i in 0..x.len() {
            carry = self.put(i, x.at(i).add_carry(0, carry));
        }
        self.set(x.len(), carry);
        self.offset(x.len() + 1).clear();
    }

    /// Computes `z = x - 1` for `x >= 1`. `z` needs as many digits as `x`.
    pub fn subtract_one(mut self, x: Digits<'_>) {
        let mut borrow = 1;
        for i in 0..x.len() {
            borrow = self.put(i, x.at(i).sub_borrow(0, borrow));
        }
        debug_assert_eq!(borrow, 0, "subtract_one needs x >= 1");
        self.offset(x.len()).clear();
    }

    /// Computes `z = x + y` for signed operands and returns whether `z` is negative. `z` needs one more digit than the longer
    /// of `x` and `y`.
    pub fn add_signed(mut self, x: Digits<'_>, x_negative: bool, y: Digits<'_>, y_negative: bool) -> bool {
        if x_negative == y_negative {
            self.reborrow().add(x, y);
            return x_negative && !self.read().is_zero();
        }
        match x.compare(y) {
            Ordering::Less => {
                self.reborrow().subtract(y, x);
                y_negative
            }
            _ => {
                self.reborrow().subtract(x, y);
                x_negative && !self.read().is_zero()
            }
        }
    }

    /// Computes `z = x - y` for signed operands, with the conventions of [`RWDigits::add_signed`].
    pub fn subtract_signed(self, x: Digits<'_>, x_negative: bool, y: Digits<'_>, y_negative: bool) -> bool {
        self.add_signed(x, x_negative, y, !y_negative)
    }

    /// Computes `z = x << shift`. `z` needs `x.len() + shift / DIGIT_BITS + 1` digits.
    pub fn left_shift(mut self, x: Digits<'_>, shift: usize) {
        let (digits, bits) = (shift / DIGIT_BITS, shift % DIGIT_BITS);
        self.slice(0, digits).clear();
        if bits == 0 {
            for i in 0..x.len() {
                self.set(digits + i, x.at(i));
            }
            self.offset(digits + x.len()).clear();
            return;
        }
        let mut carry = 0;
        for i in 0..x.len() {
            self.set(digits + i, x.at(i) << bits | carry);
            carry = x.at(i) >> (DIGIT_BITS - bits);
        }
        self.set(digits + x.len(), carry);
        self.offset(digits + x.len() + 1).clear();
    }

    /// Computes `z = x >> shift`, rounding toward zero. `z` needs `x.len() - shift / DIGIT_BITS` digits.
    pub fn right_shift(mut self, x: Digits<'_>, shift: usize) {
        let (digits, bits) = (shift / DIGIT_BITS, shift % DIGIT_BITS);
        let n = x.len().saturating_sub(digits);
        for i in 0..n {
            let lo = x.at(digits + i);
            let digit = if bits == 0 {
                lo
            } else {
                lo >> bits | x.get(digits + i + 1) << (DIGIT_BITS - bits)
            };
            self.set(i, digit);
        }
        self.offset(n).clear();
    }
}

impl Digits<'_> {
    /// Returns whether `x >> shift` drops any one bits. If it does, the right shift of a negative number rounds toward negative infinity, so the caller adds one to the shifted magnitude.
    pub fn shifts_out_ones(self, shift: usize) -> bool {
        let (digits, bits) = (shift / DIGIT_BITS, shift % DIGIT_BITS);
        self.slice(0, digits).iter().any(|digit| digit != 0) || (bits != 0 && self.get(digits) << (DIGIT_BITS - bits) != 0)
    }

    /// Returns the `f64` nearest to the magnitude `x`, with ties to even.
    pub fn to_f64(self) -> f64 {
        let x = self.normalize();
        let bits = x.bit_len();
        if bits <= DIGIT_BITS {
            return x.get(0) as f64;
        }
        // Take the top `DIGIT_BITS` bits of `x`. OR a sticky bit for any lower one bit into the lowest bit, so that
        // the conversion to `f64` rounds ties correctly.
        let shift = bits - DIGIT_BITS;
        let (digit, bit_shift) = (shift / DIGIT_BITS, shift % DIGIT_BITS);
        let mut top = x.at(digit) >> bit_shift;
        if bit_shift != 0 {
            top |= x.at(digit + 1) << (DIGIT_BITS - bit_shift);
        }
        let sticky = x.shifts_out_ones(shift);
        if shift > 1023 {
            return f64::INFINITY;
        }
        (top | sticky as Digit) as f64 * f64::from_bits(((1023 + shift) as u64) << 52)
    }
}
