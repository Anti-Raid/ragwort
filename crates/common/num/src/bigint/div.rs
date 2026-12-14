//! Division.

use std::cmp::Ordering;

use super::{DIGIT_BITS, Digit, DigitOps, Digits, RWDigits, TwoDigits};

impl Digits<'_> {
    /// Computes `quotient = x / y` for a single digit `y != 0` and returns `x % y`. `quotient` needs as many digits as `x`.
    /// Pass `None` for `quotient` to compute only the remainder.
    pub fn divide_single(self, mut quotient: Option<RWDigits<'_>>, y: Digit) -> Digit {
        assert!(y != 0, "division by zero");
        let mut rem: Digit = 0;
        for i in (0..self.len()).rev() {
            let num = (rem as TwoDigits) << DIGIT_BITS | self.at(i) as TwoDigits;
            rem = (num % y as TwoDigits) as Digit;
            if let Some(quotient) = &mut quotient {
                quotient.set(i, (num / y as TwoDigits) as Digit);
            }
        }
        if let Some(mut quotient) = quotient {
            quotient.offset(self.len()).clear();
        }
        rem
    }

    /// Returns the number of scratch digits that [`Digits::divide`] needs.
    pub fn divide_scratch(self, y: Digits<'_>) -> usize {
        self.normalize().len() + 1 + y.normalize().len()
    }

    /// Computes `quotient = x / y` and `remainder = x % y` for `y != 0`. Either output can be `None`. `quotient` needs
    /// `x.len() - y.len() + 1` digits, and `remainder` needs `y.len()` digits.
    pub fn divide(self,
        quotient: Option<RWDigits<'_>>,
        remainder: Option<RWDigits<'_>>,
        y: Digits<'_>,
        scratch: RWDigits<'_>,
    ) {
        let (x, y) = (self.normalize(), y.normalize());
        assert!(!y.is_empty(), "division by zero");
        if x.compare(y) == Ordering::Less {
            if let Some(mut quotient) = quotient {
                quotient.clear();
            }
            if let Some(mut remainder) = remainder {
                remainder.copy_from(x);
            }
            return;
        }
        if y.len() == 1 {
            let rem = x.divide_single(quotient, y.at(0));
            if let Some(mut remainder) = remainder {
                remainder.clear();
                remainder.set(0, rem);
            }
            return;
        }
        x.divide_schoolbook(quotient, remainder, y, scratch);
    }

    /// Divides by Knuth's Algorithm D (TAOCP 4.3.1). `x` and `y` must be normalized, with `x >= y` and at least two digits in `y`.
    fn divide_schoolbook(self,
        mut quotient: Option<RWDigits<'_>>,
        remainder: Option<RWDigits<'_>>,
        y: Digits<'_>,
        scratch: RWDigits<'_>,
    ) {
        let (n, excess) = (y.len(), self.len() - y.len());
        let (mut dividend, divisor) = scratch.split(self.len() + 1);
        let mut divisor = divisor.truncate(n);
        // Normalize: shift both operands left so that the top bit of the divisor is set. Then each quotient digit estimate is at most 2 too large.
        let shift = y.msd().leading_zeros() as usize;
        divisor.reborrow().shift_into(y, shift);
        let top_bits = dividend.reborrow().shift_into(self, shift);
        dividend.set(self.len(), top_bits);
        let (top, next) = (divisor.at(n - 1) as TwoDigits, divisor.at(n - 2) as TwoDigits);
        if let Some(quotient) = &mut quotient {
            quotient.offset(excess + 1).clear();
        }
        for j in (0..=excess).rev() {
            let num = (dividend.at(j + n) as TwoDigits) << DIGIT_BITS | dividend.at(j + n - 1) as TwoDigits;
            let (mut qhat, mut rhat) = (num / top, num % top);
            while qhat >> DIGIT_BITS != 0 || qhat * next > (rhat << DIGIT_BITS | dividend.at(j + n - 2) as TwoDigits) {
                qhat -= 1;
                rhat += top;
                if rhat >> DIGIT_BITS != 0 {
                    break;
                }
            }
            // Multiply and subtract: `dividend[j..=j + n] -= qhat * divisor`.
            let (mut carry, mut borrow) = (0 as Digit, 0 as Digit);
            for i in 0..n {
                let product = qhat * divisor.at(i) as TwoDigits + carry as TwoDigits;
                carry = (product >> DIGIT_BITS) as Digit;
                borrow = dividend.put(i + j, dividend.at(i + j).sub_borrow(product as Digit, borrow));
            }
            let negative = dividend.put(j + n, dividend.at(j + n).sub_borrow(carry, borrow));
            if negative != 0 {
                // The estimate was one too large, which is rare. Add the divisor back.
                qhat -= 1;
                let mut add_carry = 0;
                for i in 0..n {
                    add_carry = dividend.put(i + j, dividend.at(i + j).add_carry(divisor.at(i), add_carry));
                }
                dividend.set(j + n, dividend.at(j + n).wrapping_add(add_carry));
            }
            if let Some(quotient) = &mut quotient {
                quotient.set(j, qhat as Digit);
            }
        }
        if let Some(mut remainder) = remainder {
            // The remainder is less than the divisor, so it fits in `n` digits. The right shift undoes the normalization.
            remainder.reborrow().right_shift(dividend.read().slice(0, n), shift);
        }
    }
}

impl RWDigits<'_> {
    /// Computes `z = x << shift` for `shift < DIGIT_BITS`, keeping `x.len()` digits. Returns the bits shifted out of the top digit.
    fn shift_into(mut self, x: Digits<'_>, shift: usize) -> Digit {
        if shift == 0 {
            self.copy_from(x);
            return 0;
        }
        let mut carry = 0;
        for i in 0..x.len() {
            self.set(i, x.at(i) << shift | carry);
            carry = x.at(i) >> (DIGIT_BITS - shift);
        }
        carry
    }
}

impl Digits<'_> {
    /// Returns the cost of [`Digits::divide`], in digit operations.
    pub fn divide_cost(self, y: Digits<'_>) -> u64 {
        let (x, y) = (self.normalize().len() as u64, y.normalize().len() as u64);
        x.saturating_sub(y).saturating_add(1).saturating_mul(y.max(1))
    }
}
