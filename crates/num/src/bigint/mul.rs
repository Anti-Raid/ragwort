//! Multiplication.

use super::{Digit, DigitOps, Digits, RWDigits};

impl RWDigits<'_> {
    /// Computes `z = x * y` for a single digit `y`. `z` needs one more digit than `x`.
    pub fn multiply_single(mut self, x: Digits<'_>, y: Digit) {
        let mut carry = 0;
        for i in 0..x.len() {
            carry = self.put(i, x.at(i).mul_add_carry(y, 0, carry));
        }
        self.set(x.len(), carry);
        self.offset(x.len() + 1).clear();
    }

    /// Computes `z = z * factor + add` in place and returns the carry.
    pub fn multiply_add_in_place(mut self, factor: Digit, add: Digit) -> Digit {
        let mut carry = add;
        for i in 0..self.len() {
            carry = self.put(i, self.at(i).mul_add_carry(factor, 0, carry));
        }
        carry
    }

    /// Computes `z = x * y` by schoolbook multiplication. `z` needs `x.len() + y.len()` digits and must not overlap `x` or `y`.
    pub fn multiply_schoolbook(mut self, x: Digits<'_>, y: Digits<'_>) {
        let (x, y) = (x.normalize(), y.normalize());
        if x.is_empty() || y.is_empty() {
            return self.clear();
        }
        let mut carry = 0;
        for j in 0..y.len() {
            carry = self.put(j, x.at(0).mul_add_carry(y.at(j), 0, carry));
        }
        self.set(y.len(), carry);
        for i in 1..x.len() {
            let xi = x.at(i);
            let mut carry = 0;
            if xi != 0 {
                for j in 0..y.len() {
                    carry = self.put(i + j, xi.mul_add_carry(y.at(j), self.at(i + j), carry));
                }
            }
            // The rows added so far fit below digit `i + y.len()`. So that digit is still unset, and the carry is its whole value.
            self.set(i + y.len(), carry);
        }
        self.offset(x.len() + y.len()).clear();
    }

    /// Computes `z = x * y`. `z` needs `x.len() + y.len()` digits.
    pub fn multiply(self, x: Digits<'_>, y: Digits<'_>) {
        let (x, y) = (x.normalize(), y.normalize());
        if y.len() == 1 {
            return self.multiply_single(x, y.at(0));
        }
        if x.len() == 1 {
            return self.multiply_single(y, x.at(0));
        }
        self.multiply_schoolbook(x, y);
    }
}

impl Digits<'_> {
    /// Returns the cost of [`RWDigits::multiply`], in digit operations.
    pub fn multiply_cost(self, y: Digits<'_>) -> u64 {
        self.normalize().len() as u64 * y.normalize().len() as u64
    }
}
