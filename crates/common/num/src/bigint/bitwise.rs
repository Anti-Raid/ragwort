//! Bitwise operations with two's-complement semantics on sign-and-magnitude numbers. The magnitudes are not
//! converted to two's complement first. A negative number `-y` equals `!(y - 1)`, and each loop computes `y - 1` digit by digit, carrying the borrow along.
//! The name of each function gives the signs of `x` and `y`. When the signs differ, the caller passes the positive operand first.
//! Each `_len` function returns the number of digits that `z` needs.

use super::{DigitOps, Digits, RWDigits};

impl RWDigits<'_> {
    pub fn and_pos_pos(mut self, x: Digits<'_>, y: Digits<'_>) {
        let pairs = x.len().min(y.len());
        for i in 0..pairs {
            self.set(i, x.at(i) & y.at(i));
        }
        self.offset(pairs).clear();
    }
}

impl Digits<'_> {
    pub fn and_pos_pos_len(self, y: Digits<'_>) -> usize {
        self.len().min(y.len())
    }
}

impl RWDigits<'_> {
    /// Computes the magnitude of `-x & -y`, using `-x & -y == -(((x - 1) | (y - 1)) + 1)`.
    pub fn and_neg_neg(mut self, x: Digits<'_>, y: Digits<'_>) {
        let (mut xb, mut yb) = (1, 1);
        let n = x.len().max(y.len());
        for i in 0..n {
            let (xd, yd);
            (xd, xb) = x.get(i).sub_borrow(0, xb);
            (yd, yb) = y.get(i).sub_borrow(0, yb);
            let left_digit = if i < x.len() {
                xd
            } else {
                0
            };
            let right_digit = if i < y.len() {
                yd
            } else {
                0
            };
            self.set(i, left_digit | right_digit);
        }
        self.offset(n).clear();
        self.add_digit(1);
    }
}

impl Digits<'_> {
    pub fn and_neg_neg_len(self, y: Digits<'_>) -> usize {
        self.len().max(y.len()) + 1
    }
}

impl RWDigits<'_> {
    /// Computes `x & -y`, using `x & -y == x & !(y - 1)`.
    pub fn and_pos_neg(mut self, x: Digits<'_>, y: Digits<'_>) {
        let mut borrow = 1;
        for i in 0..x.len() {
            let yd;
            (yd, borrow) = y.get(i).sub_borrow(0, borrow);
            let right_digit = if i < y.len() {
                !yd
            } else {
                !0
            };
            self.set(i, x.at(i) & right_digit);
        }
        self.offset(x.len()).clear();
    }
}

impl Digits<'_> {
    pub fn and_pos_neg_len(self, _y: Digits<'_>) -> usize {
        self.len()
    }
}

impl RWDigits<'_> {
    pub fn or_pos_pos(mut self, x: Digits<'_>, y: Digits<'_>) {
        let n = x.len().max(y.len());
        for i in 0..n {
            self.set(i, x.get(i) | y.get(i));
        }
        self.offset(n).clear();
    }
}

impl Digits<'_> {
    pub fn or_pos_pos_len(self, y: Digits<'_>) -> usize {
        self.len().max(y.len())
    }
}

impl RWDigits<'_> {
    /// Computes the magnitude of `-x | -y`, using `-x | -y == -(((x - 1) & (y - 1)) + 1)`.
    pub fn or_neg_neg(mut self, x: Digits<'_>, y: Digits<'_>) {
        let (mut xb, mut yb) = (1, 1);
        let pairs = x.len().min(y.len());
        for i in 0..pairs {
            let (xd, yd);
            (xd, xb) = x.at(i).sub_borrow(0, xb);
            (yd, yb) = y.at(i).sub_borrow(0, yb);
            self.set(i, xd & yd);
        }
        self.offset(pairs).clear();
        self.add_digit(1);
    }
}

impl Digits<'_> {
    pub fn or_neg_neg_len(self, y: Digits<'_>) -> usize {
        self.len().min(y.len()) + 1
    }
}

impl RWDigits<'_> {
    /// Computes the magnitude of `x | -y`, using `x | -y == -(((y - 1) & !x) + 1)`.
    pub fn or_pos_neg(mut self, x: Digits<'_>, y: Digits<'_>) {
        let mut borrow = 1;
        for i in 0..y.len() {
            let yd;
            (yd, borrow) = y.at(i).sub_borrow(0, borrow);
            self.set(i, yd & !x.get(i));
        }
        self.offset(y.len()).clear();
        self.add_digit(1);
    }
}

impl Digits<'_> {
    pub fn or_pos_neg_len(self, y: Digits<'_>) -> usize {
        y.len() + 1
    }
}

impl RWDigits<'_> {
    pub fn xor_pos_pos(mut self, x: Digits<'_>, y: Digits<'_>) {
        let n = x.len().max(y.len());
        for i in 0..n {
            self.set(i, x.get(i) ^ y.get(i));
        }
        self.offset(n).clear();
    }
}

impl Digits<'_> {
    pub fn xor_pos_pos_len(self, y: Digits<'_>) -> usize {
        self.len().max(y.len())
    }
}

impl RWDigits<'_> {
    /// Computes `-x ^ -y`, using `-x ^ -y == (x - 1) ^ (y - 1)`.
    pub fn xor_neg_neg(mut self, x: Digits<'_>, y: Digits<'_>) {
        let (mut xb, mut yb) = (1, 1);
        let n = x.len().max(y.len());
        for i in 0..n {
            let (xd, yd);
            (xd, xb) = x.get(i).sub_borrow(0, xb);
            (yd, yb) = y.get(i).sub_borrow(0, yb);
            let left_digit = if i < x.len() {
                xd
            } else {
                0
            };
            let right_digit = if i < y.len() {
                yd
            } else {
                0
            };
            self.set(i, left_digit ^ right_digit);
        }
        self.offset(n).clear();
    }
}

impl Digits<'_> {
    pub fn xor_neg_neg_len(self, y: Digits<'_>) -> usize {
        self.len().max(y.len())
    }
}

impl RWDigits<'_> {
    /// Computes the magnitude of `x ^ -y`, using `x ^ -y == -((x ^ (y - 1)) + 1)`.
    pub fn xor_pos_neg(mut self, x: Digits<'_>, y: Digits<'_>) {
        let mut borrow = 1;
        let n = x.len().max(y.len());
        for i in 0..n {
            let yd;
            (yd, borrow) = y.get(i).sub_borrow(0, borrow);
            let right_digit = if i < y.len() {
                yd
            } else {
                0
            };
            self.set(i, x.get(i) ^ right_digit);
        }
        self.offset(n).clear();
        self.add_digit(1);
    }
}

impl Digits<'_> {
    pub fn xor_pos_neg_len(self, y: Digits<'_>) -> usize {
        self.len().max(y.len()) + 1
    }
}
