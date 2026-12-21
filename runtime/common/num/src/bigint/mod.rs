//! Big-integer algorithms on digit views, modelled on V8's `src/bigint`. A number is a magnitude, stored as a
//! little-endian sequence of digits. A function writes its result into an [`RWDigits`] that the caller
//! sizes, and fills the unused digits with zeros. The functions never allocate. The caller passes in any scratch space.

mod bitwise;
mod div;
mod mul;
mod string;
mod vector;

#[cfg(test)]
#[path = "../tests/bigint.rs"]
mod tests;

use std::cell::Cell;

pub type Digit = u64;
/// A double-width digit. It holds the product of two digits plus two more digits without overflow.
pub type TwoDigits = u128;
pub const DIGIT_BITS: usize = Digit::BITS as usize;

/// Arithmetic on single digits that returns a carry or a high digit.
pub trait DigitOps: Copy {
    /// Returns the low digit of `self + b + carry`, and the new carry.
    fn add_carry(self, b: Digit, carry: Digit) -> (Digit, Digit);

    /// Returns the low digit of `self - b - borrow`, and the new borrow.
    fn sub_borrow(self, b: Digit, borrow: Digit) -> (Digit, Digit);

    /// Returns `self * b + add + carry` as a low digit and a high digit.
    fn mul_add_carry(self, b: Digit, add: Digit, carry: Digit) -> (Digit, Digit);
}

impl DigitOps for Digit {
    #[inline]
    fn add_carry(self, b: Digit, carry: Digit) -> (Digit, Digit) {
        let sum = self as TwoDigits + b as TwoDigits + carry as TwoDigits;
        (sum as Digit, (sum >> DIGIT_BITS) as Digit)
    }

    #[inline]
    fn sub_borrow(self, b: Digit, borrow: Digit) -> (Digit, Digit) {
        let diff = (self as TwoDigits).wrapping_sub(b as TwoDigits).wrapping_sub(borrow as TwoDigits);
        (diff as Digit, (diff >> (2 * DIGIT_BITS - 1)) as Digit)
    }

    #[inline]
    fn mul_add_carry(self, b: Digit, add: Digit, carry: Digit) -> (Digit, Digit) {
        let total = self as TwoDigits * b as TwoDigits + add as TwoDigits + carry as TwoDigits;
        (total as Digit, (total >> DIGIT_BITS) as Digit)
    }
}

/// A read-only view of digits. The digits are in cells, so that a host can lend the words in which it stores them.
#[derive(Clone, Copy, Debug)]
pub struct Digits<'a> {
    digits: &'a [Cell<Digit>],
}

impl<'a> Digits<'a> {
    #[inline]
    pub fn new(digits: &'a [Cell<Digit>]) -> Self {
        Self { digits }
    }

    /// Returns a view of `digits`. The view borrows `digits` mutably, so nothing else can change them while it lives.
    #[inline]
    pub fn of_mut(digits: &'a mut [Digit]) -> Self {
        Self { digits: Cell::from_mut(digits).as_slice_of_cells() }
    }

    #[inline]
    pub fn len(self) -> usize {
        self.digits.len()
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.digits.is_empty()
    }

    /// Returns the view without its high-order zero digits.
    #[inline]
    pub fn normalize(self) -> Self {
        let len = self.digits.iter().rposition(|digit| digit.get() != 0).map_or(0, |i| i + 1);
        Self { digits: &self.digits[..len] }
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.digits.iter().all(|digit| digit.get() == 0)
    }

    /// Returns the most significant digit, or 0 if there are no digits.
    #[inline]
    pub fn msd(self) -> Digit {
        self.digits.last().map_or(0, Cell::get)
    }

    /// Returns digit `i`, or 0 if `i` is past the end.
    #[inline]
    pub fn get(self, i: usize) -> Digit {
        self.digits.get(i).map_or(0, Cell::get)
    }

    /// Returns digit `i`. Panics if `i` is past the end.
    #[inline]
    pub fn at(self, i: usize) -> Digit {
        self.digits[i].get()
    }

    /// Returns up to `len` digits starting at `offset`. The range is clamped to the digits that exist.
    #[inline]
    pub fn slice(self, offset: usize, len: usize) -> Self {
        let start = offset.min(self.len());
        Self { digits: &self.digits[start..(start + len).min(self.len())] }
    }

    #[inline]
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Digit> + 'a {
        self.digits.iter().map(Cell::get)
    }

    #[inline]
    pub fn bit_len(self) -> usize {
        let x = self.normalize();
        (x.len() * DIGIT_BITS).saturating_sub(x.msd().leading_zeros() as usize)
    }
}

/// A writable view of digits. The digits are in cells, so that a host can lend the words in which it stores them. Like a
/// `&mut`, it is the only view of its digits while it lives.
#[derive(Debug)]
pub struct RWDigits<'a> {
    digits: &'a [Cell<Digit>],
}

impl<'a> RWDigits<'a> {
    #[inline]
    pub fn new(digits: &'a mut [Digit]) -> Self {
        Self { digits: Cell::from_mut(digits).as_slice_of_cells() }
    }

    /// Returns a writable view of digits that a host keeps in cells. Nothing else may read or write the digits while the view lives.
    #[inline]
    pub fn of_cells(digits: &'a [Cell<Digit>]) -> Self {
        Self { digits }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.digits.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.digits.is_empty()
    }

    /// Returns digit `i`. Panics if `i` is past the end.
    #[inline]
    pub fn at(&self, i: usize) -> Digit {
        self.digits[i].get()
    }

    #[inline]
    pub fn set(&mut self, i: usize, digit: Digit) {
        self.digits[i].set(digit);
    }

    /// Sets digit `i` to the first element of the pair and returns the second. The pair is the result of a digit operation,
    /// so the second element is its carry or borrow.
    #[inline]
    pub fn put(&mut self, i: usize, (digit, carry): (Digit, Digit)) -> Digit {
        self.digits[i].set(digit);
        carry
    }

    #[inline]
    pub fn read(&self) -> Digits<'_> {
        Digits::new(self.digits)
    }

    #[inline]
    pub fn reborrow(&mut self) -> RWDigits<'_> {
        RWDigits { digits: self.digits }
    }

    /// Returns up to `len` digits starting at `offset`. The range is clamped to the digits that exist.
    #[inline]
    pub fn slice(&mut self, offset: usize, len: usize) -> RWDigits<'_> {
        let start = offset.min(self.len());
        let end = (start + len).min(self.len());
        RWDigits { digits: &self.digits[start..end] }
    }

    #[inline]
    pub fn offset(&mut self, offset: usize) -> RWDigits<'_> {
        let start = offset.min(self.len());
        RWDigits { digits: &self.digits[start..] }
    }

    /// Returns the first `len` digits. The result keeps the lifetime of the original borrow.
    #[inline]
    pub fn truncate(self, len: usize) -> RWDigits<'a> {
        let len = len.min(self.digits.len());
        RWDigits { digits: &self.digits[..len] }
    }

    /// Splits the view into the first `mid` digits and the rest.
    #[inline]
    pub fn split(self, mid: usize) -> (RWDigits<'a>, RWDigits<'a>) {
        let (first, rest) = self.digits.split_at(mid.min(self.digits.len()));
        (RWDigits { digits: first }, RWDigits { digits: rest })
    }

    #[inline]
    pub fn clear(&mut self) {
        self.digits.iter().for_each(|digit| digit.set(0));
    }

    #[inline]
    pub fn copy_from(&mut self, x: Digits<'_>) {
        let n = x.len().min(self.len());
        self.digits[..n].iter().zip(x.iter()).for_each(|(digit, x)| digit.set(x));
        self.digits[n..].iter().for_each(|digit| digit.set(0));
    }
}
