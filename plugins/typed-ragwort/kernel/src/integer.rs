//! Integers of any size, for computing in types. The digits come from `ragwort-common-num`, which the runtime uses too.

use std::cmp::Ordering;

use ragwort_common_num::bigint::{Digits, RWDigits};

use crate::refusal::Refusal;
use crate::store::Store;
use crate::term::{Lit, Term, TermId};

/// An integer. Equal integers have equal representations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Integer {
    Small(i64),
    /// An integer that no `i64` holds. The digits have no zeros at the end, which is the high side.
    Big { negative: bool, digits: Vec<u64> },
}

impl Default for Integer {
    fn default() -> Self {
        Self::Small(0)
    }
}

impl Integer {
    /// Returns the integer with this sign and magnitude.
    fn new(negative: bool, mut digits: Vec<u64>) -> Self {
        while digits.last() == Some(&0) {
            digits.pop();
        }
        let magnitude = match digits.as_slice() {
            [] => 0,
            [digit] => i128::from(*digit),
            _ => return Self::Big { negative, digits },
        };
        let value = if negative {
            -magnitude
        } else {
            magnitude
        };
        match i64::try_from(value) {
            Ok(value) => Self::Small(value),
            Err(_) => Self::Big { negative, digits },
        }
    }

    /// Returns the integer that `text` shows in decimal digits. Returns nothing if the text is not the one that [`Integer::show`] gives.
    fn parse(text: &str) -> Option<Self> {
        let digits = text.strip_prefix('-').unwrap_or(text);
        let mut words = vec![0; RWDigits::from_string_len(digits.len(), 10)];
        RWDigits::from_string(RWDigits::new(&mut words), digits.as_bytes(), 10)?;
        let integer = Self::new(digits.len() != text.len(), words);
        if integer.show() == text {
            Some(integer)
        } else {
            None
        }
    }

    fn show(&self) -> String {
        if let Self::Small(value) = self {
            return value.to_string();
        }
        let mut words = self.words();
        let digits = Digits::of_mut(&mut words);
        let mut scratch = vec![0; digits.len()];
        let mut bytes = vec![0; digits.to_string_len(10)];
        let start = digits.to_string(10, RWDigits::new(&mut scratch), &mut bytes);
        let mut text = String::new();
        if self.is_negative() {
            text.push('-');
        }
        for byte in &bytes[start..] {
            text.push(char::from(*byte));
        }
        text
    }

    /// Returns the digits of the magnitude.
    fn words(&self) -> Vec<u64> {
        match self {
            Self::Small(value) => vec![value.unsigned_abs()],
            Self::Big { digits, .. } => digits.clone(),
        }
    }

    fn is_negative(&self) -> bool {
        match self {
            Self::Small(value) => *value < 0,
            Self::Big { negative, .. } => *negative,
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        *self == Self::Small(0)
    }

    /// Returns the number of digits. The time and the memory of an operation depend on it.
    pub(crate) fn size(&self) -> usize {
        match self {
            Self::Small(_) => 1,
            Self::Big { digits, .. } => digits.len(),
        }
    }

    pub(crate) fn plus(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other)
            && let Some(sum) = left.checked_add(*right)
        {
            return Self::Small(sum);
        }
        let (mut left, mut right) = (self.words(), other.words());
        let mut result = vec![0; left.len().max(right.len()) + 1];
        let (left_digits, right_digits) = (Digits::of_mut(&mut left), Digits::of_mut(&mut right));
        if self.is_negative() == other.is_negative() {
            RWDigits::new(&mut result).add(left_digits, right_digits);
            return Self::new(self.is_negative(), result);
        }
        // The larger magnitude decides the sign.
        if left_digits.compare(right_digits) == Ordering::Less {
            RWDigits::new(&mut result).subtract(right_digits, left_digits);
            return Self::new(other.is_negative(), result);
        }
        RWDigits::new(&mut result).subtract(left_digits, right_digits);
        Self::new(self.is_negative(), result)
    }

    pub(crate) fn times(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other)
            && let Some(product) = left.checked_mul(*right)
        {
            return Self::Small(product);
        }
        let (mut left, mut right) = (self.words(), other.words());
        let mut result = vec![0; left.len() + right.len()];
        RWDigits::new(&mut result).multiply(Digits::of_mut(&mut left), Digits::of_mut(&mut right));
        Self::new(self.is_negative() != other.is_negative(), result)
    }

    pub(crate) fn minus(&self, other: &Self) -> Self {
        self.plus(&other.times(&Self::Small(-1)))
    }

    /// Returns whether `self < other`.
    pub(crate) fn less(&self, other: &Self) -> bool {
        self.minus(other).is_negative()
    }
}

impl Store {
    /// Returns the value of an integer literal, or nothing for any other literal.
    pub(crate) fn integer(&mut self, literal: Lit) -> Result<Option<Integer>, Refusal> {
        let text = match literal {
            Lit::Int(value) => return Ok(Some(Integer::Small(value))),
            Lit::Big(text) => text,
            _ => return Ok(None),
        };
        if let Some(integer) = self.integers.get(&text) {
            return Ok(integer.clone());
        }
        // Reading the digits takes quadratic time, so each text is read once.
        let words = self.get_text(text).len() / 16 + 1;
        self.charge(words * words)?;
        let integer = Integer::parse(self.get_text(text));
        self.integers.insert(text, integer.clone());
        Ok(integer)
    }

    /// Returns the literal for an integer: an `Int` if it has at most 63 bits, and otherwise a `BigInt`.
    pub(crate) fn integer_literal(&mut self, integer: &Integer) -> Result<TermId, Refusal> {
        if let Integer::Small(value) = integer
            && let Some(literal) = Lit::int(*value)
        {
            return self.add(Term::Lit(literal));
        }
        // Writing the digits takes quadratic time.
        self.charge(integer.size() * integer.size())?;
        let text = self.text_id(&integer.show())?;
        self.add(Term::Lit(Lit::Big(text)))
    }
}
