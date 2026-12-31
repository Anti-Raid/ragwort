//! Values that a value word holds by itself.

use ragwort_wasm_engine::layout::{FIXNUM_MASK, VALUE_FALSE, VALUE_NIL, VALUE_NONE, VALUE_NULL, VALUE_TRUE, VALUE_VOID};

use crate::host::base::Word;

/// A value that is no object, so nothing has to keep it alive. [`Reply::Immediate`](crate::host::Reply::Immediate) returns one without
/// the stack.
///
/// Small numbers are immediates too:
///
/// ```
/// use ragwort::host::Immediate;
///
/// let answer = Immediate::from(true);
/// let count = Immediate::from(3);
/// // Not every `i64` and `f64` fits.
/// assert_eq!(Immediate::integer(3), Some(count));
/// assert_eq!(Immediate::integer(i64::MAX), None);
/// # let _ = answer;
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Immediate(Word);

impl Immediate {
    /// The value that a procedure returns if it has nothing to return.
    pub const VOID: Self = Self(Word::from_bits(VALUE_VOID));
    /// `()`, the empty list.
    pub const EMPTY_LIST: Self = Self(Word::from_bits(VALUE_NULL));
    /// `#nil`.
    pub const NIL: Self = Self(Word::from_bits(VALUE_NIL));
    /// `#none`.
    pub const NONE: Self = Self(Word::from_bits(VALUE_NONE));

    /// Returns the integer `number`, or `None` if it takes an object: use [`Host::push_integer`](crate::host::Host::push_integer) then.
    pub const fn integer(number: i64) -> Option<Self> {
        match Word::from_i64(number) {
            Some(word) => Some(Self(word)),
            None => None,
        }
    }

    /// Returns the inexact real `real`, or `None` if it takes an object: use [`Host::push_real`](crate::host::Host::push_real) then.
    pub fn real(real: f64) -> Option<Self> {
        Word::from_f64(real).map(Self)
    }

    pub const fn word(self) -> Word {
        self.0
    }
}

impl From<bool> for Immediate {
    fn from(truth: bool) -> Self {
        if truth {
            Self(Word::from_bits(VALUE_TRUE))
        } else {
            Self(Word::from_bits(VALUE_FALSE))
        }
    }
}

impl From<u32> for Immediate {
    fn from(number: u32) -> Self {
        Self(Word::from_u32(number))
    }
}

impl From<i32> for Immediate {
    fn from(number: i32) -> Self {
        Self(Word::from_bits((i64::from(number) << FIXNUM_MASK.trailing_ones()) as u64))
    }
}
