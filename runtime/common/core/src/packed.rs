//! Enums that are stored in 32 bits: `#[derive(Packed)]`.
//!
//! The low 8 bits of a packed word hold the number of the variant. Its fields follow in the order of their declaration, each
//! directly above the one before, in 24 bits altogether. A variant whose fields take more does not compile.

pub use ragwort_common_derive::Packed;

/// An enum that fits in 32 bits. Derive it.
pub trait Packed: Copy {
    fn pack(self) -> u32;

    /// Returns the value that `word` holds, or `None` if no variant has its number.
    fn unpack(word: u32) -> Option<Self>;
}

/// The type of a field of a packed variant.
pub trait Field: Copy {
    const BITS: u32;

    /// Returns the field in the low `BITS` bits. The others are 0.
    fn pack(self) -> u32;

    /// Reads the field from the low `BITS` bits of `word`. The others may hold anything.
    fn unpack(word: u32) -> Self;
}

impl Field for u8 {
    const BITS: u32 = 8;

    #[inline(always)]
    fn pack(self) -> u32 {
        u32::from(self)
    }

    #[inline(always)]
    fn unpack(word: u32) -> Self {
        word as u8
    }
}

impl Field for i8 {
    const BITS: u32 = 8;

    #[inline(always)]
    fn pack(self) -> u32 {
        u32::from(self as u8)
    }

    #[inline(always)]
    fn unpack(word: u32) -> Self {
        word as u8 as i8
    }
}

impl Field for u16 {
    const BITS: u32 = 16;

    #[inline(always)]
    fn pack(self) -> u32 {
        u32::from(self)
    }

    #[inline(always)]
    fn unpack(word: u32) -> Self {
        word as u16
    }
}

impl Field for i16 {
    const BITS: u32 = 16;

    #[inline(always)]
    fn pack(self) -> u32 {
        u32::from(self as u16)
    }

    #[inline(always)]
    fn unpack(word: u32) -> Self {
        word as u16 as i16
    }
}

/// A signed number of 24 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct I24(i32);

impl I24 {
    /// Returns `number`, or `None` if it does not fit.
    pub fn new(number: i32) -> Option<Self> {
        if (number << 8) >> 8 == number {
            Some(Self(number))
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn get(self) -> i32 {
        self.0
    }
}

impl Field for I24 {
    const BITS: u32 = 24;

    #[inline(always)]
    fn pack(self) -> u32 {
        self.0 as u32 & 0xFF_FFFF
    }

    #[inline(always)]
    fn unpack(word: u32) -> Self {
        Self((word << 8) as i32 >> 8)
    }
}
