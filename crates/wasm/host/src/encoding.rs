//! The value encoding, read from the bits of a value by the layout facts (`docs/wasm-abi/values-and-errors.md`, section 2).
//! Immediates need no export call; boxed flonums go through `gc_flonum` and `gc_as_flonum`.

use crate::layout::{
    BOXED_FLONUM_NUMBER, CHAR_BIT, CONSTANT_SHIFT, CONSTANT_TAG, CURSOR_TAG, FALSE_IDS, FIXNUM_MASK, FLONUM_MASK, FLONUM_ROTATE,
    FLONUM_SPECIAL, FLONUM_SPECIAL_BASE, FLONUM_SPECIAL_STEP, INLINE_STRING_BYTES_SHIFT, INLINE_STRING_LEN_SHIFT,
    INLINE_STRING_TAG, KIND_CONSTANTS, KIND_OF_CLASS_CHAR, KIND_OF_CLASS_CURSOR, KIND_OF_CLASS_FIXNUM, KIND_OF_CLASS_FLONUM,
    KIND_OF_CLASS_INLINE_STRING, KIND_OF_CONSTANT, KIND_OF_TYPE, KIND_TYPES, OBJECT_TAG, TAG_MASK, TYPE_MASK, TYPE_SHIFT, VALUE_FALSE,
    VALUE_TRUE,
};

#[cfg(test)]
#[path = "tests/encoding.rs"]
mod tests;

/// Bits of the fixnum's integer below its tag bit.
const FIXNUM_SHIFT: u32 = FIXNUM_MASK.trailing_ones();

/// Returns the fixnum of `number`, or `None` if it needs a bignum.
pub(crate) fn fixnum(number: i64) -> Option<u64> {
    let word = (number as u64) << FIXNUM_SHIFT;
    if (word as i64) >> FIXNUM_SHIFT == number {
        Some(word)
    } else {
        None
    }
}

/// Returns the integer of the fixnum `bits`, or `None` if they are no fixnum.
pub(crate) fn as_fixnum(bits: u64) -> Option<i64> {
    if bits & FIXNUM_MASK == 0 {
        Some(bits as i64 >> FIXNUM_SHIFT)
    } else {
        None
    }
}

/// Returns `#t` or `#f`.
pub(crate) fn boolean(flag: bool) -> u64 {
    if flag {
        VALUE_TRUE
    } else {
        VALUE_FALSE
    }
}

/// Returns whether a conditional takes `bits` as true: anything but `#f`, `#nil` and `#none`, whose ids differ from `#f`'s
/// only in `false_ids`.
pub(crate) fn is_true(bits: u64) -> bool {
    bits & !FALSE_IDS != VALUE_FALSE
}

/// The low bits of every constant: its tag, below the id.
const CONSTANT_LOW: u64 = (1 << CONSTANT_SHIFT) - 1;

/// Returns the character `character`, a constant whose id has the character bit.
pub(crate) fn char(character: char) -> u64 {
    CHAR_BIT | u64::from(character) << CONSTANT_SHIFT | CONSTANT_TAG
}

/// Returns the character of `bits`, or `None` if they are none.
pub(crate) fn as_char(bits: u64) -> Option<char> {
    if bits & CONSTANT_LOW != CONSTANT_TAG || bits & CHAR_BIT == 0 {
        return None;
    }
    char::from_u32(((bits & !CHAR_BIT) >> CONSTANT_SHIFT) as u32)
}

/// Returns whether `bits` is a flonum: an immediate one, or one boxed in the arena.
pub(crate) fn is_flonum(bits: u64) -> bool {
    if bits & FLONUM_MASK == FLONUM_MASK {
        return true;
    }
    bits & TAG_MASK == OBJECT_TAG && bits >> TYPE_SHIFT & TYPE_MASK == u64::from(BOXED_FLONUM_NUMBER)
}

/// Offset from `FLONUM_SPECIAL_BASE` of the last special double's word.
const FLONUM_LAST_SPECIAL: u64 = FLONUM_SPECIAL_STEP * (FLONUM_SPECIAL.len() as u64 - 1);

/// Returns `real` as an inline flonum, or `None` if the runtime boxes it (section 4.14).
pub(crate) fn inline_flonum(real: f64) -> Option<u64> {
    let bits = real.to_bits();
    // The rotation drops the exponent's top two bits, so they must follow from the bit below them: `10` above a 0, `01` above a 1.
    let below = bits >> (63 - FLONUM_ROTATE) & 1;
    let elided = bits >> (64 - FLONUM_ROTATE) & 0b11;
    if elided == 2 - below {
        let word = bits.rotate_left(FLONUM_ROTATE) | FLONUM_MASK;
        // The words of the special doubles are taken, so the doubles that would rotate to them are boxed.
        if word.wrapping_sub(FLONUM_SPECIAL_BASE) > FLONUM_LAST_SPECIAL {
            return Some(word);
        }
        return None;
    }
    for (position, special) in FLONUM_SPECIAL.into_iter().enumerate() {
        if special == bits {
            return Some(FLONUM_SPECIAL_BASE + FLONUM_SPECIAL_STEP * position as u64);
        }
    }
    None
}

/// Returns the `f64` of the inline flonum `bits`, or `None` if they are none.
pub(crate) fn as_inline_flonum(bits: u64) -> Option<f64> {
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

/// Returns the number of the kind of `bits`, as the runtime gives it, from the bits alone.
pub(crate) fn kind_of(bits: u64) -> u8 {
    if bits & FIXNUM_MASK == 0 {
        return KIND_OF_CLASS_FIXNUM;
    }
    if bits & FLONUM_MASK == FLONUM_MASK {
        return KIND_OF_CLASS_FLONUM;
    }
    let tag = bits & TAG_MASK;
    if tag == OBJECT_TAG {
        let number = (bits >> TYPE_SHIFT & TYPE_MASK) as usize;
        return KIND_OF_TYPE[number.min(KIND_TYPES as usize)];
    }
    if tag == INLINE_STRING_TAG {
        return KIND_OF_CLASS_INLINE_STRING;
    }
    if tag == CURSOR_TAG {
        return KIND_OF_CLASS_CURSOR;
    }
    if bits & CHAR_BIT != 0 {
        return KIND_OF_CLASS_CHAR;
    }
    let id = (bits >> CONSTANT_SHIFT) as usize;
    KIND_OF_CONSTANT[id.min(KIND_CONSTANTS as usize)]
}

/// The text of an inline string: up to 7 UTF-8 bytes in the value itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct InlineText {
    bytes: [u8; 8],
    len: usize,
}

impl InlineText {
    /// Returns the inline string `bits`, or `None` if they are none. The byte count is in the 4 bits above the tag, the bytes
    /// above it, little-endian.
    pub(crate) fn of(bits: u64) -> Option<InlineText> {
        if bits & TAG_MASK != INLINE_STRING_TAG {
            return None;
        }
        let len = (bits >> INLINE_STRING_LEN_SHIFT & 0xF) as usize;
        Some(InlineText { bytes: (bits >> INLINE_STRING_BYTES_SHIFT).to_le_bytes(), len: len.min(8) })
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Returns the count of characters: the bytes that do not continue a character.
    pub(crate) fn chars(&self) -> usize {
        let mut count = 0;
        for byte in self.bytes() {
            if byte & 0xC0 != 0x80 {
                count += 1;
            }
        }
        count
    }
}
