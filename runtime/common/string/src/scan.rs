//! Scans that look for certain bytes, eight bytes at a time.

use std::cell::Cell;

use crate::Units;
use crate::word::{HIGH, ONES, low_bytes, pack};

/// The bytes that a scan looks for.
pub(crate) trait Wanted: Copy {
    /// Sets the high bit of each wanted byte of `word`. Bytes above the first wanted one can be marked by mistake.
    fn marks(self, word: u64) -> u64;
}

/// Looks for one byte.
#[derive(Clone, Copy)]
pub(crate) struct Byte(pub(crate) u8);

impl Wanted for Byte {
    #[inline(always)]
    fn marks(self, word: u64) -> u64 {
        let differences = word ^ (ONES * u64::from(self.0));
        // A zero byte of `differences` is a match. The subtraction borrows from the bytes above a zero byte, so only the lowest mark is exact.
        differences.wrapping_sub(ONES) & !differences & HIGH
    }
}

/// Looks for bytes that can start a whitespace character: ASCII up to the space, and every byte that is not ASCII.
#[derive(Clone, Copy)]
pub(crate) struct MaybeSpace;

impl Wanted for MaybeSpace {
    #[inline(always)]
    fn marks(self, word: u64) -> u64 {
        (word.wrapping_sub(ONES * 0x21) | word) & HIGH
    }
}

impl Units<'_> {
    /// Returns the offset of the first wanted byte at or after byte `from`, or the number of bytes if there is none.
    #[inline]
    pub(crate) fn scan(self, from: usize, wanted: impl Wanted) -> usize {
        let len = self.len();
        if from >= len {
            return len;
        }
        let found = match self {
            Units::Inline(inline) => from + first(wanted.marks(inline.word() >> (8 * from))),
            Units::Packed(packed) => {
                let (words, skip) = packed.words();
                let (start, end) = (skip + from, skip + len);
                let (index, inside) = (start / 8, start % 8);
                // The first word is shifted, so that the bytes before `from` cannot spoil the marks.
                let marks = wanted.marks(words[index].get() >> (8 * inside)) & low_bytes(8 - inside);
                if marks != 0 {
                    from + first(marks)
                } else {
                    8 * (index + 1) + scan_words(&words[index + 1..end.div_ceil(8)], wanted) - skip
                }
            }
            Units::Slice(bytes) => from + scan_bytes(&bytes[from..], wanted),
        };
        // The bytes past the end can hold anything.
        found.min(len)
    }
}

/// Returns the offset of the lowest marked byte, or 8 if none is marked.
#[inline(always)]
fn first(marks: u64) -> usize {
    marks.trailing_zeros() as usize / 8
}

/// Returns the offset of the first wanted byte of `words`, or the number of their bytes.
#[inline]
fn scan_words(words: &[Cell<u64>], wanted: impl Wanted) -> usize {
    let mut at = 0;
    for word in words {
        let marks = wanted.marks(word.get());
        if marks != 0 {
            return at + first(marks);
        }
        at += 8;
    }
    at
}

/// As [`scan_words`], for bytes.
#[inline]
fn scan_bytes(bytes: &[u8], wanted: impl Wanted) -> usize {
    let mut at = 0;
    let (chunks, tail) = bytes.as_chunks::<8>();
    for chunk in chunks {
        let marks = wanted.marks(u64::from_le_bytes(*chunk));
        if marks != 0 {
            return at + first(marks);
        }
        at += 8;
    }
    if tail.is_empty() {
        return at;
    }
    at + first(wanted.marks(pack(tail)))
}
