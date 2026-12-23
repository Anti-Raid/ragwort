//! Immutable UTF-8 strings parameterized over an arbitrary heap via [`Host`].
//!
//! A string is one run of UTF-8 bytes, in the host's heap or [`External`]. Concatenation copies; a program that builds a long
//! string a piece at a time uses a string builder instead.
//!
//! # Positions
//!
//! Public functions like [`len`], [`char_at`], [`substring`], and [`find`] use character indices.
//! Internally, strings track both byte and character counts: ASCII strings map character indices
//! 1:1 to byte offsets, while non-ASCII strings count UTF-8 characters word-by-word.
//!
//! Byte-indexed variants ([`char_at_byte`], [`byte_before`], [`substring_bytes`], [`find_bytes`],
//! [`rfind_bytes`]) skip character counting and validate UTF-8 boundaries. Use [`char_index`] and
//! [`byte_offset_of`] to convert between character indices and byte offsets.

mod case;
mod digit;
mod external;
mod hash;
mod intern;
mod iter;
mod parts;
mod search;
mod units;
mod word;

#[cfg(test)]
#[path = "tests/support.rs"]
mod testing;
#[cfg(test)]
#[path = "tests/string.rs"]
mod tests;

use std::cmp::Ordering;
use std::fmt;

pub use case::{compare_ci, downcase, downcase_char, foldcase, foldcase_char, upcase, upcase_char};
pub use digit::digit_value;
pub use external::{External, ExternalText, check_external};
pub use hash::{hash, hash_str, hash_units};
pub use intern::{Table, intern, intern_str};
pub use iter::Chars;
pub use parts::{concat, concat_all, substring, substring_bytes};
pub use search::{Split, SplitWhitespace, ends_with, find, find_bytes, rfind, rfind_bytes, split, split_whitespace, splitn, starts_with, trim, trim_end, trim_start};
pub use units::{Inline, Packed, PackedMut, Units, UnitsMut};

/// Maximum string length in bytes. Memory bounds it too; this keeps sums of lengths from overflowing.
// A 32-bit `usize` cannot hold 2^48. There the limit is half of `usize::MAX`, so the sum of two lengths cannot overflow.
pub const MAX_LEN: usize = if usize::BITS > 48 {
    ((1u64 << 48) - 1) as usize
} else {
    isize::MAX as usize
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StrError {
    OutOfRange,
    TooLong,
    /// Input bytes are not valid UTF-8.
    NotUtf8,
}

/// The size of a string.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Info {
    pub bytes: usize,
    /// Character count (equals `bytes` iff the string is ASCII).
    pub chars: usize,
}

/// The text of a string: its UTF-8 bytes and its number of characters.
#[derive(Clone, Copy)]
pub struct StrView<'a> {
    pub units: Units<'a>,
    pub chars: usize,
}

/// Heap interface for reading and allocating strings ([`Host::view`], [`Host::flat`]).
pub trait Host {
    /// Handle to a string; equal handles refer to the same string.
    type Str: Copy + Eq;
    type Error: From<StrError>;

    fn view(&self, string: Self::Str) -> StrView<'_>;

    /// Allocates a zero-initialized string of `bytes` bytes (`chars` characters) and runs `init` to write its UTF-8.
    /// Existing views remain valid during `init`. Interning hosts may return an existing equal string.
    fn flat(&self, bytes: usize, chars: usize, init: impl FnOnce(UnitsMut<'_>)) -> Result<Self::Str, Self::Error>;

    /// Returns the canonical interned handle for `string` in O(1) if already known.
    /// Equal canonical handles denote equal text. Defaults to `None` (no interning).
    fn known(&self, string: Self::Str) -> Option<Self::Str> {
        let _ = string;
        None
    }

    /// Returns the canonical interned handle for `string`, interning it if needed, or `None` if unsupported. See [`Host::known`].
    fn canonical(&self, string: Self::Str) -> Result<Option<Self::Str>, Self::Error> {
        let _ = string;
        Ok(None)
    }

    /// Optionally returns a zero-copy slice of `string[start..end]` (both UTF-8 boundaries).
    /// Defaults to `None`, causing the caller to copy the bytes.
    fn slice(&self, string: Self::Str, start: usize, end: usize, chars: Option<usize>) -> Result<Option<Self::Str>, Self::Error> {
        let _ = (string, start, end, chars);
        Ok(None)
    }

    /// Returns `string`'s [`Info`]. Override if metadata can be read more cheaply than [`Host::view`].
    #[inline]
    fn info(&self, string: Self::Str) -> Info {
        let view = self.view(string);
        Info { bytes: view.units.len(), chars: view.chars }
    }

    /// Returns `string`'s [`Info`] if the host knows it without reading the text, such as for text that is read on first use.
    #[inline]
    fn known_info(&self, string: Self::Str) -> Option<Info> {
        let _ = string;
        None
    }

    /// Charges `work` byte-operations against the host's fuel/budget before proceeding.
    #[inline]
    fn charge(&self, work: u64) -> Result<(), Self::Error> {
        let _ = work;
        Ok(())
    }
}

pub type Res<H> = Result<<H as Host>::Str, <H as Host>::Error>;

#[inline]
pub(crate) fn info<H: Host>(h: &H, string: H::Str) -> Info {
    h.info(string)
}

/// Returns the UTF-8 bytes of `string`.
#[inline]
pub fn units<H: Host>(h: &H, string: H::Str) -> Units<'_> {
    h.view(string).units
}

/// Charges for finding character `index` in the string `units`, which holds `chars` characters. Text that is not ASCII is
/// scanned from its start, so the cost grows with `index`.
#[inline]
pub(crate) fn charge_scan<H: Host>(h: &H, units: Units<'_>, chars: usize, index: usize) -> Result<(), H::Error> {
    if chars == units.len() {
        return Ok(());
    }
    h.charge(index.min(chars) as u64)
}

/// Returns the byte offset of character `index` in the string `units`, which holds `chars` characters. `index` is at most `chars`.
#[inline]
pub(crate) fn offset(units: Units<'_>, chars: usize, index: usize) -> usize {
    if chars == units.len() {
        index
    } else {
        units.offset_of(index)
    }
}

/// Returns the byte offset of character `index` of `string`. `index` is at most the number of characters.
pub(crate) fn byte_offset<H: Host>(h: &H, string: H::Str, index: usize) -> Result<usize, H::Error> {
    let StrView { units, chars } = h.view(string);
    charge_scan(h, units, chars, index)?;
    Ok(offset(units, chars, index))
}

/// Returns whether byte offset `at` is a UTF-8 character boundary in `string` (including `0` and `byte_len`).
#[inline]
pub fn is_boundary<H: Host>(h: &H, string: H::Str, at: usize) -> bool {
    let units = units(h, string);
    if at >= units.len() {
        return at == units.len();
    }
    units.byte(at) & 0xC0 != 0x80
}

/// Returns `(char, utf8_len)` starting at byte offset `at`, or `OutOfRange` if `at` is not a character start.
#[inline]
pub fn char_at_byte<H: Host>(h: &H, string: H::Str, at: usize) -> Result<(char, usize), H::Error> {
    units_char_at_byte(units(h, string), at).ok_or_else(|| StrError::OutOfRange.into())
}

/// Returns `(char, utf8_len)` at byte offset `at` of `units`.
#[inline]
fn units_char_at_byte(units: Units<'_>, at: usize) -> Option<(char, usize)> {
    if at >= units.len() {
        return None;
    }
    let first = units.byte(at);
    if first < 0x80 {
        return Some((char::from(first), 1));
    }
    if first & 0xC0 == 0x80 {
        return None;
    }
    Some(units.char_at(at))
}

/// Returns the starting byte offset of the character immediately before `at`. Fails if `at == 0` or not a UTF-8 boundary.
pub fn byte_before<H: Host>(h: &H, string: H::Str, at: usize) -> Result<usize, H::Error> {
    if at == 0 || !is_boundary(h, string, at) {
        return Err(StrError::OutOfRange.into());
    }
    Ok(units(h, string).before(at))
}

/// Returns the byte at offset `at`.
pub fn byte_at<H: Host>(h: &H, string: H::Str, at: usize) -> Result<u8, H::Error> {
    let units = units(h, string);
    if at >= units.len() {
        return Err(StrError::OutOfRange.into());
    }
    Ok(units.byte(at))
}

/// Returns the character index at UTF-8 byte boundary `at`, or `OutOfRange` if `at` is not a boundary.
pub fn char_index<H: Host>(h: &H, string: H::Str, at: usize) -> Result<usize, H::Error> {
    if !is_boundary(h, string, at) {
        return Err(StrError::OutOfRange.into());
    }
    let StrView { units, chars } = h.view(string);
    if chars == units.len() {
        return Ok(at);
    }
    Ok(units.slice(0..at).count_chars())
}

/// Returns the byte offset at which character `index` of `string` starts. `index` can be the number of characters, which gives the number of bytes.
pub fn byte_offset_of<H: Host>(h: &H, string: H::Str, index: usize) -> Result<usize, H::Error> {
    if index > len(h, string) {
        return Err(StrError::OutOfRange.into());
    }
    byte_offset(h, string, index)
}

pub fn empty<H: Host>(h: &H) -> Res<H> {
    h.flat(0, 0, |_| {})
}

pub fn from_str<H: Host>(h: &H, string: &str) -> Res<H> {
    if string.len() > MAX_LEN {
        return Err(StrError::TooLong.into());
    }
    h.charge(string.len() as u64)?;
    h.flat(string.len(), string.chars().count(), |mut out| out.write(0, Units::Slice(string.as_bytes())))
}

/// Returns a string of the characters that `chars` yields. `chars` is iterated twice, and both passes must yield the same characters.
pub fn from_chars<H: Host>(h: &H, chars: impl Iterator<Item = char> + Clone) -> Res<H> {
    let (bytes, count) = chars.clone().fold((0usize, 0usize), |(bytes, count), character| (bytes.saturating_add(character.len_utf8()), count + 1));
    if bytes > MAX_LEN {
        return Err(StrError::TooLong.into());
    }
    h.charge(bytes as u64)?;
    h.flat(bytes, count, |mut out| {
        let mut at = 0;
        for character in chars.take(count) {
            // A second pass that yields other characters must not write past the end.
            if at + character.len_utf8() > bytes {
                break;
            }
            at += out.encode(at, character);
        }
    })
}

/// Returns a string of `n` copies of `character`.
pub fn repeat<H: Host>(h: &H, character: char, n: usize) -> Res<H> {
    let size = character.len_utf8();
    let bytes = n.checked_mul(size).filter(|&bytes| bytes <= MAX_LEN).ok_or(StrError::TooLong)?;
    h.charge(bytes as u64)?;
    h.flat(bytes, n, |mut out| {
        if character.is_ascii() {
            out.write_words(std::iter::repeat(word::ONES * character as u64));
            return;
        }
        for i in 0..n {
            out.encode(i * size, character);
        }
    })
}

/// Returns the number of characters in `string`.
pub fn len<H: Host>(h: &H, string: H::Str) -> usize {
    info(h, string).chars
}

/// Returns the number of bytes that `string` takes as UTF-8.
pub fn byte_len<H: Host>(h: &H, string: H::Str) -> usize {
    info(h, string).bytes
}

/// Returns the character at index `i` (O(1) for ASCII).
#[inline]
pub fn char_at<H: Host>(h: &H, string: H::Str, i: usize) -> Result<char, H::Error> {
    let StrView { units, chars } = h.view(string);
    charge_scan(h, units, chars, i)?;
    units_char_at(units, chars, i).ok_or_else(|| StrError::OutOfRange.into())
}

/// Returns character `i` of `units` (`chars` characters).
#[inline]
fn units_char_at(units: Units<'_>, chars: usize, i: usize) -> Option<char> {
    if i >= chars {
        return None;
    }
    if chars == units.len() {
        return Some(char::from(units.byte(i)));
    }
    Some(units.char_at(units.offset_of(i)).0)
}

pub fn chars<H: Host>(h: &H, string: H::Str) -> Chars<'_> {
    Chars::new(units(h, string))
}

/// Compares `a` and `b` lexicographically by code point. If one string is a prefix of the other, the shorter string orders first.
/// In UTF-8 the order of the bytes is the order of the code points, so the bytes are compared.
#[inline]
pub fn compare<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<Ordering, H::Error> {
    if a == b {
        return Ok(Ordering::Equal);
    }
    let (units_a, units_b) = (units(h, a), units(h, b));
    let n = units_a.len().min(units_b.len());
    h.charge(n as u64)?;
    Ok(units_a.slice(0..n).compare(units_b.slice(0..n)).then(units_a.len().cmp(&units_b.len())))
}

#[inline]
pub fn equal<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<bool, H::Error> {
    if a == b {
        return Ok(true);
    }
    // Two interned strings are compared as handles. No character is read.
    if let (Some(first), Some(second)) = (h.known(a), h.known(b)) {
        return Ok(first == second);
    }
    let (units_a, units_b) = (units(h, a), units(h, b));
    if units_a.len() != units_b.len() {
        return Ok(false);
    }
    h.charge(units_a.len() as u64)?;
    // A host that interns its strings interns the two. They are compared as handles, now and from now on.
    if let (Some(first), Some(second)) = (h.canonical(a)?, h.canonical(b)?) {
        return Ok(first == second);
    }
    Ok(units_a.equal(units_b))
}

/// Compares `a` and `b` by raw characters without interning (used by intern table lookups).
pub fn same_chars<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<bool, H::Error> {
    if a == b {
        return Ok(true);
    }
    let (units_a, units_b) = (units(h, a), units(h, b));
    if units_a.len() != units_b.len() {
        return Ok(false);
    }
    h.charge(units_a.len() as u64)?;
    Ok(units_a.equal(units_b))
}

/// Returns whether `string` has the same characters as `text`.
#[inline]
pub fn equal_str<H: Host>(h: &H, string: H::Str, text: &str) -> Result<bool, H::Error> {
    units_equal_str(h, units(h, string), text)
}

#[inline]
fn units_equal_str<H: Host>(h: &H, units: Units<'_>, text: &str) -> Result<bool, H::Error> {
    if units.len() != text.len() {
        return Ok(false);
    }
    h.charge(text.len() as u64)?;
    // Each representation gets its own `if` instead of one `match`.
    // Names mix representations, and the indirect jump of a jump table is predicted worse than these branches.
    if let Units::Inline(inline) = units {
        return Ok(inline.word() == word::pack(text.as_bytes()));
    }
    if let Units::Slice(bytes) = units {
        return Ok(word::equal(bytes, text.as_bytes()));
    }
    if let Units::Packed(packed) = units {
        return Ok(packed.equal_bytes(text.as_bytes()));
    }
    Ok(false)
}

/// Returns the number of bytes that `string` takes as UTF-8. It is kept in the string, so no character is read.
pub fn utf8_len<H: Host>(h: &H, string: H::Str) -> Result<usize, H::Error> {
    Ok(byte_len(h, string))
}

/// Copies `string` into `out` as UTF-8. Returns the number of bytes written, or `None` if `out` is too short for the whole string.
///
/// This is the cheap way to get a short string as a `&str`: it allocates nothing and uses no formatter.
pub fn copy_utf8<H: Host>(h: &H, string: H::Str, out: &mut [u8]) -> Option<usize> {
    let units = units(h, string);
    units.copy_to(out.get_mut(..units.len())?);
    Some(units.len())
}

/// Copies `string[start..end]` into `out` (which must have length `end - start`). Valid UTF-8 if both offsets are character boundaries.
pub fn copy_bytes<H: Host>(h: &H, string: H::Str, start: usize, end: usize, out: &mut [u8]) {
    units(h, string).slice(start..end).copy_to(out);
}

/// Appends `string`'s raw UTF-8 bytes directly to `out` without re-encoding or validation.
pub fn append_utf8<H: Host>(h: &H, string: H::Str, out: &mut Vec<u8>) {
    let (start, bytes) = (out.len(), byte_len(h, string));
    out.resize(start + bytes, 0);
    copy_bytes(h, string, 0, bytes, &mut out[start..]);
}

/// Copies `string` into an owned `String` (replacing any invalid host bytes with U+FFFD).
pub fn to_string<H: Host>(h: &H, string: H::Str) -> String {
    let mut bytes = Vec::new();
    append_utf8(h, string, &mut bytes);
    String::from_utf8(bytes).unwrap_or_else(|error| String::from_utf8_lossy(error.as_bytes()).into_owned())
}

/// Allocates a string from UTF-8 `bytes`, returning [`StrError::NotUtf8`] on invalid UTF-8.
pub fn from_utf8<H: Host>(h: &H, bytes: &[u8]) -> Res<H> {
    from_str(h, std::str::from_utf8(bytes).map_err(|_| StrError::NotUtf8)?)
}

/// Returns a value that formats `string`, for use with `write!` or `to_string`.
pub fn display<H: Host>(h: &H, string: H::Str) -> Display<'_, H> {
    display_prefix(h, string, usize::MAX)
}

/// Returns a value that formats only the characters of `string` that start in its first `most` bytes.
pub fn display_prefix<H: Host>(h: &H, string: H::Str, most: usize) -> Display<'_, H> {
    Display { h, s: string, most }
}

pub struct Display<'h, H: Host> {
    h: &'h H,
    s: H::Str,
    /// Characters that start at this byte or later are left out.
    most: usize,
}

impl<H: Host> fmt::Display for Display<'_, H> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = Utf8 { f: formatter, buf: [0; 256], n: 0 };
        let units = units(self.h, self.s);
        let mut end = self.most.min(units.len());
        while end < units.len() && units.byte(end) & 0xC0 == 0x80 {
            end += 1;
        }
        out.units(units.slice(0..end))?;
        out.flush()
    }
}

/// A buffer of UTF-8 bytes in front of a formatter. The bytes of whole characters collect in `buf` and are written a block at a time.
struct Utf8<'a, 'f> {
    f: &'a mut fmt::Formatter<'f>,
    buf: [u8; 256],
    n: usize,
}

/// Writes `bytes` to `formatter` as text. Bytes that are not valid UTF-8 are written as U+FFFD.
fn write_text(formatter: &mut fmt::Formatter<'_>, bytes: &[u8]) -> fmt::Result {
    match std::str::from_utf8(bytes) {
        Ok(text) => formatter.write_str(text),
        Err(_) => formatter.write_str(&String::from_utf8_lossy(bytes)),
    }
}

impl Utf8<'_, '_> {
    fn flush(&mut self) -> fmt::Result {
        let n = std::mem::take(&mut self.n);
        write_text(self.f, &self.buf[..n])
    }

    /// Writes the bytes of `units`, which hold whole characters.
    fn units(&mut self, units: Units<'_>) -> fmt::Result {
        if let Units::Slice(bytes) = units {
            self.flush()?;
            return write_text(self.f, bytes);
        }
        let (len, mut at) = (units.len(), 0);
        while at < len {
            let room = self.buf.len() - self.n;
            // Flush on UTF-8 character boundaries to avoid splitting a multi-byte sequence.
            let mut end = (at + room).min(len);
            while end < len && end > at && units.byte(end) & 0xC0 == 0x80 {
                end -= 1;
            }
            if end == at {
                if self.n > 0 {
                    self.flush()?;
                    continue;
                }
                // Invalid UTF-8 bytes; write raw so `write_text` emits U+FFFD.
                end = (at + room).min(len);
            }
            units.slice(at..end).copy_to(&mut self.buf[self.n..]);
            self.n += end - at;
            at = end;
        }
        Ok(())
    }
}
