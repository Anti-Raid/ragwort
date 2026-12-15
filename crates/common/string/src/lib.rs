//! Immutable UTF-8 strings parameterized over an arbitrary heap via [`Host`].
//!
//! Strings are either flat UTF-8 byte arrays (heap-allocated or [`External`]) or balanced binary
//! ropes built by [`concat()`] when copying would be too expensive.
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
mod rope;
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
pub use iter::{Chars, Chunks};
pub use rope::{concat, concat_all, flatten, substring, substring_bytes};
pub use search::{Split, SplitWhitespace, ends_with, find, find_bytes, rfind, rfind_bytes, split, split_whitespace, splitn, starts_with, trim, trim_end, trim_start};
pub use units::{Inline, Packed, PackedMut, Units, UnitsMut};

/// Maximum string length in bytes (ropes can share subtrees, so memory alone does not bound length).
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

/// String metadata stored in each rope node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Info {
    pub bytes: usize,
    /// Character count (equals `bytes` iff the string is ASCII).
    pub chars: usize,
    /// Tree height to the deepest flat leaf (`0` for flat strings).
    pub depth: u8,
}

pub enum StrView<'a, S> {
    Flat { units: Units<'a>, chars: usize },
    /// `flat` holds the cached flattened copy from [`Host::flattened`], if any.
    Rope { left: S, right: S, info: Info, flat: Option<S> },
}

/// Heap interface for reading and allocating strings ([`Host::view`], [`Host::flat`], [`Host::rope`]).
pub trait Host {
    /// Handle to a string; equal handles refer to the same string.
    type Str: Copy + Eq;
    type Error: From<StrError>;

    fn view(&self, string: Self::Str) -> StrView<'_, Self::Str>;

    /// Allocates a zero-initialized flat string of `bytes` bytes (`chars` characters) and runs `init` to write its UTF-8.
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

    /// Optionally returns a zero-copy slice of flat string `string[start..end]` (both UTF-8 boundaries).
    /// Defaults to `None`, causing the caller to copy the bytes.
    fn slice(&self, string: Self::Str, start: usize, end: usize, chars: Option<usize>) -> Result<Option<Self::Str>, Self::Error> {
        let _ = (string, start, end, chars);
        Ok(None)
    }

    /// Returns `string`'s [`Info`]. Override if metadata can be read more cheaply than [`Host::view`].
    #[inline]
    fn info(&self, string: Self::Str) -> Info {
        match self.view(string) {
            StrView::Flat { units, chars } => Info { bytes: units.len(), chars, depth: 0 },
            StrView::Rope { info, .. } => info,
        }
    }

    /// Returns `string`'s [`Info`] if the host knows it without reading the text, such as for text that is read on first use.
    #[inline]
    fn known_info(&self, string: Self::Str) -> Option<Info> {
        let _ = string;
        None
    }

    /// Allocates a rope node joining two non-empty strings `left` and `right` with precomputed `info`.
    fn rope(&self, left: Self::Str, right: Self::Str, info: Info) -> Result<Self::Str, Self::Error>;

    /// Caches `flat` as the flattened backing of `rope` for future [`StrView::Rope`] views.
    fn flattened(&self, rope: Self::Str, flat: Self::Str) {
        let _ = (rope, flat);
    }

    /// Increments and returns the indexed read count for `rope` to trigger lazy flattening; `0` disables flattening.
    fn count_read(&self, rope: Self::Str) -> u64 {
        let _ = rope;
        0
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

/// Charges for finding character `index` in the flat string `units`, which holds `chars` characters. Text that is not ASCII is
/// scanned from its start, so the cost grows with `index`.
#[inline]
pub(crate) fn charge_scan<H: Host>(h: &H, units: Units<'_>, chars: usize, index: usize) -> Result<(), H::Error> {
    if chars == units.len() {
        return Ok(());
    }
    h.charge(index.min(chars) as u64)
}

/// Returns the byte offset of character `index` in the flat string `units`, which holds `chars` characters. `index` is at most `chars`.
#[inline]
pub(crate) fn offset(units: Units<'_>, chars: usize, index: usize) -> usize {
    if chars == units.len() {
        index
    } else {
        units.offset_of(index)
    }
}

/// Returns the byte offset of character `index` of `string`. `index` is at most the number of characters.
pub(crate) fn byte_offset<H: Host>(h: &H, mut string: H::Str, mut index: usize) -> Result<usize, H::Error> {
    let mut base = 0;
    loop {
        match h.view(string) {
            StrView::Flat { units, chars } => {
                charge_scan(h, units, chars, index)?;
                return Ok(base + offset(units, chars, index));
            }
            StrView::Rope { info, .. } if info.chars == info.bytes => return Ok(base + index),
            StrView::Rope { flat: Some(flat), .. } => string = flat,
            StrView::Rope { left, right, .. } => {
                let left_info = info(h, left);
                if index < left_info.chars {
                    string = left;
                } else {
                    (base, index, string) = (base + left_info.bytes, index - left_info.chars, right);
                }
            }
        }
    }
}

/// Returns the flat string of `string` that holds byte `at`, and the offset of that byte in it. `at` is less than the number of bytes.
fn leaf<H: Host>(h: &H, mut string: H::Str, mut at: usize) -> (Units<'_>, usize) {
    loop {
        match h.view(string) {
            StrView::Flat { units, .. } => return (units, at),
            StrView::Rope { flat: Some(flat), .. } => string = flat,
            StrView::Rope { left, right, .. } => {
                let left_bytes = info(h, left).bytes;
                (string, at) = if at < left_bytes {
                    (left, at)
                } else {
                    (right, at - left_bytes)
                };
            }
        }
    }
}

/// Returns whether byte offset `at` is a UTF-8 character boundary in `string` (including `0` and `byte_len`).
#[inline]
pub fn is_boundary<H: Host>(h: &H, string: H::Str, at: usize) -> bool {
    let (units, offset) = match h.view(string) {
        StrView::Flat { units, .. } => (units, at),
        StrView::Rope { info, .. } if at < info.bytes => leaf(h, string, at),
        StrView::Rope { info, .. } => return at == info.bytes,
    };
    if offset >= units.len() {
        return offset == units.len();
    }
    units.byte(offset) & 0xC0 != 0x80
}

/// Returns `(char, utf8_len)` starting at byte offset `at`, or `OutOfRange` if `at` is not a character start.
#[inline]
pub fn char_at_byte<H: Host>(h: &H, string: H::Str, at: usize) -> Result<(char, usize), H::Error> {
    match h.view(string) {
        StrView::Flat { units, .. } => flat_char_at_byte(units, at).ok_or_else(|| StrError::OutOfRange.into()),
        StrView::Rope { info, .. } => rope_char_at_byte(h, string, at, info.bytes),
    }
}

/// Returns `(char, utf8_len)` at byte offset `at` of flat string `units`.
#[inline]
fn flat_char_at_byte(units: Units<'_>, at: usize) -> Option<(char, usize)> {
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

/// Out-of-line rope path for [`char_at_byte`].
#[inline(never)]
fn rope_char_at_byte<H: Host>(h: &H, string: H::Str, at: usize, bytes: usize) -> Result<(char, usize), H::Error> {
    if at >= bytes {
        return Err(StrError::OutOfRange.into());
    }
    let (units, offset) = leaf(h, string, at);
    flat_char_at_byte(units, offset).ok_or_else(|| StrError::OutOfRange.into())
}

/// Returns the starting byte offset of the character immediately before `at`. Fails if `at == 0` or not a UTF-8 boundary.
pub fn byte_before<H: Host>(h: &H, string: H::Str, at: usize) -> Result<usize, H::Error> {
    if at == 0 || !is_boundary(h, string, at) {
        return Err(StrError::OutOfRange.into());
    }
    // UTF-8 characters never span rope leaves, so the whole character lives in the leaf containing `at - 1`.
    let (units, offset) = leaf(h, string, at - 1);
    Ok(at - 1 - (offset - units.before(offset + 1)))
}

/// Returns the byte at offset `at`.
pub fn byte_at<H: Host>(h: &H, string: H::Str, at: usize) -> Result<u8, H::Error> {
    if at >= byte_len(h, string) {
        return Err(StrError::OutOfRange.into());
    }
    let (units, offset) = leaf(h, string, at);
    Ok(units.byte(offset))
}

/// Returns the character index at UTF-8 byte boundary `at`, or `OutOfRange` if `at` is not a boundary.
pub fn char_index<H: Host>(h: &H, mut string: H::Str, mut at: usize) -> Result<usize, H::Error> {
    if !is_boundary(h, string, at) {
        return Err(StrError::OutOfRange.into());
    }
    let mut before = 0;
    loop {
        match h.view(string) {
            StrView::Flat { units, chars } => {
                let counted = if chars == units.len() {
                    at
                } else {
                    units.slice(0..at).count_chars()
                };
                return Ok(before + counted);
            }
            StrView::Rope { info, .. } if info.chars == info.bytes => return Ok(before + at),
            StrView::Rope { flat: Some(flat), .. } => string = flat,
            StrView::Rope { left, right, .. } => {
                let left_info = info(h, left);
                if at < left_info.bytes {
                    string = left;
                } else {
                    (before, at, string) = (before + left_info.chars, at - left_info.bytes, right);
                }
            }
        }
    }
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

pub fn is_flat<H: Host>(h: &H, string: H::Str) -> bool {
    matches!(h.view(string), StrView::Flat { .. })
}

/// Returns the character at index `i` (O(1) for flat ASCII; lazily flattens frequently-indexed ASCII ropes).
#[inline]
pub fn char_at<H: Host>(h: &H, string: H::Str, i: usize) -> Result<char, H::Error> {
    match h.view(string) {
        StrView::Flat { units, chars } => {
            charge_scan(h, units, chars, i)?;
            flat_char_at(units, chars, i).ok_or_else(|| StrError::OutOfRange.into())
        }
        StrView::Rope { .. } => rope_char_at(h, string, i),
    }
}

/// Returns character `i` of flat string `units` (`chars` characters).
#[inline]
fn flat_char_at(units: Units<'_>, chars: usize, i: usize) -> Option<char> {
    if i >= chars {
        return None;
    }
    if chars == units.len() {
        return Some(char::from(units.byte(i)));
    }
    Some(units.char_at(units.offset_of(i)).0)
}

/// Out-of-line rope path for [`char_at`] so flat paths stay small when inlined.
#[inline(never)]
fn rope_char_at<H: Host>(h: &H, mut string: H::Str, mut i: usize) -> Result<char, H::Error> {
    match h.view(string) {
        StrView::Rope { flat: Some(flat), .. } => string = flat,
        // Only flatten ASCII ropes: flat ASCII gives O(1) indexing, whereas non-ASCII ropes are faster to index by subtree counts than linear scanning.
        StrView::Rope { info, .. } if info.chars == info.bytes && h.count_read(string).saturating_mul(rope::CHARS_PER_READ) >= info.chars as u64 => {
            string = flatten(h, string)?;
        }
        _ => {}
    }
    loop {
        match h.view(string) {
            StrView::Flat { units, chars } => {
                charge_scan(h, units, chars, i)?;
                return flat_char_at(units, chars, i).ok_or_else(|| StrError::OutOfRange.into());
            }
            StrView::Rope { flat: Some(flat), .. } => string = flat,
            StrView::Rope { left, right, info, .. } => {
                if i >= info.chars {
                    return Err(StrError::OutOfRange.into());
                }
                let left_chars = len(h, left);
                (string, i) = if i < left_chars {
                    (left, i)
                } else {
                    (right, i - left_chars)
                };
            }
        }
    }
}

pub fn chunks<H: Host>(h: &H, string: H::Str) -> Chunks<'_, H> {
    Chunks::new(h, string, 0, byte_len(h, string))
}

pub fn chars<H: Host>(h: &H, string: H::Str) -> Chars<'_, H> {
    Chars::new(chunks(h, string))
}

/// Compares `a` and `b` lexicographically by code point. If one string is a prefix of the other, the shorter string orders first.
/// In UTF-8 the order of the bytes is the order of the code points, so the bytes are compared.
#[inline]
pub fn compare<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<Ordering, H::Error> {
    if a == b {
        return Ok(Ordering::Equal);
    }
    if let (Some(units_a), Some(units_b)) = (flat(h, a), flat(h, b)) {
        let n = units_a.len().min(units_b.len());
        h.charge(n as u64)?;
        return Ok(units_a.slice(0..n).compare(units_b.slice(0..n)).then(units_a.len().cmp(&units_b.len())));
    }
    rope_compare(h, a, b)
}

#[inline(never)]
fn rope_compare<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<Ordering, H::Error> {
    let ((ia, fa), (ib, fb)) = (summary(h, a), summary(h, b));
    let n = ia.bytes.min(ib.bytes);
    h.charge(n as u64)?;
    if let (Some(units_a), Some(units_b)) = (fa, fb) {
        return Ok(units_a.slice(0..n).compare(units_b.slice(0..n)).then(ia.bytes.cmp(&ib.bytes)));
    }
    compare_chunks(h, a, b)
}

#[inline(never)]
fn compare_chunks<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<Ordering, H::Error> {
    Ok(compare_runs(chunks(h, a), chunks(h, b)).then(byte_len(h, a).cmp(&byte_len(h, b))))
}

/// Compares the bytes of two chunk sequences, up to the length of the shorter sequence. Returns `Equal` if they agree over that length.
pub(crate) fn compare_runs<'a>(mut ca: impl Iterator<Item = Units<'a>>, mut cb: impl Iterator<Item = Units<'a>>) -> Ordering {
    let (mut run_a, mut run_b) = (Units::Slice(&[]), Units::Slice(&[]));
    loop {
        while run_a.is_empty() {
            let Some(next) = ca.next() else { return Ordering::Equal };
            run_a = next;
        }
        while run_b.is_empty() {
            let Some(next) = cb.next() else { return Ordering::Equal };
            run_b = next;
        }
        let n = run_a.len().min(run_b.len());
        match run_a.slice(0..n).compare(run_b.slice(0..n)) {
            Ordering::Equal => (run_a, run_b) = (run_a.slice(n..run_a.len()), run_b.slice(n..run_b.len())),
            order => return order,
        }
    }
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
    if let (Some(units_a), Some(units_b)) = (flat(h, a), flat(h, b)) {
        if units_a.len() != units_b.len() {
            return Ok(false);
        }
        h.charge(units_a.len() as u64)?;
        // A host that interns its strings interns the two. They are compared as handles, now and from now on.
        if let (Some(first), Some(second)) = (h.canonical(a)?, h.canonical(b)?) {
            return Ok(first == second);
        }
        return Ok(units_a.equal(units_b));
    }
    rope_equal(h, a, b, true)
}

/// Compares `a` and `b` by raw characters without interning or mutating ropes (used by intern table lookups).
pub fn same_chars<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<bool, H::Error> {
    if a == b {
        return Ok(true);
    }
    rope_equal(h, a, b, false)
}

/// Equality slow path for ropes or non-interning comparisons.
#[inline(never)]
fn rope_equal<H: Host>(h: &H, a: H::Str, b: H::Str, intern: bool) -> Result<bool, H::Error> {
    let (ia, fa) = summary(h, a);
    let (ib, fb) = summary(h, b);
    if ia.bytes != ib.bytes || ia.chars != ib.chars {
        return Ok(false);
    }
    h.charge(ia.bytes as u64)?;
    // The two interned strings are compared as handles, now and from now on.
    if intern
        && let (Some(first), Some(second)) = (h.canonical(a)?, h.canonical(b)?)
    {
        return Ok(first == second);
    }
    if let (Some(units_a), Some(units_b)) = (fa, fb) {
        return Ok(units_a.equal(units_b));
    }
    Ok(compare_chunks(h, a, b)? == Ordering::Equal)
}

/// Returns whether `string` has the same characters as `text`.
#[inline]
pub fn equal_str<H: Host>(h: &H, string: H::Str, text: &str) -> Result<bool, H::Error> {
    match flat(h, string) {
        Some(units) => units_equal_str(h, units, text),
        None => rope_equal_str(h, string, text),
    }
}

#[inline(never)]
fn rope_equal_str<H: Host>(h: &H, string: H::Str, text: &str) -> Result<bool, H::Error> {
    let (info, flat) = summary(h, string);
    if let Some(units) = flat {
        return units_equal_str(h, units, text);
    }
    if info.bytes != text.len() {
        return Ok(false);
    }
    h.charge(info.bytes as u64)?;
    let mut rest = text.as_bytes();
    for chunk in chunks(h, string) {
        let (head, tail) = rest.split_at(chunk.len());
        if !chunk.equal_bytes(head) {
            return Ok(false);
        }
        rest = tail;
    }
    Ok(true)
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

/// Returns the bytes of `string` if it is flat, or `None` if it is a rope.
#[inline]
fn flat<H: Host>(h: &H, string: H::Str) -> Option<Units<'_>> {
    match h.view(string) {
        StrView::Flat { units, .. } => Some(units),
        StrView::Rope { .. } => None,
    }
}

/// Returns the bytes of `string` and its number of characters if it is flat, or `None` if it is a rope.
#[inline]
fn flat_counted<H: Host>(h: &H, string: H::Str) -> Option<(Units<'_>, usize)> {
    match h.view(string) {
        StrView::Flat { units, chars } => Some((units, chars)),
        StrView::Rope { .. } => None,
    }
}

/// Returns the [`Info`] of `string` and, if `string` is flat or is a rope with a flat copy, its bytes.
/// It views `string` only once.
fn summary<H: Host>(h: &H, string: H::Str) -> (Info, Option<Units<'_>>) {
    match h.view(string) {
        StrView::Flat { units, chars } => (Info { bytes: units.len(), chars, depth: 0 }, Some(units)),
        StrView::Rope { info, flat: Some(flat), .. } => match h.view(flat) {
            StrView::Flat { units, .. } => (info, Some(units)),
            StrView::Rope { .. } => (info, None),
        },
        StrView::Rope { info, .. } => (info, None),
    }
}

/// Returns the number of bytes that `string` takes as UTF-8. It is kept in the string, so no character is read.
pub fn utf8_len<H: Host>(h: &H, string: H::Str) -> Result<usize, H::Error> {
    Ok(byte_len(h, string))
}

/// Copies `string` into `out` as UTF-8. Returns the number of bytes written, or `None` if `out` is too short for the whole string.
///
/// This is the cheap way to get a short string as a `&str`: it allocates nothing and uses no formatter.
pub fn copy_utf8<H: Host>(h: &H, string: H::Str, out: &mut [u8]) -> Option<usize> {
    let mut written = 0;
    match flat(h, string) {
        Some(units) => {
            units.copy_to(out.get_mut(..units.len())?);
            written = units.len();
        }
        None => {
            for chunk in chunks(h, string) {
                chunk.copy_to(out.get_mut(written..written + chunk.len())?);
                written += chunk.len();
            }
        }
    }
    Some(written)
}

/// Copies `string[start..end]` into `out` (which must have length `end - start`). Valid UTF-8 if both offsets are character boundaries.
pub fn copy_bytes<H: Host>(h: &H, string: H::Str, start: usize, end: usize, out: &mut [u8]) {
    match flat(h, string) {
        Some(units) => units.slice(start..end).copy_to(out),
        None => {
            let mut written = 0;
            for chunk in Chunks::new(h, string, start, end) {
                chunk.copy_to(&mut out[written..]);
                written += chunk.len();
            }
        }
    }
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
    Display { h, s: string }
}

pub struct Display<'h, H: Host> {
    h: &'h H,
    s: H::Str,
}

impl<H: Host> fmt::Display for Display<'_, H> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = Utf8 { f: formatter, buf: [0; 256], n: 0 };
        match flat(self.h, self.s) {
            Some(units) => out.units(units)?,
            None => {
                for chunk in chunks(self.h, self.s) {
                    out.units(chunk)?;
                }
            }
        }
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
