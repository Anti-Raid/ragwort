//! Strings made of parts of others: concatenation, which copies, and substrings, which copy or share the host's bytes.

use crate::units::RunWriter;
use crate::{Host, Inline, MAX_LEN, Res, StrError, StrView, Units, info};

/// Returns `a` followed by `b`.
pub fn concat<H: Host>(h: &H, a: H::Str, b: H::Str) -> Res<H> {
    concat_all(h, &[a, b])
}

/// Returns all of `parts` joined in order.
pub fn concat_all<H: Host>(h: &H, parts: &[H::Str]) -> Res<H> {
    let (mut bytes, mut chars, mut filled) = (0usize, 0usize, None);
    for &part in parts {
        let part_info = info(h, part);
        if part_info.bytes > 0 {
            // A single nonempty part is the result as it is.
            filled = match filled {
                None => Some(Some(part)),
                Some(_) => Some(None),
            };
        }
        bytes = bytes.saturating_add(part_info.bytes);
        chars += part_info.chars;
    }
    if let Some(Some(only)) = filled {
        return Ok(only);
    }
    if bytes > MAX_LEN {
        return Err(StrError::TooLong.into());
    }
    copy(h, parts, bytes, chars)
}

/// Returns the characters of `string` from index `start` up to, but not including, `end`. The host may share the bytes; otherwise they are copied.
pub fn substring<H: Host>(h: &H, string: H::Str, start: usize, end: usize) -> Res<H> {
    // In ASCII every character is a byte, so a part that the host can share needs no read of the text.
    if let Some(info) = h.known_info(string)
        && info.chars == info.bytes
    {
        if start > end || end > info.chars {
            return Err(StrError::OutOfRange.into());
        }
        if start == 0 && end == info.chars {
            return Ok(string);
        }
        if let Some(shared) = h.slice(string, start, end, Some(end - start))? {
            return Ok(shared);
        }
    }
    let StrView { units, chars } = h.view(string);
    if start > end || end > chars {
        return Err(StrError::OutOfRange.into());
    }
    if start == 0 && end == chars {
        return Ok(string);
    }
    let (from, to) = if chars == units.len() {
        (start, end)
    } else {
        // The end is found from the start, so the characters before the start are counted once.
        crate::charge_scan(h, units, chars, end)?;
        let from = units.offset_of(start);
        (from, from + units.slice(from..units.len()).offset_of(end - start))
    };
    sub(h, string, from, to, Some(end - start))
}

/// Returns the characters of `string` from byte offset `start` up to, but not including, byte offset `end`. Fails if either offset does not lie between two characters.
pub fn substring_bytes<H: Host>(h: &H, string: H::Str, start: usize, end: usize) -> Res<H> {
    if start > end || !crate::is_boundary(h, string, start) || !crate::is_boundary(h, string, end) {
        return Err(StrError::OutOfRange.into());
    }
    sub(h, string, start, end, None)
}

/// Returns the bytes of `string` from byte `start` up to, but not including, byte `end`, as a string. Both offsets are between characters.
/// `chars` is the number of characters in the range, if the caller knows it.
pub(crate) fn sub<H: Host>(h: &H, string: H::Str, start: usize, end: usize, chars: Option<usize>) -> Res<H> {
    sub_units(h, string, h.view(string), start, end, chars)
}

/// As [`sub`], for a caller that has the text of `string` already.
pub(crate) fn sub_units<H: Host>(h: &H, string: H::Str, view: StrView<'_>, start: usize, end: usize, chars: Option<usize>) -> Res<H> {
    let StrView { units, chars: all } = view;
    if start == 0 && end == units.len() {
        return Ok(string);
    }
    // A short part is one word, which no host shares.
    if start < end && end - start <= 8 {
        let part = Inline::new(units.word_from(start).0, end - start);
        h.charge(part.len() as u64)?;
        return h.flat(part.len(), part.chars(), |mut out| out.write_words(std::iter::once(part.word())));
    }
    // In an ASCII string every byte is a character.
    let ascii = if all == units.len() {
        Some(end - start)
    } else {
        None
    };
    let known = chars.or(ascii);
    // A host that keeps long strings outside its heap can let the part share the bytes.
    if let Some(shared) = h.slice(string, start, end, known)? {
        return Ok(shared);
    }
    let part = units.slice(start..end);
    copy_units(h, part, known.unwrap_or_else(|| part.count_chars()))
}

/// Returns a copy of `units`, which hold `chars` characters.
fn copy_units<H: Host>(h: &H, units: Units<'_>, chars: usize) -> Res<H> {
    h.charge(units.len() as u64)?;
    h.flat(units.len(), chars, |mut out| out.write(0, units))
}

/// Returns `parts` joined into one string. `bytes` is the number of bytes of the parts together, and `chars` is their number of characters.
fn copy<H: Host>(h: &H, parts: &[H::Str], bytes: usize, chars: usize) -> Res<H> {
    h.charge(bytes as u64)?;
    if bytes <= 8 {
        // The result is at most eight bytes, which is common. Shift the parts into one word.
        let (mut word, mut at) = (0, 0);
        for &part in parts {
            let units = h.view(part).units;
            if !units.is_empty() {
                word |= units.byte_chunk(0).checked_shl(8 * at as u32).unwrap_or(0);
                at += units.len();
            }
        }
        if at == bytes {
            return h.flat(bytes, chars, |mut out| out.write_words(std::iter::once(word)));
        }
    }
    h.flat(bytes, chars, |mut out| {
        let mut writer = RunWriter::new(&mut out);
        for &part in parts {
            writer.push(h.view(part).units);
        }
        writer.finish();
    })
}
