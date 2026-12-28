//! Case mapping and case-insensitive comparison. Both use the full Unicode mappings that `char`
//! provides, so one character can map to several. The mappings ignore context: a final capital sigma
//! lowercases to `σ`, not `ς`. Folding is Unicode full case folding. It is computed as the lowercase of the
//! uppercase of the lowercase, with two exceptions: dotless `ı` stays as it is, and Cherokee folds to
//! uppercase.

use std::cmp::Ordering;
use std::char::{ToLowercase, ToUppercase};
use std::iter::FlatMap;

use crate::units::Run;
use crate::word::{HIGH, ONES};
use crate::{Host, Inline, MAX_LEN, Res, StrError, StrView, Units, byte_len};

#[cfg(test)]
#[path = "tests/case.rs"]
mod tests;

pub fn upcase<H: Host>(h: &H, string: H::Str) -> Res<H> {
    map_case(h, string, Case::Upper)
}

pub fn downcase<H: Host>(h: &H, string: H::Str) -> Res<H> {
    map_case(h, string, Case::Lower)
}

/// Returns `string` case-folded. Strings that differ only in case fold to the same characters.
pub fn foldcase<H: Host>(h: &H, string: H::Str) -> Res<H> {
    map_case(h, string, Case::Fold)
}

/// Returns the uppercase of `character` if the mapping is a single character. Otherwise returns `character` unchanged, as R7RS `char-upcase` does.
pub fn upcase_char(character: char) -> char {
    single(Case::Upper.map(character), character)
}

pub fn downcase_char(character: char) -> char {
    single(Case::Lower.map(character), character)
}

/// Returns `character` folded as [`foldcase`] folds it, if the result is a single character. Otherwise returns `character` unchanged.
pub fn foldcase_char(character: char) -> char {
    single(Case::Fold.map(character), character)
}

fn single(mut mapped: Mapped, character: char) -> char {
    match (mapped.next(), mapped.next()) {
        (Some(one), None) => one,
        _ => character,
    }
}

/// Compares `a` and `b` as [`crate::compare`] would compare their case-folded forms.
pub fn compare_ci<H: Host>(h: &H, a: H::Str, b: H::Str) -> Result<Ordering, H::Error> {
    if a == b {
        return Ok(Ordering::Equal);
    }
    h.charge((byte_len(h, a) + byte_len(h, b)) as u64)?;
    // A string is ASCII exactly when it has as many characters as bytes. Two ASCII strings are folded and compared a word at a time, however they are stored.
    let (view_a, view_b) = (h.view(a), h.view(b));
    if view_a.units.len() == view_a.chars && view_b.units.len() == view_b.chars {
        let (units_a, units_b) = (view_a.units, view_b.units);
        let n = units_a.len().min(units_b.len());
        let (head_a, head_b) = (units_a.slice(0..n), units_b.slice(0..n));
        for index in 0..n.div_ceil(8) {
            let (x, y) = (Case::Fold.ascii(head_a.byte_chunk(index)), Case::Fold.ascii(head_b.byte_chunk(index)));
            if x != y {
                // The first byte of a word is in its lowest bits, so the lowest differing bit lies in the first differing byte.
                let shift = (x ^ y).trailing_zeros() / 8 * 8;
                return Ok((x >> shift & 0xFF).cmp(&(y >> shift & 0xFF)));
            }
        }
        return Ok(units_a.len().cmp(&units_b.len()));
    }
    let (a, b) = (view_a.units, view_b.units);
    let at = same_start(a, b);
    let (rest_a, rest_b) = (a.slice(at..a.len()), b.slice(at..b.len()));
    Ok(rest_a.chars().flat_map(|character| Case::Fold.map(character)).cmp(rest_b.chars().flat_map(|character| Case::Fold.map(character))))
}

/// Returns an offset between characters up to which `a` and `b` are the same apart from the case of ASCII letters.
fn same_start(a: Units<'_>, b: Units<'_>) -> usize {
    let mut at = 0;
    while at < a.len() && at < b.len() {
        let size = match (a.run_at(at), b.run_at(at)) {
            (Run::Ascii(x), Run::Ascii(y)) if x.len() == y.len() && Case::Fold.ascii(x.word()) == Case::Fold.ascii(y.word()) => x.len(),
            (Run::Other(x, size), Run::Other(y, _)) if x == y => size,
            _ => break,
        };
        at += size;
    }
    at
}

#[derive(Clone, Copy)]
enum Case {
    Upper,
    Lower,
    Fold,
}

type Folded = FlatMap<FlatMap<ToLowercase, ToUppercase, fn(char) -> ToUppercase>, ToLowercase, fn(char) -> ToLowercase>;

/// Iterator over the characters that one character maps to.
#[derive(Clone)]
enum Mapped {
    Upper(ToUppercase),
    Lower(ToLowercase),
    Fold(Folded),
}

impl Iterator for Mapped {
    type Item = char;

    fn next(&mut self) -> Option<char> {
        match self {
            Self::Upper(mapping) => mapping.next(),
            Self::Lower(mapping) => mapping.next(),
            Self::Fold(mapping) => mapping.next(),
        }
    }
}

impl Case {
    fn map(self, character: char) -> Mapped {
        match self {
            Self::Upper => Mapped::Upper(character.to_uppercase()),
            Self::Lower => Mapped::Lower(character.to_lowercase()),
            Self::Fold => match character {
                'ı' => Mapped::Lower(character.to_lowercase()),
                '\u{13A0}'..='\u{13FD}' | '\u{AB70}'..='\u{ABBF}' => Mapped::Upper(character.to_uppercase()),
                _ => Mapped::Fold(character.to_lowercase().flat_map(char::to_uppercase as fn(char) -> ToUppercase).flat_map(char::to_lowercase as fn(char) -> ToLowercase)),
            },
        }
    }

    /// Maps eight ASCII bytes at once. Each byte in the range `lo` to `hi` has its 0x20 bit flipped. All the bytes
    /// are below 0x80, so the additions never carry from one byte into the next.
    fn ascii(self, word: u64) -> u64 {
        let (lo, hi) = match self {
            Self::Upper => (b'a', b'z'),
            Self::Lower | Self::Fold => (b'A', b'Z'),
        };
        let from_lo = word + ONES * u64::from(0x80 - lo);
        let past_hi = word + ONES * u64::from(0x7F - hi);
        word ^ (from_lo & !past_hi & HIGH) >> 2
    }
}

/// Returns `string` mapped by `case`, or `string` itself if the mapping changes nothing.
fn map_case<H: Host>(h: &H, string: H::Str, case: Case) -> Res<H> {
    h.charge(byte_len(h, string) as u64)?;
    // ASCII text is mapped a word at a time, however it is stored.
    let StrView { units, chars: count } = h.view(string);
    if units.len() == count {
        let n = units.len();
        let words = (0..n.div_ceil(8)).map(move |index| units.byte_chunk(index));
        if words.clone().all(|word| case.ascii(word) == word) {
            return Ok(string);
        }
        return h.flat(n, n, |mut out| out.write_words(words.map(|word| case.ascii(word))));
    }
    let (mut bytes, mut chars, mut changed) = (0, 0, false);
    let mut at = 0;
    while at < units.len() {
        match units.run_at(at) {
            Run::Ascii(run) => {
                changed |= case.ascii(run.word()) != run.word();
                (bytes, chars, at) = (bytes + run.len(), chars + run.len(), at + run.len());
            }
            Run::Other(character, size) => {
                let mapped = case.map(character);
                changed |= !mapped.clone().eq([character]);
                for character in mapped {
                    (bytes, chars) = (bytes + character.len_utf8(), chars + 1);
                }
                at += size;
            }
        }
    }
    if !changed {
        return Ok(string);
    }
    if bytes > MAX_LEN {
        return Err(StrError::TooLong.into());
    }
    h.charge(bytes as u64)?;
    h.flat(bytes, chars, |mut out| {
        let (mut at, mut to) = (0, 0);
        while at < units.len() {
            match units.run_at(at) {
                Run::Ascii(run) => {
                    out.write(to, Units::Inline(Inline::new(case.ascii(run.word()), run.len())));
                    (at, to) = (at + run.len(), to + run.len());
                }
                Run::Other(character, size) => {
                    for character in case.map(character) {
                        to += out.encode(to, character);
                    }
                    at += size;
                }
            }
        }
    })
}
