use crate::Units;

/// Iterator over the characters of a string.
#[derive(Clone)]
pub struct Chars<'h> {
    units: Units<'h>,
    /// The byte offset of the next character.
    at: usize,
}

impl<'h> Chars<'h> {
    pub(crate) fn new(units: Units<'h>) -> Self {
        Self { units, at: 0 }
    }
}

impl Iterator for Chars<'_> {
    type Item = char;

    #[inline]
    fn next(&mut self) -> Option<char> {
        if self.at >= self.units.len() {
            return None;
        }
        let (character, size) = self.units.char_at(self.at);
        self.at += size;
        Some(character)
    }
}
