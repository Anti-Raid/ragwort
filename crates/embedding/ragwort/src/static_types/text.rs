//! Reading the text of a [`RagwortString`] handle.
//!
//! The arena keeps a string in one of three forms, and each is read differently:
//!
//! - A long flat string is text outside the arena. [`RagwortString::text`] borrows it without a copy.
//! - A short flat string, of up to [`SHORT_TEXT`] bytes, is packed into words of the arena. It is not one run of bytes, so it is copied
//!   into a [`TextBuffer`].
//! - A rope is a concatenation of other strings. It is always longer than [`SHORT_TEXT`]: a shorter concatenation or substring is
//!   copied into one flat string. Reading it as one `&str` flattens it: the rope then forwards to its flat copy, and reads as a flat
//!   string from then on. [`RagwortString::pieces`] reads a rope without flattening it.
//!
//! A rope is a `RagwortString` handle like any other string. [`RagwortString::is_rope`] tells the two apart.
//!
//! Flattening a rope counts as work of the run it happens in, and fails with [`Error::OutOfFuel`] when the run's fuel cannot pay
//! for it. Nothing else here charges fuel. A host function that reads text 
//! for a program charges for its length, as the intrinsics do.

use std::borrow::Cow;

use ragwort_common_types::gc::Mutation;
use ragwort_common_types::string::{self as text, Host, Str, StrView, Strings};

use super::{Error, RagwortString};

/// The longest string that the arena packs into its own words, in bytes. A longer flat string is text outside the arena.
pub const SHORT_TEXT: usize = text::BUILD * 8;

/// Room for the text of a short string, which the arena cannot lend as a `&str`. See [`RagwortString::text`].
pub struct TextBuffer {
    short: [u8; SHORT_TEXT],
    /// A copy of text that does not fit `short`. The arena keeps such text outside its words, so this is a fallback only.
    long: String,
}

impl TextBuffer {
    pub fn new() -> Self {
        TextBuffer { short: [0; SHORT_TEXT], long: String::new() }
    }
}

impl Default for TextBuffer {
    fn default() -> Self {
        Self::new()
    }
}

impl RagwortString {
    /// Returns a string that holds a copy of `contents`.
    pub fn new(mc: &Mutation<'_>, contents: &str) -> Result<RagwortString, Error> {
        let string = text::from_str(&Strings::unmetered(mc), contents).map_err(Error::of)?;
        Ok(RagwortString::known(mc, string.value())?)
    }

    /// Returns the text of the string.
    ///
    /// A long flat string is borrowed where it is. A short string is copied into `buffer`. A rope is flattened, which allocates; the
    /// rope then forwards to the flat copy, so a later read borrows it.
    pub fn text<'a, 'gc: 'a>(&self, mc: &'a Mutation<'gc>, buffer: &'a mut TextBuffer) -> Result<&'a str, Error> {
        let strings = Strings::new(mc);
        let string = self.get(mc)?;
        if let Some(borrowed) = strings.as_str(string) {
            return Ok(borrowed);
        }
        if let Some(length) = text::copy_utf8(&strings, string, &mut buffer.short) {
            if let Ok(copied) = std::str::from_utf8(&buffer.short[..length]) {
                return Ok(copied);
            }
        } else {
            let flat = text::flatten(&strings, string).map_err(Error::of)?;
            if let Some(borrowed) = strings.as_str(flat) {
                return Ok(borrowed);
            }
        }
        buffer.long = text::to_string(&strings, string);
        Ok(&buffer.long)
    }

    /// Returns a copy of the text of the string.
    pub fn to_text(&self, mc: &Mutation<'_>) -> Result<String, Error> {
        Ok(text::to_string(&Strings::new(mc), self.get(mc)?))
    }

    /// Returns the number of characters of the string.
    pub fn len(&self, mc: &Mutation<'_>) -> Result<usize, Error> {
        Ok(text::len(&Strings::new(mc), self.get(mc)?))
    }

    /// Returns whether the string has no character.
    pub fn is_empty(&self, mc: &Mutation<'_>) -> Result<bool, Error> {
        Ok(self.len(mc)? == 0)
    }

    /// Returns the number of bytes of the string's UTF-8 text.
    pub fn byte_len(&self, mc: &Mutation<'_>) -> Result<usize, Error> {
        Ok(text::byte_len(&Strings::new(mc), self.get(mc)?))
    }

    /// Returns whether the string is a rope, a concatenation of other strings that has not been flattened.
    pub fn is_rope(&self, mc: &Mutation<'_>) -> Result<bool, Error> {
        Ok(!text::is_flat(&Strings::new(mc), self.get(mc)?))
    }

    /// Returns a handle of the string as one flat string. A rope is flattened and forwards to the flat copy from then on, so a second
    /// call costs nothing. A flat string is returned as it is.
    pub fn flatten(&self, mc: &Mutation<'_>) -> Result<RagwortString, Error> {
        let strings = Strings::new(mc);
        let flat = text::flatten(&strings, self.get(mc)?).map_err(Error::of)?;
        Ok(RagwortString::known(mc, flat.value())?)
    }

    /// Returns an iterator over the pieces of the string's text in order, without flattening a rope. A flat string is one piece.
    ///
    /// A piece that is text outside the arena is borrowed. A short piece is copied. An empty piece is skipped.
    pub fn pieces<'a, 'gc>(&self, mc: &'a Mutation<'gc>) -> Result<Pieces<'a, 'gc>, Error> {
        Ok(Pieces { strings: Strings::new(mc), pending: vec![self.get(mc)?] })
    }
}

/// The pieces of a string's text. See [`RagwortString::pieces`].
pub struct Pieces<'a, 'gc> {
    strings: Strings<'a, 'gc>,
    /// The parts of the rope still to read, the next one last. A rope is balanced, so the stack stays short.
    pending: Vec<Str<'gc>>,
}

impl<'gc> Iterator for Pieces<'_, 'gc> {
    type Item = Cow<'gc, str>;

    fn next(&mut self) -> Option<Cow<'gc, str>> {
        while let Some(string) = self.pending.pop() {
            match self.strings.view(string) {
                StrView::Flat { .. } => {
                    let piece = match self.strings.as_str(string) {
                        Some(borrowed) => Cow::Borrowed(borrowed),
                        None => Cow::Owned(text::to_string(&self.strings, string)),
                    };
                    if !piece.is_empty() {
                        return Some(piece);
                    }
                }
                StrView::Rope { left, right, .. } => self.pending.extend([right, left]),
            }
        }
        None
    }
}
