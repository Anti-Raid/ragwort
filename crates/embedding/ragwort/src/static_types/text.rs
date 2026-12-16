//! Reading the text of a [`RagwortString`] handle.
//!
//! The arena keeps a string in one of two forms, and each is read differently:
//!
//! - A long string is text outside the arena. [`RagwortString::text`] borrows it without a copy.
//! - A short string, of up to [`SHORT_TEXT`] bytes, is packed into words of the arena. It is not one run of bytes, so it is copied
//!   into a [`TextBuffer`].
//!
//! Nothing here charges fuel. A host function that reads text for a program charges for its length, as the intrinsics do.

use ragwort_common_types::gc::Mutation;
use ragwort_common_types::string::{self as text, Strings};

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

    /// Returns the text of the string. A long string is borrowed where it is, and a short string is copied into `buffer`.
    pub fn text<'a, 'gc: 'a>(&self, mc: &'a Mutation<'gc>, buffer: &'a mut TextBuffer) -> Result<&'a str, Error> {
        let strings = Strings::new(mc);
        let string = self.get(mc)?;
        if let Some(borrowed) = strings.as_str(string) {
            return Ok(borrowed);
        }
        if let Some(length) = text::copy_utf8(&strings, string, &mut buffer.short)
            && let Ok(copied) = std::str::from_utf8(&buffer.short[..length])
        {
            return Ok(copied);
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
}
