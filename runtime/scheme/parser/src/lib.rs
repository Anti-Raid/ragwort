//! Arena-free R7RS Scheme lexer.
//!
//! Decodes string and `|`-quoted identifier escapes, skips `;` line comments and nested `#| |#`
//! block comments, and applies `#!fold-case` / `#!no-fold-case` directives.
//!
//! - `#~"` opens an interpolated string (e.g. `#~"hello {name}"`); text segments are read via
//!   [`Lexer::piece`] with `{{`/`}}` as escaped braces, and holes are lexed normally.
//!
//! - `#^` starts a property on the next datum (e.g. `#^(type Int) n`).
//!
//! Bracket matching and datum construction are handled by the reader.

#[cfg(test)]
#[path = "tests/lexer.rs"]
mod tests;

use std::borrow::Cow;
use std::fmt;

fn is_space(byte: u8) -> bool {
    const SPACES: u64 = 1 << b' ' | 1 << b'\t' | 1 << b'\n' | 1 << b'\r' | 1 << 0x0b | 1 << 0x0c;
    byte < 64 && SPACES >> byte & 1 != 0
}

/// Lookup table of identifier-terminating bytes. See [`ends_name`].
const ENDS_NAME: [bool; 256] = byte_set(b" \t\n\r\x0b\x0c()[]{}\"';`,|");

/// Builds a byte lookup table (faster than `matches!`; uses `while` since `for` is disallowed in `const fn`).
const fn byte_set(bytes: &[u8]) -> [bool; 256] {
    let mut set = [false; 256];
    let mut i = 0;
    while i < bytes.len() {
        set[bytes[i] as usize] = true;
        i += 1;
    }
    set
}

/// Returns `true` if `byte` terminates an identifier (whitespace, brackets, braces, quotes, `;`, `,`, or `|`).
pub fn ends_name(byte: u8) -> bool {
    ENDS_NAME[byte as usize]
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bracket {
    /// `(` and `)`.
    Round,
    /// `[` and `]`.
    Square,
    /// `{` and `}` (table literals).
    Curly,
}

/// Abbreviation prefix for a two-element list (e.g. `'x` -> `(quote x)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prefix {
    /// `'`
    Quote,
    /// `` ` ``
    Quasiquote,
    /// `,`
    Unquote,
    /// `,@`
    UnquoteSplicing,
    /// `#'`
    Syntax,
    /// `` #` ``
    Quasisyntax,
    /// `#,`
    Unsyntax,
    /// `#,@`
    UnsyntaxSplicing,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Token<'a> {
    Open(Bracket),
    /// `#(`, closed by `)`.
    OpenVector,
    /// `#u8(`, closed by `)`.
    OpenBytevector,
    /// `#~"`, opening an interpolated string (text pieces are read via [`Lexer::piece`]).
    OpenInterpolation,
    Close(Bracket),
    Prefix(Prefix),
    /// `#;`, commenting out the following datum.
    DatumComment,
    /// `#^`, followed by a property and the datum that the property is on.
    Property,
    /// Standalone `.` separating a dotted list tail.
    Dot,
    Boolean(bool),
    /// `#nil` (absence of a value).
    Nil,
    /// `#none` (explicit "none" value).
    NoneValue,
    Char(char),
    String(Cow<'a, str>),
    Identifier(Cow<'a, str>),
    /// Dotted identifier such as `a.b`, read as `(rg/intr table-ref a 'b)`. See [`is_dotted`].
    Dotted(Cow<'a, str>),
    /// `#:name` keyword.
    Keyword(Cow<'a, str>),
    /// Token that must parse as a number (starts numerically per [`starts_numeric`] or has a `#` radix/exactness prefix).
    Number(&'a str),
    /// Ambiguous token parsed as a number if valid (e.g. `+i`, `-inf.0`), otherwise as identifier `name` (e.g. `+inf.0x`).
    NumberOr { text: &'a str, name: Cow<'a, str> },
}

/// A token with its source byte range `start..end`.
#[derive(Clone, PartialEq, Debug)]
pub struct Lexeme<'a> {
    pub token: Token<'a>,
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// Input ended inside a string, `|`-quoted identifier, or block comment; range points to the opening delimiter.
    Unclosed,
    /// Unsupported syntax (e.g. an unrecognized `#` form).
    Unsupported,
    /// Unknown character name after `#\`.
    BadChar,
    /// Invalid backslash escape in a string or `|`-quoted identifier.
    BadEscape,
    /// Unmatched `}` inside an interpolated string.
    LoneBrace,
}

/// Text segment of an interpolated string, returned by [`Lexer::piece`].
#[derive(Clone, PartialEq, Debug)]
pub struct Piece<'a> {
    /// Decoded text with escapes resolved and doubled braces collapsed.
    pub text: Cow<'a, str>,
    pub end: PieceEnd,
}

/// Delimiter that terminated a [`Piece`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PieceEnd {
    /// Opening `{` of an interpolation hole (followed by a datum and `}`).
    Hole,
    /// Closing `"` of the interpolated string.
    Close,
}

/// Lexical error with its source byte range `start..end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LexError {
    pub kind: ErrorKind,
    pub start: usize,
    pub end: usize,
}

impl fmt::Display for LexError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let what = match self.kind {
            ErrorKind::Unclosed => "unclosed string or comment",
            ErrorKind::Unsupported => "unsupported syntax",
            ErrorKind::BadChar => "unknown character name",
            ErrorKind::BadEscape => "unknown escape sequence",
            ErrorKind::LoneBrace => "unmatched } in interpolated string (write }} for a brace)",
        };
        write!(formatter, "{what} at bytes {}..{}", self.start, self.end)
    }
}

impl std::error::Error for LexError {}

/// Streaming Scheme lexer (also implements [`Iterator`]).
pub struct Lexer<'a> {
    text: &'a str,
    at: usize,
    /// Whether `#!fold-case` is active.
    fold: bool,
}

impl<'a> Lexer<'a> {
    pub fn new(text: &'a str) -> Self {
        Self { text, at: 0, fold: false }
    }

    /// Returns the current byte offset in the input.
    pub fn position(&self) -> usize {
        self.at
    }

    /// Advances to the end of the input so no further tokens are produced.
    pub fn finish(&mut self) {
        self.at = self.text.len();
    }

    fn error(&self, kind: ErrorKind, start: usize, end: usize) -> LexError {
        LexError { kind, start, end }
    }

    /// Returns the next token, or `None` at the end of the text.
    #[inline]
    pub fn next_token(&mut self) -> Result<Option<Lexeme<'a>>, LexError> {
        loop {
            self.skip_space()?;
            let start = self.at;
            let Some(&byte) = self.text.as_bytes().get(start) else { return Ok(None) };
            self.at += 1;
            let token = match byte {
                b'(' => Token::Open(Bracket::Round),
                b'[' => Token::Open(Bracket::Square),
                b')' => Token::Close(Bracket::Round),
                b']' => Token::Close(Bracket::Square),
                b'{' => Token::Open(Bracket::Curly),
                b'}' => Token::Close(Bracket::Curly),
                b'\'' | b'`' | b',' => Token::Prefix(self.prefix(byte, [Prefix::Quote, Prefix::Quasiquote, Prefix::Unquote, Prefix::UnquoteSplicing])),
                b'"' => Token::String(self.quoted(start, '"')?),
                b'|' => Token::Identifier(self.quoted(start, '|')?),
                b'#' => match self.hash(start)? {
                    Some(token) => token,
                    None => continue,
                },
                _ => {
                    self.at = self.name_end(start);
                    self.atom(start)
                }
            };
            return Ok(Some(Lexeme { token, start, end: self.at }));
        }
    }

    /// Returns the byte offset of the next delimiter after `start`, or end of input.
    #[inline]
    fn name_end(&self, start: usize) -> usize {
        let rest = &self.text.as_bytes()[start..];
        start + rest.iter().position(|&byte| ENDS_NAME[byte as usize]).unwrap_or(rest.len())
    }

    #[inline]
    fn skip_space(&mut self) -> Result<(), LexError> {
        let bytes = self.text.as_bytes();
        while let Some(&byte) = bytes.get(self.at) {
            if is_space(byte) {
                self.at += 1;
            } else if byte == b';' {
                self.at = bytes[self.at..].iter().position(|&byte| byte == b'\n').map_or(bytes.len(), |offset| self.at + offset + 1);
            } else if byte == b'#' && bytes.get(self.at + 1) == Some(&b'|') {
                self.block_comment()?;
            } else {
                break;
            }
        }
        Ok(())
    }

    /// Skips a nested `#| ... |#` block comment.
    fn block_comment(&mut self) -> Result<(), LexError> {
        let (bytes, start) = (self.text.as_bytes(), self.at);
        let (mut depth, mut at) = (0usize, start);
        while at + 1 < bytes.len() {
            match (bytes[at], bytes[at + 1]) {
                (b'#', b'|') => (depth, at) = (depth + 1, at + 2),
                (b'|', b'#') => {
                    (depth, at) = (depth - 1, at + 2);
                    if depth == 0 {
                        self.at = at;
                        return Ok(());
                    }
                }
                _ => at += 1,
            }
        }
        Err(self.error(ErrorKind::Unclosed, start, start + 2))
    }

    /// Consumes an abbreviation prefix (`'`, `` ` ``, `,`, or `,@`) mapped through `which`.
    fn prefix(&mut self, byte: u8, which: [Prefix; 4]) -> Prefix {
        match byte {
            b'\'' => which[0],
            b'`' => which[1],
            _ if self.text.as_bytes().get(self.at) == Some(&b'@') => {
                self.at += 1;
                which[3]
            }
            _ => which[2],
        }
    }

    /// Lexes a `#`-prefixed token starting at `start`, returning `None` for directives.
    fn hash(&mut self, start: usize) -> Result<Option<Token<'a>>, LexError> {
        let rest = &self.text.as_bytes()[self.at..];
        let (token, len) = match *rest {
            [byte @ (b'\'' | b'`' | b','), ..] => {
                self.at += 1;
                return Ok(Some(Token::Prefix(self.prefix(byte, [Prefix::Syntax, Prefix::Quasisyntax, Prefix::Unsyntax, Prefix::UnsyntaxSplicing]))));
            }
            [b'(', ..] => (Token::OpenVector, 1),
            [b'~', b'"', ..] => (Token::OpenInterpolation, 2),
            [b'u' | b'U', b'8', b'(', ..] => (Token::OpenBytevector, 3),
            [b';', ..] => (Token::DatumComment, 1),
            [b'^', ..] => (Token::Property, 1),
            [b'\\', ..] => return self.character(start).map(Some),
            [b':', ..] => return self.keyword(start).map(Some),
            _ => return self.hash_name(start),
        };
        self.at += len;
        Ok(Some(token))
    }

    /// Lexes a `#`-prefixed literal, directive, or prefixed number starting at `start`, returning `None` for directives.
    fn hash_name(&mut self, start: usize) -> Result<Option<Token<'a>>, LexError> {
        self.at = self.name_end(self.at);
        let token = &self.text[start..self.at];
        fn is(token: &str, names: &[&str]) -> bool {
            names.iter().any(|name| token.eq_ignore_ascii_case(name))
        }
        if is(token, &["#!fold-case", "#!no-fold-case"]) {
            self.fold = token.len() == "#!fold-case".len();
            return Ok(None);
        }
        let token = if is(token, &["#t", "#true"]) {
            Token::Boolean(true)
        } else if is(token, &["#f", "#false"]) {
            Token::Boolean(false)
        } else if is(token, &["#nil"]) {
            Token::Nil
        } else if is(token, &["#none"]) {
            Token::NoneValue
        } else if matches!(token.as_bytes()[1..].first(), Some(b'x' | b'X' | b'b' | b'B' | b'o' | b'O' | b'd' | b'D' | b'e' | b'E' | b'i' | b'I')) {
            Token::Number(token)
        } else {
            return Err(self.error(ErrorKind::Unsupported, start, self.at));
        };
        Ok(Some(token))
    }

    /// Lexes a `#:` keyword starting at `start` (plain or `|`-quoted).
    fn keyword(&mut self, start: usize) -> Result<Token<'a>, LexError> {
        let from = start + 2;
        if self.text.as_bytes().get(from) == Some(&b'|') {
            self.at = from + 1;
            return Ok(Token::Keyword(self.quoted(from, '|')?));
        }
        self.at = self.name_end(from);
        if self.at == from {
            return Err(self.error(ErrorKind::Unsupported, start, self.at));
        }
        let name = &self.text[from..self.at];
        let folded = if self.fold {
            Cow::Owned(name.to_lowercase())
        } else {
            Cow::Borrowed(name)
        };
        Ok(Token::Keyword(folded))
    }

    /// Lexes a `#\` character literal starting at `start`.
    fn character(&mut self, start: usize) -> Result<Token<'a>, LexError> {
        let from = start + 2;
        let Some(first) = self.text[from..].chars().next() else { return Err(self.error(ErrorKind::BadChar, start, from)) };
        self.at = from + first.len_utf8();
        if first.is_alphanumeric() {
            self.at = self.name_end(self.at);
        }
        let folded = if self.fold && self.at - from > first.len_utf8() {
            Some(self.text[from..self.at].to_lowercase())
        } else {
            None
        };
        let name = folded.as_deref().unwrap_or(&self.text[from..self.at]);
        let character = match name {
            _ if name.len() == first.len_utf8() => Some(first),
            _ => named_char(name),
        };
        character.map(Token::Char).ok_or(self.error(ErrorKind::BadChar, start, self.at))
    }

    /// Lexes a `quote`-delimited string or `|`-quoted identifier starting at `start`, borrowing when unescaped.
    fn quoted(&mut self, start: usize, quote: char) -> Result<Cow<'a, str>, LexError> {
        Ok(self.text_until(start, quote, false)?.text)
    }

    /// Reads the next text segment of an interpolated string opened at `start`, stopping at `{` or closing `"`. Unclosed errors point to `start`.
    pub fn piece(&mut self, start: usize) -> Result<Piece<'a>, LexError> {
        self.text_until(start, '"', true)
    }

    /// Reads text up to closing `quote` (or an unescaped `{` when `holes` is true).
    fn text_until(&mut self, start: usize, quote: char, holes: bool) -> Result<Piece<'a>, LexError> {
        let text = self.text;
        let bytes = text.as_bytes();
        let from = self.at;
        let plain = bytes[from..].iter().position(|&byte| byte == quote as u8 || byte == b'\\' || (holes && (byte == b'{' || byte == b'}')));
        if let Some(length) = plain {
            let end = match (bytes[from + length], bytes.get(from + length + 1)) {
                (byte, _) if byte == quote as u8 => Some(PieceEnd::Close),
                (b'{', next) if next != Some(&b'{') => Some(PieceEnd::Hole),
                _ => None,
            };
            if let Some(end) = end {
                self.at = from + length + 1;
                return Ok(Piece { text: Cow::Borrowed(&text[from..from + length]), end });
            }
        }
        // Unclosed error span covers the opening delimiter (`"`, `|`, or `#~"`).
        let opening = if holes {
            3
        } else {
            1
        };
        let unclosed = LexError { kind: ErrorKind::Unclosed, start, end: start + opening };
        let mut out = String::new();
        let mut chars = text[from..].char_indices().map(|(offset, character)| (from + offset, character)).peekable();
        let (end, stop) = loop {
            let Some((at, character)) = chars.next() else { return Err(unclosed) };
            match character {
                _ if character == quote => break (at + 1, PieceEnd::Close),
                '{' if holes => {
                    if chars.next_if(|&(_, character)| character == '{').is_none() {
                        break (at + 1, PieceEnd::Hole);
                    }
                    out.push('{');
                }
                '}' if holes => {
                    if chars.next_if(|&(_, character)| character == '}').is_none() {
                        return Err(self.error(ErrorKind::LoneBrace, at, at + 1));
                    }
                    out.push('}');
                }
                '\\' => {
                    let Some((next, escape)) = chars.next() else { return Err(unclosed) };
                    match escape {
                        'a' => out.push('\x07'),
                        'b' => out.push('\x08'),
                        't' => out.push('\t'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        'e' => out.push('\x1b'),
                        'f' => out.push('\x0c'),
                        'v' => out.push('\x0b'),
                        '0' => out.push('\0'),
                        '"' | '\\' | '|' => out.push(escape),
                        'x' => {
                            let digits: String = std::iter::from_fn(|| chars.next_if(|&(_, character)| character.is_ascii_hexdigit()).map(|(_, character)| character)).collect();
                            let semicolon = chars.next_if(|&(_, character)| character == ';');
                            let to = semicolon.map_or(next + 1 + digits.len(), |(position, _)| position + 1);
                            let character = u32::from_str_radix(&digits, 16).ok().and_then(char::from_u32).filter(|_| semicolon.is_some());
                            out.push(character.ok_or(self.error(ErrorKind::BadEscape, at, to))?);
                        }
                        // Line continuation: drop backslash, trailing spaces/tabs, one newline, and leading spaces/tabs.
                        ' ' | '\t' | '\n' | '\r' if quote == '"' => {
                            let mut escape = escape;
                            while escape == ' ' || escape == '\t' {
                                match chars.next() {
                                    Some((_, character)) => escape = character,
                                    None => return Err(unclosed),
                                }
                            }
                            match escape {
                                '\r' => _ = chars.next_if(|&(_, character)| character == '\n'),
                                '\n' => {}
                                _ => return Err(self.error(ErrorKind::BadEscape, at, next + 1)),
                            }
                            while chars.next_if(|&(_, character)| character == ' ' || character == '\t').is_some() {}
                        }
                        _ => return Err(self.error(ErrorKind::BadEscape, at, next + escape.len_utf8())),
                    }
                }
                character => out.push(character),
            }
        };
        self.at = end;
        Ok(Piece { text: Cow::Owned(out), end: stop })
    }

    /// Classifies the atom spanning `start..self.at` as a dot, number, dotted name, or identifier.
    #[inline]
    fn atom(&self, start: usize) -> Token<'a> {
        let token = &self.text[start..self.at];
        if token == "." {
            return Token::Dot;
        }
        // Numerically prefixed tokens must be numbers; `±i`/`±inf.0`/`±nan.0` prefixes may fall back to identifiers.
        if starts_numeric(token) {
            return Token::Number(token);
        }
        let name = if self.fold {
            Cow::Owned(token.to_lowercase())
        } else {
            Cow::Borrowed(token)
        };
        if might_be_number(token) {
            Token::NumberOr { text: token, name }
        } else if is_dotted(token) {
            Token::Dotted(name)
        } else {
            Token::Identifier(name)
        }
    }
}

/// Returns `true` if `token` is a dotted identifier with non-empty segments (e.g. `a.b.c`, not `...`, `a.`, or `.a`).
#[inline]
pub fn is_dotted(token: &str) -> bool {
    token.contains('.') && token.split('.').all(|part| !part.is_empty())
}

/// Returns `true` if `token` starts unambiguously like a number (optional sign and/or `.` followed by a digit).
#[inline]
pub fn starts_numeric(token: &str) -> bool {
    matches!(token.as_bytes(), [b'0'..=b'9', ..] | [b'+' | b'-' | b'.', b'0'..=b'9', ..] | [b'+' | b'-', b'.', b'0'..=b'9', ..])
}

/// Returns `true` if `token` is `±i` or starts with `±inf.0` or `±nan.0` (potentially a number or identifier).
#[inline]
pub fn might_be_number(token: &str) -> bool {
    let after_sign = token.strip_prefix(['+', '-']).unwrap_or("");
    fn special(after_sign: &str, name: &str) -> bool {
        after_sign.get(..name.len()).is_some_and(|prefix| prefix.eq_ignore_ascii_case(name))
    }
    after_sign.eq_ignore_ascii_case("i") || special(after_sign, "inf.0") || special(after_sign, "nan.0")
}

/// Resolves a `#\` character name (e.g. `space`) or hex scalar (`x...` / `u...`).
pub fn named_char(name: &str) -> Option<char> {
    match name {
        "alarm" => Some('\x07'),
        "backspace" => Some('\x08'),
        "delete" | "rubout" => Some('\x7f'),
        "escape" => Some('\x1b'),
        "newline" | "linefeed" => Some('\n'),
        "null" | "nul" => Some('\0'),
        "return" => Some('\r'),
        "space" => Some(' '),
        "tab" => Some('\t'),
        "vtab" => Some('\x0b'),
        "page" => Some('\x0c'),
        _ => name.strip_prefix(['x', 'u']).and_then(|digits| u32::from_str_radix(digits, 16).ok().and_then(char::from_u32)),
    }
}

impl<'a> Iterator for Lexer<'a> {
    type Item = Result<Lexeme<'a>, LexError>;

    fn next(&mut self) -> Option<Self::Item> {
        self.next_token().transpose()
    }
}
