//! The reader turns source text into [`Syntax`] nodes. It builds the nodes from the tokens of
//! `ragwort-parser-scheme`.
//!
//! [`Reader`] builds [`Syntax`] objects in the arena. [`Reading`] builds the nodes of any [`Build`]. The expander builds its own tree that way,
//! so a form is not read into syntax objects first.
//!
//! The reader accepts the syntax of R7RS, and keywords as Racket writes them:
//!
//! - identifiers, including `|`-quoted identifiers
//! - lists in `()` or `[]`, with dotted tails as in `(a b . c)`
//! - vectors, written `#(a b)`
//! - the abbreviations `'`, `` ` ``, `,` and `,@`, and the syntax abbreviations `#'`, `` #` ``, `#,` and `#,@`
//! - literals: booleans, `#nil`, `#none`, numbers (including complex numbers), strings, characters,
//!   bytevectors written `#u8(1 2)`, and keywords written `#:name`
//! - tables written `{key value ...}`, which stand for `(rg/table (key value ...))`
//! - dotted names such as `a.b`, which stand for `(rg/intr table-ref a 'b)`. Every part must be non-empty, and a token that may be a
//!   number, such as `1.5` or `+inf.0`, is not split. `|a.b|` is a single identifier.
//! - interpolated strings written `#~"text {datum} text"`. Each `{}` holds one datum. The string stands for
//!   `(rg/interpolate ("text " datum " text"))`. In the text, `{{` and `}}` stand for one brace each. Without a `{}`, it is a plain string.
//! - notes written `#^(key datum) x` or `#^(key) x`, and `#^"text" x` for `#^(doc "text") x`. On an identifier the note is a part of the identifier. On any other datum it stands for
//!   `(rg/note (key datum) x)`.
//!
//! `;` line comments, nested `#| |#` block comments and `#;` datum comments are skipped. After
//! `#!fold-case`, identifiers, keywords and character names are read in lower case until `#!no-fold-case`.
//!
//! Datum labels, `#n=datum` and `#n#`, are not supported. They would let a short text stand for a datum that is exponentially
//! big when it is walked as a tree.
//!
//! Any other syntax is an [`ErrorKind::Unsupported`] error.
//!
//! Open lists are kept in vectors, not on the native stack, so deep nesting cannot overflow
//! the stack.

mod error;

#[cfg(test)]
#[path = "tests/reader.rs"]
mod tests;

pub use error::{ErrorKind, ReadError};


use ragwort_parser_scheme::{Bracket, LexError, Lexer, PieceEnd, Prefix, Token};

/// The form and the primitive that the reader writes for a dotted name: `a.b` reads as `(rg/intr table-ref a 'b)`.
const DOT: [&str; 2] = ["rg/intr", "table-ref"];

/// The form that the reader writes for a note on a datum that is no identifier, and the key of a note that is only a text.
const NOTE: [&str; 2] = ["rg/note", "doc"];

use ragwort_common_types::bytevector::Bytevectors;
use ragwort_common_types::gc::{Mutation, OutOfMemory, ScratchVec, Value};
use ragwort_common_types::kind::Basic;
use ragwort_common_types::num::{Complexes, Nums};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::syntax::{Abbreviation, Syntax, SyntaxKind, SyntaxMeta, SyntaxSession, SyntaxSource, SyntaxSpan};
use ragwort_common_types::vector::Vectors;

/// Builds the nodes of the data that a [`Reading`] reads. The reading builds the items of a list before the list.
pub trait Build<'gc> {
    type Node: Copy;

    fn identifier(&mut self, symbol: Symbol<'gc>, span: SyntaxSpan<'gc>) -> Result<Self::Node, OutOfMemory>;

    /// Builds a self-evaluating datum, such as a number, string, character or bytevector.
    fn literal(&mut self, value: Value<'gc>, span: SyntaxSpan<'gc>) -> Result<Self::Node, OutOfMemory>;

    /// Builds a list. `tail` is the tail of an improper list.
    fn list(&mut self, items: &[Self::Node], tail: Option<Self::Node>, span: SyntaxSpan<'gc>) -> Result<Self::Node, OutOfMemory>;

    fn vector(&mut self, items: &[Self::Node], span: SyntaxSpan<'gc>) -> Result<Self::Node, OutOfMemory>;

    /// Builds an abbreviation, such as `'datum`, around `datum`.
    fn abbreviation(&mut self, abbreviation: Abbreviation, datum: Self::Node, span: SyntaxSpan<'gc>) -> Result<Self::Node, OutOfMemory>;

    /// Returns whether `node` is a note: `(key)` or `(key datum)`, where `key` is an identifier.
    fn is_note(&self, node: Self::Node) -> bool;

    /// Returns the identifier `id` with `note` in front of its other notes, or `None` if `id` is no identifier.
    fn marked(&mut self, id: Self::Node, note: Self::Node) -> Result<Option<Self::Node>, OutOfMemory>;

    /// Returns the value of `node` if it is a literal.
    fn literal_value(&self, node: Self::Node) -> Option<Value<'gc>>;

    fn span(&self, node: Self::Node) -> SyntaxSpan<'gc>;
}

/// A construct that is open and not complete yet. A list, vector or bytevector waits for its closing bracket. A prefix or datum comment waits for its datum.
enum Open<N> {
    /// `items[first..]` holds the items read so far for this list.
    List { start: usize, close: Bracket, first: usize, tail: Tail<N>, shape: Shape },
    /// A quote or other abbreviation, which wraps the next datum.
    Prefix { start: usize, end: usize, abbreviation: Abbreviation },
    /// A `#^`, which waits for its note, and then for the datum that the note is on.
    Note { start: usize, end: usize, note: Option<N> },
    /// A `#;` comment, which discards the next datum.
    Skip { start: usize, end: usize },
    /// An interpolated string. `items[first..]` holds its pieces of text and the data of its holes so far. `holes` counts the holes.
    Interpolation { start: usize, first: usize, holes: u32, awaits: Awaits },
}

/// What an open interpolated string waits for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Awaits {
    /// The next piece of its text.
    Text,
    /// The datum in a hole.
    Datum,
    /// The `}` that closes a hole.
    Brace,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    List,
    Vector,
    Bytevector,
    /// The keys and values between `{` and `}`.
    Table,
}

#[derive(Clone, Copy)]
enum Tail<N> {
    None,
    /// A `.` was read at this byte offset, and the tail datum has not been read yet.
    Dot(usize),
    Datum(N),
}

/// Reads the data in a session's text one at a time, and builds their nodes with a [`Build`]. After an error, it returns no more data.
/// Every call to [`Reading::read`] must pass the same builder.
pub struct Reading<'a, 'gc, N> {
    mc: &'a Mutation<'gc>,
    strings: Strings<'a, 'gc>,
    nums: Nums<'a, 'gc>,
    symbols: Symbols<'gc>,
    source: SyntaxSource<'gc>,
    lexer: Lexer<'gc>,
    /// The byte offset where the current token ends.
    at: usize,
    /// The open constructs, innermost last. `open` and `items` are both charged to the arena's budget, so deep nesting cannot use
    /// more memory than the budget allows.
    open: ScratchVec<'gc, Open<N>>,
    /// The items of every open list. The items of an inner list follow the items of the list that encloses it.
    items: ScratchVec<'gc, N>,
}

impl<'a, 'gc, N: Copy> Reading<'a, 'gc, N> {
    /// Creates a reading of `session`'s text. Identifiers are interned in `symbols`.
    pub fn new(mc: &'a Mutation<'gc>, symbols: Symbols<'gc>, session: &SyntaxSession) -> Result<Self, ReadError> {
        let source = session.source(mc).map_err(|_| ReadError::new(ErrorKind::ForeignSession, 0, 0))?;
        let bytes = session.text(mc).map_err(|_| ReadError::new(ErrorKind::ForeignSession, 0, 0))?.bytes(mc);
        let text = std::str::from_utf8(bytes).map_err(|error| {
            let at = error.valid_up_to();
            ReadError::new(ErrorKind::InvalidUtf8, at, error.error_len().map_or(bytes.len(), |length| at + length))
        })?;
        Ok(Self {
            mc,
            strings: Strings::new(mc),
            nums: Nums::new(mc),
            symbols,
            source,
            lexer: Lexer::new(text),
            at: 0,
            open: ScratchVec::new(mc),
            items: ScratchVec::new(mc),
        })
    }

    /// Returns the next datum, or `None` at the end of the text. After an error, every later call returns `None`.
    pub fn read<B: Build<'gc, Node = N>>(&mut self, build: &mut B) -> Result<Option<N>, ReadError> {
        let read = self.read_datum(build);
        if read.is_err() {
            self.open.clear();
            self.items.clear();
            self.lexer.finish();
        }
        read
    }

    fn read_datum<B: Build<'gc, Node = N>>(&mut self, build: &mut B) -> Result<Option<N>, ReadError> {
        loop {
            if let Some(&Open::Interpolation { start, awaits, .. }) = self.open.last() {
                match awaits {
                    Awaits::Text => {
                        if let Some(done) = self.piece(build, start)? {
                            return Ok(Some(done));
                        }
                        continue;
                    }
                    Awaits::Brace => {
                        self.brace(start)?;
                        continue;
                    }
                    Awaits::Datum => {}
                }
            }
            let lexeme = self.lexer.next_token().map_err(lex_error)?;
            let Some(lexeme) = lexeme else { return self.end() };
            let start = lexeme.start;
            self.at = lexeme.end;
            let node = match lexeme.token {
                Token::Open(Bracket::Curly) => {
                    self.open_list(start, Bracket::Curly, Shape::Table)?;
                    continue;
                }
                Token::Open(close) => {
                    self.open_list(start, close, Shape::List)?;
                    continue;
                }
                Token::OpenVector => {
                    self.open_list(start, Bracket::Round, Shape::Vector)?;
                    continue;
                }
                Token::OpenBytevector => {
                    self.open_list(start, Bracket::Round, Shape::Bytevector)?;
                    continue;
                }
                Token::OpenInterpolation => {
                    self.push(Open::Interpolation { start, first: self.items.len(), holes: 0, awaits: Awaits::Text }, start)?;
                    continue;
                }
                Token::Close(close) => self.close(build, start, close)?,
                Token::Prefix(prefix) => {
                    self.push(Open::Prefix { start, end: self.at, abbreviation: abbreviation(prefix) }, start)?;
                    continue;
                }
                Token::DatumComment => {
                    self.push(Open::Skip { start, end: self.at }, start)?;
                    continue;
                }
                Token::Note => {
                    self.push(Open::Note { start, end: self.at, note: None }, start)?;
                    continue;
                }
                Token::Dot => {
                    self.dot(start)?;
                    continue;
                }
                Token::Boolean(boolean) => {
                    let value = if boolean {
                        Value::TRUE
                    } else {
                        Value::FALSE
                    };
                    self.literal(build, value, start)?
                }
                Token::Nil => self.literal(build, Value::NIL, start)?,
                Token::NoneValue => self.literal(build, Value::NONE, start)?,
                Token::Char(character) => self.literal(build, Value::char(character), start)?,
                Token::String(text) => {
                    let string = string::from_str(&self.strings, &text).map_err(|error| ReadError::new(error, start, self.at))?;
                    self.literal(build, string.value(), start)?
                }
                Token::Identifier(name) => self.identifier(build, &name, start)?,
                Token::Dotted(name) => self.dotted(build, &name, start)?,
                Token::Keyword(name) => {
                    let symbol = self.symbols.intern_str(&self.strings, &name).map_err(|error| ReadError::new(error, start, self.at))?;
                    let keyword = self.symbols.keyword(self.mc, symbol).map_err(|error| ReadError::new(error, start, self.at))?;
                    self.literal(build, keyword.value(self.mc), start)?
                }
                Token::Number(text) => {
                    let number = self.number(text, start)?.ok_or(ReadError::new(ErrorKind::BadNumber, start, self.at))?;
                    self.literal(build, number, start)?
                }
                Token::NumberOr { text, name } => match self.number(text, start)? {
                    Some(number) => self.literal(build, number, start)?,
                    None => self.identifier(build, &name, start)?,
                },
            };
            if let Some(done) = self.finish(build, node)? {
                return Ok(Some(done));
            }
        }
    }

    /// Reads the next piece of the text of the interpolated string that opened at `open`. If the piece ends the string, delivers the string's
    /// node to the constructs that enclose it, and returns the datum if it is at the top level.
    fn piece<B: Build<'gc, Node = N>>(&mut self, build: &mut B, open: usize) -> Result<Option<N>, ReadError> {
        let from = self.lexer.position();
        let piece = self.lexer.piece(open).map_err(lex_error)?;
        self.at = self.lexer.position();
        let Some(&Open::Interpolation { first, holes, .. }) = self.open.last() else { return Err(ReadError::new(ErrorKind::Unsupported, from, self.at)) };
        let text = if piece.text.is_empty() {
            None
        } else {
            Some(string::from_str(&self.strings, &piece.text).map_err(|error| ReadError::new(error, from, self.at))?.value())
        };
        if piece.end == PieceEnd::Close && holes == 0 {
            // A string without holes is a plain string. Its text is in one piece, or it is empty.
            self.open.pop();
            let text = match text {
                Some(text) => text,
                None => string::empty(&self.strings).map_err(|error| ReadError::new(error, open, self.at))?.value(),
            };
            let node = self.literal(build, text, open)?;
            return self.finish(build, node);
        }
        if let Some(text) = text {
            let node = self.literal(build, text, from)?;
            self.items.push(node).map_err(|error| ReadError::new(error, from, self.at))?;
        }
        if piece.end == PieceEnd::Hole {
            if let Some(Open::Interpolation { holes, awaits, .. }) = self.open.last_mut() {
                *holes += 1;
                *awaits = Awaits::Datum;
            }
            return Ok(None);
        }
        self.open.pop();
        let span = self.span(open);
        let list = build.list(&self.items[first..], None, span).map_err(|error| ReadError::new(error, open, self.at))?;
        let node = build.abbreviation(Abbreviation::Interpolate, list, span).map_err(|error| ReadError::new(error, open, self.at))?;
        self.items.truncate(first);
        self.finish(build, node)
    }

    /// Reads the `}` that closes a hole of the interpolated string that opened at `open`.
    fn brace(&mut self, open: usize) -> Result<(), ReadError> {
        let lexeme = self.lexer.next_token().map_err(lex_error)?;
        let Some(lexeme) = lexeme else { return Err(ReadError::new(ErrorKind::Unclosed, open, open + 3)) };
        if lexeme.token != Token::Close(Bracket::Curly) {
            return Err(ReadError::new(ErrorKind::UnclosedHole, lexeme.start, lexeme.end));
        }
        self.at = lexeme.end;
        if let Some(Open::Interpolation { awaits, .. }) = self.open.last_mut() {
            *awaits = Awaits::Text;
        }
        Ok(())
    }

    fn open_list(&mut self, start: usize, close: Bracket, shape: Shape) -> Result<(), ReadError> {
        self.push(Open::List { start, close, first: self.items.len(), tail: Tail::None, shape }, start)
    }

    fn push(&mut self, open: Open<N>, start: usize) -> Result<(), ReadError> {
        self.open.push(open).map_err(|error| ReadError::new(error, start, self.at))
    }

    fn number(&self, text: &str, start: usize) -> Result<Option<Value<'gc>>, ReadError> {
        let number = Complexes(&self.nums).parse(text).map_err(|error| ReadError::new(error, start, self.at))?;
        Ok(number.map(|parsed| parsed.value()))
    }

    fn identifier<B: Build<'gc, Node = N>>(&self, build: &mut B, name: &str, start: usize) -> Result<N, ReadError> {
        let symbol = self.symbols.intern_str(&self.strings, name).map_err(|error| ReadError::new(error, start, self.at))?;
        build.identifier(symbol, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))
    }

    /// Reads `name`, a name with dots inside it that starts at `start`: `a.b.c` as `(rg/intr table-ref (rg/intr table-ref a 'b) 'c)`. Each
    /// part is an identifier with a span of its own. Each read spans the name up to the end of its key.
    fn dotted<B: Build<'gc, Node = N>>(&self, build: &mut B, name: &str, start: usize) -> Result<N, ReadError> {
        let mut read = None;
        let mut from = start;
        for part in name.split('.') {
            // A folded name can differ in length from the text. The spans then stay inside the token.
            let to = (from + part.len()).min(self.at);
            let symbol = self.symbols.intern_str(&self.strings, part).map_err(|error| ReadError::new(error, start, self.at))?;
            let span = SyntaxSpan::new(self.mc, self.source, from.min(to) as u32, to as u32).expect("spans lie in the text");
            let part = build.identifier(symbol, span).map_err(|error| ReadError::new(error, start, self.at))?;
            read = Some(match read {
                None => part,
                Some(table) => {
                    let whole = SyntaxSpan::new(self.mc, self.source, start as u32, to as u32).expect("spans lie in the text");
                    let mut items = Vec::with_capacity(4);
                    for name in DOT {
                        let symbol = self.symbols.intern_str(&self.strings, name).map_err(|error| ReadError::new(error, start, self.at))?;
                        items.push(build.identifier(symbol, whole).map_err(|error| ReadError::new(error, start, self.at))?);
                    }
                    items.push(table);
                    items.push(build.abbreviation(Abbreviation::Quote, part, span).map_err(|error| ReadError::new(error, start, self.at))?);
                    build.list(&items, None, whole).map_err(|error| ReadError::new(error, start, self.at))?
                }
            });
            from = to + 1;
        }
        Ok(read.expect("a name has a part"))
    }

    fn dot(&mut self, at: usize) -> Result<(), ReadError> {
        let len = self.items.len();
        if let Some(Open::List { first, tail: tail @ Tail::None, shape: Shape::List, .. }) = self.open.last_mut()
            && len > *first
        {
            *tail = Tail::Dot(at);
            return Ok(());
        }
        Err(ReadError::new(ErrorKind::BadDot, at, at + 1))
    }

    /// Returns the node for the list, vector or bytevector that the closing `bracket` at `start` completes.
    fn close<B: Build<'gc, Node = N>>(&mut self, build: &mut B, start: usize, bracket: Bracket) -> Result<N, ReadError> {
        match self.open.pop() {
            Some(Open::List { start: open, close, first, tail, shape }) if close == bracket => {
                let tail = match tail {
                    Tail::None => None,
                    Tail::Datum(tail) => Some(tail),
                    Tail::Dot(dot) => return Err(ReadError::new(ErrorKind::BadDot, dot, dot + 1)),
                };
                let span = self.span(open);
                let items = &self.items[first..];
                let node = match shape {
                    Shape::List | Shape::Table => build.list(items, tail, span),
                    Shape::Vector => build.vector(items, span),
                    Shape::Bytevector => {
                        let bytes = bytes(build, items).map_err(|node| {
                            let span = build.span(node);
                            ReadError::new(ErrorKind::BadByte, span.start() as usize, span.end() as usize)
                        })?;
                        let bytevector = Bytevectors::new(self.mc).immutable_from_slice(&bytes).map_err(|error| ReadError::new(error, open, self.at))?;
                        build.literal(bytevector.value(self.mc), span)
                    }
                };
                let node = node.map_err(|error| ReadError::new(error, open, self.at))?;
                self.items.truncate(first);
                if shape == Shape::Table {
                    // The list of the keys and values is the datum of an abbreviation, as the datum after a `'` is.
                    return build.abbreviation(Abbreviation::Table, node, span).map_err(|error| ReadError::new(error, open, self.at));
                }
                Ok(node)
            }
            Some(Open::List { start: open, .. }) => {
                Err(ReadError::new(ErrorKind::Mismatched { open: open as u32 }, start, start + 1))
            }
            Some(Open::Interpolation { .. }) if bracket == Bracket::Curly => Err(ReadError::new(ErrorKind::EmptyHole, start, start + 1)),
            Some(Open::Interpolation { start: open, .. }) => {
                Err(ReadError::new(ErrorKind::Mismatched { open: open as u32 }, start, start + 1))
            }
            Some(Open::Prefix { start, end, .. } | Open::Note { start, end, .. } | Open::Skip { start, end }) => Err(ReadError::new(ErrorKind::EmptyQuote, start, end)),
            None => Err(ReadError::new(ErrorKind::UnexpectedClose, start, start + 1)),
        }
    }

    /// Delivers the finished datum `node` to the constructs that enclose it. Each enclosing prefix wraps it. An enclosing `#;` discards it,
    /// and an enclosing list takes it as an item or as its tail. Returns the datum if it is at the top level, and `None` otherwise.
    fn finish<B: Build<'gc, Node = N>>(&mut self, build: &mut B, mut node: N) -> Result<Option<N>, ReadError> {
        loop {
            match self.open.last_mut() {
                Some(&mut Open::Prefix { start, abbreviation, .. }) => {
                    self.open.pop();
                    node = build.abbreviation(abbreviation, node, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))?;
                }
                Some(&mut Open::Note { start, end, note: None }) => {
                    let read = self.note(build, node)?;
                    self.open.pop();
                    return self.push(Open::Note { start, end, note: Some(read) }, start).map(|()| None);
                }
                Some(&mut Open::Note { start, note: Some(note), .. }) => {
                    self.open.pop();
                    node = match build.marked(node, note).map_err(|error| ReadError::new(error, start, self.at))? {
                        Some(marked) => marked,
                        None => {
                            let form = self.identifier(build, NOTE[0], start)?;
                            build.list(&[form, note, node], None, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))?
                        }
                    };
                }
                Some(Open::Skip { .. }) => {
                    self.open.pop();
                    return Ok(None);
                }
                Some(Open::Interpolation { awaits, .. }) => {
                    *awaits = Awaits::Brace;
                    let span = build.span(node);
                    self.items.push(node).map_err(|error| ReadError::new(error, span.start() as usize, span.end() as usize))?;
                    return Ok(None);
                }
                Some(Open::List { tail, .. }) => {
                    match *tail {
                        Tail::None => {}
                        Tail::Dot(_) => {
                            *tail = Tail::Datum(node);
                            return Ok(None);
                        }
                        Tail::Datum(_) => {
                            let span = build.span(node);
                            return Err(ReadError::new(ErrorKind::BadDot, span.start() as usize, span.end() as usize));
                        }
                    }
                    let span = build.span(node);
                    self.items.push(node).map_err(|error| ReadError::new(error, span.start() as usize, span.end() as usize))?;
                    return Ok(None);
                }
                None => return Ok(Some(node)),
            }
        }
    }

    /// Returns the note that `node`, the datum after a `#^`, writes.
    fn note<B: Build<'gc, Node = N>>(&self, build: &mut B, node: N) -> Result<N, ReadError> {
        let span = build.span(node);
        let (start, end) = (span.start() as usize, span.end() as usize);
        if build.literal_value(node).is_some_and(|value| matches!(Basic::of(value), Basic::String)) {
            let symbol = self.symbols.intern_str(&self.strings, NOTE[1]).map_err(|error| ReadError::new(error, start, end))?;
            let key = build.identifier(symbol, span).map_err(|error| ReadError::new(error, start, end))?;
            return build.list(&[key, node], None, span).map_err(|error| ReadError::new(error, start, end));
        }
        if build.is_note(node) {
            Ok(node)
        } else {
            Err(ReadError::new(ErrorKind::BadNote, start, end))
        }
    }

    /// Handles the end of the text. Returns `None` at the top level. Fails if a list is still open, or if a prefix or `#;` has no datum after it.
    fn end(&self) -> Result<Option<N>, ReadError> {
        match self.open.last() {
            None => Ok(None),
            Some(&Open::List { start, .. }) => Err(ReadError::new(ErrorKind::Unclosed, start, start + 1)),
            Some(&Open::Interpolation { start, .. }) => Err(ReadError::new(ErrorKind::Unclosed, start, start + 3)),
            Some(&(Open::Prefix { start, end, .. } | Open::Note { start, end, .. } | Open::Skip { start, end })) => Err(ReadError::new(ErrorKind::EmptyQuote, start, end)),
        }
    }

    fn literal<B: Build<'gc, Node = N>>(&self, build: &mut B, value: Value<'gc>, start: usize) -> Result<N, ReadError> {
        build.literal(value, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))
    }

    /// Returns the span from `start` to the end of the current token.
    fn span(&self, start: usize) -> SyntaxSpan<'gc> {
        SyntaxSpan::new(self.mc, self.source, start as u32, self.at as u32).expect("spans lie in the text")
    }
}

/// Returns the bytes of a bytevector whose items are `items`. Fails with the first item that is not an exact integer from 0 to 255.
fn bytes<'gc, B: Build<'gc>>(build: &B, items: &[B::Node]) -> Result<Vec<u8>, B::Node> {
    let mut bytes = Vec::with_capacity(items.len());
    for &item in items {
        let byte = build.literal_value(item).and_then(|value| value.as_fixnum()).and_then(|number| u8::try_from(number).ok());
        bytes.push(byte.ok_or(item)?);
    }
    Ok(bytes)
}

fn lex_error(error: LexError) -> ReadError {
    ReadError::new(error.kind, error.start, error.end)
}

/// Returns the [`Abbreviation`] that the token `prefix` stands for.
fn abbreviation(prefix: Prefix) -> Abbreviation {
    match prefix {
        Prefix::Quote => Abbreviation::Quote,
        Prefix::Quasiquote => Abbreviation::Quasiquote,
        Prefix::Unquote => Abbreviation::Unquote,
        Prefix::UnquoteSplicing => Abbreviation::UnquoteSplicing,
        Prefix::Syntax => Abbreviation::Syntax,
        Prefix::Quasisyntax => Abbreviation::Quasisyntax,
        Prefix::Unsyntax => Abbreviation::Unsyntax,
        Prefix::UnsyntaxSplicing => Abbreviation::UnsyntaxSplicing,
    }
}

/// Builds [`Syntax`] objects in the arena.
pub struct Syntaxes<'a, 'gc> {
    mc: &'a Mutation<'gc>,
    pairs: Pairs<'a, 'gc>,
    /// Nodes built by the reader have no lexical context and no expansion origin. So all nodes of one kind share one [`SyntaxMeta`].
    identifier: SyntaxMeta<'gc>,
    literal: SyntaxMeta<'gc>,
    list: SyntaxMeta<'gc>,
    vector: SyntaxMeta<'gc>,
    /// The metadata for each [`Abbreviation`], in the order of `Abbreviation::ALL`.
    abbreviations: Vec<SyntaxMeta<'gc>>,
}

impl<'a, 'gc> Syntaxes<'a, 'gc> {
    pub fn new(mc: &'a Mutation<'gc>) -> Result<Self, OutOfMemory> {
        let mut abbreviations = Vec::with_capacity(Abbreviation::ALL.len());
        for &kind in Abbreviation::ALL {
            abbreviations.push(meta(mc, SyntaxKind::Abbreviation(kind))?);
        }
        Ok(Self {
            mc,
            pairs: Pairs::new(mc),
            identifier: meta(mc, SyntaxKind::Identifier)?,
            literal: meta(mc, SyntaxKind::Literal)?,
            list: meta(mc, SyntaxKind::List)?,
            vector: meta(mc, SyntaxKind::Vector)?,
            abbreviations,
        })
    }
}

fn meta<'gc>(mc: &Mutation<'gc>, kind: SyntaxKind) -> Result<SyntaxMeta<'gc>, OutOfMemory> {
    SyntaxMeta::new(mc, kind, None, None)
}

impl<'gc> Build<'gc> for Syntaxes<'_, 'gc> {
    type Node = Syntax<'gc>;

    fn identifier(&mut self, symbol: Symbol<'gc>, span: SyntaxSpan<'gc>) -> Result<Syntax<'gc>, OutOfMemory> {
        Syntax::new(self.mc, symbol.value(self.mc), span, Some(self.identifier))
    }

    fn literal(&mut self, value: Value<'gc>, span: SyntaxSpan<'gc>) -> Result<Syntax<'gc>, OutOfMemory> {
        Syntax::new(self.mc, value, span, Some(self.literal))
    }

    fn list(&mut self, items: &[Syntax<'gc>], tail: Option<Syntax<'gc>>, span: SyntaxSpan<'gc>) -> Result<Syntax<'gc>, OutOfMemory> {
        let mc = self.mc;
        let tail = match tail {
            Some(tail) => tail.value(mc),
            None => Value::NULL,
        };
        let list = self.pairs.list_with_tail(items.iter().map(|item| item.value(mc)), tail)?;
        Syntax::new(mc, list, span, Some(self.list))
    }

    fn vector(&mut self, items: &[Syntax<'gc>], span: SyntaxSpan<'gc>) -> Result<Syntax<'gc>, OutOfMemory> {
        let mc = self.mc;
        let vector = Vectors::new(mc).immutable_with(items.len(), |index| items[index].value(mc))?;
        Syntax::new(mc, vector.value(mc), span, Some(self.vector))
    }

    fn abbreviation(&mut self, abbreviation: Abbreviation, datum: Syntax<'gc>, span: SyntaxSpan<'gc>) -> Result<Syntax<'gc>, OutOfMemory> {
        Syntax::new(self.mc, datum.value(self.mc), span, Some(self.abbreviations[abbreviation as usize]))
    }

    fn is_note(&self, node: Syntax<'gc>) -> bool {
        let Some(key) = Pair::of(node.datum(self.mc)).filter(|_| node.kind(self.mc) == Some(SyntaxKind::List)) else { return false };
        let is_key = Syntax::of(key.head(self.mc)).is_some_and(|key| key.kind(self.mc) == Some(SyntaxKind::Identifier));
        let rest = key.tail(self.mc);
        is_key && (rest == Value::NULL || Pair::of(rest).is_some_and(|rest| rest.tail(self.mc) == Value::NULL))
    }

    fn marked(&mut self, id: Syntax<'gc>, note: Syntax<'gc>) -> Result<Option<Syntax<'gc>>, OutOfMemory> {
        if id.kind(self.mc) != Some(SyntaxKind::Identifier) {
            return Ok(None);
        }
        let notes = self.pairs.cons(note.value(self.mc), id.notes(self.mc))?.value(self.mc);
        id.with_notes(self.mc, notes).map(Some)
    }

    fn literal_value(&self, node: Syntax<'gc>) -> Option<Value<'gc>> {
        if node.kind(self.mc) == Some(SyntaxKind::Literal) {
            Some(node.datum(self.mc))
        } else {
            None
        }
    }

    fn span(&self, node: Syntax<'gc>) -> SyntaxSpan<'gc> {
        node.span(self.mc)
    }
}

/// Reads the data in a session's text one at a time as [`Syntax`] objects. It is also an iterator. After an error, the reader returns no more data.
pub struct Reader<'a, 'gc> {
    reading: Reading<'a, 'gc, Syntax<'gc>>,
    syntaxes: Syntaxes<'a, 'gc>,
}

impl<'a, 'gc> Reader<'a, 'gc> {
    /// Creates a reader of `session`'s text. Identifiers are interned in `symbols`.
    pub fn new(mc: &'a Mutation<'gc>, symbols: Symbols<'gc>, session: &SyntaxSession) -> Result<Self, ReadError> {
        let reading = Reading::new(mc, symbols, session)?;
        let syntaxes = Syntaxes::new(mc).map_err(|error| ReadError::new(error, 0, 0))?;
        Ok(Self { reading, syntaxes })
    }

    /// Returns the next datum, or `None` at the end of the text. After an error, every later call returns `None`.
    pub fn read(&mut self) -> Result<Option<Syntax<'gc>>, ReadError> {
        self.reading.read(&mut self.syntaxes)
    }
}

impl<'gc> Iterator for Reader<'_, 'gc> {
    type Item = Result<Syntax<'gc>, ReadError>;

    fn next(&mut self) -> Option<Self::Item> {
        self.read().transpose()
    }
}

/// Reads every datum in `session`'s text. Identifiers are interned in `symbols`.
pub fn read_all<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, session: &SyntaxSession) -> Result<Vec<Syntax<'gc>>, ReadError> {
    Reader::new(mc, symbols, session)?.collect()
}
