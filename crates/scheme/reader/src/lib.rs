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
//! - dotted names such as `a.b.c`, which stand for `(rg/dot a b c)`. Every part must be non-empty, and a token that may be a
//!   number, such as `1.5` or `+inf.0`, is not split. `|a.b|` is a single identifier.
//! - interpolated strings written `#~"text {datum} text"`. Each `{}` holds one datum. The string stands for
//!   `(%string-interpolate ("text " datum " text"))`. In the text, `{{` and `}}` stand for one brace each. Without a `{}`, it is a plain string.
//!
//! `;` line comments, nested `#| |#` block comments and `#;` datum comments are skipped. After
//! `#!fold-case`, identifiers, keywords and character names are read in lower case until `#!no-fold-case`.
//!
//! `#n=datum` labels a datum. A later `#n#` in the same top-level datum is the same node.
//! A label cannot be referenced inside the datum that it labels, because no later stage accepts cyclic syntax.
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

use std::collections::HashMap;

use ragwort_parser_scheme::{Bracket, LexError, Lexer, PieceEnd, Prefix, Token, number};

/// The name of the form that the reader writes for a dotted name: `a.b.c` reads as `(rg/dot a b c)`.
pub const DOT: &str = "rg/dot";

use ragwort_types::bytevector::Bytevectors;
use ragwort_types::gc::{Mutation, OutOfMemory, ScratchVec, Value};
use ragwort_types::num::Nums;
use ragwort_types::pair::Pairs;
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::{Symbol, Symbols};
use ragwort_types::syntax::{Abbreviation, Syntax, SyntaxKind, SyntaxMeta, SyntaxSession, SyntaxSource, SyntaxSpan};
use ragwort_types::vector::Vectors;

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

    /// Returns the value of `node` if it is a literal.
    fn literal_value(&self, node: Self::Node) -> Option<Value<'gc>>;

    fn span(&self, node: Self::Node) -> SyntaxSpan<'gc>;
}

/// A construct that is open and not complete yet. A list, vector or bytevector waits for its closing bracket. A prefix, datum comment or label waits for its datum.
enum Open<N> {
    /// `items[first..]` holds the items read so far for this list.
    List { start: usize, close: Bracket, first: usize, tail: Tail<N>, shape: Shape },
    /// A quote or other abbreviation, which wraps the next datum.
    Prefix { start: usize, end: usize, abbreviation: Abbreviation },
    /// A `#;` comment, which discards the next datum.
    Skip { start: usize, end: usize },
    /// A `#n=` label, which labels the next datum.
    Label { start: usize, end: usize, n: u64 },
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
    /// The labelled data of the top-level datum being read, keyed by label number. An entry is `None` while its datum is still being read.
    labels: HashMap<u64, Option<N>>,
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
            labels: HashMap::new(),
        })
    }

    pub fn source(&self) -> SyntaxSource<'gc> {
        self.source
    }

    /// Returns the next datum, or `None` at the end of the text. After an error, every later call returns `None`.
    pub fn read<B: Build<'gc, Node = N>>(&mut self, build: &mut B) -> Result<Option<N>, ReadError> {
        let read = self.read_datum(build);
        if read.is_err() {
            self.open.clear();
            self.items.clear();
            self.labels.clear();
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
                Token::Label(label) => {
                    if self.labels.contains_key(&label) {
                        return Err(ReadError::new(ErrorKind::DuplicateLabel, start, self.at));
                    }
                    self.labels.insert(label, None);
                    self.push(Open::Label { start, end: self.at, n: label }, start)?;
                    continue;
                }
                Token::LabelRef(label) => match self.labels.get(&label) {
                    Some(&Some(node)) => node,
                    Some(None) => return Err(ReadError::new(ErrorKind::CyclicLabel, start, self.at)),
                    None => return Err(ReadError::new(ErrorKind::UnknownLabel, start, self.at)),
                },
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
        let number = number::parse(&self.nums, text).map_err(|error| ReadError::new(error, start, self.at))?;
        Ok(number.map(|parsed| parsed.value()))
    }

    fn identifier<B: Build<'gc, Node = N>>(&self, build: &mut B, name: &str, start: usize) -> Result<N, ReadError> {
        let symbol = self.symbols.intern_str(&self.strings, name).map_err(|error| ReadError::new(error, start, self.at))?;
        build.identifier(symbol, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))
    }

    /// Reads `name`, a name with dots inside it that starts at `start`, as `(rg/dot part ...)`. Each part is an identifier with a span of
    /// its own. The head `rg/dot` spans the whole name.
    fn dotted<B: Build<'gc, Node = N>>(&self, build: &mut B, name: &str, start: usize) -> Result<N, ReadError> {
        let head = self.symbols.intern_str(&self.strings, DOT).map_err(|error| ReadError::new(error, start, self.at))?;
        let mut items = vec![build.identifier(head, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))?];
        let mut from = start;
        for part in name.split('.') {
            // A folded name can differ in length from the text. The spans then stay inside the token.
            let to = (from + part.len()).min(self.at);
            let symbol = self.symbols.intern_str(&self.strings, part).map_err(|error| ReadError::new(error, start, self.at))?;
            let span = SyntaxSpan::new(self.mc, self.source, from.min(to) as u32, to as u32).expect("spans lie in the text");
            items.push(build.identifier(symbol, span).map_err(|error| ReadError::new(error, start, self.at))?);
            from = to + 1;
        }
        build.list(&items, None, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))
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
            Some(Open::Prefix { start, end, .. } | Open::Skip { start, end } | Open::Label { start, end, .. }) => {
                Err(ReadError::new(ErrorKind::EmptyQuote, start, end))
            }
            None => Err(ReadError::new(ErrorKind::UnexpectedClose, start, start + 1)),
        }
    }

    /// Delivers the finished datum `node` to the constructs that enclose it. Each enclosing prefix wraps it. An enclosing `#;` discards it, an enclosing label records it,
    /// and an enclosing list takes it as an item or as its tail. Returns the datum if it is at the top level, and `None` otherwise.
    fn finish<B: Build<'gc, Node = N>>(&mut self, build: &mut B, mut node: N) -> Result<Option<N>, ReadError> {
        loop {
            match self.open.last_mut() {
                Some(&mut Open::Prefix { start, abbreviation, .. }) => {
                    self.open.pop();
                    node = build.abbreviation(abbreviation, node, self.span(start)).map_err(|error| ReadError::new(error, start, self.at))?;
                }
                Some(Open::Skip { .. }) => {
                    self.open.pop();
                    return Ok(None);
                }
                Some(&mut Open::Label { n: label, .. }) => {
                    self.open.pop();
                    self.labels.insert(label, Some(node));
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
                None => {
                    self.labels.clear();
                    return Ok(Some(node));
                }
            }
        }
    }

    /// Handles the end of the text. Returns `None` at the top level. Fails if a list is still open, or if a prefix, `#;` or label has no datum after it.
    fn end(&self) -> Result<Option<N>, ReadError> {
        match self.open.last() {
            None => Ok(None),
            Some(&Open::List { start, .. }) => Err(ReadError::new(ErrorKind::Unclosed, start, start + 1)),
            Some(&Open::Interpolation { start, .. }) => Err(ReadError::new(ErrorKind::Unclosed, start, start + 3)),
            Some(&(Open::Prefix { start, end, .. } | Open::Skip { start, end } | Open::Label { start, end, .. })) => {
                Err(ReadError::new(ErrorKind::EmptyQuote, start, end))
            }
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

    pub fn source(&self) -> SyntaxSource<'gc> {
        self.reading.source()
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
