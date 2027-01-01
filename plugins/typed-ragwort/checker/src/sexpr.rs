//! A small reader for the definition files and for the tests of the checker.
//!
//! It stands in for ragwort's own reader until the checker gets expanded code. It knows the syntax of ragwort's test programs, but it
//! is no second definition of it.

use crate::term::{Problem, Span};

#[derive(Clone, Debug, PartialEq)]
pub struct SExpr {
    pub kind: SExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Round,
    Square,
    /// A table literal.
    Curly,
}

#[derive(Clone, Debug, PartialEq)]
pub enum SExprKind {
    /// An integer of at most 63 bits.
    Int(i64),
    /// Its decimal digits, in their shortest form.
    BigInt(String),
    Float(f64),
    /// A ratio or a complex number, as it is written.
    Number(String),
    Bool(bool),
    Char(char),
    String(String),
    Symbol(String),
    Keyword(String),
    Nil,
    None,
    /// A list with its tail if it is improper. `'x` is `(quote x)`.
    List(Shape, Vec<SExpr>, Option<Box<SExpr>>),
    Vector,
    /// An interpolated string with the data inside it.
    Interpolated(Vec<SExpr>),
}

impl SExpr {
    /// Reads all data of `source`.
    pub fn read_all(source: &str) -> Result<Vec<Self>, Problem> {
        let mut reader = Reader { source, at: 0, depth: 0 };
        let mut forms = Vec::new();
        while reader.skip_blanks()? {
            forms.push(reader.datum()?);
        }
        Ok(forms)
    }

    pub fn problem(&self, message: &str) -> Problem {
        Problem { message: message.to_string(), span: self.span }
    }

    pub fn symbol(&self) -> Option<&str> {
        match &self.kind {
            SExprKind::Symbol(name) => Some(name),
            _ => None,
        }
    }

    pub fn name(&self, what: &str) -> Result<String, Problem> {
        match self.symbol() {
            Some(name) => Ok(name.to_string()),
            None => Err(self.problem(&format!("expected {what}"))),
        }
    }

    /// Returns the items of a proper list in parentheses or brackets.
    pub fn items(&self) -> Option<&[SExpr]> {
        match &self.kind {
            SExprKind::List(Shape::Round | Shape::Square, items, None) => Some(items),
            _ => None,
        }
    }

    pub fn list(&self, what: &str) -> Result<&[SExpr], Problem> {
        match self.items() {
            Some(items) => Ok(items),
            None => Err(self.problem(&format!("expected {what}"))),
        }
    }

    pub fn is_square(&self) -> bool {
        matches!(self.kind, SExprKind::List(Shape::Square, ..))
    }

    /// Returns the head and the other items of a list that starts with a symbol.
    pub fn call(&self) -> Option<(&str, &[SExpr])> {
        let (head, rest) = self.items()?.split_first()?;
        Some((head.symbol()?, rest))
    }
}

struct Reader<'a> {
    source: &'a str,
    at: usize,
    depth: usize,
}

impl Reader<'_> {
    /// Data nested more deeply is refused, since this reader and the front end recurse.
    const MAX_DEPTH: usize = 200;
    const TOO_DEEP: &'static str = "code nested too deeply";

    fn rest(&self) -> &str {
        &self.source[self.at..]
    }

    fn problem(&self, start: usize, message: &str) -> Problem {
        Problem { message: message.to_string(), span: Span::new(start, self.at) }
    }

    fn eat(&mut self, prefix: &str) -> bool {
        if self.rest().starts_with(prefix) {
            self.at += prefix.len();
            true
        } else {
            false
        }
    }

    /// Returns `false` at the end of the source.
    fn skip_blanks(&mut self) -> Result<bool, Problem> {
        loop {
            let start = self.at;
            let rest = self.rest();
            self.at += rest.len() - rest.trim_start().len();
            if self.rest().starts_with(';') {
                self.at += self.rest().find('\n').unwrap_or(self.rest().len());
            } else if self.eat("#|") {
                let mut depth = 1;
                while depth > 0 {
                    if self.eat("|#") {
                        depth -= 1;
                    } else if self.eat("#|") {
                        depth += 1;
                    } else if let Some(next) = self.rest().chars().next() {
                        self.at += next.len_utf8();
                    } else {
                        return Err(self.problem(start, "unterminated comment"));
                    }
                }
            } else if self.eat("#;") {
                if self.depth == Self::MAX_DEPTH {
                    return Err(self.problem(start, Self::TOO_DEEP));
                }
                self.depth += 1;
                if !self.skip_blanks()? {
                    return Err(self.problem(start, "expected a datum"));
                }
                self.datum()?;
                self.depth -= 1;
            }
            if self.at == start {
                return Ok(self.at < self.source.len());
            }
        }
    }

    fn datum(&mut self) -> Result<SExpr, Problem> {
        if self.depth == Self::MAX_DEPTH {
            return Err(self.problem(self.at, Self::TOO_DEEP));
        }
        self.depth += 1;
        let datum = self.datum_inside();
        self.depth -= 1;
        datum
    }

    fn datum_inside(&mut self) -> Result<SExpr, Problem> {
        let start = self.at;
        for (prefix, name) in [
            ("'", "quote"),
            ("`", "quasiquote"),
            (",@", "unquote-splicing"),
            (",", "unquote"),
            ("#'", "syntax"),
            ("#`", "quasisyntax"),
            ("#,@", "unsyntax-splicing"),
            ("#,", "unsyntax"),
        ] {
            if self.eat(prefix) {
                let head = SExpr { kind: SExprKind::Symbol(name.to_string()), span: Span::new(start, self.at) };
                if !self.skip_blanks()? {
                    return Err(self.problem(start, "expected a datum"));
                }
                let items = vec![head, self.datum()?];
                return Ok(self.node(start, SExprKind::List(Shape::Round, items, None)));
            }
        }
        for (open, shape) in [("(", Shape::Round), ("[", Shape::Square), ("{", Shape::Curly)] {
            if self.eat(open) {
                return self.list(start, shape);
            }
        }
        if self.eat("#u8(") || self.eat("#(") {
            self.list(start, Shape::Round)?;
            return Ok(self.node(start, SExprKind::Vector));
        }
        if self.eat("#~\"") {
            return self.interpolated(start);
        }
        if self.eat("\"") {
            return self.string(start);
        }
        if self.eat("#\\") {
            let Some(first) = self.rest().chars().next() else {
                return Err(self.problem(start, "expected a character"));
            };
            self.at += first.len_utf8();
            let mut character = first;
            if first.is_alphanumeric() {
                let more = self.word();
                if !more.is_empty() {
                    character = Self::named_character(&format!("{first}{more}")).ok_or_else(|| self.problem(start, "unknown character"))?;
                }
            }
            return Ok(self.node(start, SExprKind::Char(character)));
        }
        if self.eat("|") {
            let length = self.rest().find('|').ok_or_else(|| self.problem(start, "unterminated symbol"))?;
            let name = self.rest()[..length].to_string();
            self.at += length + 1;
            return Ok(self.node(start, SExprKind::Symbol(name)));
        }
        let word = self.word();
        let kind = match word.as_str() {
            "" => {
                self.at += self.rest().chars().next().map_or(0, char::len_utf8);
                return Err(self.problem(start, "expected a datum"));
            }
            "#t" | "#true" => SExprKind::Bool(true),
            "#f" | "#false" => SExprKind::Bool(false),
            "#nil" => SExprKind::Nil,
            "#none" => SExprKind::None,
            word => match word.strip_prefix("#:") {
                Some(name) => SExprKind::Keyword(name.to_string()),
                None => match Self::number(word) {
                    Some(kind) => kind,
                    None if word.starts_with('#') => return Err(self.problem(start, &format!("unknown syntax `{word}`"))),
                    None => SExprKind::Symbol(word.to_string()),
                },
            },
        };
        Ok(self.node(start, kind))
    }

    fn node(&self, start: usize, kind: SExprKind) -> SExpr {
        SExpr { kind, span: Span::new(start, self.at) }
    }

    fn list(&mut self, start: usize, shape: Shape) -> Result<SExpr, Problem> {
        let close = match shape {
            Shape::Round => ")",
            Shape::Square => "]",
            Shape::Curly => "}",
        };
        let mut items = Vec::new();
        let mut tail = None;
        loop {
            if !self.skip_blanks()? {
                return Err(self.problem(start, "unterminated list"));
            }
            if self.eat(close) {
                return Ok(self.node(start, SExprKind::List(shape, items, tail)));
            }
            if tail.is_some() {
                return Err(self.problem(start, "expected the end of the list"));
            }
            let datum = self.datum()?;
            if datum.symbol() == Some(".") && !items.is_empty() {
                if !self.skip_blanks()? {
                    return Err(self.problem(start, "unterminated list"));
                }
                tail = Some(Box::new(self.datum()?));
            } else {
                items.push(datum);
            }
        }
    }

    fn string(&mut self, start: usize) -> Result<SExpr, Problem> {
        let mut text = String::new();
        while let Some(next) = self.rest().chars().next() {
            self.at += next.len_utf8();
            match next {
                '"' => return Ok(self.node(start, SExprKind::String(text))),
                '\\' => {
                    let Some(escaped) = self.rest().chars().next() else { break };
                    self.at += escaped.len_utf8();
                    text.push(match escaped {
                        'n' => '\n',
                        't' => '\t',
                        'r' => '\r',
                        '0' => '\0',
                        other => other,
                    });
                }
                _ => text.push(next),
            }
        }
        Err(self.problem(start, "unterminated string"))
    }

    fn named_character(name: &str) -> Option<char> {
        Some(match name {
            "space" => ' ',
            "newline" => '\n',
            "tab" => '\t',
            "return" => '\r',
            "null" | "nul" => '\0',
            _ => char::from_u32(u32::from_str_radix(name.strip_prefix('x')?, 16).ok()?)?,
        })
    }

    fn interpolated(&mut self, start: usize) -> Result<SExpr, Problem> {
        let mut parts = Vec::new();
        while let Some(next) = self.rest().chars().next() {
            self.at += next.len_utf8();
            match next {
                '"' => return Ok(self.node(start, SExprKind::Interpolated(parts))),
                '\\' => self.at += self.rest().chars().next().map_or(0, char::len_utf8),
                '{' if !self.eat("{") => {
                    self.skip_blanks()?;
                    parts.push(self.datum()?);
                }
                _ => {}
            }
        }
        Err(self.problem(start, "unterminated string"))
    }

    fn word(&mut self) -> String {
        let start = self.at;
        let length = self.rest().find(|c: char| c.is_whitespace() || "()[]{}\";'`,".contains(c)).unwrap_or(self.rest().len());
        self.at += length;
        self.source[start..self.at].to_string()
    }

    fn number(word: &str) -> Option<SExprKind> {
        match word {
            "+inf.0" => return Some(SExprKind::Float(f64::INFINITY)),
            "-inf.0" => return Some(SExprKind::Float(f64::NEG_INFINITY)),
            "+nan.0" | "-nan.0" => return Some(SExprKind::Float(f64::NAN)),
            _ => {}
        }
        let digits = word.trim_start_matches(['+', '-']);
        if word.starts_with("#x") || word.starts_with("#b") || word.starts_with("#o") || word.starts_with("#e") || word.starts_with("#i") {
            return Some(SExprKind::Number(word.to_string()));
        }
        if !digits.strip_prefix('.').unwrap_or(digits).starts_with(|c: char| c.is_ascii_digit()) || word.len() - digits.len() > 1 {
            return None;
        }
        if digits.bytes().all(|digit| digit.is_ascii_digit()) {
            return Some(match word.parse::<i64>() {
                Ok(value) if (-(1 << 62)..1 << 62).contains(&value) => SExprKind::Int(value),
                _ => {
                    let sign = if word.starts_with('-') {
                        "-"
                    } else {
                        ""
                    };
                    SExprKind::BigInt(format!("{sign}{}", digits.trim_start_matches('0')))
                }
            });
        }
        if let Ok(value) = word.parse::<f64>() {
            return Some(SExprKind::Float(value));
        }
        if digits.ends_with('i') || digits.bytes().all(|digit| digit.is_ascii_digit() || digit == b'/') {
            return Some(SExprKind::Number(word.to_string()));
        }
        None
    }
}
