//! A reader for the examples in `plugins/typed-ragwort/proofs/examples`. See `Sexpr.lean`.

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sexpr {
    /// A name or a number.
    Word(String),
    Text(String),
    /// A list and the line where it starts.
    List(usize, Vec<Sexpr>),
}

/// A list that is not closed yet.
struct Open {
    close: char,
    line: usize,
    items: Vec<Sexpr>,
}

/// Reads one character after the other, and keeps the open lists on a stack.
struct Reader {
    line: usize,
    word: String,
    lists: Vec<Open>,
}

impl Sexpr {
    /// Writes this as text again.
    pub fn write(&self, text: &mut String) {
        match self {
            Self::Word(word) => text.push_str(word),
            Self::Text(string) => text.push_str(&format!("{string:?}")),
            Self::List(_, items) => {
                text.push('(');
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        text.push(' ');
                    }
                    item.write(text);
                }
                text.push(')');
            }
        }
    }

    /// Returns this list once for each part, also of the lists inside, with `new` in place of that part.
    pub fn with_each_part_replaced(&self, new: &Self) -> Vec<Self> {
        let Self::List(line, items) = self else {
            return Vec::new();
        };
        let mut results = Vec::new();
        for (index, item) in items.iter().enumerate() {
            let mut replacements = item.with_each_part_replaced(new);
            replacements.push(new.clone());
            for replacement in replacements {
                let mut items = items.clone();
                items[index] = replacement;
                results.push(Self::List(*line, items));
            }
        }
        results
    }

    pub fn read_all(source: &str) -> Result<Vec<Self>, String> {
        let mut reader = Reader { line: 1, word: String::new(), lists: vec![Open { close: ' ', line: 0, items: Vec::new() }] };
        let mut characters = source.chars();
        while let Some(character) = characters.next() {
            match character {
                ';' => {
                    reader.end_word();
                    for skipped in characters.by_ref() {
                        if skipped == '\n' {
                            break;
                        }
                    }
                    reader.line += 1;
                }
                '"' => {
                    reader.end_word();
                    let text = reader.string(&mut characters)?;
                    reader.add(Self::Text(text));
                }
                _ => reader.plain(character)?,
            }
        }
        reader.end_word();
        match reader.lists.pop() {
            Some(open) if reader.lists.is_empty() => Ok(open.items),
            Some(open) => Err(format!("line {}: this list is not closed", open.line)),
            None => Ok(Vec::new()),
        }
    }
}

impl Reader {
    fn add(&mut self, item: Sexpr) {
        if let Some(open) = self.lists.last_mut() {
            open.items.push(item);
        }
    }

    fn end_word(&mut self) {
        if !self.word.is_empty() {
            let word = std::mem::take(&mut self.word);
            self.add(Sexpr::Word(word));
        }
    }

    fn string(&mut self, characters: &mut std::str::Chars<'_>) -> Result<String, String> {
        let mut text = String::new();
        while let Some(character) = characters.next() {
            match character {
                '"' => return Ok(text),
                '\\' => match characters.next() {
                    Some('n') => text.push('\n'),
                    Some(escaped @ ('"' | '\\')) => text.push(escaped),
                    _ => return Err(format!("line {}: unknown escape", self.line)),
                },
                _ => text.push(character),
            }
        }
        Err("a string is not closed".to_string())
    }

    /// Reads a character outside of strings and comments.
    fn plain(&mut self, character: char) -> Result<(), String> {
        match character {
            '(' | '[' => {
                self.end_word();
                let close = if character == '(' {
                    ')'
                } else {
                    ']'
                };
                self.lists.push(Open { close, line: self.line, items: Vec::new() });
            }
            ')' | ']' => {
                self.end_word();
                if self.lists.len() == 1 {
                    return Err(format!("line {}: there is no list to close", self.line));
                }
                if let Some(open) = self.lists.pop() {
                    if open.close != character {
                        return Err(format!("line {}: expected `{}` for the list from line {}", self.line, open.close, open.line));
                    }
                    self.add(Sexpr::List(open.line, open.items));
                }
            }
            '\n' => {
                self.end_word();
                self.line += 1;
            }
            _ if character.is_whitespace() => self.end_word(),
            _ => self.word.push(character),
        }
        Ok(())
    }
}
