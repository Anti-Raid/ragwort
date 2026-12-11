//! A rough tokenizer for Scheme text. The generators only need to find names and to move tokens around, so it does not have to
//! agree with the reader on every case.

/// Splits `text` into tokens. A comment is dropped. A string or a character is one token.
pub fn tokens(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut found = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        let first = chars[at];
        if first.is_whitespace() {
            at += 1;
        } else if first == ';' {
            while at < chars.len() && chars[at] != '\n' {
                at += 1;
            }
        } else if first == '"' {
            let end = string_end(&chars, at);
            found.push(chars[at..end].iter().collect());
            at = end;
        } else if first == '#' && chars.get(at + 1) == Some(&'\\') {
            // The character after `#\` belongs to the token even if it is a delimiter.
            let end = atom_end(&chars, (at + 3).min(chars.len()));
            found.push(chars[at..end].iter().collect());
            at = end;
        } else if is_delimiter(first) {
            found.push(first.to_string());
            at += 1;
        } else {
            let mut end = atom_end(&chars, at);
            // `#(` and `#u8(` open a vector, as one token.
            if first == '#' && chars.get(end) == Some(&'(') {
                end += 1;
            }
            found.push(chars[at..end].iter().collect());
            at = end;
        }
    }
    found
}

/// Returns the position after the string that starts at `start`.
fn string_end(chars: &[char], start: usize) -> usize {
    let mut at = start + 1;
    while at < chars.len() {
        if chars[at] == '\\' {
            at += 2;
        } else if chars[at] == '"' {
            return at + 1;
        } else {
            at += 1;
        }
    }
    chars.len()
}

/// Returns the position of the first delimiter or space at or after `start`.
fn atom_end(chars: &[char], start: usize) -> usize {
    let mut at = start;
    while at < chars.len() && !chars[at].is_whitespace() && !is_delimiter(chars[at]) && chars[at] != '"' && chars[at] != ';' {
        at += 1;
    }
    at
}

fn is_delimiter(character: char) -> bool {
    matches!(character, '(' | ')' | '[' | ']' | '{' | '}' | '\'' | '`' | ',')
}

pub fn is_open(token: &str) -> bool {
    matches!(token, "(" | "[" | "{") || token.starts_with('#') && !token.starts_with("#\\") && token.ends_with('(')
}

pub fn is_close(token: &str) -> bool {
    matches!(token, ")" | "]" | "}")
}

/// Returns whether `token` is a name or a literal, and not a bracket or a quote mark.
pub fn is_atom(token: &str) -> bool {
    !is_open(token) && !is_close(token) && !matches!(token, "'" | "`" | ",")
}

/// Returns the position after the datum that starts at `start`: one atom, or a bracketed group. A group that never closes ends
/// at the end of `tokens`.
pub fn datum_end(tokens: &[String], start: usize) -> usize {
    let mut depth = 0usize;
    let mut at = start;
    while at < tokens.len() {
        let token = tokens[at].as_str();
        if is_open(token) {
            depth += 1;
        } else if is_close(token) {
            depth = depth.saturating_sub(1);
        }
        at += 1;
        if depth == 0 && is_atom(token) || depth == 0 && is_close(token) {
            return at;
        }
    }
    tokens.len()
}
