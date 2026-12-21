//! The values that a run gives back: an immediate as plain Rust data, and any other value as the text that `write` gives it.

/// A value that is plain data: an immediate of the runtime, or a number that fits a Rust number.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Value {
    /// `#t` or `#f`.
    Boolean(bool),
    /// The empty list.
    Null,
    /// `#nil`.
    Nil,
    /// `#none`.
    None,
    /// The value of an expression that has no useful value.
    Void,
    /// An integer that fits in an `i64`.
    Integer(i64),
    /// A flonum.
    Float(f64),
    Char(char),
}

impl Value {
    /// Returns whether the two values are the same for `eqv?`. Flonums compare by their bits, so `+nan.0` is the same as
    /// itself and `0.0` differs from `-0.0`.
    pub fn eqv(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Float(left), Self::Float(right)) => left.to_bits() == right.to_bits(),
            _ => self == other,
        }
    }

    /// Returns whether the two values are the same for `equal?`. Plain data has no contents, so this is [`Value::eqv`].
    pub fn equal(&self, other: &Self) -> bool {
        self.eqv(other)
    }

    /// Returns the name of the value's kind, for messages.
    pub fn type_name(&self) -> &'static str {
        match self {
            Self::Boolean(_) => "boolean",
            Self::Null => "empty list",
            Self::Nil => "nil",
            Self::None => "none",
            Self::Void => "void",
            Self::Integer(_) => "integer",
            Self::Float(_) => "float",
            Self::Char(_) => "character",
        }
    }
}

impl From<bool> for Value {
    fn from(value: bool) -> Self {
        Self::Boolean(value)
    }
}

impl From<i64> for Value {
    fn from(value: i64) -> Self {
        Self::Integer(value)
    }
}

impl From<f64> for Value {
    fn from(value: f64) -> Self {
        Self::Float(value)
    }
}

impl From<char> for Value {
    fn from(value: char) -> Self {
        Self::Char(value)
    }
}

/// A value that a run gave: an immediate as a [`Value`], and anything else as the text that `write` gives it.
#[derive(Clone, Debug, PartialEq)]
pub enum Shown {
    Value(Value),
    Written(String),
}
