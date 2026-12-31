//! Reasons for refusing a term, and the limits of a check.

use std::fmt;

use crate::store::Store;
use crate::term::TermId;

/// The reason why a term is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// No rule accepts the term.
    Rule(&'static str),
    /// Two types have to be equal, and no equality was found.
    Types { found: TermId, expected: TermId },
    /// Two terms have to be equal, and no equality was found.
    Terms { left: TermId, right: TermId },
    /// The check needs more steps or deeper nesting than its [`Limits`] allow. This does not say that the term is wrong.
    Limit,
}

impl Refusal {
    /// Returns nothing if no rule accepts something, so that the caller can try another rule. A check that gave up still ends.
    pub(crate) fn optional<T>(result: Result<T, Self>) -> Result<Option<T>, Self> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(Self::Limit) => Err(Self::Limit),
            Err(_) => Ok(None),
        }
    }

    /// Returns the message for a person.
    pub fn message(self, store: &Store) -> String {
        match self {
            Self::Rule(message) => message.to_string(),
            Self::Types { found, expected } => format!("these types are not equal:\n  {}\n  {}", store.show(found), store.show(expected)),
            Self::Terms { left, right } => format!("these terms are not equal:\n  {}\n  {}", store.show(left), store.show(right)),
            Self::Limit => "gave up: this check needs too many steps".to_string(),
        }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rule(message) => write!(formatter, "{message}"),
            Self::Types { .. } => write!(formatter, "these types are not equal"),
            Self::Terms { .. } => write!(formatter, "these terms are not equal"),
            Self::Limit => write!(formatter, "gave up: this check needs too many steps"),
        }
    }
}

impl std::error::Error for Refusal {}

/// The limits of all work on a [`Store`]. They bound memory too, since each stored term and context costs a step.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub steps: u64,
    /// The nesting of a term, and of the calls that check it. It keeps the native stack from overflowing: a level needs up to 700 bytes in optimized code.
    pub depth: u32,
}

impl Default for Limits {
    fn default() -> Self {
        Self { steps: 5_000_000, depth: 1000 }
    }
}
