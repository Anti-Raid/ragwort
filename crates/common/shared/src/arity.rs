//! The numbers of arguments that procedures take, as messages describe them ([`ExpectedArity`]).

use std::fmt;

/// Describes the expected number of arguments for a procedure, intrinsic, request, or host function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpectedArity {
    /// Exactly `n` arguments.
    Exactly(u32),
    /// Between `min` and `max` arguments (inclusive).
    Range { min: u32, max: u32 },
    /// At least `min` arguments.
    AtLeast(u32),
    /// An even number of arguments (e.g. key/value pairs).
    Even,
    /// Union of discrete counts (bit `n` of `counts` for `n < 32`) plus all counts `>= at_least`, used for `case-lambda`.
    OneOf { counts: u32, at_least: Option<u32> },
}

impl ExpectedArity {
    /// Returns whether `count` satisfies this expected arity.
    #[inline]
    pub fn takes(self, count: usize) -> bool {
        match self {
            ExpectedArity::Exactly(n) => count == n as usize,
            ExpectedArity::Range { min, max } => count >= min as usize && count <= max as usize,
            ExpectedArity::AtLeast(min) => count >= min as usize,
            ExpectedArity::Even => count.is_multiple_of(2),
            ExpectedArity::OneOf { counts, at_least } => (count < 32 && counts >> count & 1 == 1) || at_least.is_some_and(|least| count >= least as usize),
        }
    }
}

impl fmt::Display for ExpectedArity {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ExpectedArity::Exactly(n) => write!(formatter, "expected {n}"),
            ExpectedArity::Range { min, max } => write!(formatter, "expected {min} to {max}"),
            ExpectedArity::AtLeast(min) => write!(formatter, "expected at least {min}"),
            ExpectedArity::Even => formatter.write_str("expected an even number"),
            ExpectedArity::OneOf { counts, at_least } => {
                if counts == 0 && at_least.is_none() {
                    return formatter.write_str("takes no number of arguments");
                }
                let mut listed: Vec<String> = (0..32).filter(|count| counts >> count & 1 == 1).map(|count| count.to_string()).collect();
                listed.extend(at_least.map(|least| format!("at least {least}")));
                let last = listed.pop().unwrap_or_default();
                if listed.is_empty() {
                    write!(formatter, "expected {last}")
                } else {
                    write!(formatter, "expected {} or {last}", listed.join(", "))
                }
            }
        }
    }
}
