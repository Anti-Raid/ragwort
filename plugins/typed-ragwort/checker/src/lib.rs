//! A static type checker for ragwort, see `plugins/typed-ragwort/docs/SPEC.md`.
//!
//! Only `define:` and code that uses its definitions is checked. A plain `define` stays untyped, and can use a typed definition if its
//! type is `AnySafe`: no use of it by untyped code can then break a type.
//!
//! A program is turned into terms of the kernel, which checks them ([`elab`]). What it knows about the libraries is in the definition files, see
//! `plugins/typed-ragwort/docs/DEFINITION-FILES.md`.
//!
//! The checker reads resolved terms ([`term`]). `ragwort-optimizer` makes them from expanded modules. The modules `sexpr` and `front` make them from source for the tests here.

pub mod elab;
mod front;
mod names;
pub mod sexpr;
pub mod term;

use std::fmt;

use elab::{Confirmed, Definitions};
use front::Front;
pub use term::{Module, Problem, Span};

/// What is wrong with a module, in the order of its source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problems(pub Vec<Problem>);

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}..{}: {}", self.span.start, self.span.end, self.message)
    }
}

impl fmt::Display for Problems {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, problem) in self.0.iter().enumerate() {
            if index > 0 {
                writeln!(f)?;
            }
            write!(f, "{problem}")?;
        }
        Ok(())
    }
}

impl std::error::Error for Problems {}

impl Problem {
    /// Returns whether this says only that the elaborator does not know a part of the language yet.
    pub fn is_unsupported(&self) -> bool {
        self.message.starts_with("not supported yet")
    }
}

/// Reads a module from its source, for tests.
pub fn read(source: &str, definitions: &Definitions) -> Result<Module, Problems> {
    Front::read(source, definitions).map_err(Problems)
}

/// Checks the module `source`, for tests.
pub fn confirm_source(source: &str) -> Result<Confirmed, Problems> {
    let definitions = Definitions::standard().map_err(|problem| Problems(vec![problem]))?;
    let module = read(source, &definitions)?;
    definitions.check_module(&module)
}
