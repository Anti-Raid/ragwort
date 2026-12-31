//! A static type checker for ragwort, see `docs/typed-ragwort/SPEC.md`.
//!
//! Only `define:` and code that uses its definitions is checked. A plain `define` stays untyped, and can use a typed definition if its
//! type is `AnySafe`: no use of it by untyped code can then break a type.
//!
//! The checker reads resolved terms ([`term`]). The modules `sexpr` and `front` make them from source for the tests, until ragwort's
//! expander does.

pub mod builtins;
pub mod check;
pub mod elaborate;
mod front;
mod infer;
pub mod names;
pub mod narrow;
mod operations;
pub mod sexpr;
pub mod term;
pub mod ty;

use std::fmt;

use builtins::Builtins;
pub use check::{Checked, Config};
/// The kernel, whose literals and operations the elaborated code has.
pub use ragwort_typekernel as kernel;
use check::Checker;
use elaborate::{Elaborated, Elaborator};
use front::Front;
pub use term::{Problem, Span};
use ty::Types;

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

/// Checks the module `source`.
pub fn check_source(source: &str) -> Result<Checked, Problems> {
    check_source_with(source, Config::default())
}

pub fn check_source_with(source: &str, config: Config) -> Result<Checked, Problems> {
    let mut types = Types::new();
    let builtins = Builtins::load(&mut types).map_err(|problem| Problems(vec![problem]))?;
    let module = Front::read(source, &builtins).map_err(Problems)?;
    Checker::new(&module, &builtins, types, config).check()
}

/// Turns the module `source` into a program for the kernel, which has to accept it. See [`elaborate`].
pub fn elaborate_source(source: &str) -> Result<Elaborated, Problems> {
    let mut types = Types::new();
    let builtins = Builtins::load(&mut types).map_err(|problem| Problems(vec![problem]))?;
    let module = Front::read(source, &builtins).map_err(Problems)?;
    Elaborator::new(&module, &builtins, &types).elaborate()
}
