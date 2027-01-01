//! A static type checker for ragwort, see `plugins/typed-ragwort/docs/SPEC.md`.
//!
//! Only `define:` and code that uses its definitions is checked. A plain `define` stays untyped, and can use a typed definition if its
//! type is `AnySafe`: no use of it by untyped code can then break a type.
//!
//! The checker reads resolved terms ([`term`]). `ragwort-optimizer` makes them from expanded modules. The modules `sexpr` and `front` make them from source for the tests here.

pub mod builtins;
pub mod check;
pub mod elab;
pub mod elaborate;
mod front;
/// The front for [`check`] and [`elaborate`], which goes with them. It has a form of its own for `and`.
mod old_front;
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
use elab::{Confirmed, Definitions};
use elaborate::{Elaborated, Elaborator};
use front::Front;
pub use term::{Module, Problem, Span};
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

impl Problem {
    /// Returns whether this says only that the elaborator does not know a part of the language yet.
    pub fn is_unsupported(&self) -> bool {
        self.message.starts_with("not supported yet")
    }
}

/// The types of ragwort's library procedures, which every check needs.
pub struct Library {
    builtins: Builtins,
    types: Types,
}

impl Library {
    pub fn load() -> Result<Self, Problem> {
        let mut types = Types::new();
        let builtins = Builtins::load(&mut types)?;
        Ok(Self { builtins, types })
    }

    pub fn builtins(&self) -> &Builtins {
        &self.builtins
    }

    /// Checks a module. This knows the whole language, but nothing checks its work: see [`Library::elaborate`].
    pub fn check(&self, module: &Module, config: Config) -> Result<Checked, Problems> {
        Checker::new(module, &self.builtins, self.types.clone(), config).check()
    }

    /// Reads a module from its source, for tests.
    pub fn read(&self, source: &str) -> Result<Module, Problems> {
        Front::read(source, &self.builtins).map_err(Problems)
    }

    /// Reads a module for [`Library::check`] and [`Library::elaborate`].
    pub fn read_old(&self, source: &str) -> Result<Module, Problems> {
        old_front::Front::read(source, &self.builtins).map_err(Problems)
    }

    /// Checks a module with the kernel and the definition files. See [`elab`].
    pub fn confirm(&self, module: &Module, definitions: &Definitions) -> Result<Confirmed, Problems> {
        definitions.clone().check_module(module, &self.builtins)
    }

    /// Turns a module into a program for the kernel, which has to accept it. See [`elaborate`].
    pub fn elaborate(&self, module: &Module) -> Result<Elaborated, Problems> {
        Elaborator::new(module, &self.builtins, &self.types).elaborate()
    }
}

/// Checks the module `source`.
pub fn check_source(source: &str) -> Result<Checked, Problems> {
    check_source_with(source, Config::default())
}

pub fn check_source_with(source: &str, config: Config) -> Result<Checked, Problems> {
    let library = Library::load().map_err(|problem| Problems(vec![problem]))?;
    library.check(&library.read_old(source)?, config)
}

/// Checks the module `source` with the kernel, as [`elab`] does it.
pub fn confirm_source(source: &str) -> Result<Confirmed, Problems> {
    let library = Library::load().map_err(|problem| Problems(vec![problem]))?;
    let definitions = Definitions::standard().map_err(|problem| Problems(vec![problem]))?;
    library.confirm(&library.read(source)?, &definitions)
}

/// Checks the module `source` with the kernel.
pub fn elaborate_source(source: &str) -> Result<Elaborated, Problems> {
    let library = Library::load().map_err(|problem| Problems(vec![problem]))?;
    library.elaborate(&library.read_old(source)?)
}
