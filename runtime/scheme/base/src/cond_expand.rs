//! `cond-expand`, which picks code when a module is expanded, and `rg/features`, which lists the features it can ask for.
//!
//! ```text
//! (cond-expand
//!   ((and ragwort (library scheme/table)) (define cache (make-table)))
//!   (else (define cache #f)))
//! ```
//!
//! The first clause whose requirement holds replaces the whole form, so its forms can be definitions and `require`s. The other
//! clauses are never expanded. If no requirement holds, the form expands to `(begin)`, which is an error where a value is needed.
//!
//! A requirement is the name of a feature, `(library name)`, `(and requirement ...)`, `(or requirement ...)` or
//! `(not requirement)`. The last clause can start with `else`. As in R7RS, these words are compared by name. So they mean the
//! same in a module that requires no library, or that defines a variable named `not`.

use ragwort_compiler::front::steps::{self, Step};

use crate::expand::Expander;
use crate::tree::Stx;
use crate::{ExpandError, ExpandErrorKind};

/// The features of this Ragwort, in the order in which `(features)` returns them. All but `ragwort` are names from appendix B of
/// R7RS, which defines what each one promises. `r7rs` is not among them, because parts of that standard are missing.
pub(crate) const FEATURES: [&str; 6] = ["ragwort", "exact-closed", "exact-complex", "ieee-float", "full-unicode", "ratios"];

/// The feature that only the lite tier has, after the others.
pub(crate) const LITE: &str = "ragwort-lite";

/// The next step of deciding whether a requirement holds.
type Holds<'a, 'gc> = Step<'a, Expander<'a, 'gc>, Stx, bool, ExpandError>;

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Expands `(cond-expand clause ...)` to a `begin` with the forms of the first clause whose requirement holds.
    pub(crate) fn cond_expand(&mut self, stx: Stx, clauses: &[Stx]) -> Result<Stx, ExpandError> {
        for (index, &clause) in clauses.iter().enumerate() {
            let parts = self.proper(clause)?;
            let Some((&requirement, forms)) = parts.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, clause)) };
            let otherwise = self.is_id(requirement) && self.text(requirement).as_deref() == Some("else");
            if otherwise && index + 1 < clauses.len() {
                return Err(self.error(ExpandErrorKind::BadSyntax, clause));
            }
            if otherwise || steps::run(self, requirement, Self::requirement)? {
                return self.build(clause, "begin", &[forms]);
            }
        }
        self.build(stx, "begin", &[])
    }

    /// Returns the first step of deciding whether `requirement` holds. Requirements nest to any depth, so this does not recurse.
    fn requirement(&mut self, requirement: Stx) -> Result<Holds<'a, 'gc>, ExpandError> {
        if self.is_id(requirement) {
            let name = self.text(requirement);
            return Ok(Step::Done(name.is_some_and(|name| self.has_feature(&name))));
        }
        let mut parts = self.proper(requirement)?;
        let word = match parts.first() {
            Some(&head) if self.is_id(head) => self.text(head),
            _ => None,
        };
        match (word.as_deref(), parts.len()) {
            (Some("and"), _) => steps::all(parts.split_off(1), |_, held| Ok(Step::Done(held.iter().all(|&holds| holds)))),
            (Some("or"), _) => steps::all(parts.split_off(1), |_, held| Ok(Step::Done(held.iter().any(|&holds| holds)))),
            (Some("not"), 2) => steps::all(parts.split_off(1), |_, held| Ok(Step::Done(held == [false]))),
            (Some("library"), 2) => Ok(Step::Done(self.has_library(parts[1])?)),
            _ => Err(self.error(ExpandErrorKind::BadSyntax, requirement)),
        }
    }

    fn has_feature(&self, name: &str) -> bool {
        FEATURES.contains(&name) || (name == LITE && self.module.compiler().is_lite())
    }

    /// Returns whether `require` would find the module `name`. A list, such as `(srfi 1)`, is a name in R7RS but never the name of
    /// a Ragwort module, so code written for several Schemes can ask for one.
    fn has_library(&mut self, name: Stx) -> Result<bool, ExpandError> {
        match self.text(name) {
            Some(text) => Ok(self.finds_module(&text)),
            None => {
                self.proper(name)?;
                Ok(false)
            }
        }
    }

    /// Expands `(rg/features)` to the quoted list of the features.
    pub(crate) fn features(&mut self, stx: Stx) -> Result<Stx, ExpandError> {
        let mut names = Vec::with_capacity(FEATURES.len() + 1);
        for name in FEATURES.into_iter().chain([LITE]) {
            if self.has_feature(name) {
                names.push(self.introduce(name, stx)?);
            }
        }
        let names = self.list(&names, stx)?;
        self.quoted(names, stx)
    }
}
