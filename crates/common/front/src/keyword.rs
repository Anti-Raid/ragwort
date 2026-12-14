//! Describes the shape of a procedure with optional and keyword parameters: the order in which
//! its core takes them, and the calls it accepts. The compiler's first pass builds keyword
//! procedures and keyword calls from these shapes. Parameter behavior follows Racket's `lambda`.
//!
//! The VM binds omitted optional positional arguments to `#<unsupplied>`; generated code evaluates
//! their defaults. A keyword procedure has a core procedure that receives keyword values sorted by
//! name, followed by positional arguments, and a plain procedure for calls without keywords. See
//! [`ragwort_common_core::keyword`].
//!
//! Keyword calls use `keyword-apply` unless the caller knows the keyword procedure's core and can
//! call it directly.

use ragwort_common_types::gc::Mutation;
use ragwort_common_types::symbol::Keyword;
use ragwort_common_core::keyword::Keywords;
use ragwort_bytecode_core::keyword::Signatures;

use crate::module::Import;
use crate::Core;

/// Parameter metadata: its keyword, if any, and whether it has a default.
#[derive(Clone, Copy)]
pub struct Param<'gc> {
    pub keyword: Option<Keyword<'gc>>,
    pub optional: bool,
}

/// A keyword procedure's accepted arguments: sorted keywords with required flags, plus its
/// positional arity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallShape<'gc> {
    pub keywords: Vec<(Keyword<'gc>, bool)>,
    pub required: usize,
    pub optional: usize,
    pub rest: bool,
}

impl<'gc> CallShape<'gc> {
    /// Computes the argument shape of `params`, including a rest parameter when `rest` is true.
    pub fn of(mc: &Mutation<'gc>, params: &[Param<'gc>], rest: bool) -> Self {
        let mut keywords: Vec<_> = params.iter().filter_map(|param| Some((param.keyword?, !param.optional))).collect();
        keywords.sort_by(|left, right| Keywords(mc).order(left.0, right.0));
        let required = params.iter().filter(|param| param.keyword.is_none() && !param.optional).count();
        let optional = params.iter().filter(|param| param.keyword.is_none() && param.optional).count();
        CallShape { keywords, required, optional, rest }
    }

    /// Returns the imported keyword procedure's shape and core import, if the exporting module exposes
    /// them.
    pub fn of_import(mc: &Mutation<'gc>, import: Import<'gc>) -> Option<(Import<'gc>, Self)> {
        let core = import.keyword_core()?;
        let Ok(Core::Quote(procedure)) = import.reference(mc) else { return None };
        let (keywords, shape) = Signatures(mc).signature(procedure)?;
        let (required, optional) = (usize::try_from(shape.required).ok()?, usize::try_from(shape.optional).ok()?);
        Some((core, CallShape { keywords, required, optional, rest: shape.rest }))
    }

    /// Checks whether the procedure accepts sorted keywords `given` and `positional` positional
    /// arguments.
    pub fn matches(&self, given: &[Keyword<'gc>], positional: usize) -> bool {
        let takes = positional >= self.required && (self.rest || positional <= self.required + self.optional);
        let known = given.iter().all(|keyword| self.keywords.iter().any(|&(other, _)| other == *keyword));
        let required = self.keywords.iter().filter(|&&(_, is_required)| is_required).all(|(keyword, _)| given.contains(keyword));
        takes && known && required
    }

}

/// Returns indices into `params` in calling order: sorted keyword parameters followed by positional
/// parameters.
pub fn order<'gc>(mc: &Mutation<'gc>, params: &[Param<'gc>]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..params.len()).filter(|&i| params[i].keyword.is_some()).collect();
    order.sort_by(|&left, &right| Keywords(mc).order(params[left].keyword.expect("a keyword"), params[right].keyword.expect("a keyword")));
    order.extend((0..params.len()).filter(|&i| params[i].keyword.is_none()));
    order
}

/// Sorts keywords into the order required by keyword procedures.
pub fn sort<'gc>(mc: &Mutation<'gc>, keywords: &mut [Keyword<'gc>]) {
    keywords.sort_by(|&left, &right| Keywords(mc).order(left, right));
}
