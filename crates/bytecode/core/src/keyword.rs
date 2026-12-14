//! Keyword signatures of the procedures whose core is a bytecode closure. See [`Signatures`].

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::symbol::Keyword;
use ragwort_common_core::arity::Shape;
use ragwort_common_core::objects::{KeywordProcedure, KeywordProcedureFields};

use crate::objects::{BytecodeFields, Closure, ClosureFields};

/// Keyword signatures of procedures: `Signatures(mc).signature(callee)`. The keyword order is
/// `ragwort_common_core::keyword::Keywords::order`.
#[derive(Clone, Copy)]
pub struct Signatures<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Signatures<'_, 'gc> {
    /// Returns the signature of procedure `callee` if it is a [`KeywordProcedure`]. The signature is the sorted list of accepted keywords and the [`Shape`] of the positional parameters. Each keyword is paired with a boolean that tells whether it is required.
    pub fn signature(self, callee: Value<'gc>) -> Option<(Vec<(Keyword<'gc>, bool)>, Shape)> {
        let mc = self.0;
        let callee = callee.downcast::<KeywordProcedure>(mc)?;
        let pairs = Pairs::new(mc);
        let required: Vec<Value<'gc>> = pairs.elements(callee.required(mc)).collect();
        let keywords: Vec<_> = pairs.elements(callee.keywords(mc)).map(|keyword| Some((Keyword::of(keyword)?, required.contains(&keyword)))).collect::<Option<_>>()?;
        let mut shape = Shape::of(callee.core(mc).downcast::<Closure>(mc)?.code(mc)?.arity(mc));
        shape.required = shape.required.checked_sub(keywords.len() as u64)?;
        Some((keywords, shape))
    }
}
