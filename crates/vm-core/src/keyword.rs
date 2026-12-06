//! Keyword argument data: the order of keywords and the signature of a procedure.

use std::cmp::Ordering;

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Keyword;

use crate::frame::Shape;
use crate::objects::{BytecodeFields, Closure, ClosureFields, KeywordProcedure, KeywordProcedureFields};

/// Orders two keywords lexicographically by their string names, matching the behavior of Racket's `keyword<?`.
pub fn order<'gc>(mc: &Mutation<'gc>, left: Keyword<'gc>, right: Keyword<'gc>) -> Ordering {
    let strings = Strings::new(mc);
    string::compare(&strings, left.symbol(mc).name(mc), right.symbol(mc).name(mc)).unwrap_or(Ordering::Equal)
}

/// Returns the signature of procedure `callee` if it is a [`KeywordProcedure`]. The signature is the sorted list of accepted keywords and the [`Shape`] of the positional parameters. Each keyword is paired with a boolean that tells whether it is required.
pub fn signature<'gc>(mc: &Mutation<'gc>, callee: Value<'gc>) -> Option<(Vec<(Keyword<'gc>, bool)>, Shape)> {
    let callee = callee.downcast::<KeywordProcedure>(mc)?;
    let pairs = Pairs::new(mc);
    let required: Vec<Value<'gc>> = pairs.elements(callee.required(mc)).collect();
    let keywords: Vec<_> = pairs.elements(callee.keywords(mc)).map(|keyword| Some((Keyword::of(keyword)?, required.contains(&keyword)))).collect::<Option<_>>()?;
    let mut shape = Shape::of(callee.core(mc).downcast::<Closure>(mc)?.code(mc)?.arity(mc));
    shape.required = shape.required.checked_sub(keywords.len() as u64)?;
    Some((keywords, shape))
}
