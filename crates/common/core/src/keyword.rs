//! Keyword argument data: the order of keywords. The signature of a bytecode procedure is in `ragwort_bytecode_core::keyword`.

use std::cmp::Ordering;

use ragwort_common_types::gc::Mutation;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Keyword;

/// Keyword ordering: `Keywords(mc).order(left, right)`.
#[derive(Clone, Copy)]
pub struct Keywords<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Keywords<'_, 'gc> {
    /// Orders two keywords lexicographically by their string names, matching the behavior of Racket's `keyword<?`.
    pub fn order(self, left: Keyword<'gc>, right: Keyword<'gc>) -> Ordering {
        let mc = self.0;
        let strings = Strings::new(mc);
        string::compare(&strings, left.symbol(mc).name(mc), right.symbol(mc).name(mc)).unwrap_or(Ordering::Equal)
    }
}

