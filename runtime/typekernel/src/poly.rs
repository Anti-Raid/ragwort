//! Sums and products of integers, multiplied out. See `Sums.lean`.

use std::collections::BTreeMap;

use crate::evaluate::Depth;
use crate::integer::Integer;
use crate::kernel::Kernel;
use crate::refusal::Refusal;
use crate::store::Context;
use crate::term::{Mode, NumOp, NumRow, Prim, Term, TermId};

/// The number of products that one multiplication may make. Larger ones are not multiplied out. The limit decides which programs are accepted.
const MOST_PARTS: usize = 100;

/// `constant + factor · product + ...`
///
/// A product is a sorted list of terms that are no sums themselves, and no factor is 0. So two sums are the same exactly if their polynomials are equal.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Poly {
    constant: Integer,
    parts: BTreeMap<Vec<TermId>, Integer>,
}

/// A term whose sum the kernel remembers. A sum with shared parts would otherwise take exponential time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct SumOf {
    depth: Depth,
    row: NumRow,
    context: Context,
    term: TermId,
}

impl Poly {
    fn constant(constant: Integer) -> Self {
        Self { constant, parts: BTreeMap::new() }
    }

    fn part(term: TermId) -> Self {
        Self { constant: Integer::default(), parts: BTreeMap::from([(vec![term], Integer::Small(1))]) }
    }

    /// Adds `factor` times the product of `terms`.
    fn add_part(&mut self, factor: &Integer, mut terms: Vec<TermId>) {
        terms.sort_unstable();
        let sum = match self.parts.get(&terms) {
            Some(known) => known.plus(factor),
            None => factor.clone(),
        };
        if sum.is_zero() {
            self.parts.remove(&terms);
        } else {
            self.parts.insert(terms, sum);
        }
    }

    /// Adds `factor` times `other`.
    fn add_scaled(&mut self, factor: &Integer, other: &Self) {
        self.constant = self.constant.plus(&factor.times(&other.constant));
        for (terms, part_factor) in &other.parts {
            self.add_part(&factor.times(part_factor), terms.clone());
        }
    }

    /// Multiplies out.
    fn times(&self, other: &Self) -> Self {
        let mut result = Self::default();
        result.add_scaled(&self.constant, other);
        for (terms, factor) in &self.parts {
            result.add_part(&factor.times(&other.constant), terms.clone());
            for (other_terms, other_factor) in &other.parts {
                let mut product = terms.clone();
                product.extend(other_terms);
                result.add_part(&factor.times(other_factor), product);
            }
        }
        result
    }

    /// Returns `self - other`.
    fn minus(&self, other: &Self) -> Self {
        let mut result = self.clone();
        result.add_scaled(&Integer::Small(-1), other);
        result
    }

    /// Returns the number of terms and digits. The time of an operation depends on it.
    fn size(&self) -> usize {
        let mut size = self.constant.size();
        for (terms, factor) in &self.parts {
            size += terms.len() + factor.size();
        }
        size
    }

    fn is_zero(&self) -> bool {
        self.constant.is_zero() && self.parts.is_empty()
    }

    /// Returns whether this says more than `term` itself. If not, comparing the parts would be the same question again.
    fn is_more(&self, term: TermId) -> bool {
        *self != Self::part(term)
    }
}

impl Kernel {
    /// Evaluates `term` as a sum of products: first the whole term, and then both sides of a `+`, `-` or `*`.
    fn sum_of(&mut self, depth: Depth, row: NumRow, context: Context, term: TermId) -> Result<Poly, Refusal> {
        let question = SumOf { depth, row, context, term };
        if let Some(sum) = self.sums.get(&question) {
            return Ok(sum.clone());
        }
        self.store.enter()?;
        let result = self.sum_of_parts(depth, row, context, term);
        self.store.leave();
        let sum = result?;
        self.sums.insert(question, sum.clone());
        Ok(sum)
    }

    fn sum_of_parts(&mut self, depth: Depth, row: NumRow, context: Context, term: TermId) -> Result<Poly, Refusal> {
        let value = self.eval(depth, context, term)?;
        let value = self.bare(value);
        if let Term::Lit(literal) = self.store.get(value)
            && let Some(constant) = self.store.integer(literal)?
        {
            return Ok(Poly::constant(constant));
        }
        let Some((op, left, right)) = self.arith(row, value) else {
            return Ok(Poly::part(value));
        };
        if matches!(op, NumOp::Div | NumOp::Less | NumOp::Equal) {
            return Ok(Poly::part(value));
        }
        let mut left = self.sum_of(depth, row, context, left)?;
        let right = self.sum_of(depth, row, context, right)?;
        self.store.charge(left.size() + right.size())?;
        if op != NumOp::Mul {
            let factor = if op == NumOp::Add {
                Integer::Small(1)
            } else {
                Integer::Small(-1)
            };
            left.add_scaled(&factor, &right);
            return Ok(left);
        }
        if (left.parts.len() + 1) * (right.parts.len() + 1) > MOST_PARTS {
            return Ok(Poly::part(value));
        }
        self.store.charge(left.size() * right.size())?;
        Ok(left.times(&right))
    }

    /// Returns the operation and both arguments, if `term` is a call of an operation for the numbers `row`.
    pub(crate) fn arith(&self, row: NumRow, term: TermId) -> Option<(NumOp, TermId, TermId)> {
        let Term::App(Mode::Total, function, arguments) = self.store.get(term) else {
            return None;
        };
        let Term::Prim(Prim::Arith(op, op_row)) = self.store.get(function) else {
            return None;
        };
        if op_row != row || self.store.arg_count(arguments) != 2 {
            return None;
        }
        Some((op, self.store.nth_arg(0, arguments)?, self.store.nth_arg(1, arguments)?))
    }

    /// Returns whether two integers of the type `ty` are the same sum of products.
    pub(crate) fn same_sum(&mut self, row: NumRow, context: Context, left: TermId, right: TermId, ty: TermId) -> Result<bool, Refusal> {
        // First compare the parts as they are written.
        if self.sum_of(Depth::Deep, row, context, left)? == self.sum_of(Depth::Deep, row, context, right)? {
            return Ok(true);
        }
        let left_sum = self.sum_of(Depth::Typed, row, context, left)?;
        let right_sum = self.sum_of(Depth::Typed, row, context, right)?;
        let left_value = self.eval(Depth::Typed, context, left)?;
        let right_value = self.eval(Depth::Typed, context, right)?;
        if !left_sum.is_more(self.bare(left_value)) && !right_sum.is_more(self.bare(right_value)) {
            return Ok(false);
        }
        let difference = left_sum.minus(&right_sum);
        if !difference.constant.is_zero() {
            return Ok(false);
        }
        self.cancels(context, &difference, ty)
    }

    /// Returns whether the parts add up to nothing after equal terms get the same name. Each pair of terms is compared at most once.
    fn cancels(&mut self, context: Context, sum: &Poly, ty: TermId) -> Result<bool, Refusal> {
        let mut names: BTreeMap<TermId, TermId> = BTreeMap::new();
        let mut known: Vec<TermId> = Vec::new();
        for term in sum.parts.keys().flatten() {
            if names.contains_key(term) {
                continue;
            }
            let mut name = *term;
            for other in &known {
                if self.same(context, *other, *term, ty)? {
                    name = *other;
                    break;
                }
            }
            if name == *term {
                known.push(name);
            }
            names.insert(*term, name);
        }
        let mut renamed = Poly::default();
        for (terms, factor) in &sum.parts {
            let mut product = Vec::new();
            for term in terms {
                product.push(names[term]);
            }
            renamed.add_part(factor, product);
        }
        Ok(renamed.is_zero())
    }
}
