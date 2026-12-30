//! Finds out which values of a function are numbers, and the range of each fixnum. [`Program::unbox`] and the copies of loops build on it.
//!
//! The analysis starts from values that it has not seen and visits the blocks until nothing changes, so a loop variable can depend on itself. A
//! range that keeps growing is widened to the next constant that the function compares something with, and later to the end of the fixnum range.
//!
//! A branch on a comparison narrows the ranges of what it compares, in every block that is reached only through that side of the branch. The ranges
//! are narrowed when they are looked up, from the ranges of that moment, so no narrowed range can outlive the range that it came from.

use super::*;

/// The most narrowings that one lookup applies.
const NARROWINGS: usize = 8;

/// The most constants that ranges are widened to.
const THRESHOLDS: usize = 24;

/// The passes over the function before ranges are widened, before they are widened to the ends of the fixnum range, and at most.
const EXACT_SWEEPS: usize = 2;
const CAREFUL_SWEEPS: usize = 40;
const SWEEPS: usize = 128;

/// The fixnums that a value can be, both ends included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Range {
    pub low: i64,
    pub high: i64,
}

impl Range {
    pub const ALL: Range = Range { low: Value::MIN_FIXNUM, high: Value::MAX_FIXNUM };

    /// The largest integer up to which a flonum holds every integer.
    const EXACT_FLOAT: i64 = 1 << f64::MANTISSA_DIGITS;

    /// Returns the range between `low` and `high`, or `None` if one of them overflowed or is no fixnum.
    fn checked(low: Option<i64>, high: Option<i64>) -> Option<Range> {
        let (low, high) = (low?, high?);
        if low < Value::MIN_FIXNUM || high > Value::MAX_FIXNUM {
            return None;
        }
        Some(Range { low, high })
    }

    fn plus(self, other: Range) -> Option<Range> {
        Range::checked(self.low.checked_add(other.low), self.high.checked_add(other.high))
    }

    fn minus(self, other: Range) -> Option<Range> {
        Range::checked(self.low.checked_sub(other.high), self.high.checked_sub(other.low))
    }

    fn times(self, other: Range) -> Option<Range> {
        let first = self.low.checked_mul(other.low)?;
        let (mut low, mut high) = (first, first);
        for (left, right) in [(self.low, other.high), (self.high, other.low), (self.high, other.high)] {
            let product = left.checked_mul(right)?;
            low = low.min(product);
            high = high.max(product);
        }
        Range::checked(Some(low), Some(high))
    }

    /// Returns the range of the common bits of two fixnums.
    fn and(self, other: Range) -> Range {
        match (self.low >= 0, other.low >= 0) {
            (true, true) => Range { low: 0, high: self.high.min(other.high) },
            (true, false) => Range { low: 0, high: self.high },
            (false, true) => Range { low: 0, high: other.high },
            (false, false) => Range::ALL,
        }
    }

    fn join(self, other: Range) -> Range {
        Range { low: self.low.min(other.low), high: self.high.max(other.high) }
    }

    fn has_zero(self) -> bool {
        self.low <= 0 && self.high >= 0
    }

    /// Returns whether a flonum holds each of the fixnums exactly.
    fn is_exact_float(self) -> bool {
        self.low >= -Self::EXACT_FLOAT && self.high <= Self::EXACT_FLOAT
    }

    /// Returns the fixnums of the range for which `relation` to some fixnum of `other` can hold, or `None` if there are none.
    fn narrowed(self, relation: Relation, other: Range) -> Option<Range> {
        let Range { mut low, mut high } = self;
        match relation {
            Relation::Equal => {
                low = low.max(other.low);
                high = high.min(other.high);
            }
            Relation::Unequal => {
                if other.low == other.high {
                    if low == other.low {
                        low += 1;
                    }
                    if high == other.low {
                        high -= 1;
                    }
                }
            }
            Relation::Less => high = high.min(other.high - 1),
            Relation::AtMost => high = high.min(other.high),
            Relation::Greater => low = low.max(other.low + 1),
            Relation::AtLeast => low = low.max(other.low),
        }
        if low > high {
            return None;
        }
        Some(Range { low, high })
    }
}

/// How a comparison says that its first operand relates to the second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Relation {
    Equal,
    Unequal,
    Less,
    AtMost,
    Greater,
    AtLeast,
}

impl Relation {
    fn of(intrinsic: Intrinsic) -> Option<Relation> {
        Some(match intrinsic {
            // Fixnums are the same object if they are equal.
            Intrinsic::NumEq | Intrinsic::Eq => Relation::Equal,
            Intrinsic::Lt => Relation::Less,
            Intrinsic::Le => Relation::AtMost,
            Intrinsic::Gt => Relation::Greater,
            Intrinsic::Ge => Relation::AtLeast,
            _ => return None,
        })
    }

    /// Returns the relation of two fixnums for which this one does not hold.
    fn negated(self) -> Relation {
        match self {
            Relation::Equal => Relation::Unequal,
            Relation::Unequal => Relation::Equal,
            Relation::Less => Relation::AtLeast,
            Relation::AtMost => Relation::Greater,
            Relation::Greater => Relation::AtMost,
            Relation::AtLeast => Relation::Less,
        }
    }

    /// Returns the relation of the second operand to the first.
    fn mirrored(self) -> Relation {
        match self {
            Relation::Equal | Relation::Unequal => self,
            Relation::Less => Relation::Greater,
            Relation::AtMost => Relation::AtLeast,
            Relation::Greater => Relation::Less,
            Relation::AtLeast => Relation::AtMost,
        }
    }
}

/// What is known of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Known {
    /// The analysis has found no way that the value gets made.
    Unseen,
    Fixnum(Range),
    Flonum,
    /// `#t` or `#f`, from a comparison.
    Bool,
    Unknown,
}

impl Known {
    pub const FIXNUM: Known = Known::Fixnum(Range::ALL);

    fn of_constant<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Known {
        if let Some(number) = value.as_fixnum() {
            Known::Fixnum(Range { low: number, high: number })
        } else if value.as_flonum(mc).is_some() {
            Known::Flonum
        } else {
            Known::Unknown
        }
    }

    fn join(self, other: Known) -> Known {
        match (self, other) {
            (Known::Unseen, known) | (known, Known::Unseen) => known,
            (Known::Fixnum(first), Known::Fixnum(second)) => Known::Fixnum(first.join(second)),
            (Known::Flonum, Known::Flonum) => Known::Flonum,
            (Known::Bool, Known::Bool) => Known::Bool,
            _ => Known::Unknown,
        }
    }

    /// Returns what is known of the result of `intrinsic`, and the operation on unboxed operands that computes it, if there is one.
    fn of_result(intrinsic: Intrinsic, args: &[Known]) -> (Known, Option<UnboxedOp>) {
        if args.contains(&Known::Unseen) {
            return (Known::Unseen, None);
        }
        match (intrinsic, args) {
            (Intrinsic::VectorLength | Intrinsic::StringLength | Intrinsic::BytevectorLength | Intrinsic::TableLength, [_]) => {
                (Known::Fixnum(Range { low: 0, high: i64::from(i32::MAX) }), None)
            }
            (Intrinsic::CharToInteger, [_]) => (Known::Fixnum(Range { low: 0, high: 0x10_FFFF }), None),
            (Intrinsic::Not, [Known::Bool]) => (Known::Bool, Some(UnboxedOp::BoolNot)),
            (_, &[Known::Fixnum(left), Known::Fixnum(right)]) => Known::of_fixnums(intrinsic, left, right),
            (_, [Known::Flonum, Known::Flonum]) => Known::of_flonums(intrinsic),
            (_, &[Known::Flonum, Known::Fixnum(fixnum)] | &[Known::Fixnum(fixnum), Known::Flonum]) => {
                // An exact 0 times a flonum is an exact 0, and dividing by an exact 0 is an error.
                let scales = matches!(intrinsic, Intrinsic::Mul | Intrinsic::Div);
                if fixnum.is_exact_float() && !(scales && fixnum.has_zero()) {
                    Known::of_flonums(intrinsic)
                } else {
                    (Known::Unknown, None)
                }
            }
            _ => (Known::Unknown, None),
        }
    }

    fn of_fixnums(intrinsic: Intrinsic, left: Range, right: Range) -> (Known, Option<UnboxedOp>) {
        let (range, op) = match intrinsic {
            Intrinsic::Add => (left.plus(right), UnboxedOp::I64Add),
            Intrinsic::Sub => (left.minus(right), UnboxedOp::I64Sub),
            Intrinsic::Mul => (left.times(right), UnboxedOp::I64Mul),
            Intrinsic::BitwiseAnd => (Some(left.and(right)), UnboxedOp::I64BitAnd),
            Intrinsic::NumEq | Intrinsic::Eq => return (Known::Bool, Some(UnboxedOp::I64Eq)),
            Intrinsic::Lt => return (Known::Bool, Some(UnboxedOp::I64Lt)),
            Intrinsic::Le => return (Known::Bool, Some(UnboxedOp::I64Le)),
            Intrinsic::Gt => return (Known::Bool, Some(UnboxedOp::I64Gt)),
            Intrinsic::Ge => return (Known::Bool, Some(UnboxedOp::I64Ge)),
            _ => return (Known::Unknown, None),
        };
        match range {
            Some(range) => (Known::Fixnum(range), Some(op)),
            // The result can be a bignum.
            None => (Known::Unknown, None),
        }
    }

    fn of_flonums(intrinsic: Intrinsic) -> (Known, Option<UnboxedOp>) {
        let op = match intrinsic {
            Intrinsic::Add => UnboxedOp::F64Add,
            Intrinsic::Sub => UnboxedOp::F64Sub,
            Intrinsic::Mul => UnboxedOp::F64Mul,
            Intrinsic::Div => UnboxedOp::F64Div,
            Intrinsic::NumEq => UnboxedOp::F64Eq,
            Intrinsic::Lt => UnboxedOp::F64Lt,
            Intrinsic::Le => UnboxedOp::F64Le,
            Intrinsic::Gt => UnboxedOp::F64Gt,
            Intrinsic::Ge => UnboxedOp::F64Ge,
            _ => return (Known::Unknown, None),
        };
        if op.dst_rep() == Rep::Bool {
            (Known::Bool, Some(op))
        } else {
            (Known::Flonum, Some(op))
        }
    }
}

/// What the analysis takes for granted in one loop. A copy of the loop runs only if it holds.
#[derive(Clone, Default)]
pub(super) struct Assumed {
    /// The kinds of values from before the loop.
    pub kinds: std::vec::Vec<(Val, Known)>,
    /// Whether each block is in the loop.
    pub within: std::vec::Vec<bool>,
    /// Tests for equality that decide the same as another comparison of the same operands.
    pub tests: std::vec::Vec<(Val, Intrinsic)>,
}

/// A comparison that a block is reached through.
struct Passed {
    relation: Relation,
    left: Val,
    right: Val,
    /// The nearest one that the blocks above are reached through.
    above: Option<u32>,
}

pub(super) struct Facts {
    known: std::vec::Vec<Known>,
    passed: std::vec::Vec<Passed>,
    /// The nearest comparison that each block is reached through.
    nearest: std::vec::Vec<Option<u32>>,
    assumed: Assumed,
    /// Constants that values are compared with, and their neighbors, in order.
    thresholds: std::vec::Vec<i64>,
}

impl Facts {
    /// Analyzes `function`, in which each block comes after those that dominate it. `pass` is the work of one pass over the function. Returns
    /// `None` if the analysis does not settle.
    pub fn of<'gc>(mc: &Mutation<'gc>, function: &Function<'_, 'gc>, flow: &Flow, assumed: &Assumed, pass: u64) -> Result<Option<Facts>, CompileError> {
        mc.spend_work(pass)?;
        let mut facts = Facts { known: vec![Known::Unseen; function.values as usize], passed: std::vec::Vec::new(), nearest: vec![None; function.blocks.len()], assumed: assumed.clone(), thresholds: std::vec::Vec::new() };
        for value in iter::once(&function.this).chain(&function.params).chain(&function.rest) {
            facts.known[value.0 as usize] = Known::Unknown;
        }
        facts.find_comparisons(function, flow);
        for sweep in 0..SWEEPS {
            mc.spend_work(pass)?;
            if !facts.sweep(mc, function, sweep) {
                return Ok(Some(facts));
            }
        }
        Ok(None)
    }

    /// Returns facts that say nothing about any value of `function`.
    pub fn none(function: &Function<'_, '_>) -> Facts {
        Facts {
            known: vec![Known::Unknown; function.values as usize],
            passed: std::vec::Vec::new(),
            nearest: vec![None; function.blocks.len()],
            assumed: Assumed::default(),
            thresholds: std::vec::Vec::new(),
        }
    }

    /// Finds the comparisons that each block is reached through, and the constants in them.
    fn find_comparisons(&mut self, function: &Function<'_, '_>, flow: &Flow) {
        let mut constants = HashMap::default();
        let mut comparisons = HashMap::default();
        for block in &function.blocks {
            for inst in &block.insts {
                match inst {
                    Inst::Const(dst, value) => {
                        if let Some(number) = value.as_fixnum() {
                            constants.insert(*dst, number);
                        }
                    }
                    Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } => {
                        let Some(relation) = Relation::of(self.assumed.test(*dst).unwrap_or(*intrinsic)) else { continue };
                        if let &[left, right] = args.as_slice() {
                            comparisons.insert(*dst, (relation, left, right));
                            for operand in [left, right] {
                                if let Some(&number) = constants.get(&operand) {
                                    self.thresholds.extend([number - 1, number, number + 1]);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        self.thresholds.sort_unstable();
        self.thresholds.dedup();
        self.thresholds.truncate(THRESHOLDS);
        for block in 1..function.blocks.len() {
            let above = self.nearest[flow.idom[block]];
            self.nearest[block] = above;
            let &[pred] = flow.preds[block].as_slice() else { continue };
            let End::Branch { test, then, other } = function.blocks[pred].end else { continue };
            if then == other {
                continue;
            }
            if let Some(&(mut relation, left, right)) = comparisons.get(&test) {
                if then.0 as usize != block {
                    relation = relation.negated();
                }
                self.nearest[block] = Some(self.passed.len() as u32);
                self.passed.push(Passed { relation, left, right, above });
            }
        }
    }

    /// Visits every block once, and returns whether anything changed.
    fn sweep<'gc>(&mut self, mc: &Mutation<'gc>, function: &Function<'_, 'gc>, sweep: usize) -> bool {
        let mut changed = false;
        for (index, block) in function.blocks.iter().enumerate() {
            for inst in &block.insts {
                let known = match inst {
                    Inst::Const(_, value) => Known::of_constant(mc, *value),
                    Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } => self.result(index, self.assumed.test(*dst).unwrap_or(*intrinsic), args).0,
                    Inst::UnboxI64 { .. } => Known::FIXNUM,
                    Inst::UnboxF64 { .. } => Known::Flonum,
                    _ => Known::Unknown,
                };
                for &value in inst.defs() {
                    let before = self.known[value.0 as usize];
                    let after = before.join(known);
                    if after != before {
                        self.known[value.0 as usize] = after;
                        changed = true;
                    }
                }
            }
            if let End::Jump(to, args) = &block.end {
                for (&arg, &param) in args.iter().zip(&function.blocks[to.0 as usize].params) {
                    let before = self.known[param.0 as usize];
                    let after = self.widened(before, before.join(self.passed_to(index, to.0 as usize, arg)), sweep);
                    if after != before {
                        self.known[param.0 as usize] = after;
                        changed = true;
                    }
                }
            }
        }
        changed
    }

    /// Returns `after`, with each end of its range that grew since `before` moved on to the next threshold.
    fn widened(&self, before: Known, after: Known, sweep: usize) -> Known {
        let (Known::Fixnum(old), Known::Fixnum(mut new)) = (before, after) else { return after };
        if sweep < EXACT_SWEEPS {
            return after;
        }
        let mut thresholds = self.thresholds.as_slice();
        if sweep >= CAREFUL_SWEEPS {
            thresholds = &[];
        }
        if new.low < old.low {
            let next = thresholds.iter().rev().find(|&&threshold| threshold <= new.low);
            new.low = next.copied().unwrap_or(Value::MIN_FIXNUM).max(Value::MIN_FIXNUM);
        }
        if new.high > old.high {
            let next = thresholds.iter().find(|&&threshold| threshold >= new.high);
            new.high = next.copied().unwrap_or(Value::MAX_FIXNUM).min(Value::MAX_FIXNUM);
        }
        Known::Fixnum(new)
    }

    /// Returns whether an operation on unboxed values can compute `intrinsic`, a comparison aside.
    pub fn is_arithmetic(intrinsic: Intrinsic) -> bool {
        matches!(intrinsic, Intrinsic::Add | Intrinsic::Sub | Intrinsic::Mul | Intrinsic::Div | Intrinsic::BitwiseAnd)
    }

    /// Returns whether `intrinsic` takes numbers that most likely have the same kind.
    pub fn combines(intrinsic: Intrinsic) -> bool {
        Facts::is_arithmetic(intrinsic) || matches!(intrinsic, Intrinsic::NumEq | Intrinsic::Lt | Intrinsic::Le | Intrinsic::Gt | Intrinsic::Ge)
    }

    /// Returns whether `ordering`, `<=` or `>=`, is sure to hold for two fixnums in `block`.
    pub fn is_sure(&self, block: usize, ordering: Intrinsic, left: Val, right: Val) -> bool {
        match (self.at(block, left), self.at(block, right)) {
            (Known::Fixnum(left), Known::Fixnum(right)) if ordering == Intrinsic::Le => left.high <= right.low,
            (Known::Fixnum(left), Known::Fixnum(right)) if ordering == Intrinsic::Ge => left.low >= right.high,
            _ => false,
        }
    }

    /// Returns what is known of `value` in every block.
    pub fn known(&self, value: Val) -> Known {
        self.known[value.0 as usize]
    }

    /// Returns what is known of `value` in `block`.
    pub fn at(&self, block: usize, value: Val) -> Known {
        self.narrowed(block, value, self.kind(block, value))
    }

    /// Returns what is known of `value` where `block` passes it to block `to`.
    fn passed_to(&self, block: usize, to: usize, value: Val) -> Known {
        // The tests come between the block before the loop and the loop.
        let mut within = block;
        if self.assumed.is_within(to) {
            within = to;
        }
        self.narrowed(block, value, self.kind(within, value))
    }

    /// Returns the kind of `value` in `block`, and its range without the comparisons that the block is reached through.
    fn kind(&self, block: usize, value: Val) -> Known {
        if self.assumed.is_within(block) {
            for &(assumed, known) in &self.assumed.kinds {
                if assumed == value {
                    return known;
                }
            }
        }
        self.known(value)
    }

    /// Returns `known`, what is known of `value`, narrowed by the comparisons that `block` is reached through.
    fn narrowed(&self, block: usize, value: Val, known: Known) -> Known {
        let Known::Fixnum(mut range) = known else { return known };
        let mut nearest = self.nearest[block];
        for _ in 0..NARROWINGS {
            let Some(index) = nearest else { break };
            let passed = &self.passed[index as usize];
            nearest = passed.above;
            let (relation, other) = if passed.left == value {
                (passed.relation, passed.right)
            } else if passed.right == value {
                (passed.relation.mirrored(), passed.left)
            } else {
                continue;
            };
            if let Known::Fixnum(other) = self.kind(block, other) {
                // Nothing is left if the block is never reached.
                let Some(narrowed) = range.narrowed(relation, other) else { return Known::Unseen };
                range = narrowed;
            }
        }
        Known::Fixnum(range)
    }

    /// Returns what is known of the result of `intrinsic` on `args` in `block`, and the operation on unboxed operands that computes it.
    pub fn result(&self, block: usize, intrinsic: Intrinsic, args: &[Val]) -> (Known, Option<UnboxedOp>) {
        match *args {
            [only] => Known::of_result(intrinsic, &[self.at(block, only)]),
            [left, right] => Known::of_result(intrinsic, &[self.at(block, left), self.at(block, right)]),
            _ => (Known::Unknown, None),
        }
    }

    /// Returns the operation on unboxed operands that computes `inst` of `block`, if there is one.
    pub fn unboxed(&self, block: usize, inst: &Inst<'_, '_>) -> Option<UnboxedOp> {
        match inst {
            Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } => self.result(block, self.assumed.test(*dst).unwrap_or(*intrinsic), args).1,
            _ => None,
        }
    }
}

impl Assumed {
    /// Returns the comparison that decides the same as the test with result `value`.
    pub fn test(&self, value: Val) -> Option<Intrinsic> {
        for &(test, intrinsic) in &self.tests {
            if test == value {
                return Some(intrinsic);
            }
        }
        None
    }

    fn is_within(&self, block: usize) -> bool {
        self.within.get(block) == Some(&true)
    }

    /// Returns whether the kind of `value` is assumed.
    pub fn has(&self, value: Val) -> bool {
        self.kinds.iter().any(|&(assumed, _)| assumed == value)
    }
}
