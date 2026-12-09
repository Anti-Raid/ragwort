//! Rules that simplify the calls of intrinsic operations when code is compiled.
//!
//! An operation may have a [`Rule`]. The compiler calls it for each call of the operation, with a [`Simplify`] view of the call.
//! The view says what is known about each argument. The rule returns a [`Rewrite`]: an expression with the same value. It returns
//! `None` to keep the call.
//!
//! The compiler keeps the meaning of the call:
//!
//! - An argument that the rewrite drops still runs if it has an effect.
//! - An argument that the rewrite uses twice runs once.
//! - The arguments run in the order they are written.
//!
//! The compiler simplifies the calls of a rewrite again. It stops after a few rounds, so rules that undo each other end.
//!
//! A rule must fault where the call faults. A rule may drop a call that faults only if the operation is
//! [`Traits::DISCARD`](crate::Traits::DISCARD).
//!
//! An example: `(cadr x)` becomes `(car (cdr x))`.
//!
//! ```ignore
//! fn cadr<'gc>(_: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
//!     let mut rewrite = Rewrite::new();
//!     let x = rewrite.arg(0);
//!     let rest = rewrite.call(Callee::Core(CoreIntrinsic::Cdr), &[x]);
//!     rewrite.call(Callee::Core(CoreIntrinsic::Car), &[rest]);
//!     Some(rewrite)
//! }
//! ```

use ragwort_types::gc::{Mutation, Value};

use crate::{IntrinsicRef, Fuel, CoreIntrinsic};

/// A rule of an operation. See the [module documentation](self).
pub type Rule = for<'v, 'gc> fn(&mut Simplify<'v, 'gc>) -> Option<Rewrite<'gc>>;

/// An operation that a rewrite or a known argument calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    Core(CoreIntrinsic),
    Intrinsic(IntrinsicRef),
}

impl Callee {
    /// Returns the name of the operation.
    pub fn name(self) -> &'static str {
        match self {
            Callee::Core(intrinsic) => intrinsic.name(),
            Callee::Intrinsic(intrinsic) => intrinsic.name(),
        }
    }

    /// Returns whether the operation takes `count` arguments.
    pub fn takes(self, count: usize) -> bool {
        match self {
            Callee::Core(intrinsic) => intrinsic.expected_arity().is_none_or(|expected| expected.takes(count)),
            Callee::Intrinsic(intrinsic) => intrinsic.def().takes(count),
        }
    }
}

/// What the compiler knows about one argument of a call.
#[derive(Clone, Copy, Debug)]
pub enum Known<'v, 'gc> {
    /// The argument is a constant.
    Constant(Value<'gc>),
    /// The argument is a call of `callee`, or a variable bound to one. The call can be dropped. `parts` holds its arguments that
    /// are constants. A rewrite can use any of its arguments with [`Rewrite::part`].
    Made { callee: Callee, parts: &'v [Option<Value<'gc>>] },
    /// Nothing is known.
    Unknown,
}

/// A call as a rule sees it.
pub struct Simplify<'v, 'gc> {
    mc: &'v Mutation<'gc>,
    callee: Callee,
    args: &'v [Known<'v, 'gc>],
    fuel: &'v mut Fuel,
}

impl<'v, 'gc> Simplify<'v, 'gc> {
    /// Returns the view of a call of `callee` with the arguments `args`. A rule may spend `fuel` on work such as joining strings.
    pub fn new(mc: &'v Mutation<'gc>, callee: Callee, args: &'v [Known<'v, 'gc>], fuel: &'v mut Fuel) -> Self {
        Simplify { mc, callee, args, fuel }
    }

    pub fn mc(&self) -> &'v Mutation<'gc> {
        self.mc
    }

    /// Returns the operation that is called.
    pub fn callee(&self) -> Callee {
        self.callee
    }

    /// Returns the number of arguments.
    pub fn len(&self) -> usize {
        self.args.len()
    }

    /// Returns whether the call has no arguments.
    pub fn is_empty(&self) -> bool {
        self.args.is_empty()
    }

    /// Returns what is known about argument `index`. An argument past the last is [`Known::Unknown`].
    pub fn arg(&self, index: usize) -> Known<'v, 'gc> {
        self.args.get(index).copied().unwrap_or(Known::Unknown)
    }

    /// Returns argument `index` if it is a constant.
    pub fn constant(&self, index: usize) -> Option<Value<'gc>> {
        match self.arg(index) {
            Known::Constant(value) => Some(value),
            Known::Made { .. } | Known::Unknown => None,
        }
    }

    /// Returns operation `op` of the group of the called operation.
    pub fn sibling(&self, op: u16) -> Option<Callee> {
        match self.callee {
            Callee::Intrinsic(intrinsic) => intrinsic.sibling(op).map(Callee::Intrinsic),
            Callee::Core(_) => None,
        }
    }

    /// Returns the fuel that the rule may spend.
    pub fn fuel(&mut self) -> &mut Fuel {
        self.fuel
    }
}

/// One part of a [`Rewrite`].
#[derive(Clone, Copy, Debug)]
pub enum Part<'gc> {
    /// An argument of the call.
    Arg(usize),
    Constant(Value<'gc>),
    /// Argument `index` of argument `arg`, which is [`Known::Made`].
    Part { arg: usize, index: usize },
    /// A call of `callee` with the parts `operands` of [`Rewrite::operands`].
    Call { callee: Callee, first: usize, count: usize },
}

/// The expression that a rule gives for a call. It is a list of parts. A call names earlier parts as its arguments. The last part is
/// the value of the expression. Every other part is the argument of exactly one call.
#[derive(Clone, Debug, Default)]
pub struct Rewrite<'gc> {
    parts: Vec<Part<'gc>>,
    operands: Vec<usize>,
}

impl<'gc> Rewrite<'gc> {
    pub fn new() -> Self {
        Rewrite::default()
    }

    /// Returns a rewrite to the constant `value`.
    pub fn to_constant(value: Value<'gc>) -> Self {
        let mut rewrite = Rewrite::new();
        rewrite.constant(value);
        rewrite
    }

    /// Returns a rewrite to argument `index` of the call.
    pub fn to_arg(index: usize) -> Self {
        let mut rewrite = Rewrite::new();
        rewrite.arg(index);
        rewrite
    }

    /// Adds argument `index` of the call, and returns its part.
    pub fn arg(&mut self, index: usize) -> usize {
        self.add(Part::Arg(index))
    }

    /// Adds the constant `value`, and returns its part.
    pub fn constant(&mut self, value: Value<'gc>) -> usize {
        self.add(Part::Constant(value))
    }

    /// Adds argument `index` of argument `arg`, and returns its part. Argument `arg` must be [`Known::Made`].
    pub fn part(&mut self, arg: usize, index: usize) -> usize {
        self.add(Part::Part { arg, index })
    }

    /// Adds a call of `callee` with the parts `args`, and returns its part.
    pub fn call(&mut self, callee: Callee, args: &[usize]) -> usize {
        let first = self.operands.len();
        self.operands.extend_from_slice(args);
        self.add(Part::Call { callee, first, count: args.len() })
    }

    fn add(&mut self, part: Part<'gc>) -> usize {
        self.parts.push(part);
        self.parts.len() - 1
    }

    /// Returns the parts in order. The last is the value.
    pub fn parts(&self) -> &[Part<'gc>] {
        &self.parts
    }

    /// Returns the parts that call `first..first + count` passes.
    pub fn operands(&self, first: usize, count: usize) -> &[usize] {
        &self.operands[first..first + count]
    }

    /// Returns whether the rewrite is well formed for a call with the arguments `args`. Each argument and part it names exists. Each
    /// call names earlier parts and takes that many arguments. Every part but the last is used by exactly one call.
    pub fn fits(&self, args: &[Known<'_, 'gc>]) -> bool {
        let Some(last) = self.parts.len().checked_sub(1) else { return false };
        let mut used = vec![false; self.parts.len()];
        for (index, part) in self.parts.iter().enumerate() {
            let fits = match *part {
                Part::Arg(arg) => arg < args.len(),
                Part::Constant(_) => true,
                Part::Part { arg, index } => matches!(args.get(arg), Some(Known::Made { parts, .. }) if index < parts.len()),
                Part::Call { callee, first, count } => {
                    let mut fits = callee.takes(count);
                    for &operand in &self.operands[first..first + count] {
                        if operand >= index || used[operand] {
                            fits = false;
                        } else {
                            used[operand] = true;
                        }
                    }
                    fits
                }
            };
            if !fits {
                return false;
            }
        }
        used[..last].iter().all(|&used| used)
    }
}
