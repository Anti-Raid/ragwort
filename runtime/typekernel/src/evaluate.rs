//! Evaluation of total terms in types. See the first section of `Compare.lean`. Each step is an equation of `Equal` in `Rules.lean`, whose name stands
//! at the step.

use crate::count::Count;
use crate::kernel::Kernel;
use crate::refusal::Refusal;
use crate::store::Context;
use crate::term::{Base, Lit, Mode, NumOp, NumRow, Prim, Term, TermId};

/// Which parts of a term evaluation enters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Depth {
    /// Everything that is needed for the result, without regard to types.
    Deep,
    /// Only steps that keep the types inside of the term.
    Typed,
}

/// What a test can tell about a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Lit(Lit),
    /// A value of the data type with this number.
    Data(u32),
    /// Any other value.
    Other,
}

impl Kernel {
    /// Evaluates `term` until the form of the result is known.
    pub(crate) fn eval(&mut self, depth: Depth, context: Context, term: TermId) -> Result<TermId, Refusal> {
        if let Some(value) = self.values.get(&(depth, context, term)) {
            return Ok(*value);
        }
        self.store.enter()?;
        let result = self.eval_steps(depth, context, term);
        self.store.leave();
        let value = result?;
        self.values.insert((depth, context, term), value);
        Ok(value)
    }

    fn eval_steps(&mut self, depth: Depth, context: Context, term: TermId) -> Result<TermId, Refusal> {
        match self.store.get(term) {
            Term::Var(index) => {
                // Equal.known
                if let Some(value) = self.store.entry(context, index).and_then(|entry| entry.value) {
                    let value = self.store.shift(value, index + 1)?;
                    return self.eval(depth, context, value);
                }
                Ok(term)
            }
            Term::App(Mode::Total, function, arguments) => {
                let function = self.eval(depth, context, function)?;
                // Equal.param, Equal.body
                if let Some(body) = self.enter_function(Mode::Total, function, arguments)? {
                    return self.eval(depth, context, body);
                }
                self.eval_call(depth, context, function, arguments)
            }
            // Equal.letIn
            Term::Let(_, _, value, body) => {
                let body = self.store.inst(body, value)?;
                self.eval(depth, context, body)
            }
            Term::Ite(test, yes, first, no, second) => {
                let value = self.eval(Depth::Deep, context, test)?;
                let Some(shape) = self.shape(value) else {
                    if depth == Depth::Typed {
                        return Ok(term);
                    }
                    return self.store.add(Term::Ite(value, yes, first, no, second));
                };
                // Equal.iteTrue, Equal.iteFalse
                let branch = if Self::truthy(shape) {
                    first
                } else {
                    second
                };
                let proof = self.store.trivial()?;
                let branch = self.store.inst(branch, proof)?;
                self.eval(depth, context, branch)
            }
            Term::Match(parameters, value, arms) => {
                let value = self.eval(depth, context, value)?;
                // Equal.caseOf
                if let Some((_, ctor, fields)) = self.made(value)
                    && let Some(arm) = self.store.nth_case(ctor, arms)
                {
                    let fields = self.store.drop_args(parameters, fields);
                    let proof = self.store.trivial()?;
                    let fields = self.store.snoc(Count::Erased, proof, fields)?;
                    let call = self.store.apply(Mode::Total, arm, fields)?;
                    return self.eval(depth, context, call);
                }
                if depth == Depth::Typed {
                    return Ok(term);
                }
                self.store.add(Term::Match(parameters, value, arms))
            }
            Term::Field(index, value) => {
                let value = self.eval(depth, context, value)?;
                // Equal.field
                if let Some((data, ctor, fields)) = self.made(value)
                    && self.module.ctor(data, ctor).is_some_and(|ctor| !ctor.cells.contains(&true))
                    && let Some(field) = self.store.nth_arg(index, fields)
                {
                    return self.eval(depth, context, field);
                }
                if depth == Depth::Typed {
                    return Ok(term);
                }
                self.store.add(Term::Field(index, value))
            }
            // Equal.the. The type is kept on a term that waits for a value, since such a term does not show its type.
            Term::The(ty, inner) => {
                let value = self.eval(depth, context, inner)?;
                let value = self.bare(value);
                if depth == Depth::Typed && matches!(self.store.get(value), Term::Ite(..) | Term::Match(..) | Term::Fix(..)) {
                    return self.store.add(Term::The(ty, value));
                }
                Ok(value)
            }
            // Equal.up, Equal.down
            Term::Up(_, inner) | Term::Down(_, inner, _) if depth == Depth::Deep => self.eval(depth, context, inner),
            _ => Ok(term),
        }
    }

    /// Returns the data type, the constructor and the arguments of a value, if it is a call of a constructor with all its arguments.
    fn made(&self, value: TermId) -> Option<(u32, u32, TermId)> {
        let Term::App(Mode::Total, function, arguments) = self.store.get(value) else {
            return None;
        };
        let Term::Ctor(data, ctor) = self.store.get(function) else {
            return None;
        };
        let cells = &self.module.ctor(data, ctor)?.cells;
        if self.store.arg_count(arguments) as usize == cells.len() {
            Some((data, ctor, arguments))
        } else {
            None
        }
    }

    /// Returns the body of a function that is written out, for all its arguments at once.
    pub(crate) fn enter_function(&mut self, mode: Mode, function: TermId, arguments: TermId) -> Result<Option<TermId>, Refusal> {
        let mut body = function;
        let mut rest = arguments;
        loop {
            match (self.store.get(body), self.store.get(rest)) {
                (Term::Lam(count, _, inner), Term::Arg(argument_count, argument, more)) if count == argument_count => {
                    body = self.store.inst(inner, argument)?;
                    rest = more;
                }
                (Term::Body(body_mode, result), Term::Done) if body_mode == mode => return Ok(Some(result)),
                _ => return Ok(None),
            }
        }
    }

    /// Evaluates a call of something that is no written-out function.
    fn eval_call(&mut self, depth: Depth, context: Context, function: TermId, arguments: TermId) -> Result<TermId, Refusal> {
        let call = self.store.apply(Mode::Total, function, arguments)?;
        let bare = self.bare(function);
        match self.store.get(bare) {
            // Equal.prim
            Term::Prim(prim) if depth == Depth::Deep => Ok(self.compute(context, prim, arguments)?.unwrap_or(call)),
            // Equal.isData
            Term::IsData(data) if depth == Depth::Deep => {
                let Term::Arg(_, argument, _) = self.store.get(arguments) else {
                    return Ok(call);
                };
                let value = self.eval(Depth::Deep, context, argument)?;
                match self.shape(value) {
                    Some(shape) => self.store.bool(shape == Shape::Data(data)),
                    None => Ok(call),
                }
            }
            // Equal.fix. The function is entered only if it does not get stuck at once.
            Term::Fix(parameters, body) if self.store.arg_count(arguments) == parameters => {
                let again = self.store.add(Term::Again(parameters, body))?;
                let inner = self.store.snoc(Count::Many, again, arguments)?;
                let inner = self.store.apply(Mode::Total, body, inner)?;
                let result = self.eval(depth, context, inner)?;
                let waiting = self.bare(result);
                if matches!(self.store.get(waiting), Term::Ite(..) | Term::Match(..)) {
                    return Ok(call);
                }
                Ok(result)
            }
            // Equal.again
            Term::Again(parameters, body) if self.store.arg_count(arguments) == parameters + 1 => {
                let fix = self.store.add(Term::Fix(parameters, body))?;
                let arguments = self.store.take_args(parameters, arguments)?;
                let call = self.store.apply(Mode::Total, fix, arguments)?;
                self.eval(depth, context, call)
            }
            _ => Ok(call),
        }
    }

    /// Computes a primitive, if its arguments are values. An `Int` that needs more than 63 bits is not computed, so the call stays as it is.
    fn compute(&mut self, context: Context, prim: Prim, arguments: TermId) -> Result<Option<TermId>, Refusal> {
        let mut values = Vec::new();
        let mut rest = arguments;
        while let Term::Arg(_, argument, more) = self.store.get(rest) {
            let value = self.eval(Depth::Deep, context, argument)?;
            values.push(self.shape(value));
            rest = more;
        }
        let result = match (prim, values.as_slice()) {
            (Prim::Arith(op, row @ (NumRow::Fixed | NumRow::Exact)), [Some(Shape::Lit(left)), Some(Shape::Lit(right))]) => return self.compute_integers(op, row, *left, *right),
            (Prim::StringLength, [Some(Shape::Lit(Lit::String(text)))]) => {
                let length = self.store.get_text(*text).chars().count();
                i64::try_from(length).ok().and_then(Lit::int)
            }
            // The kernel does not know which kind of number this is.
            (Prim::Is(Base::Int | Base::BigInt | Base::Float), [Some(Shape::Lit(Lit::Number(_)))]) => None,
            (Prim::Is(base), [Some(Shape::Lit(literal))]) => Some(Lit::Bool(base.holds(*literal))),
            (Prim::Is(_), [Some(Shape::Data(_) | Shape::Other)]) => Some(Lit::Bool(false)),
            // The first argument is the type of the value.
            (Prim::IsNil, [_, Some(shape)]) => Some(Lit::Bool(*shape == Shape::Lit(Lit::Nil))),
            (Prim::Truthy, [_, Some(shape)]) => Some(Lit::Bool(Self::truthy(*shape))),
            (Prim::Same(kind), [Some(Shape::Lit(Lit::Other(left_kind, left))), Some(Shape::Lit(Lit::Other(right_kind, right)))]) if *left_kind == kind && *right_kind == kind => {
                Some(Lit::Bool(left == right))
            }
            _ => None,
        };
        match result {
            Some(literal) => Ok(Some(self.store.add(Term::Lit(literal))?)),
            None => Ok(None),
        }
    }

    fn compute_integers(&mut self, op: NumOp, row: NumRow, left: Lit, right: Lit) -> Result<Option<TermId>, Refusal> {
        let (Some(left), Some(right)) = (self.store.integer(left)?, self.store.integer(right)?) else {
            return Ok(None);
        };
        self.store.charge(left.size() * right.size())?;
        let integer = match op {
            NumOp::Add => left.plus(&right),
            NumOp::Sub => left.minus(&right),
            NumOp::Mul => left.times(&right),
            // A quotient is no total term.
            NumOp::Div => return Ok(None),
            NumOp::Less => return Ok(Some(self.store.bool(left.less(&right))?)),
            NumOp::Equal => return Ok(Some(self.store.bool(left == right)?)),
        };
        let literal = self.store.integer_literal(&integer)?;
        if row == NumRow::Fixed && !matches!(self.store.get(literal), Term::Lit(Lit::Int(_))) {
            return Ok(None);
        }
        Ok(Some(literal))
    }

    /// Returns what tests can tell about a term, or nothing if it is no value yet.
    fn shape(&self, term: TermId) -> Option<Shape> {
        match self.store.get(term) {
            Term::Lit(literal) => Some(Shape::Lit(literal)),
            Term::Prim(_) | Term::Ctor(..) | Term::IsData(_) | Term::Data(_) | Term::Lam(..) | Term::Body(..) | Term::Fix(..) | Term::Again(..) => Some(Shape::Other),
            Term::App(Mode::Total, function, _) => match self.store.get(function) {
                Term::Ctor(data, _) => Some(Shape::Data(data)),
                _ => None,
            },
            _ => None,
        }
    }

    fn truthy(shape: Shape) -> bool {
        match shape {
            Shape::Lit(literal) => literal.truthy(),
            Shape::Data(_) | Shape::Other => true,
        }
    }

    /// Returns the term without the type that is written on it.
    pub(crate) fn bare(&self, term: TermId) -> TermId {
        match self.store.get(term) {
            Term::The(_, inner) => inner,
            _ => term,
        }
    }

    /// Evaluates a type until its form is known.
    pub fn exposed(&mut self, context: Context, ty: TermId) -> Result<TermId, Refusal> {
        self.eval(Depth::Typed, context, ty)
    }

    /// Computes the value of a term, for tests. The result can be part of a larger term if the term is no literal.
    pub fn compute_value(&mut self, context: Context, term: TermId) -> Result<TermId, Refusal> {
        self.eval(Depth::Deep, context, term)
    }
}
