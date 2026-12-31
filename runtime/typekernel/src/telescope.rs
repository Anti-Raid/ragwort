//! Function types, arguments, fields and arms. See `Syntax.lean` and `Rules.lean`, which have a definition with the same name for each function.

use crate::count::Count;
use crate::refusal::Refusal;
use crate::store::{Context, Entry, Store};
use crate::term::{Base, Level, Lit, Mode, NumOp, Prim, Term, TermId};

/// What gets smaller with each call of a recursive function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// A value of a data type. The calls get parts of it.
    Parts,
    /// An integer that stays at 0 or above.
    Ints,
}

impl Store {
    /// Adds an argument at the end.
    pub(crate) fn snoc(&mut self, count: Count, argument: TermId, arguments: TermId) -> Result<TermId, Refusal> {
        if let Term::Arg(first_count, first, rest) = self.get(arguments) {
            let rest = self.snoc(count, argument, rest)?;
            return self.add(Term::Arg(first_count, first, rest));
        }
        let done = self.done();
        self.add(Term::Arg(count, argument, done))
    }

    pub(crate) fn arg_count(&self, arguments: TermId) -> u32 {
        let mut count = 0;
        let mut rest = arguments;
        while let Term::Arg(_, _, next) = self.get(rest) {
            count += 1;
            rest = next;
        }
        count
    }

    pub(crate) fn drop_args(&self, count: u32, arguments: TermId) -> TermId {
        let mut rest = arguments;
        for _ in 0..count {
            if let Term::Arg(_, _, next) = self.get(rest) {
                rest = next;
            }
        }
        rest
    }

    pub(crate) fn take_args(&mut self, count: u32, arguments: TermId) -> Result<TermId, Refusal> {
        if count > 0
            && let Term::Arg(first_count, first, rest) = self.get(arguments)
        {
            let rest = self.take_args(count - 1, rest)?;
            return self.add(Term::Arg(first_count, first, rest));
        }
        Ok(self.done())
    }

    pub(crate) fn nth_arg(&self, index: u32, arguments: TermId) -> Option<TermId> {
        match self.get(self.drop_args(index, arguments)) {
            Term::Arg(_, argument, _) => Some(argument),
            _ => None,
        }
    }

    pub(crate) fn nth_case(&self, index: u32, arms: TermId) -> Option<TermId> {
        let mut rest = arms;
        for _ in 0..index {
            let Term::Case(_, next) = self.get(rest) else {
                return None;
            };
            rest = next;
        }
        match self.get(rest) {
            Term::Case(arm, _) => Some(arm),
            _ => None,
        }
    }

    /// Returns the number of parameters of a function type.
    pub(crate) fn pis(&self, ty: TermId) -> u32 {
        let mut count = 0;
        let mut rest = ty;
        while let Term::Pi(_, _, next) = self.get(rest) {
            count += 1;
            rest = next;
        }
        count
    }

    /// Returns the mode in which a function type ends, or nothing if `ty` is no function type.
    pub(crate) fn ending(&self, ty: TermId) -> Option<Mode> {
        let mut rest = ty;
        while let Term::Pi(_, _, next) = self.get(rest) {
            rest = next;
        }
        match self.get(rest) {
            Term::Ret(mode, _) => Some(mode),
            Term::All(_) => Some(Mode::Total),
            _ => None,
        }
    }

    /// Returns whether `ty` is a function type that does not end in a statement.
    pub(crate) fn is_function(&self, ty: TermId) -> bool {
        let mut rest = ty;
        while let Term::Pi(_, _, next) = self.get(rest) {
            rest = next;
        }
        matches!(self.get(rest), Term::Ret(..))
    }

    /// Applies the type of a constructor to the parameters of its data type.
    pub(crate) fn apply_type(&mut self, parameters: TermId, ty: TermId) -> Result<Option<TermId>, Refusal> {
        match (self.get(parameters), self.get(ty)) {
            (Term::Done, _) => Ok(Some(ty)),
            (Term::Arg(Count::Erased, parameter, more), Term::Pi(Count::Erased, _, rest)) => {
                let rest = self.inst(rest, parameter)?;
                self.apply_type(more, rest)
            }
            _ => Ok(None),
        }
    }

    /// Returns all arguments of `first` and then those of `second`.
    pub(crate) fn append(&mut self, first: TermId, second: TermId) -> Result<TermId, Refusal> {
        if let Term::Arg(count, argument, rest) = self.get(first) {
            let rest = self.append(rest, second)?;
            return self.add(Term::Arg(count, argument, rest));
        }
        Ok(second)
    }

    /// Returns `function` applied to all `arguments`, one argument list at a time.
    pub(crate) fn apply(&mut self, mode: Mode, function: TermId, arguments: TermId) -> Result<TermId, Refusal> {
        self.add(Term::App(mode, function, arguments))
    }

    /// Returns the proof of a true equation. Proofs that evaluation puts into a term all look like this.
    pub(crate) fn trivial(&mut self) -> Result<TermId, Refusal> {
        let refl = self.add(Term::Refl)?;
        self.add(Term::Proof(refl))
    }

    /// Returns the type of the arm for a constructor. `ty` is the type of the constructor after its parameters, and `made` is the constructor with the
    /// fields so far. The arm takes the fields and a proof that `value` is `made`, and returns a `result`. Without a `value`, the proof says nothing.
    pub(crate) fn arm_type(&mut self, mode: Mode, ty: TermId, value: Option<TermId>, result: TermId, made: TermId) -> Result<TermId, Refusal> {
        match self.get(ty) {
            Term::Pi(count, domain, rest) => {
                let value = match value {
                    Some(value) => Some(self.shift(value, 1)?),
                    None => None,
                };
                let result = self.shift(result, 1)?;
                let made = self.add_field(count, made)?;
                let rest = self.arm_type(mode, rest, value, result, made)?;
                self.add(Term::Pi(count, domain, rest))
            }
            Term::Ret(_, data) => {
                let statement = match value {
                    Some(value) => self.add(Term::Eq(data, value, made))?,
                    None => self.nothing()?,
                };
                let result = self.shift(result, 1)?;
                let end = self.add(Term::Ret(mode, result))?;
                self.add(Term::Pi(Count::Erased, statement, end))
            }
            _ => Ok(ty),
        }
    }

    /// Returns the statement that a branch gets if its test is no total term. It says nothing.
    pub fn nothing(&mut self) -> Result<TermId, Refusal> {
        let yes = self.bool(true)?;
        self.gives(yes, true)
    }

    /// Moves a call of a constructor below a new variable, and adds that variable as an argument.
    fn add_field(&mut self, count: Count, made: TermId) -> Result<TermId, Refusal> {
        let Term::App(Mode::Total, ctor, arguments) = self.get(made) else {
            return Ok(made);
        };
        let arguments = self.shift(arguments, 1)?;
        let ctor = self.shift(ctor, 1)?;
        let field = self.var(0)?;
        let arguments = self.snoc(count, field, arguments)?;
        self.apply(Mode::Total, ctor, arguments)
    }

    /// Returns the count and the type of the field `index` of `value`. `ty` is the type of the constructor from the field `first` on.
    pub(crate) fn field_type(&mut self, value: TermId, first: u32, ty: TermId, index: u32) -> Result<Option<(Count, TermId)>, Refusal> {
        let mut position = first;
        let mut rest = ty;
        while let Term::Pi(count, domain, next) = self.get(rest) {
            if position == index {
                return Ok(Some((count, domain)));
            }
            let field = self.add(Term::Field(position, value))?;
            rest = self.inst(next, field)?;
            position += 1;
        }
        Ok(None)
    }

    /// Returns the count and the type of the field `index`, if no type of a field up to it mentions an earlier one. `first` and `ty` are as in
    /// [`Store::field_type`].
    pub(crate) fn plain_field_type(&mut self, first: u32, ty: TermId, index: u32) -> Result<Option<(Count, TermId)>, Refusal> {
        let mut position = first;
        let mut rest = ty;
        while let Term::Pi(count, domain, next) = self.get(rest) {
            if position == index {
                return Ok(Some((count, domain)));
            }
            let Some(lowered) = self.lower(next)? else {
                return Ok(None);
            };
            rest = lowered;
            position += 1;
        }
        Ok(None)
    }

    /// Finds `value` among the arguments `fields` of a constructor, and returns its type.
    pub(crate) fn part_at(&mut self, ty: TermId, fields: TermId, value: TermId) -> Result<Option<TermId>, Refusal> {
        let (Term::Pi(count, domain, rest), Term::Arg(argument_count, field, more)) = (self.get(ty), self.get(fields)) else {
            return Ok(None);
        };
        if count != argument_count {
            return Ok(None);
        }
        if field == value {
            return Ok(Some(domain));
        }
        let rest = self.inst(rest, field)?;
        self.part_at(rest, more, value)
    }

    // Types

    /// Returns a function type. The type of each parameter is below the parameters before it, and `result` is below all of them.
    pub fn function_type(&mut self, parameters: &[(Count, TermId)], mode: Mode, result: TermId) -> Result<TermId, Refusal> {
        let mut ty = self.add(Term::Ret(mode, result))?;
        for (count, parameter) in parameters.iter().rev() {
            ty = self.add(Term::Pi(*count, *parameter, ty))?;
        }
        Ok(ty)
    }

    /// Returns the type of a function from requests to the types of their answers.
    pub(crate) fn family_type(&mut self, request: TermId) -> Result<TermId, Refusal> {
        let sort = self.sort(Level::Type(0))?;
        self.function_type(&[(Count::Many, request)], Mode::Total, sort)
    }

    /// Returns the type of an effect whose answers all have the type `answer`.
    pub fn plain_effect(&mut self, request: TermId, answer: TermId) -> Result<TermId, Refusal> {
        let answer = self.shift(answer, 1)?;
        let body = self.add(Term::Body(Mode::Total, answer))?;
        let answers = self.add(Term::Lam(Count::Many, request, body))?;
        self.add(Term::Effect(request, answers))
    }

    /// Returns the type of the answer to the request `request`.
    pub(crate) fn answer_to(&mut self, answers: TermId, request: TermId) -> Result<TermId, Refusal> {
        self.call(answers, &[request])
    }

    /// Returns the statement that an `if` learns from testing a value of a type other than `Bool`: whether it counts as true.
    pub fn tested(&mut self, ty: TermId, value: TermId, result: bool) -> Result<TermId, Refusal> {
        let done = self.done();
        let arguments = self.add(Term::Arg(Count::Many, value, done))?;
        let arguments = self.add(Term::Arg(Count::Erased, ty, arguments))?;
        let function = self.add(Term::Prim(Prim::Truthy))?;
        let test = self.apply(Mode::Total, function, arguments)?;
        self.gives(test, result)
    }

    /// Returns the type and the value that a statement made by [`Store::tested`] is about.
    pub(crate) fn tested_type(&self, statement: TermId) -> Option<(TermId, TermId)> {
        if let Term::Eq(_, test, _) = self.get(statement)
            && let Term::App(Mode::Total, function, arguments) = self.get(test)
            && let Term::Prim(Prim::Truthy) = self.get(function)
            && let Term::Arg(Count::Erased, ty, rest) = self.get(arguments)
            && let Term::Arg(Count::Many, value, end) = self.get(rest)
            && end == self.done()
        {
            return Some((ty, value));
        }
        None
    }

    // Recursive functions

    /// Adds a last parameter to a function type.
    pub(crate) fn add_last(&mut self, count: Count, parameter: TermId, ty: TermId) -> Result<TermId, Refusal> {
        match self.get(ty) {
            Term::Pi(first_count, domain, rest) => {
                let rest = self.add_last(count, parameter, rest)?;
                self.add(Term::Pi(first_count, domain, rest))
            }
            Term::Ret(..) | Term::All(_) => {
                let end = self.shift(ty, 1)?;
                self.add(Term::Pi(count, parameter, end))
            }
            _ => Ok(ty),
        }
    }

    /// Returns the context below all parameters of a function type.
    pub(crate) fn scope(&mut self, ty: TermId, context: Context) -> Result<Context, Refusal> {
        let mut inside = context;
        let mut rest = ty;
        while let Term::Pi(count, domain, next) = self.get(rest) {
            inside = self.push(inside, Entry::plain(count, domain))?;
            rest = next;
        }
        Ok(inside)
    }

    /// Returns the statement that `small` is smaller than `large`.
    fn smaller(&mut self, order: Order, small_type: TermId, small: TermId, large_type: TermId, large: TermId) -> Result<TermId, Refusal> {
        match order {
            Order::Parts => self.add(Term::Part(small_type, small, large_type, large)),
            Order::Ints => {
                let zero = self.add(Term::Lit(Lit::Int(0)))?;
                let negative = self.compare_ints(NumOp::Less, small, zero)?;
                let less = self.compare_ints(NumOp::Less, small, large)?;
                let less = self.shift(less, 1)?;
                let yes = self.gives(negative, true)?;
                let no = self.gives(negative, false)?;
                let refused = self.bool(false)?;
                let test = self.add(Term::Ite(negative, yes, refused, no, less))?;
                self.gives(test, true)
            }
        }
    }

    /// Returns the type of a recursive function as its own body sees it, below the parameters. After its arguments, the function takes a proof that `measure` gets
    /// smaller.
    pub fn self_type(&mut self, order: Order, measure_type: TermId, measure: TermId, ty: TermId) -> Result<TermId, Refusal> {
        let count = self.pis(ty);
        // The parameters of the call take the place of the innermost variables.
        let small_type = self.shift_from(measure_type, count, count)?;
        let small = self.shift_from(measure, count, count)?;
        let large_type = self.shift(measure_type, count)?;
        let large = self.shift(measure, count)?;
        let statement = self.smaller(order, small_type, small, large_type, large)?;
        let ty = self.shift(ty, count)?;
        self.add_last(Count::Erased, statement, ty)
    }

    /// Returns whether `self_type` is the [`Store::self_type`] of a function with the type `ty`, where one of the parameters is the measure.
    pub(crate) fn has_measure(&mut self, context: Context, ty: TermId, self_type: TermId) -> Result<bool, Refusal> {
        for index in 0..self.pis(ty) {
            let measure = self.var(index)?;
            let inside = self.scope(ty, context)?;
            let Some(measure_type) = self.entry_type(inside, index)? else {
                return Ok(false);
            };
            for order in [Order::Ints, Order::Parts] {
                if order == Order::Ints && measure_type != self.base(Base::Int)? {
                    continue;
                }
                if self.self_type(order, measure_type, measure, ty)? == self_type {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}
