//! Comparison of terms and types. See `compare` in `Compare.lean`: each method has the name of a constructor of `Ask` there.
//!
//! A `true` means that the two sides are equal by the rules, which is proven for the Lean version (`equalAt_right`). A `false` only means that no equality was
//! found.

use crate::count::Count;
use crate::evaluate::Depth;
use crate::kernel::{Kernel, Question};
use crate::refusal::Refusal;
use crate::store::{Context, Entry};
use crate::term::{Base, Level, Lit, Mode, NumOp, NumRow, Term, TermId};

impl Kernel {
    /// Goes below a new variable.
    fn below(&mut self, context: Context, count: Count, ty: TermId) -> Result<Context, Refusal> {
        self.store.push(context, Entry::plain(count, ty))
    }

    /// Goes below new variables whose types are unknown. No equality depends on the type of such a variable.
    fn below_unknown(&mut self, context: Context, variables: u32) -> Result<Context, Refusal> {
        let unknown = self.store.done();
        let mut inside = context;
        for _ in 0..variables {
            inside = self.below(inside, Count::Erased, unknown)?;
        }
        Ok(inside)
    }

    /// Answers a question from memory, or remembers the answer. Two terms that differ would otherwise take twice as long for each level of nesting.
    fn ask(&mut self, question: Question) -> Result<bool, Refusal> {
        if let Some(answer) = self.memory.get(&question) {
            return Ok(*answer);
        }
        self.store.enter()?;
        let answer = match question {
            Question::Quick { context, left, right } => self.compare_forms(context, left, right),
            Question::Same { context, left, right, ty } => self.compare_terms(context, left, right, ty),
            Question::Types { context, left, right } => self.compare_types(context, left, right),
            Question::Programs { context, left, right, ty } => self.compare_programs(context, left, right, ty),
        };
        self.store.leave();
        let answer = answer?;
        self.memory.insert(question, answer);
        Ok(answer)
    }

    // The first stage

    /// Returns whether two terms are the same after evaluation, without looking at types.
    pub(crate) fn quick(&mut self, context: Context, left: TermId, right: TermId) -> Result<bool, Refusal> {
        if left == right {
            return Ok(true);
        }
        self.ask(Question::Quick { context, left, right })
    }

    fn compare_forms(&mut self, context: Context, left: TermId, right: TermId) -> Result<bool, Refusal> {
        if self.same_parts(context, left, right)? {
            return Ok(true);
        }
        let left_value = self.eval(Depth::Deep, context, left)?;
        let right_value = self.eval(Depth::Deep, context, right)?;
        if left_value == left && right_value == right {
            return Ok(false);
        }
        Ok(left_value == right_value || self.same_parts(context, left_value, right_value)?)
    }

    /// Compares the parts of two terms of the same form. All proofs are equal.
    fn same_parts(&mut self, context: Context, left: TermId, right: TermId) -> Result<bool, Refusal> {
        let left = self.store.get(left);
        let right = self.store.get(right);
        if let (Term::Proof(_), Term::Proof(_)) = (left, right) {
            return Ok(true);
        }
        // With equal parts, the two terms are the same exactly if their form is.
        let mut parts = [self.store.done(); 5];
        for (index, (part, _)) in right.parts().iter().enumerate() {
            parts[index] = part;
        }
        if left.with_parts(parts) != right {
            return Ok(false);
        }
        for ((left_part, below), (right_part, _)) in left.parts().iter().zip(right.parts().iter()) {
            let inside = self.below_unknown(context, below)?;
            if !self.quick(inside, left_part, right_part)? {
                return Ok(false);
            }
        }
        // Constants have no parts. They would be the same term.
        Ok(left.parts().iter().next().is_some())
    }

    // The second stage

    /// Checks that two total terms have the type `ty`, and returns whether they are equal.
    pub fn equal(&mut self, context: Context, left: TermId, right: TermId, ty: TermId) -> Result<bool, Refusal> {
        self.sort_of(context, ty)?;
        self.check_erased(context, left, ty)?;
        self.check_erased(context, right, ty)?;
        self.same(context, left, right, ty)
    }

    /// Returns whether two terms are equal. Both must have been checked to have the type `ty`: the answer for two proofs is always `true`.
    pub(crate) fn same(&mut self, context: Context, left: TermId, right: TermId, ty: TermId) -> Result<bool, Refusal> {
        if self.quick(context, left, right)? {
            return Ok(true);
        }
        self.ask(Question::Same { context, left, right, ty })
    }

    fn compare_terms(&mut self, context: Context, left: TermId, right: TermId, ty: TermId) -> Result<bool, Refusal> {
        let ty = self.eval(Depth::Deep, context, ty)?;
        let shape = self.store.get(ty);
        // All proofs of a statement are equal.
        if matches!(shape, Term::False | Term::Eq(..) | Term::Part(..)) {
            return Ok(true);
        }
        if matches!(shape, Term::Sort(_)) && self.types(context, left, right)? {
            return Ok(true);
        }
        if self.store.ending(ty).is_some() {
            let done = self.store.done();
            if self.calls(context, left, right, done, ty)? {
                return Ok(true);
            }
        }
        let left_value = self.eval(Depth::Typed, context, left)?;
        let right_value = self.eval(Depth::Typed, context, right)?;
        if !matches!(shape, Term::Sort(_)) && self.store.ending(ty).is_none() {
            // Compare calls with the names of functions first, and then with their definitions.
            if self.heads(context, left, right)?.is_some() {
                return Ok(true);
            }
            if (left_value != left || right_value != right) && self.heads(context, left_value, right_value)?.is_some() {
                return Ok(true);
            }
        }
        let left_value = self.bare(left_value);
        let right_value = self.bare(right_value);
        if self.waiting(context, left_value, right_value, ty)? {
            return Ok(true);
        }
        match shape {
            Term::App(Mode::Total, function, parameters) if matches!(self.store.get(function), Term::Data(_)) => self.structs(context, left, right, function, parameters),
            Term::Base(Base::Int) => self.same_sum(NumRow::Fixed, context, left, right, ty),
            Term::Base(Base::BigInt) => {
                // A `BigInt` that fits into an `Int` is stored as one. Only the operations for `BigInt` and literals are known to do that.
                let left_value = self.eval(Depth::Deep, context, left)?;
                let right_value = self.eval(Depth::Deep, context, right)?;
                Ok(self.simplest(left_value) && self.simplest(right_value) && self.same_sum(NumRow::Exact, context, left, right, ty)?)
            }
            _ => Ok(false),
        }
    }

    /// Returns whether an integer is known to be in its simplest form.
    fn simplest(&self, term: TermId) -> bool {
        match self.arith(NumRow::Exact, term) {
            Some((op, _, _)) => matches!(op, NumOp::Add | NumOp::Sub | NumOp::Mul),
            None => matches!(self.store.get(term), Term::Lit(Lit::Int(_) | Lit::Big(_))),
        }
    }

    /// Compares two functions by a call with new variables. `ty` is their type after the `arguments` so far.
    fn calls(&mut self, context: Context, left: TermId, right: TermId, arguments: TermId, ty: TermId) -> Result<bool, Refusal> {
        match self.store.get(ty) {
            Term::Pi(count, domain, rest) => {
                let inside = self.below(context, count, domain)?;
                let left = self.store.shift(left, 1)?;
                let right = self.store.shift(right, 1)?;
                let arguments = self.store.shift(arguments, 1)?;
                let variable = self.store.var(0)?;
                let arguments = self.store.snoc(count, variable, arguments)?;
                self.calls(inside, left, right, arguments, rest)
            }
            Term::Ret(Mode::Prog, result) => {
                let left_call = self.program_call(left, arguments)?;
                let right_call = self.program_call(right, arguments)?;
                if self.quick(context, left_call, right_call)? {
                    return Ok(true);
                }
                let left = self.eval(Depth::Typed, context, left)?;
                let right = self.eval(Depth::Typed, context, right)?;
                let left_call = self.program_call(left, arguments)?;
                let right_call = self.program_call(right, arguments)?;
                self.programs(context, left_call, right_call, Some(result))
            }
            Term::Ret(Mode::Total, result) | Term::All(result) => {
                let left = self.store.apply(Mode::Total, left, arguments)?;
                let right = self.store.apply(Mode::Total, right, arguments)?;
                self.same(context, left, right, result)
            }
            _ => Ok(false),
        }
    }

    /// Returns the body of a program for these arguments, or the call.
    fn program_call(&mut self, function: TermId, arguments: TermId) -> Result<TermId, Refusal> {
        match self.enter_function(Mode::Prog, function, arguments)? {
            Some(body) => Ok(body),
            None => self.store.apply(Mode::Prog, function, arguments),
        }
    }

    /// Compares two values of a struct without mutable fields, field by field.
    fn structs(&mut self, context: Context, left: TermId, right: TermId, function: TermId, parameters: TermId) -> Result<bool, Refusal> {
        let Term::Data(data) = self.store.get(function) else {
            return Ok(false);
        };
        let Some(ctor_type) = self.struct_type(data) else {
            return Ok(false);
        };
        let first = self.store.arg_count(parameters);
        let has_fields = self.store.pis(ctor_type) != first;
        if has_fields && !self.is_made(context, left)? && !self.is_made(context, right)? {
            return Ok(false);
        }
        let Some(ty) = self.store.apply_type(parameters, ctor_type)? else {
            return Ok(false);
        };
        self.fields(context, left, right, first, ty)
    }

    /// Returns the type of the constructor, if `data` is a struct without mutable fields.
    fn struct_type(&self, data: u32) -> Option<TermId> {
        let data = self.module.data.get(data as usize)?;
        match data.ctors.as_slice() {
            [ctor] if data.frozen() => Some(ctor.ty),
            _ => None,
        }
    }

    /// Returns whether a term evaluates to a call of a constructor.
    fn is_made(&mut self, context: Context, term: TermId) -> Result<bool, Refusal> {
        let value = self.eval(Depth::Deep, context, term)?;
        let Term::App(Mode::Total, function, _) = self.store.get(value) else {
            return Ok(false);
        };
        Ok(matches!(self.store.get(function), Term::Ctor(..)))
    }

    /// Compares the fields from `index` on. `ty` is the rest of the type of the constructor.
    fn fields(&mut self, context: Context, left: TermId, right: TermId, index: u32, ty: TermId) -> Result<bool, Refusal> {
        match self.store.get(ty) {
            Term::Pi(_, domain, rest) => {
                let left_field = self.store.add(Term::Field(index, left))?;
                let right_field = self.store.add(Term::Field(index, right))?;
                if !self.same(context, left_field, right_field, domain)? {
                    return Ok(false);
                }
                let rest = self.store.inst(rest, left_field)?;
                self.fields(context, left, right, index + 1, rest)
            }
            Term::Ret(..) => Ok(true),
            _ => Ok(false),
        }
    }

    /// Returns whether two types are equal.
    pub(crate) fn types(&mut self, context: Context, left: TermId, right: TermId) -> Result<bool, Refusal> {
        if self.quick(context, left, right)? {
            return Ok(true);
        }
        self.ask(Question::Types { context, left, right })
    }

    fn compare_types(&mut self, context: Context, left: TermId, right: TermId) -> Result<bool, Refusal> {
        let left = self.eval(Depth::Typed, context, left)?;
        let right = self.eval(Depth::Typed, context, right)?;
        if self.store.ending(left).is_some() && self.store.ending(right).is_some() && self.teles(context, left, right)? {
            return Ok(true);
        }
        match (self.store.get(left), self.store.get(right)) {
            (Term::Nullable(left), Term::Nullable(right)) | (Term::BoxOf(left), Term::BoxOf(right)) => self.types(context, left, right),
            (Term::Resumption(left_answer, left_result), Term::Resumption(right_answer, right_result)) => {
                Ok(self.types(context, left_answer, right_answer)? && self.types(context, left_result, right_result)?)
            }
            (Term::Effect(left_request, left_answers), Term::Effect(right_request, right_answers)) => {
                if !self.types(context, left_request, right_request)? {
                    return Ok(false);
                }
                let family_type = self.store.family_type(left_request)?;
                self.same(context, left_answers, right_answers, family_type)
            }
            (Term::Eq(left_type, left_first, left_second), Term::Eq(right_type, right_first, right_second)) => {
                Ok(self.types(context, left_type, right_type)? && self.same(context, left_first, right_first, left_type)? && self.same(context, left_second, right_second, left_type)?)
            }
            (Term::Such(left_type, left_test), Term::Such(right_type, right_test)) => {
                if !self.types(context, left_type, right_type)? {
                    return Ok(false);
                }
                let inside = self.below(context, Count::Many, left_type)?;
                let bool_type = self.store.base(Base::Bool)?;
                self.same(inside, left_test, right_test, bool_type)
            }
            _ => {
                let Some(sort) = self.heads(context, left, right)? else {
                    return Ok(false);
                };
                let sort = self.eval(Depth::Deep, context, sort)?;
                Ok(matches!(self.store.get(sort), Term::Sort(_)))
            }
        }
    }

    /// Compares two function types parameter by parameter.
    fn teles(&mut self, context: Context, left: TermId, right: TermId) -> Result<bool, Refusal> {
        match (self.store.get(left), self.store.get(right)) {
            (Term::Pi(left_count, left_domain, left_rest), Term::Pi(right_count, right_domain, right_rest)) => {
                if left_count != right_count || !self.types(context, left_domain, right_domain)? {
                    return Ok(false);
                }
                let inside = self.below(context, left_count, left_domain)?;
                self.teles(inside, left_rest, right_rest)
            }
            (Term::Ret(left_mode, left), Term::Ret(right_mode, right)) => Ok(left_mode == right_mode && self.types(context, left, right)?),
            (Term::All(left), Term::All(right)) => self.types(context, left, right),
            _ => Ok(false),
        }
    }

    /// Compares two terms that show their type, such as variables and calls of them. Returns the type if they are equal.
    fn heads(&mut self, context: Context, left: TermId, right: TermId) -> Result<Option<TermId>, Refusal> {
        self.store.enter()?;
        let result = self.compare_heads(context, left, right);
        self.store.leave();
        result
    }

    fn compare_heads(&mut self, context: Context, left: TermId, right: TermId) -> Result<Option<TermId>, Refusal> {
        match (self.store.get(left), self.store.get(right)) {
            (Term::Var(index), Term::Var(other)) if index == other => self.store.entry_type(context, index),
            (Term::App(Mode::Total, left_function, left_arguments), Term::App(Mode::Total, right_function, right_arguments)) => {
                let Some(ty) = self.heads(context, left_function, right_function)? else {
                    return Ok(None);
                };
                let ty = self.eval(Depth::Deep, context, ty)?;
                self.args_equal(context, left_arguments, right_arguments, ty)
            }
            (Term::Field(index, left), Term::Field(other, right)) if index == other => self.field_heads(context, left, right, index),
            (Term::The(left_type, left), Term::The(right_type, right)) => {
                if self.types(context, left_type, right_type)? && self.same(context, left, right, left_type)? {
                    return Ok(Some(left_type));
                }
                Ok(None)
            }
            (Term::Up(left_type, left), Term::Up(right_type, right)) => {
                if !self.quick(context, left_type, right_type)? {
                    return Ok(None);
                }
                if self.quick(context, left, right)? {
                    return Ok(Some(left_type));
                }
                let left = self.eval(Depth::Typed, context, left)?;
                let right = self.eval(Depth::Typed, context, right)?;
                if self.heads(context, left, right)?.is_some() {
                    return Ok(Some(left_type));
                }
                Ok(None)
            }
            (Term::Down(left_type, _, _), Term::Down(right_type, _, _)) => {
                if self.quick(context, left, right)? && self.quick(context, left_type, right_type)? {
                    return Ok(Some(left_type));
                }
                Ok(None)
            }
            (shape, _) if left == right => self.constant_type(shape),
            _ => Ok(None),
        }
    }

    fn field_heads(&mut self, context: Context, left: TermId, right: TermId, index: u32) -> Result<Option<TermId>, Refusal> {
        let left_value = self.eval(Depth::Typed, context, left)?;
        let right_value = self.eval(Depth::Typed, context, right)?;
        let Some(ty) = self.heads(context, left_value, right_value)? else {
            return Ok(None);
        };
        let ty = self.eval(Depth::Deep, context, ty)?;
        let Term::App(Mode::Total, function, parameters) = self.store.get(ty) else {
            return Ok(None);
        };
        let Term::Data(data) = self.store.get(function) else {
            return Ok(None);
        };
        let Some(ctor_type) = self.struct_type(data) else {
            return Ok(None);
        };
        let Some(rest) = self.store.apply_type(parameters, ctor_type)? else {
            return Ok(None);
        };
        let first = self.store.arg_count(parameters);
        let field = self.store.field_type(left, first, rest, index)?;
        Ok(field.map(|(_, ty)| ty))
    }

    /// Compares arguments of a function with the type `ty`. Returns the type of the call if they are equal.
    fn args_equal(&mut self, context: Context, left: TermId, right: TermId, ty: TermId) -> Result<Option<TermId>, Refusal> {
        match (self.store.get(left), self.store.get(right), self.store.get(ty)) {
            (Term::Arg(left_count, left, left_rest), Term::Arg(right_count, right, right_rest), Term::Pi(count, domain, rest)) => {
                if left_count != count || right_count != count || !self.same(context, left, right, domain)? {
                    return Ok(None);
                }
                let rest = self.store.inst(rest, left)?;
                self.args_equal(context, left_rest, right_rest, rest)
            }
            (Term::Done, Term::Done, Term::Ret(Mode::Total, result) | Term::All(result)) => Ok(Some(result)),
            _ => Ok(None),
        }
    }

    /// Returns the type of a constant. A proof with [`Term::Refl`] has none, since it does not say what it proves.
    pub(crate) fn constant_type(&mut self, term: Term) -> Result<Option<TermId>, Refusal> {
        let ty = match term {
            Term::Sort(level) => {
                let number = level.number().checked_add(1).ok_or(Refusal::Limit)?;
                self.store.sort(Level::Type(number))?
            }
            Term::Base(_) => self.store.sort(Level::Type(0))?,
            Term::False => self.store.sort(Level::Prop(0))?,
            Term::Lit(literal) => self.store.base(literal.base())?,
            Term::Prim(prim) => return self.prim_type(prim),
            Term::Data(data) => match self.module.data.get(data as usize) {
                Some(data) => data.ty,
                None => return Ok(None),
            },
            Term::IsData(data) => {
                if data as usize >= self.module.data.len() {
                    return Ok(None);
                }
                let any = self.store.base(Base::Any)?;
                let result = self.store.base(Base::Bool)?;
                self.store.function_type(&[(Count::Many, any)], Mode::Total, result)?
            }
            Term::Ctor(data, ctor) => match self.module.ctor(data, ctor) {
                Some(ctor) => ctor.ty,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(ty))
    }

    // Terms that wait for the value of a variable

    /// Compares two conditionals, matches or calls of a recursive function that wait for a value.
    fn waiting(&mut self, context: Context, left: TermId, right: TermId, ty: TermId) -> Result<bool, Refusal> {
        let left_taken = self.taken(context, left)?;
        let right_taken = self.taken(context, right)?;
        if left_taken.is_some() || right_taken.is_some() {
            return self.same(context, left_taken.unwrap_or(left), right_taken.unwrap_or(right), ty);
        }
        match (self.store.get(left), self.store.get(right)) {
            (Term::Ite(_, left_yes, left_first, left_no, left_second), Term::Ite(_, right_yes, right_first, right_no, right_second)) => {
                // The statements say what the tests give. If they are equal, then so are the results of the tests. A test that is a program has statements that
                // say nothing, so `programs` has to compare the tests.
                if left_yes == self.store.nothing()? || !self.types(context, left_yes, right_yes)? || !self.types(context, left_no, right_no)? {
                    return Ok(false);
                }
                let ty = self.store.shift(ty, 1)?;
                let first = self.below(context, Count::Erased, left_yes)?;
                let second = self.below(context, Count::Erased, left_no)?;
                Ok(self.same(first, left_first, right_first, ty)? && self.same(second, left_second, right_second, ty)?)
            }
            (Term::Match(left_count, left_value, left_arms), Term::Match(right_count, right_value, right_arms)) if left_count == right_count => {
                let left_head = self.eval(Depth::Typed, context, left_value)?;
                let right_head = self.eval(Depth::Typed, context, right_value)?;
                let Some(data_type) = self.heads(context, left_head, right_head)? else {
                    return Ok(false);
                };
                let data_type = self.eval(Depth::Deep, context, data_type)?;
                self.arms(context, data_type, left_count, left_value, left_arms, right_arms, ty)
            }
            (Term::App(Mode::Total, left_function, left_arguments), Term::App(Mode::Total, right_function, right_arguments)) if left_function == right_function => {
                let Term::Fix(_, body) = self.store.get(left_function) else {
                    return Ok(false);
                };
                let body = self.eval(Depth::Typed, context, body)?;
                let body = self.bare(body);
                self.params(context, left_arguments, right_arguments, body)
            }
            _ => Ok(false),
        }
    }

    /// Returns the first branch of an `if` that tests a function, since functions always count as true. The type of the function is written in the branch.
    fn taken(&mut self, context: Context, term: TermId) -> Result<Option<TermId>, Refusal> {
        let Term::Ite(test, yes, first, _, _) = self.store.get(term) else {
            return Ok(None);
        };
        let Some((test_type, tested)) = self.store.tested_type(yes) else {
            return Ok(None);
        };
        let test_type = self.eval(Depth::Deep, context, test_type)?;
        if test != tested || !self.store.is_function(test_type) {
            return Ok(None);
        }
        let proof = self.store.trivial()?;
        Ok(Some(self.store.inst(first, proof)?))
    }

    /// Compares the arms of two matches on `value`, whose type `data_type` has `parameters` parameters.
    #[allow(clippy::too_many_arguments)]
    fn arms(&mut self, context: Context, data_type: TermId, parameters: u32, value: TermId, left: TermId, right: TermId, ty: TermId) -> Result<bool, Refusal> {
        let Term::App(Mode::Total, function, arguments) = self.store.get(data_type) else {
            return Ok(false);
        };
        let Term::Data(data) = self.store.get(function) else {
            return Ok(false);
        };
        let Some(declaration) = self.module.data.get(data as usize) else {
            return Ok(false);
        };
        if !declaration.frozen() || self.store.arg_count(arguments) != parameters {
            return Ok(false);
        }
        for ctor in 0..declaration.ctors.len() as u32 {
            let Some(arm_type) = self.arm_type(Mode::Total, data, ctor, arguments, Some(value), ty)? else {
                return Ok(false);
            };
            let (Some(left), Some(right)) = (self.store.nth_case(ctor, left), self.store.nth_case(ctor, right)) else {
                return Ok(false);
            };
            if !self.same(context, left, right, arm_type)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Returns the type of the arm for a constructor in a match on `value` with the result type `result`. A match that is not total has no `value` here.
    pub fn arm_type(&mut self, mode: Mode, data: u32, ctor: u32, parameters: TermId, value: Option<TermId>, result: TermId) -> Result<Option<TermId>, Refusal> {
        let Some(declaration) = self.module.ctor(data, ctor) else {
            return Ok(None);
        };
        let Some(ty) = self.store.apply_type(parameters, declaration.ty)? else {
            return Ok(None);
        };
        let function = self.store.add(Term::Ctor(data, ctor))?;
        let made = self.store.apply(Mode::Total, function, parameters)?;
        Ok(Some(self.store.arm_type(mode, ty, value, result, made)?))
    }

    // Programs

    /// Returns whether two programs do the same, step by step. Without a type, this goes only by their forms.
    fn programs(&mut self, context: Context, left: TermId, right: TermId, ty: Option<TermId>) -> Result<bool, Refusal> {
        if self.quick(context, left, right)? {
            return Ok(true);
        }
        self.ask(Question::Programs { context, left, right, ty })
    }

    fn compare_programs(&mut self, context: Context, left: TermId, right: TermId, ty: Option<TermId>) -> Result<bool, Refusal> {
        match (self.store.get(left), self.store.get(right)) {
            (Term::App(Mode::Prog, left_function, left_arguments), Term::App(Mode::Prog, right_function, right_arguments)) => {
                let left_head = self.eval(Depth::Typed, context, left_function)?;
                let right_head = self.eval(Depth::Typed, context, right_function)?;
                if let Some(ty) = self.heads(context, left_head, right_head)? {
                    let ty = self.eval(Depth::Deep, context, ty)?;
                    return self.program_args(context, left_arguments, right_arguments, ty);
                }
                Ok(self.programs(context, left_function, right_function, None)? && self.programs(context, left_arguments, right_arguments, None)?)
            }
            (Term::LetRun(left_count, left_assigned, left_type, left_value, left_body), Term::LetRun(right_count, right_assigned, right_type, right_value, right_body)) => {
                if left_count != right_count || left_assigned != right_assigned || !self.types(context, left_type, right_type)? || !self.programs(context, left_value, right_value, Some(left_type))? {
                    return Ok(false);
                }
                let mut entry = Entry::plain(left_count, left_type);
                entry.late = left_assigned;
                let inside = self.store.push(context, entry)?;
                let ty = self.shift_type(ty)?;
                self.programs(inside, left_body, right_body, ty)
            }
            (Term::Let(left_count, left_type, left_value, left_body), Term::Let(right_count, right_type, right_value, right_body)) => {
                if left_count != right_count || !self.types(context, left_type, right_type)? || !self.programs(context, left_value, right_value, Some(left_type))? {
                    return Ok(false);
                }
                let inside = self.below(context, left_count, left_type)?;
                let ty = self.shift_type(ty)?;
                self.programs(inside, left_body, right_body, ty)
            }
            (Term::Ite(left_test, yes, left_first, no, left_second), Term::Ite(right_test, _, right_first, _, right_second)) => {
                if !self.programs(context, left_test, right_test, None)? {
                    return Ok(false);
                }
                let ty = self.shift_type(ty)?;
                let first = self.below(context, Count::Erased, yes)?;
                let second = self.below(context, Count::Erased, no)?;
                Ok(self.programs(first, left_first, right_first, ty)? && self.programs(second, left_second, right_second, ty)?)
            }
            (left_form, right_form) => {
                if let Some(ty) = ty {
                    if self.same(context, left, right, ty)? {
                        return Ok(true);
                    }
                } else {
                    let left = self.eval(Depth::Typed, context, left)?;
                    let right = self.eval(Depth::Typed, context, right)?;
                    if self.heads(context, left, right)?.is_some() {
                        return Ok(true);
                    }
                }
                self.program_parts(context, left_form, right_form)
            }
        }
    }

    fn shift_type(&mut self, ty: Option<TermId>) -> Result<Option<TermId>, Refusal> {
        match ty {
            Some(ty) => Ok(Some(self.store.shift(ty, 1)?)),
            None => Ok(None),
        }
    }

    /// Compares the parts of two programs of the same form.
    fn program_parts(&mut self, context: Context, left: Term, right: Term) -> Result<bool, Refusal> {
        let mut parts = [self.store.done(); 5];
        for (index, (part, _)) in right.parts().iter().enumerate() {
            parts[index] = part;
        }
        if left.with_parts(parts) != right {
            return Ok(false);
        }
        for ((left_part, below), (right_part, _)) in left.parts().iter().zip(right.parts().iter()) {
            let inside = self.below_unknown(context, below)?;
            if !self.programs(inside, left_part, right_part, None)? {
                return Ok(false);
            }
        }
        // Constants have no parts. They would be the same term.
        Ok(left.parts().iter().next().is_some())
    }

    /// Compares the arguments of two calls of a function with the type `ty`.
    fn program_args(&mut self, context: Context, left: TermId, right: TermId, ty: TermId) -> Result<bool, Refusal> {
        match (self.store.get(left), self.store.get(right), self.store.get(ty)) {
            (Term::Arg(left_count, left, left_rest), Term::Arg(right_count, right, right_rest), Term::Pi(count, domain, rest)) => {
                if left_count != count || right_count != count || !self.programs(context, left, right, Some(domain))? {
                    return Ok(false);
                }
                let rest = self.store.inst(rest, left)?;
                self.program_args(context, left_rest, right_rest, rest)
            }
            (Term::Done, Term::Done, _) => Ok(true),
            _ => Ok(false),
        }
    }

    /// Compares the arguments of two calls of the same recursive function, whose body shows the types of its parameters.
    fn params(&mut self, context: Context, left: TermId, right: TermId, body: TermId) -> Result<bool, Refusal> {
        match (self.store.get(left), self.store.get(right), self.store.get(body)) {
            (Term::Arg(left_count, left, left_rest), Term::Arg(right_count, right, right_rest), Term::Lam(count, domain, rest)) => {
                if left_count != count || right_count != count || !self.same(context, left, right, domain)? {
                    return Ok(false);
                }
                let rest = self.store.inst(rest, left)?;
                self.params(context, left_rest, right_rest, rest)
            }
            (Term::Done, Term::Done, _) => Ok(true),
            _ => Ok(false),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::count::Count;
    use crate::kernel::Kernel;
    use crate::refusal::{Limits, Refusal};
    use crate::store::Context;
    use crate::term::{Base, Lit, NumOp, NumRow, Prim, Term};

    /// Terms that share their parts are small in memory and enormous when written out.
    #[test]
    fn shared_parts_are_compared_once() -> Result<(), Refusal> {
        let mut kernel = Kernel::new(Limits::default());
        let int = kernel.store.base(Base::Int)?;
        let context = kernel.assume(Context::EMPTY, Count::Many, int)?;
        let plus = kernel.store.add(Term::Prim(Prim::Arith(NumOp::Add, NumRow::Fixed)))?;
        let one = kernel.store.add(Term::Lit(Lit::Int(1)))?;
        let mut shared = kernel.store.var(0)?;
        for _ in 0..60 {
            shared = kernel.store.call(plus, &[shared, shared])?;
        }
        let left = kernel.store.call(plus, &[shared, one])?;
        let right = kernel.store.call(plus, &[one, shared])?;
        let before = kernel.store.steps_left();
        assert!(kernel.same(context, left, right, int)?);
        let used = before - kernel.store.steps_left();
        assert!(used < 100_000, "the comparison took {used} steps");
        Ok(())
    }
}
