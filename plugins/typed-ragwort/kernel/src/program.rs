//! The rules for terms that are never total: assignments, effects, errors and untyped code. See the sections on functions and programs of `Ok` in
//! `TypedEquality.lean`.

use crate::check::{Place, Running, Typing};
use crate::count::{Count, Uses};
use crate::kernel::Kernel;
use crate::refusal::Refusal;
use crate::rule::Rule;
use crate::store::{Context, Entry};
use crate::term::{Base, Mode, Term, TermId};

impl Kernel {
    /// Adds a variable that programs can read and assign, whose type was checked.
    fn with_late(&mut self, context: Context, ty: TermId) -> Result<Context, Refusal> {
        self.rule(Rule::ContextNew)?;
        self.store.push(context, Entry::late(ty))
    }

    /// Returns the typing of a program from that of its body, which is below one variable.
    fn leave_body(&mut self, context: Context, count: Count, body: Typing) -> Result<Typing, Refusal> {
        let Some(ty) = self.store.lower(body.ty)? else {
            return Err(Refusal::Rule("the type of this body mentions a variable that is out of scope"));
        };
        if !count.allows(body.uses.of(0)) {
            return Err(Refusal::Rule("a variable is used too often"));
        }
        self.runs(context, ty, Mode::Prog)?;
        Ok(Typing { ty, mode: Mode::Prog, uses: body.uses.outside() })
    }

    // Variables of programs

    pub(crate) fn infer_let_run(&mut self, place: Place, context: Context, count: Count, assigned: bool, [ty, value, body]: [TermId; 3]) -> Result<Typing, Refusal> {
        if count == Count::Erased || (assigned && count != Count::Many) {
            return Err(Refusal::Rule("this variable has the wrong count"));
        }
        self.value_level(context, ty)?;
        let value = self.check(place, context, value, ty)?;
        let inside = if assigned {
            self.with_late(context, ty)?
        } else {
            if value.mode == Mode::Total {
                self.runs(context, ty, Mode::Prog)?;
                self.rule(Rule::AsProg)?;
            }
            self.with_new(context, count, ty)?
        };
        let body = self.infer(place, inside, body)?;
        let mut typing = self.leave_body(context, count, body)?;
        typing.uses = value.uses.times(count).plus(&typing.uses);
        let rule = if assigned {
            Rule::LetAssigned
        } else {
            Rule::LetProg
        };
        self.rule(rule)?;
        Ok(typing)
    }

    /// Checks a variable whose value can mention it. Reading the variable is not total, so the value cannot be a total function that calls itself.
    pub(crate) fn infer_let_rec(&mut self, place: Place, context: Context, ty: TermId, value: TermId, body: TermId) -> Result<Typing, Refusal> {
        self.value_level(context, ty)?;
        let inside = self.with_late(context, ty)?;
        let ty_inside = self.store.shift(ty, 1)?;
        let value = self.check(place, inside, value, ty_inside)?;
        let body = self.infer(place, inside, body)?;
        let mut typing = self.leave_body(context, Count::Many, body)?;
        typing.uses = value.uses.outside().times(Count::Many).plus(&typing.uses);
        self.rule(Rule::LetRec)?;
        Ok(typing)
    }

    /// Adds a variable that gets its value later, and returns the context below it. A [`Term::Declare`] does the same for its body, so checking the definitions of a
    /// module one after another below such variables is checking one long program.
    pub fn declare_variable(&mut self, context: Context, ty: TermId) -> Result<Context, Refusal> {
        self.value_level(context, ty)?;
        self.with_late(context, ty)
    }

    /// Checks a variable that gets its value later.
    pub(crate) fn infer_declare(&mut self, place: Place, context: Context, ty: TermId, body: TermId) -> Result<Typing, Refusal> {
        let inside = self.declare_variable(context, ty)?;
        let body = self.infer(place, inside, body)?;
        let typing = self.leave_body(context, Count::Many, body)?;
        self.rule(Rule::Declare)?;
        Ok(typing)
    }

    pub(crate) fn infer_assign(&mut self, place: Place, context: Context, variable: TermId, value: TermId) -> Result<Typing, Refusal> {
        let Term::Var(index) = self.store.get(variable) else {
            return Err(Refusal::Rule("only a variable can be assigned"));
        };
        let (Some(entry), Some(ty)) = (self.store.entry(context, index), self.store.entry_type(context, index)?) else {
            return Err(Refusal::Rule("unbound variable"));
        };
        if !entry.late {
            return Err(Refusal::Rule("this variable is never assigned"));
        }
        let value = self.check(place, context, value, ty)?;
        self.rule(Rule::Assign)?;
        let ty = self.store.base(Base::Void)?;
        Ok(Typing { ty, mode: Mode::Prog, uses: place.use_of(index).plus(&value.uses) })
    }

    // Fields of structs with mutable fields

    /// Reads a field in a program. Its type cannot mention other fields, since a mutable one can change.
    pub(crate) fn infer_field_prog(&mut self, context: Context, index: u32, value: Typing) -> Result<Typing, Refusal> {
        let ty = self.plain_field(value.ty, index)?;
        self.runs(context, ty, Mode::Prog)?;
        self.rule(Rule::FieldProg)?;
        Ok(Typing { ty, mode: Mode::Prog, uses: value.uses })
    }

    /// Returns the type of a field that exists at run time, whose type mentions no other field.
    fn plain_field(&mut self, struct_type: TermId, index: u32) -> Result<TermId, Refusal> {
        let (data, parameters) = self.data_type(struct_type)?;
        let ctor = self.struct_ctor(data)?;
        let Some(rest) = self.store.apply_type(parameters, ctor.ty)? else {
            return Err(Refusal::Rule("wrong type arguments"));
        };
        let first = self.store.arg_count(parameters);
        match self.store.plain_field_type(first, rest, index)? {
            Some((Count::Erased, _)) => Err(Refusal::Rule("a type or proof does not exist at run time")),
            Some((_, ty)) => Ok(ty),
            None => Err(Refusal::Rule("unknown field, or one whose type mentions another field")),
        }
    }

    pub(crate) fn infer_set_field(&mut self, place: Place, context: Context, index: u32, value: TermId, new: TermId) -> Result<Typing, Refusal> {
        let value = self.infer_exposed(place, context, value)?;
        let ty = self.plain_field(value.ty, index)?;
        let (data, _) = self.data_type(value.ty)?;
        if self.struct_ctor(data)?.cells.get(index as usize) != Some(&true) {
            return Err(Refusal::Rule("this field is read-only"));
        }
        let new = self.check(place, context, new, ty)?;
        self.rule(Rule::SetField)?;
        let ty = self.store.base(Base::Void)?;
        // The struct can be read many times.
        Ok(Typing { ty, mode: Mode::Prog, uses: value.uses.plus(&new.uses.times(Count::Many)) })
    }

    // Effects and errors

    pub(crate) fn infer_perform(&mut self, place: Place, context: Context, effect: TermId, request: TermId) -> Result<Typing, Refusal> {
        let effect = self.infer_exposed(place, context, effect)?;
        let Term::Effect(request_type, answers) = self.store.get(effect.ty) else {
            return Err(Refusal::Rule("this needs an effect"));
        };
        let argument = self.check(place, context, request, request_type)?;
        let (ty, rule) = match self.plain_answer(context, request_type, answers)? {
            Some(answer) => (answer, Rule::Perform),
            None => {
                if argument.mode == Mode::Prog {
                    return Err(Refusal::Rule("the type of the answer mentions this request, so it has to be total"));
                }
                (self.store.answer_to(answers, request)?, Rule::PerformFor)
            }
        };
        self.runs(context, ty, Mode::Prog)?;
        self.rule(rule)?;
        Ok(Typing { ty, mode: Mode::Prog, uses: effect.uses.plus(&argument.uses) })
    }

    /// Returns the type of the answers, if it is the same for each request.
    fn plain_answer(&mut self, context: Context, request_type: TermId, answers: TermId) -> Result<Option<TermId>, Refusal> {
        let answers = self.exposed(context, answers)?;
        if let Term::Lam(Count::Many, domain, body) = self.store.get(answers)
            && self.quick(context, domain, request_type)?
            && let Term::Body(Mode::Total, answer) = self.store.get(body)
        {
            return self.store.lower(answer);
        }
        Ok(None)
    }

    pub(crate) fn check_handle(&mut self, place: Place, context: Context, body: TermId, arms: TermId, ty: TermId) -> Result<Running, Refusal> {
        let body = self.check(place, context, body, ty)?;
        let mut uses = body.uses;
        let mut rest = arms;
        while let Term::Arm(count, effect, request_type, resume_type, arm, next) = self.store.get(rest) {
            let arm_uses = self.check_arm(place, context, count, [effect, request_type, resume_type, arm], ty)?;
            uses = uses.plus(&arm_uses);
            rest = next;
        }
        if rest != self.store.done() {
            return Err(Refusal::Rule("a handler needs a list of arms"));
        }
        self.rule(Rule::ArmsDone)?;
        self.runs(context, ty, Mode::Prog)?;
        self.rule(Rule::Handle)?;
        // An arm can run many times, and so can the rest of the body.
        Ok(Running { mode: Mode::Prog, uses: uses.times(Count::Many) })
    }

    /// Checks an arm, which sees the request and the continuation. The continuation returns the result of the whole handler.
    fn check_arm(&mut self, place: Place, context: Context, count: Count, [effect, request_type, resume_type, body]: [TermId; 4], ty: TermId) -> Result<Uses, Refusal> {
        let effect = self.infer_exposed(place, context, effect)?;
        let Term::Effect(expected_request, answers) = self.store.get(effect.ty) else {
            return Err(Refusal::Rule("this needs an effect"));
        };
        if effect.mode == Mode::Prog {
            return Err(Refusal::Rule("the effect of an arm has to be total"));
        }
        if request_type != expected_request {
            return Err(Refusal::Types { found: request_type, expected: expected_request });
        }
        let with_request = self.with_new(context, Count::Many, request_type)?;
        let answers = self.store.shift(answers, 1)?;
        let request = self.store.var(0)?;
        let expected_answer = self.store.answer_to(answers, request)?;
        let result = self.store.shift(ty, 1)?;
        let Term::Resumption(answer, resume_result) = self.store.get(resume_type) else {
            return Err(Refusal::Rule("an arm needs the type of its continuation"));
        };
        if resume_result != result || !self.quick(with_request, answer, expected_answer)? {
            let expected = self.store.add(Term::Resumption(expected_answer, result))?;
            return Err(Refusal::Types { found: resume_type, expected });
        }
        self.value_level(with_request, resume_type)?;
        let inside = self.with_new(with_request, count, resume_type)?;
        let result = self.store.shift(ty, 2)?;
        let body = self.check(place, inside, body, result)?;
        if !count.allows(body.uses.of(0)) {
            return Err(Refusal::Rule("a continuation is used too often"));
        }
        self.rule(Rule::ArmsArm)?;
        Ok(effect.uses.plus(&body.uses.outside().outside()))
    }

    /// Checks a program and what runs if it raises an error.
    pub(crate) fn check_guard(&mut self, place: Place, context: Context, body: TermId, handler: TermId, ty: TermId) -> Result<Running, Refusal> {
        let body = self.check(place, context, body, ty)?;
        let any = self.store.base(Base::Any)?;
        let inside = self.with_new(context, Count::Many, any)?;
        let result = self.store.shift(ty, 1)?;
        let handler = self.check(place, inside, handler, result)?;
        self.runs(context, ty, Mode::Prog)?;
        self.rule(Rule::Guard)?;
        // The body can stop halfway, so both can run.
        Ok(Running { mode: Mode::Prog, uses: body.uses.plus(&handler.uses.outside()) })
    }

    // Untyped code

    pub(crate) fn infer_assert(&mut self, place: Place, context: Context, base: Base, term: TermId) -> Result<Typing, Refusal> {
        let typing = self.infer(place, context, term)?;
        let any = self.store.base(Base::Any)?;
        self.sub(context, typing.ty, any)?;
        self.rule(Rule::Assert)?;
        Ok(Typing { ty: self.store.base(base)?, mode: Mode::Prog, uses: typing.uses })
    }

    pub(crate) fn infer_app_any(&mut self, place: Place, context: Context, function: TermId, arguments: TermId) -> Result<Typing, Refusal> {
        let any = self.store.base(Base::Any)?;
        let function = self.check(place, context, function, any)?;
        let mut parameters = Vec::new();
        for _ in 0..self.store.arg_count(arguments) {
            parameters.push((Count::Many, any));
        }
        let function_type = self.store.function_type(&parameters, Mode::Prog, any)?;
        let (ty, _, uses) = self.args(place, context, arguments, function_type)?;
        self.rule(Rule::AppAny)?;
        Ok(Typing { ty, mode: Mode::Prog, uses: function.uses.plus(&uses) })
    }
}
