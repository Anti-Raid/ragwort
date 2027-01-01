//! The rules. See `Ok` in `TypedEquality.lean`, and `Checker.lean`, which does the same with a proof for each step.
//!
//! There is one method for each form of judgment, and `self.rule(Rule::App)` stands where the rule `Ok.app` applies. Types only exist in erased places, so
//! all types are checked with [`Place::Erased`].

use crate::count::{Count, Uses};
use crate::integer::Integer;
use crate::kernel::Kernel;
use crate::module::Ctor;
use crate::refusal::Refusal;
use crate::rule::Rule;
use crate::store::{Context, Entry};
use crate::term::{Base, Level, Lit, Mode, NumOp, NumRow, Prim, Term, TermId};

/// Whether a term exists at run time. Uses of variables count only there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Runtime,
    Erased,
}

impl Place {
    pub(crate) fn use_of(self, index: u32) -> Uses {
        match self {
            Self::Runtime => Uses::one(index),
            Self::Erased => Uses::none(),
        }
    }

    /// Refuses types and proofs at run time.
    fn only_erased(self) -> Result<(), Refusal> {
        match self {
            Self::Erased => Ok(()),
            Self::Runtime => Err(Refusal::Rule("a type or proof does not exist at run time")),
        }
    }
}

/// The type of a term, and what running it does.
#[derive(Clone, Debug)]
pub struct Typing {
    pub ty: TermId,
    pub mode: Mode,
    pub uses: Uses,
}

impl Typing {
    /// Returns the typing of a value that uses no variables.
    fn constant(ty: TermId) -> Self {
        Self { ty, mode: Mode::Total, uses: Uses::none() }
    }
}

/// What running a term of a known type does.
#[derive(Clone, Debug)]
pub struct Running {
    pub mode: Mode,
    pub uses: Uses,
}

impl Running {
    /// Refuses a term that is not total. Types and proofs contain only total terms.
    fn total(self) -> Result<Uses, Refusal> {
        match self.mode {
            Mode::Total => Ok(self.uses),
            Mode::Prog => Err(Refusal::Rule("this has to be total")),
        }
    }
}

impl Kernel {
    // Contexts

    /// Adds a variable without a value, whose type was checked.
    pub(crate) fn with_new(&mut self, context: Context, count: Count, ty: TermId) -> Result<Context, Refusal> {
        self.rule(Rule::ContextNew)?;
        self.store.push(context, Entry::plain(count, ty))
    }

    /// Adds a definition, and returns the context below it. The value is checked at run time, or in a type if `count` is [`Count::Erased`].
    pub fn define(&mut self, context: Context, count: Count, value: TermId) -> Result<Context, Refusal> {
        let place = if count == Count::Erased {
            Place::Erased
        } else {
            Place::Runtime
        };
        let typing = self.infer(place, context, value)?;
        if typing.mode == Mode::Prog {
            return Err(Refusal::Rule("a definition has to be total"));
        }
        if !self.allowed(context, &typing.uses) {
            return Err(Refusal::Rule("an erased definition is used at run time"));
        }
        self.sort_of(context, typing.ty)?;
        self.with_known(context, count, typing.ty, value)
    }

    /// Adds a variable with a value for reading a term, without checking how the value uses other variables. The check of the whole term does that.
    pub fn assume_known(&mut self, context: Context, count: Count, value: TermId) -> Result<Context, Refusal> {
        let typing = self.infer(Place::Erased, context, value)?;
        if typing.mode == Mode::Prog {
            return Err(Refusal::Rule("a definition has to be total"));
        }
        self.sort_of(context, typing.ty)?;
        self.with_known(context, count, typing.ty, value)
    }

    /// Returns whether a term may use the variables in scope as often as `uses` says.
    pub fn allowed(&self, context: Context, uses: &Uses) -> bool {
        // Any variable may stay unused, so the ones after the last use do not matter.
        uses.counts().iter().zip(self.store.entries(context)).all(|(used, entry)| entry.count.allows(*used))
    }

    /// Adds a parameter without a value, and returns the context below it.
    pub fn assume(&mut self, context: Context, count: Count, ty: TermId) -> Result<Context, Refusal> {
        self.sort_of(context, ty)?;
        self.with_new(context, count, ty)
    }

    // Terms

    /// Finds the type of a term.
    pub fn infer(&mut self, place: Place, context: Context, term: TermId) -> Result<Typing, Refusal> {
        self.store.enter()?;
        let result = self.infer_term(place, context, term);
        self.store.leave();
        result
    }

    fn infer_term(&mut self, place: Place, context: Context, term: TermId) -> Result<Typing, Refusal> {
        let shape = self.store.get(term);
        match shape {
            Term::Var(index) => {
                let Some(ty) = self.store.entry_type(context, index)? else {
                    return Err(Refusal::Rule("unbound variable"));
                };
                if self.store.entry(context, index).is_some_and(|entry| entry.late) {
                    self.rule(Rule::Late)?;
                    return Ok(Typing { ty, mode: Mode::Prog, uses: place.use_of(index) });
                }
                self.rule(Rule::Var)?;
                Ok(Typing { ty, mode: Mode::Total, uses: place.use_of(index) })
            }
            Term::Lit(_) | Term::Prim(_) | Term::Ctor(..) | Term::IsData(_) | Term::Sort(_) | Term::Base(_) | Term::False | Term::Data(_) => {
                let rule = match shape {
                    Term::Lit(_) => Rule::Lit,
                    Term::Prim(_) => Rule::Prim,
                    Term::Ctor(..) => Rule::Ctor,
                    Term::IsData(_) => Rule::IsData,
                    Term::Sort(_) => Rule::Sort,
                    Term::Base(_) => Rule::Base,
                    Term::False => Rule::Falsum,
                    _ => Rule::Data,
                };
                if !matches!(rule, Rule::Lit | Rule::Prim | Rule::Ctor | Rule::IsData) {
                    place.only_erased()?;
                }
                if let Term::Lit(literal) = shape {
                    self.check_literal(literal)?;
                }
                let Some(ty) = self.constant_type(shape)? else {
                    let message = match shape {
                        Term::Prim(_) => "unknown operation of the runtime",
                        _ => "unknown data type",
                    };
                    return Err(Refusal::Rule(message));
                };
                self.rule(rule)?;
                Ok(Typing::constant(ty))
            }
            Term::Pi(..) | Term::Ret(..) | Term::All(_) => {
                place.only_erased()?;
                let level = self.tele(context, term)?;
                self.rule(Rule::Tele)?;
                Ok(Typing::constant(self.store.sort(level)?))
            }
            Term::Nullable(ty) => {
                place.only_erased()?;
                let level = self.value_level(context, ty)?;
                self.rule(Rule::Nullable)?;
                Ok(Typing::constant(self.store.sort(Level::Type(level))?))
            }
            Term::BoxOf(ty) => {
                place.only_erased()?;
                let level = self.value_level(context, ty)?;
                self.rule(Rule::BoxOf)?;
                Ok(Typing::constant(self.store.sort(Level::Type(level))?))
            }
            Term::Effect(request, answers) => {
                place.only_erased()?;
                let sort = self.store.sort(Level::Type(0))?;
                self.check_erased(context, request, sort)?;
                let family_type = self.store.family_type(request)?;
                self.check_erased(context, answers, family_type)?;
                self.rule(Rule::Effect)?;
                Ok(Typing::constant(sort))
            }
            Term::Resumption(answer, result) => {
                place.only_erased()?;
                let sort = self.store.sort(Level::Type(0))?;
                self.check_erased(context, answer, sort)?;
                let level = self.value_level(context, result)?;
                self.rule(Rule::Resumption)?;
                Ok(Typing::constant(self.store.sort(Level::Type(level))?))
            }
            Term::Such(ty, test) => {
                place.only_erased()?;
                let level = self.value_level(context, ty)?;
                let inside = self.with_new(context, Count::Many, ty)?;
                let bool_type = self.store.base(Base::Bool)?;
                self.check_erased(inside, test, bool_type)?;
                self.rule(Rule::Such)?;
                Ok(Typing::constant(self.store.sort(Level::Type(level))?))
            }
            Term::Eq(ty, left, right) => {
                place.only_erased()?;
                let level = self.value_level(context, ty)?;
                self.check_erased(context, left, ty)?;
                self.check_erased(context, right, ty)?;
                self.rule(Rule::EqType)?;
                Ok(Typing::constant(self.store.sort(Level::Prop(level))?))
            }
            Term::Part(small_type, small, large_type, large) => {
                place.only_erased()?;
                let small_level = self.value_level(context, small_type)?;
                let large_level = self.value_level(context, large_type)?;
                self.check_erased(context, small, small_type)?;
                self.check_erased(context, large, large_type)?;
                self.rule(Rule::PartType)?;
                Ok(Typing::constant(self.store.sort(Level::Prop(small_level.max(large_level)))?))
            }
            Term::Lam(..) | Term::Body(..) => {
                let (ty, uses) = self.infer_lams(place, context, term)?;
                self.tele(context, ty)?;
                self.rule(Rule::Lam)?;
                Ok(Typing { ty, mode: Mode::Total, uses })
            }
            Term::App(mode, function, arguments) => {
                let function = self.infer_exposed(place, context, function)?;
                let (result, arguments_mode, uses) = self.args(place, context, arguments, function.ty)?;
                let found = function.mode.join(arguments_mode);
                if !found.fits(mode) {
                    return Err(Refusal::Rule("this call is marked with the wrong mode"));
                }
                if found != mode {
                    // The function counts as a program.
                    self.runs(context, function.ty, mode)?;
                    self.rule(Rule::AsProg)?;
                }
                self.runs(context, result, mode)?;
                self.rule(Rule::App)?;
                Ok(Typing { ty: result, mode, uses: function.uses.plus(&uses) })
            }
            Term::Let(count, ty, value, body) => self.infer_let(place, context, count, ty, value, body),
            Term::Field(index, value) => self.infer_field(place, context, index, value),
            Term::LetRun(count, assigned, ty, value, body) => self.infer_let_run(place, context, count, assigned, [ty, value, body]),
            Term::LetRec(ty, value, body) => self.infer_let_rec(place, context, ty, value, body),
            Term::Declare(ty, body) => self.infer_declare(place, context, ty, body),
            Term::Assign(variable, value) => self.infer_assign(place, context, variable, value),
            Term::SetField(index, value, new) => self.infer_set_field(place, context, index, value, new),
            Term::Perform(effect, request) => self.infer_perform(place, context, effect, request),
            Term::Assert(base, inner) => self.infer_assert(place, context, base, inner),
            Term::AppAny(function, arguments) => self.infer_app_any(place, context, function, arguments),
            Term::The(ty, inner) => {
                self.sort_of(context, ty)?;
                let running = self.check(place, context, inner, ty)?;
                self.rule(Rule::The)?;
                Ok(Typing { ty, mode: running.mode, uses: running.uses })
            }
            Term::Up(ty, inner) => {
                let typing = self.infer_exposed(place, context, inner)?;
                self.sort_of(context, ty)?;
                match self.sub(context, typing.ty, ty) {
                    Err(Refusal::Limit) => Err(Refusal::Limit),
                    Err(refusal) => {
                        // The types inside of the value may change in a program.
                        if Refusal::optional(self.wide(context, typing.ty, ty))?.is_none() {
                            return Err(refusal);
                        }
                        self.value_level(context, ty)?;
                        self.rule(Rule::Widen)?;
                        Ok(Typing { ty, mode: Mode::Prog, uses: typing.uses })
                    }
                    Ok(()) => {
                        self.rule(Rule::Up)?;
                        Ok(Typing { ty, ..typing })
                    }
                }
            }
            Term::Down(ty, inner, proof) => self.infer_down(place, context, ty, inner, proof),
            Term::Absurd(ty, proof) => {
                self.sort_of(context, ty)?;
                let falsum = self.store.add(Term::False)?;
                self.check_erased(context, proof, falsum)?;
                self.rule(Rule::Absurd)?;
                Ok(Typing::constant(ty))
            }
            Term::Proof(inner) => {
                place.only_erased()?;
                if let Term::Sides(first, second) = self.store.get(inner) {
                    return self.infer_part_trans(context, first, second);
                }
                let typing = self.infer_exposed(Place::Erased, context, inner)?;
                if typing.mode == Mode::Prog {
                    return Err(Refusal::Rule("this has to be total"));
                }
                // A value of a type `Such` proves that it passes the test.
                if let Term::Such(_, test) = self.store.get(typing.ty) {
                    let test = self.store.inst(test, inner)?;
                    self.rule(Rule::Passes)?;
                    return Ok(Typing::constant(self.store.gives(test, true)?));
                }
                if !matches!(self.sort_of(context, typing.ty)?, Level::Prop(_)) {
                    return Err(Refusal::Rule("this proves nothing"));
                }
                self.rule(Rule::Proof)?;
                Ok(Typing::constant(typing.ty))
            }
            Term::Ite(..) | Term::Match(..) | Term::Fix(..) | Term::Handle(..) | Term::Guard(..) | Term::Refl => Err(Refusal::Rule("the type of this term has to be written with `the`")),
            Term::Arg(..) | Term::Done | Term::Case(..) | Term::Arm(..) | Term::Sides(..) | Term::Again(..) => Err(Refusal::Rule("this is no term on its own")),
        }
    }

    fn check_literal(&mut self, literal: Lit) -> Result<(), Refusal> {
        match literal {
            Lit::Int(value) if Lit::int(value).is_none() => Err(Refusal::Rule("an `Int` has at most 63 bits")),
            Lit::Big(_) => match self.store.integer(literal)? {
                Some(Integer::Small(value)) if Lit::int(value).is_some() => Err(Refusal::Rule("this `BigInt` has to be written as an `Int`")),
                Some(_) => Ok(()),
                None => Err(Refusal::Rule("a `BigInt` needs decimal digits")),
            },
            _ => Ok(()),
        }
    }

    /// Finds the type of a term, evaluated until its form is known.
    pub(crate) fn infer_exposed(&mut self, place: Place, context: Context, term: TermId) -> Result<Typing, Refusal> {
        let typing = self.infer(place, context, term)?;
        let ty = self.exposed(context, typing.ty)?;
        if ty == typing.ty {
            return Ok(typing);
        }
        self.sort_of(context, ty)?;
        self.rule(Rule::Conv)?;
        Ok(Typing { ty, ..typing })
    }

    fn infer_let(&mut self, place: Place, context: Context, count: Count, ty: TermId, value: TermId, body: TermId) -> Result<Typing, Refusal> {
        if count == Count::Erased {
            self.sort_of(context, ty)?;
            self.check_erased(context, value, ty)?;
            let inside = self.with_known(context, count, ty, value)?;
            let typing = self.infer(place, inside, body)?;
            if typing.uses.of(0) != Count::Erased {
                return Err(Refusal::Rule("an erased variable is used at run time"));
            }
            self.rule(Rule::LetErased)?;
            return Ok(Typing { ty: self.store.inst(typing.ty, value)?, mode: typing.mode, uses: typing.uses.outside() });
        }
        self.value_level(context, ty)?;
        let value_uses = self.check(place, context, value, ty)?.total()?;
        let inside = self.with_known(context, count, ty, value)?;
        let typing = self.infer(place, inside, body)?;
        if !count.allows(typing.uses.of(0)) {
            return Err(Refusal::Rule("a variable is used too often"));
        }
        self.rule(Rule::LetTotal)?;
        Ok(Typing { ty: self.store.inst(typing.ty, value)?, mode: typing.mode, uses: value_uses.times(count).plus(&typing.uses.outside()) })
    }

    /// Adds a variable with a value, both of which were checked.
    fn with_known(&mut self, context: Context, count: Count, ty: TermId, value: TermId) -> Result<Context, Refusal> {
        self.rule(Rule::ContextKnown)?;
        self.store.push(context, Entry { value: Some(value), ..Entry::plain(count, ty) })
    }

    fn infer_field(&mut self, place: Place, context: Context, index: u32, value: TermId) -> Result<Typing, Refusal> {
        let typing = self.infer_exposed(place, context, value)?;
        let (data, parameters) = self.data_type(typing.ty)?;
        let ctor = self.struct_ctor(data)?;
        if typing.mode == Mode::Prog || ctor.cells.get(index as usize) == Some(&true) {
            return self.infer_field_prog(context, index, typing);
        }
        let Some(rest) = self.store.apply_type(parameters, ctor.ty)? else {
            return Err(Refusal::Rule("wrong type arguments"));
        };
        let first = self.store.arg_count(parameters);
        let Some((count, ty)) = self.store.field_type(value, first, rest, index)? else {
            return Err(Refusal::Rule("unknown field"));
        };
        if count == Count::Erased {
            place.only_erased()?;
        }
        self.sort_of(context, ty)?;
        self.rule(Rule::Field)?;
        Ok(Typing { ty, ..typing })
    }

    /// Returns the data type and its parameters. Refuses all other types.
    pub(crate) fn data_type(&self, ty: TermId) -> Result<(u32, TermId), Refusal> {
        if let Term::App(Mode::Total, function, parameters) = self.store.get(ty)
            && let Term::Data(data) = self.store.get(function)
            && (data as usize) < self.module.data.len()
        {
            return Ok((data, parameters));
        }
        Err(Refusal::Rule("this needs a value of a data type"))
    }

    /// Returns the constructor of a struct.
    pub(crate) fn struct_ctor(&self, data: u32) -> Result<Ctor, Refusal> {
        match self.module.data[data as usize].ctors.as_slice() {
            [ctor] => Ok(ctor.clone()),
            _ => Err(Refusal::Rule("only a struct has fields")),
        }
    }

    /// Checks a value of a narrower type, whose `proof` says that this is right.
    fn infer_down(&mut self, place: Place, context: Context, ty: TermId, value: TermId, proof: TermId) -> Result<Typing, Refusal> {
        if let Term::App(Mode::Total, family, arguments) = self.store.get(ty)
            && let Term::Lam(Count::Many, ..) = self.store.get(family)
            && let Term::Arg(Count::Many, target, rest) = self.store.get(arguments)
            && rest == self.store.done()
        {
            return self.infer_cast(place, context, ty, family, target, value, proof);
        }
        self.sort_of(context, ty)?;
        let typing = self.infer(place, context, value)?;
        if typing.mode == Mode::Prog {
            return Err(Refusal::Rule("only a total value can be tested"));
        }
        if self.store.get(typing.ty) == Term::Base(Base::Any)
            && let Ok((data, parameters)) = self.data_type(ty)
        {
            return self.infer_down_data(context, [ty, value, proof], data, parameters, typing.uses);
        }
        let statement = self.narrows(typing.ty, ty, value)?;
        self.sort_of(context, statement)?;
        match self.check_erased(context, proof, statement) {
            // Narrows.notFalse. The proof says which of the two tests was made.
            Err(refusal) if refusal != Refusal::Limit && self.store.get(typing.ty) == Term::Nullable(ty) => {
                let statement = self.store.tested(typing.ty, value, true)?;
                self.sort_of(context, statement)?;
                self.check_erased(context, proof, statement).map_err(|second| if second == Refusal::Limit { second } else { refusal })?;
            }
            checked => checked?,
        }
        self.rule(Rule::Down)?;
        Ok(Typing { ty, ..typing })
    }

    /// Checks a value of the type `Any` that passed the test for a data type. The type `Any` does not say what the fields of a value are, so this is a program.
    fn infer_down_data(&mut self, context: Context, [ty, value, proof]: [TermId; 3], data: u32, parameters: TermId, uses: Uses) -> Result<Typing, Refusal> {
        if self.any_args(data)? != Some(parameters) {
            return Err(Refusal::Rule("the test for this type says nothing about its arguments"));
        }
        let function = self.store.add(Term::IsData(data))?;
        let test = self.store.call(function, &[value])?;
        let statement = self.store.gives(test, true)?;
        self.sort_of(context, statement)?;
        self.check_erased(context, proof, statement)?;
        self.runs(context, ty, Mode::Prog)?;
        self.rule(Rule::DownData)?;
        Ok(Typing { ty, mode: Mode::Prog, uses })
    }

    /// Returns the arguments that a data type has when all we know is that a value of it is an `Any`: each one is `Any`. This is right only for parameters
    /// that may get wider, or that had to be `Any` already.
    fn any_args(&mut self, number: u32) -> Result<Option<TermId>, Refusal> {
        let data = &self.module.data[number as usize];
        let count = self.store.pis(data.ty);
        for parameter in 0..count {
            if !data.is_covariant(parameter) && !data.is_exact(parameter) {
                return Ok(None);
            }
        }
        let any = self.store.base(Base::Any)?;
        let mut arguments = self.store.done();
        for _ in 0..count {
            arguments = self.store.add(Term::Arg(Count::Erased, any, arguments))?;
        }
        Ok(Some(arguments))
    }

    /// Returns the statement that a value of the type `from` also has the type `to`. See `Narrows` in `Rules.lean`.
    fn narrows(&mut self, from: TermId, to: TermId, value: TermId) -> Result<TermId, Refusal> {
        match (self.store.get(from), self.store.get(to)) {
            // Narrows.such
            (_, Term::Such(ty, test)) if ty == from => {
                let test = self.store.inst(test, value)?;
                self.store.gives(test, true)
            }
            // Narrows.anyBase, Narrows.base
            (Term::Base(from), Term::Base(to)) if to != Base::Any => {
                let any = self.store.base(Base::Any)?;
                let value = if from == Base::Any {
                    value
                } else {
                    self.store.add(Term::Up(any, value))?
                };
                let function = self.store.add(Term::Prim(Prim::Is(to)))?;
                let test = self.store.call(function, &[value])?;
                self.store.gives(test, true)
            }
            // Narrows.notTrue
            (Term::Nullable(ty), Term::Base(Base::Nil)) if self.is_always_true(ty) => self.store.tested(from, value, false),
            // Narrows.notNil
            (Term::Nullable(ty), _) if ty == to => {
                let function = self.store.add(Term::Prim(Prim::IsNil))?;
                let done = self.store.done();
                let arguments = self.store.add(Term::Arg(Count::Many, value, done))?;
                let arguments = self.store.add(Term::Arg(Count::Erased, from, arguments))?;
                let test = self.store.apply(Mode::Total, function, arguments)?;
                self.store.gives(test, false)
            }
            _ => Err(Refusal::Rule("this test says nothing about the type")),
        }
    }

    /// Returns whether no value of this type counts as false. See `AlwaysTrue` in `Rules.lean`.
    pub fn is_always_true(&self, ty: TermId) -> bool {
        let mut result = ty;
        while let Term::Pi(_, _, rest) = self.store.get(result) {
            result = rest;
        }
        match self.store.get(result) {
            Term::Ret(..) => true,
            Term::Base(base) => result == ty && base.is_always_true(),
            Term::App(Mode::Total, function, _) => result == ty && matches!(self.store.get(function), Term::Data(_)),
            _ => false,
        }
    }

    /// Checks a value whose type changes from `(family source)` to `(family target)`, where `proof` proves that `source` and `target` are equal.
    #[allow(clippy::too_many_arguments)]
    fn infer_cast(&mut self, place: Place, context: Context, ty: TermId, family: TermId, target: TermId, value: TermId, proof: TermId) -> Result<Typing, Refusal> {
        let statement = self.infer_exposed(Place::Erased, context, proof)?;
        let Term::Eq(index_type, source, proven) = self.store.get(statement.ty) else {
            return Err(Refusal::Rule("a cast needs a proof of an equation"));
        };
        if statement.mode == Mode::Prog || proven != target {
            return Err(Refusal::Rule("this cast is for another value"));
        }
        self.sort_of(context, index_type)?;
        // `(family x)` has to be a type for each `x`, and not only for these two.
        let inside = self.with_new(context, Count::Many, index_type)?;
        let shifted = self.store.shift(family, 1)?;
        let variable = self.store.var(0)?;
        let any_type = self.store.call(shifted, &[variable])?;
        self.sort_of(inside, any_type)?;
        let source_type = self.store.call(family, &[source])?;
        self.sort_of(context, source_type)?;
        let running = self.check(place, context, value, source_type)?;
        self.check_erased(context, target, index_type)?;
        self.rule(Rule::Cast)?;
        Ok(Typing { ty, mode: running.mode, uses: running.uses })
    }

    /// Checks that `term` has the type `ty`, which has to be a type that was checked.
    pub fn check(&mut self, place: Place, context: Context, term: TermId, ty: TermId) -> Result<Running, Refusal> {
        self.store.enter()?;
        let result = self.check_term(place, context, term, ty);
        self.store.leave();
        result
    }

    fn check_term(&mut self, place: Place, context: Context, term: TermId, ty: TermId) -> Result<Running, Refusal> {
        match self.store.get(term) {
            Term::Lam(..) => match self.check_function(place, context, term, ty) {
                Err(refusal) if refusal != Refusal::Limit => {
                    // The types of the parameters may be written in another way than in `ty`.
                    match self.check_inferred(place, context, term, ty) {
                        Err(Refusal::Limit) => Err(Refusal::Limit),
                        Err(_) => Err(refusal),
                        accepted => accepted,
                    }
                }
                result => result,
            },
            Term::Refl => {
                place.only_erased()?;
                let exposed = self.exposed(context, ty)?;
                let Term::Eq(value_type, left, right) = self.store.get(exposed) else {
                    return Err(Refusal::Rule("`refl` proves only equations"));
                };
                self.sort_of(context, exposed)?;
                if !self.same(context, left, right, value_type)? {
                    return Err(Refusal::Terms { left, right });
                }
                self.rule(Rule::Compared)?;
                self.rule(Rule::Refl)?;
                Ok(Running { mode: Mode::Total, uses: Uses::none() })
            }
            Term::Ite(test, yes, first, no, second) => self.check_ite(place, context, [test, yes, first, no, second], ty),
            Term::Match(parameters, value, arms) => self.check_match(place, context, parameters, value, arms, ty),
            Term::Handle(body, arms) => self.check_handle(place, context, body, arms, ty),
            Term::Guard(body, handler) => self.check_guard(place, context, body, handler, ty),
            Term::Fix(parameters, body) => self.check_fix(place, context, parameters, body, ty),
            Term::Proof(inner) => {
                place.only_erased()?;
                match self.check_inferred(place, context, term, ty) {
                    Err(refusal) if refusal != Refusal::Limit => match self.check_proof(context, inner, ty) {
                        Err(Refusal::Limit) => Err(Refusal::Limit),
                        // The first refusal is the useful one, unless a special rule fits.
                        Err(_) => Err(refusal),
                        Ok(()) => Ok(Running { mode: Mode::Total, uses: Uses::none() }),
                    },
                    result => result,
                }
            }
            _ => self.check_inferred(place, context, term, ty),
        }
    }

    /// Finds the type of the term, and compares it with `ty`.
    fn check_inferred(&mut self, place: Place, context: Context, term: TermId, ty: TermId) -> Result<Running, Refusal> {
        let typing = self.infer(place, context, term)?;
        self.convert(context, typing.ty, ty)?;
        Ok(Running { mode: typing.mode, uses: typing.uses })
    }

    /// Checks that a term of the type `found` also has the type `expected`.
    fn convert(&mut self, context: Context, found: TermId, expected: TermId) -> Result<(), Refusal> {
        if found == expected {
            return Ok(());
        }
        // This does not look at the types inside. It is needed for `passes`, whose statement uses a value of a narrower type.
        if self.quick(context, found, expected)? {
            return self.rule(Rule::Conv);
        }
        self.equal_types(context, found, expected)?;
        self.rule(Rule::ConvSame)
    }

    pub(crate) fn equal_types(&mut self, context: Context, found: TermId, expected: TermId) -> Result<(), Refusal> {
        let found_level = self.sort_of(context, found)?;
        let expected_level = self.sort_of(context, expected)?;
        if found_level != expected_level {
            return Err(Refusal::Types { found, expected });
        }
        let sort = self.store.sort(found_level)?;
        if !self.same(context, found, expected, sort)? {
            return Err(Refusal::Types { found, expected });
        }
        self.rule(Rule::Compared)
    }

    /// Checks a term in a type or a proof.
    pub(crate) fn check_erased(&mut self, context: Context, term: TermId, ty: TermId) -> Result<(), Refusal> {
        self.check(Place::Erased, context, term, ty)?.total()?;
        Ok(())
    }

    fn check_function(&mut self, place: Place, context: Context, term: TermId, ty: TermId) -> Result<Running, Refusal> {
        let uses = self.check_lams(place, context, term, ty)?;
        self.tele(context, ty)?;
        self.rule(Rule::Lam)?;
        Ok(Running { mode: Mode::Total, uses })
    }

    fn check_ite(&mut self, place: Place, context: Context, parts: [TermId; 5], ty: TermId) -> Result<Running, Refusal> {
        let [test, yes, first, no, second] = parts;
        let (rule, test_uses) = self.check_test(place, context, test, yes, no)?;
        let ty_below = self.store.shift(ty, 1)?;
        let first_context = self.with_new(context, Count::Erased, yes)?;
        let first = self.check(place, first_context, first, ty_below)?;
        let second_context = self.with_new(context, Count::Erased, no)?;
        let second = self.check(place, second_context, second, ty_below)?;
        let mut mode = first.mode.join(second.mode);
        if first.mode != second.mode {
            // The total branch counts as a program.
            self.runs(first_context, ty_below, mode)?;
            self.rule(Rule::AsProg)?;
        }
        if rule == Rule::IteProg {
            mode = Mode::Prog;
        }
        if first.uses.of(0) != Count::Erased || second.uses.of(0) != Count::Erased {
            return Err(Refusal::Rule("the proof of a branch is used at run time"));
        }
        self.runs(context, ty, mode)?;
        self.rule(rule)?;
        Ok(Running { mode, uses: test_uses.plus(&first.uses.outside().larger(&second.uses.outside())) })
    }

    /// Checks the test of a conditional, and that `yes` and `no` are the statements about it. Returns the rule for the conditional, and what the test uses.
    fn check_test(&mut self, place: Place, context: Context, test: TermId, yes: TermId, no: TermId) -> Result<(Rule, Uses), Refusal> {
        let nothing = self.store.nothing()?;
        if yes == nothing && no == nothing {
            // The branches learn nothing, so the test may be a program of any type.
            let typing = self.infer(place, context, test)?;
            if typing.mode == Mode::Total {
                self.runs(context, typing.ty, Mode::Prog)?;
                self.rule(Rule::AsProg)?;
            }
            return Ok((Rule::IteProg, typing.uses));
        }
        let refusal = Refusal::Rule("a conditional needs the statements about its test");
        if let Some((ty, _)) = self.store.tested_type(yes)
            && yes == self.store.tested(ty, test, true)?
        {
            if no != self.store.tested(ty, test, false)? {
                return Err(refusal);
            }
            let sort = self.store.sort(Level::Type(0))?;
            self.check_erased(context, ty, sort)?;
            return Ok((Rule::IteTruthy, self.check(place, context, test, ty)?.total()?));
        }
        let bool_type = self.store.base(Base::Bool)?;
        let uses = self.check(place, context, test, bool_type)?.total()?;
        if yes != self.store.gives(test, true)? || no != self.store.gives(test, false)? {
            return Err(refusal);
        }
        Ok((Rule::IteTotal, uses))
    }

    /// Checks a match. The arms learn what the value is, unless the value is a program or can change, or the arms are written without that knowledge.
    fn check_match(&mut self, place: Place, context: Context, parameters: u32, value: TermId, arms: TermId, ty: TermId) -> Result<Running, Refusal> {
        let typing = self.infer_exposed(place, context, value)?;
        let (data, arguments) = self.data_type(typing.ty)?;
        let declaration = &self.module.data[data as usize];
        let ctors = declaration.ctors.len() as u32;
        let can_learn = typing.mode == Mode::Total && declaration.frozen();
        let known = if can_learn && !self.learns_nothing(arms)? {
            Some(value)
        } else {
            None
        };
        if self.store.arg_count(arguments) != parameters {
            return Err(Refusal::Rule("a match with the wrong number of type arguments"));
        }
        let mode = self.arms_mode(arms);
        let mut uses = Uses::none();
        let mut rest = arms;
        for ctor in 0..ctors {
            let Term::Case(arm, next) = self.store.get(rest) else {
                return Err(Refusal::Rule("a match needs one arm for each constructor"));
            };
            let Some(arm_type) = self.arm_type(mode, data, ctor, arguments, known, ty)? else {
                return Err(Refusal::Rule("wrong type arguments"));
            };
            self.tele(context, arm_type)?;
            let arm_uses = self.check_lams(place, context, arm, arm_type)?;
            self.rule(Rule::CasesCase)?;
            uses = uses.larger(&arm_uses);
            rest = next;
        }
        if rest != self.store.done() {
            return Err(Refusal::Rule("a match needs one arm for each constructor"));
        }
        self.rule(Rule::CasesDone)?;
        if known.is_some() {
            self.runs(context, ty, mode)?;
            self.rule(Rule::MatchTotal)?;
            return Ok(Running { mode, uses: typing.uses.plus(&uses) });
        }
        self.runs(context, ty, Mode::Prog)?;
        self.rule(Rule::MatchProg)?;
        Ok(Running { mode: Mode::Prog, uses: typing.uses.plus(&uses) })
    }

    /// Returns whether the first arm is written for a match that is not total, whose arms learn nothing about the value.
    fn learns_nothing(&mut self, arms: TermId) -> Result<bool, Refusal> {
        let nothing = self.store.nothing()?;
        let Term::Case(mut arm, _) = self.store.get(arms) else {
            return Ok(false);
        };
        let mut proof = arm;
        while let Term::Lam(_, domain, rest) = self.store.get(arm) {
            proof = domain;
            arm = rest;
        }
        Ok(proof == nothing)
    }

    /// Returns the mode that is written in the first arm. The others need the same one.
    fn arms_mode(&self, arms: TermId) -> Mode {
        let Term::Case(mut arm, _) = self.store.get(arms) else {
            return Mode::Total;
        };
        while let Term::Lam(_, _, rest) = self.store.get(arm) {
            arm = rest;
        }
        match self.store.get(arm) {
            Term::Body(mode, _) => mode,
            _ => Mode::Total,
        }
    }

    /// Checks a total function that calls itself. Its body takes the function as its last parameter, whose type shows what gets smaller.
    fn check_fix(&mut self, place: Place, context: Context, parameters: u32, body: TermId, ty: TermId) -> Result<Running, Refusal> {
        self.tele(context, ty)?;
        if self.store.ending(ty) != Some(Mode::Total) || self.store.pis(ty) != parameters {
            return Err(Refusal::Rule("a function that calls itself has to be total"));
        }
        let mut inner = body;
        for _ in 0..parameters {
            if let Term::Lam(_, _, rest) = self.store.get(inner) {
                inner = rest;
            }
        }
        let Term::Lam(Count::Many, self_type, _) = self.store.get(inner) else {
            return Err(Refusal::Rule("a recursive function needs itself as its last parameter"));
        };
        if !self.store.has_measure(context, ty, self_type)? {
            return Err(Refusal::Rule("no parameter gets smaller"));
        }
        let body_type = self.store.add_last(Count::Many, self_type, ty)?;
        self.sort_of(context, body_type)?;
        let uses = self.check(place, context, body, body_type)?.total()?;
        self.rule(Rule::Fix)?;
        Ok(Running { mode: Mode::Total, uses: uses.times(Count::Many) })
    }

    /// Checks the proof `(proof inner)` of the statement `ty` with a rule that needs to know the statement.
    fn check_proof(&mut self, context: Context, inner: TermId, ty: TermId) -> Result<(), Refusal> {
        let statement = self.exposed(context, ty)?;
        self.sort_of(context, statement)?;
        match self.store.get(statement) {
            Term::Eq(value_type, left, right) => {
                let int = self.store.base(Base::Int)?;
                if value_type == int {
                    // The test `(= left right)` gave `#t`.
                    let test = self.store.compare_ints(NumOp::Equal, left, right)?;
                    let premise = self.store.gives(test, true)?;
                    self.sort_of(context, premise)?;
                    self.check_erased(context, inner, premise)?;
                    return self.rule(Rule::EqualOfTest);
                }
                let Some((NumOp::Equal, first, second)) = self.arith(NumRow::Fixed, left) else {
                    return Err(Refusal::Rule("no rule proves this"));
                };
                if !matches!(self.store.get(right), Term::Lit(Lit::Bool(true))) {
                    return Err(Refusal::Rule("no rule proves this"));
                }
                let premise = self.store.add(Term::Eq(int, first, second))?;
                self.sort_of(context, premise)?;
                self.check_erased(context, inner, premise)?;
                self.rule(Rule::TestOfEqual)
            }
            Term::Part(small_type, small, large_type, large) => {
                if let Term::Nullable(_) = self.store.get(large_type) {
                    return self.check_part_nullable(context, inner, statement);
                }
                if inner == self.store.add(Term::Refl)? {
                    return self.check_part_read([small_type, small, large_type, large]);
                }
                self.check_part(context, inner, [small_type, small, large_type, large])
            }
            _ => Err(Refusal::Rule("no rule proves this")),
        }
    }

    /// Checks that `small` is a field of `large`. The proof `inner` says which constructor made `large`, and with which fields.
    fn check_part(&mut self, context: Context, inner: TermId, parts: [TermId; 4]) -> Result<(), Refusal> {
        let [small_type, small, large_type, large] = parts;
        let refusal = Refusal::Rule("this value is no part of the other one");
        let typing = self.infer_exposed(Place::Erased, context, inner)?;
        let Term::Eq(value_type, value, made) = self.store.get(typing.ty) else {
            return Err(refusal);
        };
        let (data, parameters) = self.data_type(value_type)?;
        if typing.mode == Mode::Prog || value_type != large_type || value != large || !self.module.data[data as usize].frozen() {
            return Err(refusal);
        }
        let Term::App(Mode::Total, function, arguments) = self.store.get(made) else {
            return Err(refusal);
        };
        let Term::Ctor(ctor_data, ctor) = self.store.get(function) else {
            return Err(refusal);
        };
        let Some(ctor_type) = self.module.ctor(data, ctor).map(|ctor| ctor.ty) else {
            return Err(refusal);
        };
        let fields = self.store.drop_args(self.store.arg_count(parameters), arguments);
        if ctor_data != data || self.store.append(parameters, fields)? != arguments {
            return Err(refusal);
        }
        let Some(rest) = self.store.apply_type(parameters, ctor_type)? else {
            return Err(refusal);
        };
        if self.store.part_at(rest, fields, small)? != Some(small_type) {
            return Err(refusal);
        }
        self.rule(Rule::PartField)
    }

    /// Checks the statement that something is a part of a `(nullable A)`. The proof `inner` says so for the same value as an `A`.
    fn check_part_nullable(&mut self, context: Context, inner: TermId, statement: TermId) -> Result<(), Refusal> {
        let refusal = Refusal::Rule("this value is no part of the other one");
        let typing = self.infer_exposed(Place::Erased, context, inner)?;
        let Term::Part(small_type, small, large_type, large) = self.store.get(typing.ty) else {
            return Err(refusal);
        };
        if typing.mode == Mode::Prog {
            return Err(refusal);
        }
        let nullable = self.store.add(Term::Nullable(large_type))?;
        let proven = self.store.add(Term::Part(small_type, small, nullable, large))?;
        self.rule(Rule::PartNullable)?;
        // The statement has the value with its wider type, which evaluation removes.
        if !self.quick(context, proven, statement)? {
            return Err(refusal);
        }
        self.rule(Rule::Conv)
    }

    /// Checks that `small` is an immutable field of `large`, read by its name. The types were checked.
    fn check_part_read(&mut self, parts: [TermId; 4]) -> Result<(), Refusal> {
        let [small_type, small, large_type, large] = parts;
        let refusal = Refusal::Rule("this value is no part of the other one");
        let Term::Field(index, value) = self.store.get(small) else {
            return Err(refusal);
        };
        let (data, parameters) = self.data_type(large_type)?;
        let ctor = self.struct_ctor(data)?;
        if value != large || ctor.cells.get(index as usize) != Some(&false) {
            return Err(refusal);
        }
        let Some(rest) = self.store.apply_type(parameters, ctor.ty)? else {
            return Err(refusal);
        };
        let first = self.store.arg_count(parameters);
        match self.store.field_type(value, first, rest, index)? {
            Some((_, ty)) if ty == small_type => self.rule(Rule::PartRead),
            _ => Err(refusal),
        }
    }

    /// Finds what two proofs give together: `first` says that `z` is a part of `y`, and `second` that `y` is a part of `x`.
    fn infer_part_trans(&mut self, context: Context, first: TermId, second: TermId) -> Result<Typing, Refusal> {
        let first = self.infer_exposed(Place::Erased, context, first)?;
        let second = self.infer_exposed(Place::Erased, context, second)?;
        if let Term::Part(small_type, small, middle_type, middle) = self.store.get(first.ty)
            && let Term::Part(other_type, other, large_type, large) = self.store.get(second.ty)
            && (middle_type, middle) == (other_type, other)
            && first.mode == Mode::Total
            && second.mode == Mode::Total
        {
            self.rule(Rule::PartTrans)?;
            return Ok(Typing::constant(self.store.add(Term::Part(small_type, small, large_type, large))?));
        }
        Err(Refusal::Rule("these two proofs do not fit together"))
    }

    // Types

    /// Checks a type, and returns its sort.
    pub fn sort_of(&mut self, context: Context, ty: TermId) -> Result<Level, Refusal> {
        let typing = self.infer_exposed(Place::Erased, context, ty)?;
        match (self.store.get(typing.ty), typing.mode) {
            (Term::Sort(level), Mode::Total) => Ok(level),
            _ => Err(Refusal::Rule("this is not a type")),
        }
    }

    /// Checks a type of values, and returns its level. Statements are refused.
    pub(crate) fn value_level(&mut self, context: Context, ty: TermId) -> Result<u32, Refusal> {
        match self.sort_of(context, ty)? {
            Level::Type(level) => Ok(level),
            Level::Prop(_) => Err(Refusal::Rule("this has to be a type of values, not a statement")),
        }
    }

    /// Checks that code of the mode `mode` may have the type `ty`. A program never proves a statement.
    pub(crate) fn runs(&mut self, context: Context, ty: TermId, mode: Mode) -> Result<(), Refusal> {
        match mode {
            Mode::Total => {
                self.sort_of(context, ty)?;
                self.rule(Rule::RunsTotal)
            }
            Mode::Prog => {
                self.value_level(context, ty)?;
                self.rule(Rule::RunsProg)
            }
        }
    }

    /// Checks a function type, and returns its sort.
    fn tele(&mut self, context: Context, ty: TermId) -> Result<Level, Refusal> {
        self.store.enter()?;
        let result = self.tele_part(context, ty);
        self.store.leave();
        result
    }

    fn tele_part(&mut self, context: Context, ty: TermId) -> Result<Level, Refusal> {
        match self.store.get(ty) {
            Term::Pi(count, domain, rest) => {
                let sort = self.sort_of(context, domain)?;
                if matches!(sort, Level::Prop(_)) && count != Count::Erased {
                    return Err(Refusal::Rule("a parameter that is a proof has to be erased"));
                }
                let inside = self.with_new(context, count, domain)?;
                let level = self.tele(inside, rest)?;
                let rule = match sort {
                    Level::Type(_) => Rule::TelePi,
                    Level::Prop(_) => Rule::TelePiProof,
                };
                self.rule(rule)?;
                Ok(level.above(sort.number()))
            }
            Term::Ret(mode, result) => match (self.sort_of(context, result)?, mode) {
                (Level::Type(level), _) => {
                    self.rule(Rule::TeleRet)?;
                    Ok(Level::Type(level))
                }
                (Level::Prop(level), Mode::Total) => {
                    self.rule(Rule::TeleRetProof)?;
                    Ok(Level::Type(level))
                }
                (Level::Prop(_), Mode::Prog) => Err(Refusal::Rule("a program cannot prove a statement")),
            },
            Term::All(statement) => match self.sort_of(context, statement)? {
                Level::Prop(level) => {
                    self.rule(Rule::TeleAll)?;
                    Ok(Level::Prop(level))
                }
                Level::Type(_) => Err(Refusal::Rule("this has to be a statement")),
            },
            _ => Err(Refusal::Rule("this is no function type")),
        }
    }

    // Functions and calls

    /// Finds the type of a function that is written out.
    fn infer_lams(&mut self, place: Place, context: Context, term: TermId) -> Result<(TermId, Uses), Refusal> {
        match self.store.get(term) {
            Term::Lam(count, domain, rest) => {
                self.sort_of(context, domain)?;
                let inside = self.with_new(context, count, domain)?;
                let (ty, uses) = self.infer_lams(place, inside, rest)?;
                if !count.allows(uses.of(0)) {
                    return Err(Refusal::Rule("a parameter is used too often"));
                }
                self.rule(Rule::LamsLam)?;
                Ok((self.store.add(Term::Pi(count, domain, ty))?, uses.outside()))
            }
            Term::Body(mode, result) => {
                let typing = self.infer(place, context, result)?;
                if !typing.mode.fits(mode) {
                    return Err(Refusal::Rule("the body of a total function has to be total"));
                }
                self.rule(Rule::LamsBody)?;
                Ok((self.store.add(Term::Ret(mode, typing.ty))?, typing.uses))
            }
            _ => Err(Refusal::Rule("this is no function")),
        }
    }

    /// Checks a function that is written out against its type.
    fn check_lams(&mut self, place: Place, context: Context, term: TermId, ty: TermId) -> Result<Uses, Refusal> {
        match (self.store.get(term), self.store.get(ty)) {
            (Term::Lam(count, domain, rest), Term::Pi(expected_count, expected_domain, ty)) => {
                if count != expected_count || domain != expected_domain {
                    return Err(Refusal::Rule("a parameter has another type or count than expected"));
                }
                self.sort_of(context, domain)?;
                let inside = self.with_new(context, count, domain)?;
                let uses = self.check_lams(place, inside, rest, ty)?;
                if !count.allows(uses.of(0)) {
                    return Err(Refusal::Rule("a parameter is used too often"));
                }
                self.rule(Rule::LamsLam)?;
                Ok(uses.outside())
            }
            (Term::Body(mode, result), Term::Ret(expected_mode, ty)) if mode == expected_mode => {
                self.sort_of(context, ty)?;
                let running = self.check(place, context, result, ty)?;
                if !running.mode.fits(mode) {
                    return Err(Refusal::Rule("the body of a total function has to be total"));
                }
                self.rule(Rule::LamsBody)?;
                Ok(running.uses)
            }
            (Term::Body(Mode::Total, result), Term::All(statement)) => {
                self.sort_of(context, statement)?;
                let uses = self.check(place, context, result, statement)?.total()?;
                self.rule(Rule::LamsProof)?;
                Ok(uses)
            }
            _ => Err(Refusal::Rule("a function with the wrong number of parameters")),
        }
    }

    /// Checks the arguments of a function with the type `ty`. Returns the type and the mode of the call, and what the arguments use.
    pub(crate) fn args(&mut self, place: Place, context: Context, arguments: TermId, ty: TermId) -> Result<(TermId, Mode, Uses), Refusal> {
        match (self.store.get(arguments), self.store.get(ty)) {
            (Term::Done, Term::Ret(mode, result)) => {
                self.rule(Rule::ArgsDone)?;
                Ok((result, mode, Uses::none()))
            }
            (Term::Done, Term::All(statement)) => {
                self.rule(Rule::ArgsProof)?;
                Ok((statement, Mode::Total, Uses::none()))
            }
            (Term::Arg(count, argument, more), Term::Pi(expected_count, domain, rest)) => {
                if count != expected_count {
                    return Err(Refusal::Rule("an argument has another count than its parameter"));
                }
                self.sort_of(context, domain)?;
                if count == Count::Erased {
                    self.check_erased(context, argument, domain)?;
                    let rest = self.store.inst(rest, argument)?;
                    let result = self.args(place, context, more, rest)?;
                    self.rule(Rule::ArgsErased)?;
                    return Ok(result);
                }
                let running = self.check(place, context, argument, domain)?;
                let argument_uses = running.uses.times(count);
                if running.mode == Mode::Total {
                    let rest = self.store.inst(rest, argument)?;
                    let (result, mode, uses) = self.args(place, context, more, rest)?;
                    self.rule(Rule::ArgsTotal)?;
                    return Ok((result, mode, argument_uses.plus(&uses)));
                }
                let Some(rest) = self.store.lower(rest)? else {
                    return Err(Refusal::Rule("a type mentions this argument, so it has to be total"));
                };
                let (result, _, uses) = self.args(place, context, more, rest)?;
                self.rule(Rule::ArgsProg)?;
                Ok((result, Mode::Prog, argument_uses.plus(&uses)))
            }
            (Term::Done, _) => Err(Refusal::Rule("too few arguments")),
            _ => Err(Refusal::Rule("too many arguments")),
        }
    }

    // Wider types
}
