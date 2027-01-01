//! When a value fits a wider type, and which values untyped code may see. See the judgments `sub`, `wide` and `anySafe` in `TypedEquality.lean`.
//!
//! Lean says which types are wider, and this finds out by going through both types at the same time. So the rules for one step after another, such as
//! `subTrans`, stand where a type is evaluated or a part of it is dropped.

use crate::count::Count;
use crate::kernel::Kernel;
use crate::refusal::Refusal;
use crate::rule::Rule;
use crate::store::{Context, Entry};
use crate::term::{Base, Level, Mode, Term, TermId};

impl Kernel {
    // Types whose values fit without a change

    /// Checks that each value of the type `from` is a value of the type `to`. Both types were checked.
    pub(crate) fn sub(&mut self, context: Context, from: TermId, to: TermId) -> Result<(), Refusal> {
        if self.quick(context, from, to)? {
            return self.rule(Rule::SubEqual);
        }
        self.store.enter()?;
        let result = self.sub_evaluated(context, from, to);
        self.store.leave();
        result
    }

    fn sub_evaluated(&mut self, context: Context, from: TermId, to: TermId) -> Result<(), Refusal> {
        let from = self.sub_step(context, from)?;
        let to = self.sub_step(context, to)?;
        match (self.store.get(from), self.store.get(to)) {
            (Term::Base(Base::Never), _) => self.rule(Rule::SubNever),
            (_, Term::Base(Base::Any)) => {
                if let Term::Resumption(..) = self.store.get(from) {
                    let function = self.resumption_function(context, from)?;
                    return self.sub(context, function, to);
                }
                if self.value_level(context, from)? != 0 {
                    return Err(Refusal::Types { found: from, expected: to });
                }
                self.any_safe(context, from)?;
                self.rule(Rule::SubAny)
            }
            (Term::Base(narrow), Term::Base(wide)) if narrow.within(wide) => self.rule(Rule::SubBase),
            (Term::Base(Base::Nil), Term::Nullable(_)) => self.rule(Rule::SubNil),
            (Term::Sort(Level::Type(low)), Term::Sort(Level::Type(high))) if low <= high => self.rule(Rule::SubLevel),
            (Term::Nullable(inner), Term::Nullable(_)) => {
                let inner = self.exposed(context, inner)?;
                if let Term::Nullable(_) = self.store.get(inner) {
                    self.rule(Rule::SubNested)?;
                    self.sub_through(context, inner)?;
                    return self.sub(context, inner, to);
                }
                let Term::Nullable(wanted) = self.store.get(to) else { return Err(Refusal::Types { found: from, expected: to }) };
                self.sub(context, inner, wanted)?;
                self.rule(Rule::SubNullable)
            }
            // A type `Such` can fit in two ways: with its test, or as the type below it.
            (_, Term::Nullable(inner)) if Refusal::optional(self.sub(context, from, inner))?.is_some() => {
                self.rule(Rule::SubSome)?;
                self.sub_through(context, inner)
            }
            (Term::Such(ty, _), _) => {
                if self.types(context, from, to)? {
                    return self.rule(Rule::SubSame);
                }
                self.rule(Rule::SubSuch)?;
                self.sub_through(context, ty)?;
                self.sub(context, ty, to)
            }
            (Term::Resumption(..), Term::Pi(..)) => {
                let function = self.resumption_function(context, from)?;
                self.sub(context, function, to)
            }
            (Term::Pi(..) | Term::Ret(..), Term::Pi(..) | Term::Ret(..)) if self.store.is_function(from) && self.store.is_function(to) => {
                self.sub_tele(context, from, to)?;
                self.rule(Rule::SubFunction)
            }
            _ => {
                self.equal_types(context, from, to)?;
                self.rule(Rule::SubSame)
            }
        }
    }

    /// Evaluates a type until its form is known.
    fn sub_step(&mut self, context: Context, ty: TermId) -> Result<TermId, Refusal> {
        let exposed = self.exposed(context, ty)?;
        if exposed != ty {
            self.rule(Rule::SubEqual)?;
            self.sub_through(context, exposed)?;
        }
        Ok(exposed)
    }

    /// Notes that a type stands between two others. It has to be a type itself.
    fn sub_through(&mut self, context: Context, middle: TermId) -> Result<(), Refusal> {
        self.sort_of(context, middle)?;
        self.rule(Rule::SubTrans)
    }

    /// Returns the function type that a continuation can be used as.
    fn resumption_function(&mut self, context: Context, ty: TermId) -> Result<TermId, Refusal> {
        let Term::Resumption(answer, result) = self.store.get(ty) else {
            return Ok(ty);
        };
        let result = self.store.shift(result, 1)?;
        let function = self.store.function_type(&[(Count::Many, answer)], Mode::Prog, result)?;
        self.rule(Rule::SubResumption)?;
        self.sub_through(context, function)?;
        Ok(function)
    }

    /// Compares two function types. A wider function takes narrower parameters.
    fn sub_tele(&mut self, context: Context, from: TermId, to: TermId) -> Result<(), Refusal> {
        match (self.store.get(from), self.store.get(to)) {
            (Term::Pi(from_count, from_domain, from_rest), Term::Pi(to_count, to_domain, to_rest)) if from_count == to_count => {
                self.sort_of(context, to_domain)?;
                self.sub(context, to_domain, from_domain)?;
                let inside = self.with_new(context, to_count, to_domain)?;
                self.sub_tele(inside, from_rest, to_rest)?;
                self.rule(Rule::SubPi)
            }
            (Term::Ret(from_mode, from), Term::Ret(to_mode, to)) if from_mode.fits(to_mode) => {
                self.sub(context, from, to)?;
                self.rule(Rule::SubRet)
            }
            _ => Err(Refusal::Types { found: from, expected: to }),
        }
    }

    // Types whose values fit after a change of the types inside

    /// Checks that a value of the type `from` can become a value of the type `to` when the types inside of its term change, as from `(List Int)` to
    /// `(List Any)`. The new term is another one, so types cannot use it.
    pub(crate) fn wide(&mut self, context: Context, from: TermId, to: TermId) -> Result<(), Refusal> {
        self.store.enter()?;
        let result = self.wide_parts(context, from, to);
        self.store.leave();
        result
    }

    fn wide_parts(&mut self, context: Context, from: TermId, to: TermId) -> Result<(), Refusal> {
        if Refusal::optional(self.sub(context, from, to))?.is_some() {
            return self.rule(Rule::WideSub);
        }
        let from = self.wide_step(context, from)?;
        let to = self.wide_step(context, to)?;
        match (self.store.get(from), self.store.get(to)) {
            (Term::Nullable(inner), Term::Nullable(wanted)) => {
                let inner = self.exposed(context, inner)?;
                if let Term::Nullable(_) = self.store.get(inner) {
                    self.rule(Rule::SubNested)?;
                    self.rule(Rule::WideSub)?;
                    self.wide_through(context, inner)?;
                    return self.wide(context, inner, to);
                }
                self.wide(context, inner, wanted)?;
                self.rule(Rule::WideNullable)
            }
            (_, Term::Nullable(inner)) if Refusal::optional(self.wide(context, from, inner))?.is_some() => {
                self.rule(Rule::SubSome)?;
                self.rule(Rule::WideSub)?;
                self.wide_through(context, inner)
            }
            (Term::Such(ty, _), _) => {
                self.rule(Rule::SubSuch)?;
                self.rule(Rule::WideSub)?;
                self.wide_through(context, ty)?;
                self.wide(context, ty, to)
            }
            (Term::App(Mode::Total, from_data, from_arguments), Term::App(Mode::Total, to_data, to_arguments)) if from_data == to_data => {
                let Term::Data(data) = self.store.get(from_data) else {
                    return Err(Refusal::Types { found: from, expected: to });
                };
                self.wide_args(context, data, 0, from_arguments, to_arguments)?;
                self.rule(Rule::WideData)
            }
            (Term::Pi(..) | Term::Ret(..), Term::Pi(..) | Term::Ret(..)) => {
                self.wide_tele(context, from, to)?;
                self.rule(Rule::WideFunction)
            }
            _ => Err(Refusal::Types { found: from, expected: to }),
        }
    }

    fn wide_step(&mut self, context: Context, ty: TermId) -> Result<TermId, Refusal> {
        let exposed = self.exposed(context, ty)?;
        if exposed != ty {
            self.rule(Rule::SubEqual)?;
            self.rule(Rule::WideSub)?;
            self.wide_through(context, exposed)?;
        }
        Ok(exposed)
    }

    fn wide_through(&mut self, context: Context, middle: TermId) -> Result<(), Refusal> {
        self.sort_of(context, middle)?;
        self.rule(Rule::WideTrans)
    }

    /// Compares the arguments of a data type from the parameter `parameter` on. Only a covariant one may get wider.
    fn wide_args(&mut self, context: Context, data: u32, parameter: u32, from: TermId, to: TermId) -> Result<(), Refusal> {
        match (self.store.get(from), self.store.get(to)) {
            (Term::Done, Term::Done) => self.rule(Rule::WideArgsDone),
            (Term::Arg(Count::Erased, from_argument, from_rest), Term::Arg(Count::Erased, to_argument, to_rest)) => {
                let rule = if self.quick(context, from_argument, to_argument)? {
                    Rule::WideArgsSame
                } else if self.module.data.get(data as usize).is_some_and(|data| data.is_covariant(parameter)) {
                    self.wide(context, from_argument, to_argument)?;
                    Rule::WideArgsWide
                } else {
                    return Err(Refusal::Types { found: from_argument, expected: to_argument });
                };
                self.wide_args(context, data, parameter + 1, from_rest, to_rest)?;
                self.rule(rule)
            }
            _ => Err(Refusal::Rule("wrong type arguments")),
        }
    }

    /// Compares the types of two programs, in which no type mentions a parameter.
    fn wide_tele(&mut self, context: Context, from: TermId, to: TermId) -> Result<(), Refusal> {
        let refusal = Refusal::Types { found: from, expected: to };
        match (self.store.get(from), self.store.get(to)) {
            (Term::Pi(from_count, from_domain, from_rest), Term::Pi(to_count, to_domain, to_rest)) if from_count == to_count => {
                let (Some(from_rest), Some(to_rest)) = (self.store.lower(from_rest)?, self.store.lower(to_rest)?) else {
                    return Err(refusal);
                };
                self.wide(context, to_domain, from_domain)?;
                self.wide_tele(context, from_rest, to_rest)?;
                self.rule(Rule::WidePi)
            }
            (Term::Ret(Mode::Prog, from), Term::Ret(Mode::Prog, to)) => {
                self.wide(context, from, to)?;
                self.rule(Rule::WideRet)
            }
            _ => Err(refusal),
        }
    }

    // What untyped code may see

    /// Checks that untyped code can use values of the type `ty` without breaking a type.
    pub(crate) fn any_safe(&mut self, context: Context, ty: TermId) -> Result<(), Refusal> {
        self.store.enter()?;
        let result = self.any_safe_parts(context, ty);
        self.store.leave();
        result
    }

    fn any_safe_parts(&mut self, context: Context, ty: TermId) -> Result<(), Refusal> {
        let exposed = self.exposed(context, ty)?;
        if exposed != ty {
            self.rule(Rule::SafeEqual)?;
        }
        let refusal = Refusal::Rule("untyped code could break a value of this type");
        match self.store.get(exposed) {
            Term::Base(_) => self.rule(Rule::SafeBase),
            Term::Nullable(inner) => {
                self.any_safe(context, inner)?;
                self.rule(Rule::SafeNullable)
            }
            Term::Such(inner, _) => {
                self.any_safe(context, inner)?;
                self.rule(Rule::SafeSuch)
            }
            Term::BoxOf(inner) => {
                self.has_to_be_any(context, inner)?;
                self.rule(Rule::SafeBox)
            }
            Term::Effect(..) => {
                let any = self.store.base(Base::Any)?;
                let safe = self.store.plain_effect(any, any)?;
                if !self.quick(context, exposed, safe)? {
                    return Err(refusal);
                }
                self.rule(Rule::SafeEffect)
            }
            // A total function has to stay out: `Any` would hide one that calls itself.
            Term::Ret(Mode::Prog, result) => {
                self.any_safe(context, result)?;
                self.rule(Rule::SafeRet)
            }
            Term::Pi(Count::Many, domain, rest) => {
                self.has_to_be_any(context, domain)?;
                let any = self.store.base(Base::Any)?;
                let inside = self.with_new(context, Count::Many, any)?;
                self.any_safe(inside, rest)?;
                self.rule(Rule::SafePi)
            }
            Term::App(Mode::Total, function, arguments) => {
                let Term::Data(data) = self.store.get(function) else {
                    return Err(refusal);
                };
                if !self.module.data.get(data as usize).is_some_and(|data| data.safe) {
                    return Err(refusal);
                }
                self.safe_args(context, data, arguments)?;
                self.rule(Rule::SafeData)
            }
            Term::Var(index) => match self.store.entry(context, index) {
                Some(Entry { safe: true, value: None, .. }) => self.rule(Rule::SafeVar),
                _ => Err(refusal),
            },
            _ => Err(refusal),
        }
    }

    /// Checks that a type is `Any` itself. Untyped code can write there, so a narrower type would be broken.
    pub(crate) fn has_to_be_any(&mut self, context: Context, ty: TermId) -> Result<(), Refusal> {
        let any = self.store.base(Base::Any)?;
        if self.quick(context, ty, any)? {
            Ok(())
        } else {
            Err(Refusal::Rule("untyped code could break a value of this type"))
        }
    }

    fn safe_args(&mut self, context: Context, data: u32, arguments: TermId) -> Result<(), Refusal> {
        let mut rest = arguments;
        let mut parameter = 0;
        while let Term::Arg(Count::Erased, argument, next) = self.store.get(rest) {
            self.any_safe(context, argument)?;
            if self.module.data.get(data as usize).is_some_and(|data| data.is_exact(parameter)) {
                self.has_to_be_any(context, argument)?;
            }
            self.rule(Rule::SafeArgsArg)?;
            rest = next;
            parameter += 1;
        }
        if rest != self.store.done() {
            return Err(Refusal::Rule("wrong type arguments"));
        }
        self.rule(Rule::SafeArgsDone)
    }
}
