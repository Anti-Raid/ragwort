//! Effects: their types, and `handle`.
//!
//! The kernel has types for effects and for the `k` of an arm. What the library does with them is in `definitions/effect.rg`.

use ragwort_typekernel::{Base, Count, Entry, Mode, Prim, Term, TermId};

use super::terms::Code;
use super::{Definitions, Elab, Scope, TypeName, Typed};
use crate::sexpr::SExpr;
use crate::term::{self, HandleArm, Module, Span, VarId};

/// A type of the kernel that takes two others.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum KernelType {
    /// The requests and the answers of an effect.
    Effect,
    /// What a continuation takes and returns.
    Resumption,
}

impl KernelType {
    pub const PARAMS: usize = 2;

    pub fn named(name: &str) -> Option<Self> {
        match name {
            "effect" => Some(Self::Effect),
            "resumption" => Some(Self::Resumption),
            _ => None,
        }
    }
}

/// An effect and its type.
struct KnownEffect {
    term: TermId,
    request: TermId,
    /// The type of the answer, which is below the request.
    answer: TermId,
}

impl Definitions {
    pub(super) fn kernel_type(&mut self, kind: KernelType, first: TermId, second: TermId) -> Elab<TermId> {
        match kind {
            KernelType::Effect => Ok(self.kernel.store.plain_effect(first, second)?),
            KernelType::Resumption => self.add(Term::Resumption(first, second)),
        }
    }

    /// Returns the kind, the name and the parts of a type that [`Self::kernel_type`] makes. The second part is below a variable if the last one is true.
    pub(super) fn kernel_type_parts(&self, ty: TermId) -> Option<(&str, TermId, TermId, bool)> {
        let (kind, first, second, is_below) = match self.kernel.store.get(ty) {
            Term::Effect(request, answers) => {
                let Term::Lam(_, _, body) = self.kernel.store.get(answers) else { return None };
                let Term::Body(_, answer) = self.kernel.store.get(body) else { return None };
                (KernelType::Effect, request, answer, true)
            }
            Term::Resumption(answer, result) => (KernelType::Resumption, answer, result, false),
            _ => return None,
        };
        let (name, _) = self.types.iter().find(|(_, named)| matches!(named, TypeName::Kernel(known) if *known == kind))?;
        Some((name, first, second, is_below))
    }

    /// Returns the type of a continuation as that of a procedure, and any other type as it is.
    pub(super) fn as_procedure_type(&mut self, ty: TermId) -> Elab<TermId> {
        let Term::Resumption(answer, result) = self.kernel.store.get(ty) else { return Ok(ty) };
        let result = self.kernel.store.shift(result, 1)?;
        Ok(self.kernel.store.function_type(&[(Count::Many, answer)], Mode::Prog, result)?)
    }

    fn known_effect(&mut self, scope: &Scope, effect: Typed, span: Span) -> Elab<KnownEffect> {
        let ty = self.exposed(scope, effect.ty)?;
        if let Term::Effect(request, answers) = self.kernel.store.get(ty) {
            let answers = self.exposed(scope, answers)?;
            if let Term::Lam(_, _, body) = self.kernel.store.get(answers)
                && let Term::Body(_, answer) = self.kernel.store.get(body)
            {
                return Ok(KnownEffect { term: effect.term, request, answer });
            }
        }
        Err(self.problem("not-effect", &[("got", self.show(scope, ty))], span).into())
    }

    /// `(kernel-make-effect Request Answer)` in a definition file.
    pub(super) fn make_effect(&mut self, scope: &Scope, request: &SExpr, answer: &SExpr) -> Elab<Typed> {
        let (request, answer) = (self.ty(scope, request)?, self.ty(scope, answer)?);
        let ty = self.kernel.store.plain_effect(request, answer)?;
        let Term::Effect(_, answers) = self.kernel.store.get(ty) else { return Err(ragwort_typekernel::Refusal::Rule("this needs an effect").into()) };
        let function = self.add(Term::Prim(Prim::MakeEffect))?;
        let arguments = self.argument_list(&[(Count::Erased, request), (Count::Erased, answers)])?;
        Ok(Typed { term: self.add(Term::App(Mode::Prog, function, arguments))?, ty, mode: Mode::Prog })
    }

    /// `(kernel-perform effect request)` in a definition file.
    pub(super) fn perform(&mut self, scope: &Scope, effect: &SExpr, request: &SExpr) -> Elab<Typed> {
        let value = self.infer(scope, Code::Form(effect), None)?;
        let known = self.known_effect(scope, value, effect.span)?;
        let request = self.check(scope, Code::Form(request), known.request)?;
        let ty = self.kernel.store.inst(known.answer, request.term)?;
        Ok(Typed { term: self.add(Term::Perform(known.term, request.term))?, ty, mode: Mode::Prog })
    }

    /// Each arm gets the request and a `k`, which returns what the whole `handle` returns. So the type of the result has to be known before the arms: it is the expected one,
    /// or that of the body.
    pub(super) fn handle(&mut self, scope: &Scope, module: &Module, body: Code<'_>, arms: &[HandleArm], hint: Option<TermId>) -> Elab<Typed> {
        let value = self.infer(scope, body, hint)?;
        let (value, result) = match self.below(hint, scope, 0)? {
            Some(result) => (self.convert(scope, value, result, body.span())?, result),
            None => {
                let value = self.as_enum(scope, value)?;
                (value, self.resolve(value.ty, scope.depth)?)
            }
        };
        let mut known = Vec::with_capacity(arms.len());
        for arm in arms {
            let span = module.span(arm.effect);
            let effect = self.infer(scope, Code::Term(module, arm.effect), None)?;
            let effect = self.known_effect(scope, effect, span)?;
            let name = module.vars[arm.resume.0 as usize].name.clone();
            if let Err(second) = Self::resumed(module, arm.body, arm.resume, false) {
                return Err(self.problem("resumed-twice", &[("name", name)], second).into());
            }
            let with_request = self.extend_as(scope, &module.vars[arm.value.0 as usize].name, Some(arm.value), Entry::plain(Count::Many, effect.request))?;
            let below = self.kernel.store.shift(result, 1)?;
            let resume = self.add(Term::Resumption(effect.answer, below))?;
            let inside = self.extend_as(&with_request, &name, Some(arm.resume), Entry::plain(Count::Many, resume))?;
            let below = self.kernel.store.shift(result, 2)?;
            let code = Code::Term(module, arm.body);
            let body = self.body(&inside, module, &[arm.value, arm.resume], code, Some(below))?;
            let body = self.convert(&inside, body, below, code.span())?;
            known.push((effect, resume, body.term));
        }
        let mut list = self.kernel.store.done();
        for (effect, resume, body) in known.into_iter().rev() {
            // The runtime checks that `k` is used once. A count of one would refuse a `k` in a procedure, which can be right.
            list = self.add(Term::Arm(Count::Many, effect.term, effect.request, resume, body, list))?;
        }
        let term = self.add(Term::Handle(value.term, list))?;
        Ok(Typed { term: self.add(Term::The(result, term))?, ty: result, mode: Mode::Prog })
    }

    /// Returns whether `resume` has been called after `id` has run, or the place of a second call. `before` says whether it was called before. If only one of several parts
    /// runs, a call in any of them counts. Calls in a procedure do not count outside of it, since nothing here says when it runs.
    fn resumed(module: &Module, id: term::TermId, resume: VarId, before: bool) -> Result<bool, Span> {
        // A `set!` can give the variable another continuation.
        if module.vars[resume.0 as usize].assigned {
            return Ok(false);
        }
        match module.term(id) {
            term::Term::Call(callee, arguments) => {
                let is_resume = *module.term(*callee) == term::Term::Local(resume);
                let mut called = if is_resume {
                    before
                } else {
                    Self::resumed(module, *callee, resume, before)?
                };
                for argument in arguments {
                    called = Self::resumed(module, *argument, resume, called)?;
                }
                if is_resume && called {
                    return Err(module.span(id));
                }
                Ok(called || is_resume)
            }
            term::Term::If { test, then, other } => {
                let before = Self::resumed(module, *test, resume, before)?;
                Self::resumed_in_one(module, &[*then, *other], resume, before)
            }
            term::Term::Match { value, arms } => {
                let before = Self::resumed(module, *value, resume, before)?;
                let arms: Vec<term::TermId> = arms.iter().map(|arm| arm.body).collect();
                Self::resumed_in_one(module, &arms, resume, before)
            }
            // The body can raise before it gets to a call, so a call in the handler is no second one.
            term::Term::Guard { handler, body, .. } => Self::resumed_in_one(module, &[*body, *handler], resume, before),
            term::Term::Handle { body, arms } => {
                let mut parts = vec![*body];
                let mut called = before;
                for arm in arms {
                    called = Self::resumed(module, arm.effect, resume, called)?;
                    parts.push(arm.body);
                }
                Self::resumed_in_one(module, &parts, resume, called)
            }
            term::Term::Let(bindings, body) | term::Term::Letrec(bindings, body) | term::Term::Loop { bindings, body, .. } => {
                let mut called = before;
                for binding in bindings {
                    called = Self::resumed(module, binding.value, resume, called)?;
                }
                Self::resumed(module, *body, resume, called)
            }
            term::Term::Sequence(terms) => Self::resumed_in_order(module, terms, resume, before),
            term::Term::Quoted(items, tail) => {
                let called = Self::resumed_in_order(module, items, resume, before)?;
                Self::resumed_in_order(module, tail.as_slice(), resume, called)
            }
            term::Term::Receive { values, body, .. } => Self::resumed_in_order(module, &[*values, *body], resume, before),
            term::Term::SetLocal(_, value) | term::Term::SetGlobal(_, value) | term::Term::The(_, value) | term::Term::Assert(_, value) | term::Term::Inst(value, _) => {
                Self::resumed(module, *value, resume, before)
            }
            term::Term::Lambda(lambda) => {
                Self::resumed(module, lambda.body, resume, false)?;
                Ok(before)
            }
            term::Term::CaseLambda(lambdas) => {
                for lambda in lambdas {
                    Self::resumed(module, lambda.body, resume, false)?;
                }
                Ok(before)
            }
            term::Term::Unset | term::Term::Literal(_) | term::Term::Local(_) | term::Term::Global(_) | term::Term::Builtin(_) => Ok(before),
        }
    }

    fn resumed_in_order(module: &Module, terms: &[term::TermId], resume: VarId, before: bool) -> Result<bool, Span> {
        let mut called = before;
        for term in terms {
            called = Self::resumed(module, *term, resume, called)?;
        }
        Ok(called)
    }

    fn resumed_in_one(module: &Module, terms: &[term::TermId], resume: VarId, before: bool) -> Result<bool, Span> {
        let mut called = before;
        for term in terms {
            called |= Self::resumed(module, *term, resume, before)?;
        }
        Ok(called)
    }

    /// Returns whether untyped code can use an effect: what it asks for and what it gives are both an `Any`.
    pub(super) fn is_any_effect(&self, request: TermId, answers: TermId) -> bool {
        let Term::Lam(_, _, body) = self.kernel.store.get(answers) else { return false };
        let Term::Body(_, answer) = self.kernel.store.get(body) else { return false };
        self.is_any(request) && matches!(self.kernel.store.get(answer), Term::Base(Base::Any))
    }
}
