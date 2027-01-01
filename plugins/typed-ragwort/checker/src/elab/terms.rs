//! Programs: each form of the language becomes a term of the kernel.

use std::collections::HashSet;

use ragwort_typekernel::{Base, Count, Entry, Level, Lit, Mode, Place, Term, TermId};

use super::conditions::Next;
use super::{DataForm, Definitions, Elab, Failure, Name, Overload, Scope, Typed};
use crate::sexpr::{SExpr, SExprKind};
use crate::term::{self, Module, Problem, Span};

/// A part of a program: a form of a definition file, or a term of a module.
#[derive(Clone, Copy, Debug)]
pub(super) enum Code<'a> {
    Form(&'a SExpr),
    Term(&'a Module, term::TermId),
}

impl Code<'_> {
    pub(super) fn span(self) -> Span {
        match self {
            Self::Form(form) => form.span,
            Self::Term(module, term) => module.span(term),
        }
    }
}

/// An argument of a call.
#[derive(Clone, Copy, Debug)]
pub(super) enum Argument<'a> {
    /// It is elaborated again with the expected type if its own one does not fit.
    Ready(Typed, Span, Option<Code<'a>>),
    /// A procedure without written types, which takes them from where it is used. So the other arguments go first.
    Later(Code<'a>),
}

/// What a call starts with to find its type variables.
#[derive(Clone, Copy, Debug)]
enum Start {
    /// The type of the result.
    Result(TermId),
    /// The first type variable.
    Variable(TermId),
    /// All type variables, as for a table with keys and values of several types.
    Every(TermId),
}

/// A branch of an `if` or an arm of a `match`.
pub(super) struct Branch {
    pub(super) scope: Scope,
    pub(super) value: Typed,
    pub(super) span: Span,
}

/// An arm before the type of the whole `match` is known.
struct Arm {
    domains: Vec<(Count, TermId)>,
    branch: Branch,
}

/// The source of an arm.
pub(super) struct ArmSource<'a> {
    /// The variant, or nothing for an arm that takes all others.
    pub(super) name: Option<String>,
    /// The variant by its number, for a pattern that reads no fields.
    pub(super) tested: Option<u32>,
    /// The names of the fields, and their variables in a module.
    pub(super) fields: Vec<(String, Option<term::VarId>)>,
    pub(super) body: Code<'a>,
    pub(super) span: Span,
}

impl Definitions {
    /// Returns the term for `form` with the type `wanted`.
    pub(super) fn check(&mut self, scope: &Scope, code: Code<'_>, wanted: TermId) -> Elab<Typed> {
        let value = self.infer(scope, code, Some(wanted))?;
        self.convert(scope, value, wanted, code.span())
    }

    /// Returns the term for `form` with a type of its own. `hint` is the type that is expected, which may not fit in the end.
    pub(super) fn infer(&mut self, scope: &Scope, code: Code<'_>, hint: Option<TermId>) -> Elab<Typed> {
        if self.nesting == Self::MAX_NESTING {
            return Err(ragwort_typekernel::Refusal::Limit.into());
        }
        self.nesting += 1;
        let result = match code {
            Code::Form(form) => self.form(scope, form, hint),
            Code::Term(module, term) => self.term(scope, module, term, hint),
        };
        self.nesting -= 1;
        self.located(result, code.span())
    }

    fn form(&mut self, scope: &Scope, form: &SExpr, hint: Option<TermId>) -> Elab<Typed> {
        let span = form.span;
        let (kind, literal) = match &form.kind {
            SExprKind::Symbol(name) => return self.symbol(scope, name, hint, span),
            SExprKind::List(..) => return self.list(scope, form, hint),
            SExprKind::Int(value) => ("integer", Lit::int(*value)),
            SExprKind::Float(value) => ("float", Some(Lit::Float(value.to_bits()))),
            SExprKind::Bool(value) => ("boolean", Some(Lit::Bool(*value))),
            SExprKind::String(text) => ("string", Some(Lit::String(self.kernel.store.text_id(text)?))),
            SExprKind::Nil => ("nil", Some(Lit::Nil)),
            SExprKind::None => ("none", Some(Lit::None)),
            _ => return Err(self.unsupported("this constant", span)),
        };
        let (Some(literal), Some(ty)) = (literal, self.literals.get(kind).copied()) else {
            return Err(self.unsupported("this constant", span));
        };
        let term = self.add(Term::Lit(literal))?;
        let own = self.add(Term::Base(literal.base()))?;
        self.convert(scope, Typed { term, ty: own, mode: Mode::Total }, ty, span)
    }

    // Names

    /// Returns what a name stands for, before a generic procedure gets its types.
    pub(super) fn named(&mut self, scope: &Scope, name: &str, span: Span) -> Elab<Typed> {
        if let Some(local) = self.local(scope, name)? {
            return Ok(local);
        }
        let term = match self.names.get(name).cloned() {
            Some(Name::Variable(level)) => return self.variable(scope, level),
            Some(Name::Constant(term)) => term,
            Some(Name::Constructor { data, ctor }) => self.add(Term::Ctor(data, ctor))?,
            Some(Name::Inline(_)) => return Err(self.unsupported("this procedure as a value", span)),
            Some(Name::Overload(_)) => return Err(self.unsupported("an overloaded procedure as a value", span)),
            Some(Name::Refused(text)) => return Err(Problem { message: text, span }.into()),
            None => return Err(self.problem("unbound", &[("name", name.to_string())], span).into()),
        };
        Ok(Typed { term, ty: self.type_of_constant(scope, term)?, mode: Mode::Total })
    }

    fn symbol(&mut self, scope: &Scope, name: &str, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let is_local = scope.locals.iter().any(|local| local.name == name);
        if !is_local && !self.names.contains_key(name) {
            if let Some((value, field)) = name.rsplit_once('.')
                && !value.is_empty()
                && !field.is_empty()
            {
                let value = self.symbol(scope, value, None, span)?;
                return self.field(scope, value, field, span);
            }
            return Err(self.problem("unbound", &[("name", name.to_string())], span).into());
        }
        if !is_local && matches!(self.names.get(name), Some(Name::Constructor { .. })) {
            let function = self.named(scope, name, span)?;
            let ty = self.exposed(scope, function.ty)?;
            if self.has_no_arguments(ty) {
                return self.apply(scope, name, function, &[], hint, span);
            }
        }
        let value = self.named(scope, name, span)?;
        self.instantiated(scope, value, hint)
    }

    /// Returns whether all parameters of a function type are erased, as for a variant without fields.
    fn has_no_arguments(&self, ty: TermId) -> bool {
        let mut rest = ty;
        while let Term::Pi(Count::Erased, _, next) = self.kernel.store.get(rest) {
            rest = next;
        }
        matches!(self.kernel.store.get(rest), Term::Ret(..))
    }

    /// Gives a generic procedure its types where a procedure that is not generic is needed: `f` becomes `(lambda (x ...) (f x ...))`.
    pub(super) fn instantiated(&mut self, scope: &Scope, value: Typed, hint: Option<TermId>) -> Elab<Typed> {
        let ty = self.exposed(scope, value.ty)?;
        let (Term::Pi(Count::Erased, _, _), Some(hint)) = (self.kernel.store.get(ty), hint) else {
            return Ok(value);
        };
        let hint = self.exposed(scope, hint)?;
        if !matches!(self.kernel.store.get(hint), Term::Pi(Count::Many, ..)) {
            return Ok(value);
        }
        let mut arguments = Vec::new();
        let mut rest = ty;
        while let Term::Pi(Count::Erased, domain, next) = self.kernel.store.get(rest) {
            if !self.is_sort(scope, domain)? {
                return Ok(value);
            }
            let hole = self.variable_hole(scope, next)?;
            arguments.push((Count::Erased, hole));
            rest = self.kernel.store.inst(next, hole)?;
        }
        self.unify(scope.context, scope.depth, rest, hint)?;
        let rest = self.resolve(rest, scope.depth)?;
        let mut domains = Vec::new();
        let mut end = rest;
        while let Term::Pi(count, domain, next) = self.kernel.store.get(end) {
            domains.push((count, domain));
            end = next;
        }
        let Term::Ret(mode, _) = self.kernel.store.get(end) else { return Ok(value) };
        let below = domains.len() as u32;
        let mut shifted = Vec::with_capacity(arguments.len() + domains.len());
        for (count, argument) in arguments {
            // A hole stands for a term outside of the new parameters, and is replaced there.
            shifted.push((count, self.shifted_open(argument, scope, below)?));
        }
        let shifted_types = shifted.len();
        for index in (0..below).rev() {
            shifted.push((domains[(below - 1 - index) as usize].0, self.kernel.store.var(index)?));
        }
        // A variable that can change is read now, and not in each call.
        let is_read = value.mode == Mode::Prog;
        let function = if is_read {
            for (index, (_, argument)) in (0..).zip(&mut shifted) {
                // The own parameters stay as they are. A hole is below the new variable where it is replaced.
                if index < shifted_types {
                    *argument = self.kernel.store.shift_from(*argument, below, 1)?;
                }
            }
            for (index, (_, domain)) in (0..).zip(&mut domains) {
                *domain = self.kernel.store.shift_from(*domain, index, 1)?;
            }
            self.kernel.store.var(below)?
        } else {
            self.kernel.store.shift(value.term, below)?
        };
        let list = self.argument_list(&shifted)?;
        let call = self.add(Term::App(mode, function, list))?;
        let mut term = self.add(Term::Body(mode, call))?;
        for (count, domain) in domains.into_iter().rev() {
            term = self.add(Term::Lam(count, domain, term))?;
        }
        if is_read {
            term = self.add(Term::LetRun(Count::Many, false, value.ty, value.term, term))?;
        }
        Ok(Typed { term, ty: rest, mode: value.mode })
    }

    /// Moves a term below more variables. Its solved holes are replaced first, since a hole does not say where it stands.
    pub(super) fn shifted_open(&mut self, term: TermId, scope: &Scope, by: u32) -> Elab<TermId> {
        let term = self.resolve(term, scope.depth)?;
        Ok(self.kernel.store.shift(term, by)?)
    }

    pub(super) fn field(&mut self, scope: &Scope, value: Typed, name: &str, span: Span) -> Elab<Typed> {
        let ty = self.exposed(scope, value.ty)?;
        let found = match self.data_of(ty) {
            Some(data) => match self.data[data as usize].variants.as_slice() {
                [variant] => variant.fields.iter().position(|field| field == name).map(|index| (data, index as u32)),
                _ => None,
            },
            None => None,
        };
        let (Some((data, index)), Term::App(_, _, params)) = (found, self.kernel.store.get(ty)) else {
            return Err(self.problem("no-field", &[("type", self.show(scope, ty)), ("name", name.to_string())], span).into());
        };
        let constructor = self.add(Term::Ctor(data, 0))?;
        let mut rest = self.type_of_constant(scope, constructor)?;
        let mut params = params;
        let mut first = 0;
        while let (Term::Arg(_, param, more), Term::Pi(_, _, next)) = (self.kernel.store.get(params), self.kernel.store.get(rest)) {
            rest = self.kernel.store.inst(next, param)?;
            params = more;
            first += 1;
        }
        // The type of a field can mention the fields before it.
        for earlier in 0..index {
            let Term::Pi(_, _, next) = self.kernel.store.get(rest) else { break };
            let field = self.add(Term::Field(first + earlier, value.term))?;
            rest = self.kernel.store.inst(next, field)?;
        }
        let Term::Pi(_, ty, _) = self.kernel.store.get(rest) else {
            return Err(self.problem("no-field", &[("type", self.show(scope, ty)), ("name", name.to_string())], span).into());
        };
        let mode = if self.data[data as usize].variants[0].mutable[index as usize] {
            Mode::Prog
        } else {
            value.mode
        };
        Ok(Typed { term: self.add(Term::Field(first + index, value.term))?, ty, mode })
    }

    // Forms

    fn list(&mut self, scope: &Scope, form: &SExpr, hint: Option<TermId>) -> Elab<Typed> {
        let span = form.span;
        let Some((head, rest)) = form.items().and_then(<[SExpr]>::split_first) else {
            return Err(form.problem("expected an expression").into());
        };
        if let Some(name) = head.symbol()
            && self.local(scope, name)?.is_none()
        {
            match (name, rest) {
                ("quote", [datum]) if datum.items().is_some_and(<[SExpr]>::is_empty) => return self.null(),
                ("quote", [datum]) if let Some(name) = datum.symbol() => return self.literal(scope, &term::Literal::Symbol(name.to_string()), span),
                ("quote", _) => return Err(self.unsupported("this constant", span)),
                ("lambda", [params, body]) => return self.lambda(scope, params, Code::Form(body), hint, span),
                ("let", [bindings, body]) => return self.bindings(scope, bindings.list("the bindings")?, body, hint),
                ("begin", body) if !body.is_empty() => return self.sequence(scope, body, hint),
                ("if", [test, then, other]) => return self.conditional(scope, Code::Form(test), Next::Code(Code::Form(then)), Next::Code(Code::Form(other)), hint),
                ("match", [value, arms @ ..]) => return self.matching(scope, Code::Form(value), &Self::arm_sources(arms)?, hint, span),
                ("the", [ty, value]) => {
                    let ty = self.ty(scope, ty)?;
                    return self.check(scope, Code::Form(value), ty);
                }
                ("kernel-make-effect", [request, answer]) => return self.make_effect(scope, request, answer),
                ("kernel-perform", [effect, request]) => return self.perform(scope, effect, request),
                ("absurd", [proof]) => return self.absurd(scope, proof, hint, span),
                _ => {}
            }
        }
        let mut arguments = Vec::with_capacity(rest.len());
        for argument in rest {
            arguments.push(if Self::is_bare_lambda(argument) {
                Argument::Later(Code::Form(argument))
            } else {
                Argument::Ready(self.infer(scope, Code::Form(argument), None)?, argument.span, Some(Code::Form(argument)))
            });
        }
        if let Some(name) = head.symbol()
            && self.local(scope, name)?.is_none()
            && let Some(Name::Overload(overload)) = self.names.get(name).cloned()
        {
            return self.overloaded(scope, name, &overload, &arguments, hint, span);
        }
        if let Some(name) = head.symbol()
            && let Some(Name::Inline(inline)) = self.names.get(name).cloned()
        {
            return self.inlined(scope, name, &inline, &arguments, hint, span);
        }
        let name = head.symbol().unwrap_or("this procedure").to_string();
        let function = match head.symbol() {
            Some(symbol) if !symbol.contains('.') => self.named(scope, symbol, head.span)?,
            _ => self.infer(scope, Code::Form(head), None)?,
        };
        self.apply(scope, &name, function, &arguments, hint, span)
    }

    /// Elaborates the expression that an `inline:` procedure stands for, with each argument in a variable.
    pub(super) fn inlined(&mut self, scope: &Scope, name: &str, inline: &super::Inline, arguments: &[Argument<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        if inline.params.len() != arguments.len() {
            let values = [("name", name.to_string()), ("expected", inline.params.len().to_string()), ("count", arguments.len().to_string())];
            return Err(self.problem("arity", &values, span).into());
        }
        let mut inside = scope.clone();
        let mut values = Vec::with_capacity(arguments.len());
        for (index, (param, argument)) in (0..).zip(inline.params.iter().zip(arguments)) {
            let value = match argument {
                Argument::Ready(value, ..) => *value,
                Argument::Later(code) => self.infer(scope, *code, None)?,
            };
            let value = Typed { term: self.shifted_open(value.term, scope, index)?, ty: self.shifted_open(value.ty, scope, index)?, mode: value.mode };
            inside = self.extend(&inside, param, Self::entry(value))?;
            values.push((value, false));
        }
        let hint = self.below(hint, scope, values.len() as u32)?;
        let body = self.infer(&inside, Code::Form(&inline.body), hint);
        // The mistake is in the call, and not in the file.
        let body = match body {
            Err(Failure::Problem(problem)) => return Err(Problem { message: format!("`{name}`: {}", problem.message), span }.into()),
            body => body?,
        };
        self.wrapped(&inside, values, body)
    }

    fn is_bare_lambda(form: &SExpr) -> bool {
        match form.call() {
            Some(("lambda", [params, _])) => params.items().is_some_and(|params| params.iter().any(|param| param.symbol().is_some())),
            _ => false,
        }
    }

    /// Takes the first alternative that fits the arguments and the expected type.
    pub(super) fn overloaded(&mut self, scope: &Scope, name: &str, overload: &Overload, arguments: &[Argument<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        if overload.fold
            && let [first, second, rest @ ..] = arguments
            && !rest.is_empty()
        {
            let mut value = self.overloaded(scope, name, overload, &[*first, *second], None, span)?;
            for (index, argument) in rest.iter().enumerate() {
                let hint = if index + 1 == rest.len() {
                    hint
                } else {
                    None
                };
                value = self.overloaded(scope, name, overload, &[Argument::Ready(value, span, None), *argument], hint, span)?;
            }
            return Ok(value);
        }
        if overload.chain && arguments.len() > 2 {
            return self.chained(scope, name, overload, arguments, span);
        }
        let before = self.holes.clone();
        let mut failure: Option<Failure> = None;
        let mut alternatives = overload.alternatives.as_slice();
        if let Some(any) = overload.any {
            let (typed, untyped) = alternatives.split_at(any);
            alternatives = typed;
            if let Some(Argument::Ready(first, ..)) = arguments.first() {
                let ty = self.exposed(scope, first.ty)?;
                if self.is_any(ty) {
                    alternatives = untyped;
                }
            }
        }
        for wanted in [hint, None] {
            for alternative in alternatives {
                let function = self.named(scope, alternative, span)?;
                match self.apply(scope, name, function, arguments, wanted, span) {
                    Ok(value) => match wanted {
                        Some(wanted) => {
                            if self.try_convert(scope, value, wanted)?.is_some() {
                                return Ok(value);
                            }
                        }
                        None => return Ok(value),
                    },
                    Err(Failure::Refusal(refusal)) => return Err(refusal.into()),
                    Err(problem) => {
                        // An alternative for another number of arguments says less about the mistake.
                        if failure.is_none() || self.arity(scope, alternative)? == Some(arguments.len()) {
                            failure = Some(problem);
                        }
                    }
                }
                self.holes = before.clone();
            }
        }
        if let Some(text) = &overload.otherwise {
            return Err(self.otherwise(scope, text, overload, arguments, span)?.into());
        }
        match failure {
            Some(failure) => Err(failure),
            None => Err(self.unsupported("this call", span)),
        }
    }

    /// `(< a b c)` is true if `(< a b)` and `(< b c)` are. Each argument is evaluated once.
    fn chained(&mut self, scope: &Scope, name: &str, overload: &Overload, arguments: &[Argument<'_>], span: Span) -> Elab<Typed> {
        let mut inside = scope.clone();
        let mut values = Vec::with_capacity(arguments.len());
        for (index, argument) in arguments.iter().enumerate() {
            let Argument::Ready(value, ..) = argument else { return Err(self.unsupported("this comparison", span)) };
            let term = self.shifted_open(value.term, scope, index as u32)?;
            let ty = self.shifted_open(value.ty, scope, index as u32)?;
            let value = Typed { term, ty, mode: value.mode };
            inside = self.extend(&inside, "", Entry::plain(Count::Many, ty))?;
            values.push((value, false));
        }
        let count = arguments.len() as u32;
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let mut result: Option<Typed> = None;
        for index in (0..count - 1).rev() {
            let first = self.variable(&inside, scope.depth + index)?;
            let second = self.variable(&inside, scope.depth + index + 1)?;
            let test = self.overloaded(&inside, name, overload, &[Argument::Ready(first, span, None), Argument::Ready(second, span, None)], None, span)?;
            result = Some(match result {
                None => test,
                Some(rest) => {
                    let nothing = self.kernel.store.nothing()?;
                    let then = self.shifted_open(rest.term, &inside, 1)?;
                    let no = self.kernel.store.bool(false)?;
                    let term = self.add(Term::Ite(test.term, nothing, then, nothing, no))?;
                    // The statements say nothing, which is right only for a program.
                    Typed { term: self.add(Term::The(bool_type, term))?, ty: bool_type, mode: Mode::Prog }
                }
            });
        }
        match result {
            Some(result) => self.wrapped(&inside, values, result),
            None => Err(self.unsupported("this comparison", span)),
        }
    }

    fn arity(&mut self, scope: &Scope, name: &str) -> Elab<Option<usize>> {
        let function = self.named(scope, name, Span::default())?;
        let mut rest = self.exposed(scope, function.ty)?;
        let mut count = 0;
        while let Term::Pi(param, _, next) = self.kernel.store.get(rest) {
            if param != Count::Erased {
                count += 1;
            }
            rest = next;
        }
        match self.kernel.store.get(rest) {
            Term::Ret(..) => Ok(Some(count)),
            _ => Ok(None),
        }
    }

    /// Fills in the `#:else` text of an overload: `{1}` is the type of the first argument, and `{bad}` that of the first one that fits no alternative.
    fn otherwise(&mut self, scope: &Scope, text: &str, overload: &Overload, arguments: &[Argument<'_>], span: Span) -> Elab<Problem> {
        let mut values = Vec::new();
        let mut bad = None;
        let mut place = span;
        for (index, argument) in arguments.iter().enumerate() {
            let Argument::Ready(value, own, _) = argument else { continue };
            let ty = self.resolve(value.ty, scope.depth)?;
            let shown = self.show(scope, ty);
            if bad.is_none() && !self.fits_somewhere(scope, overload, *value, index)? {
                bad = Some(shown.clone());
                place = *own;
            }
            values.push(((index + 1).to_string(), shown));
        }
        let mut message = text.to_string();
        for (key, value) in &values {
            message = message.replace(&format!("{{{key}}}"), value);
        }
        let first = values.first().map(|(_, shown)| shown.clone());
        let message = message.replace("{bad}", &bad.or(first).unwrap_or_else(|| "nothing".to_string()));
        Ok(Problem { message, span: place })
    }

    fn fits_somewhere(&mut self, scope: &Scope, overload: &Overload, value: Typed, index: usize) -> Elab<bool> {
        for alternative in &overload.alternatives {
            let before = self.holes.clone();
            let function = self.named(scope, alternative, Span::default())?;
            let mut rest = self.exposed(scope, function.ty)?;
            let mut left = index;
            while let Term::Pi(count, domain, next) = self.kernel.store.get(rest) {
                let hole = self.hole(scope)?;
                if count != Count::Erased {
                    if left == 0 {
                        if self.try_convert(scope, value, domain)?.is_some() {
                            self.holes = before;
                            return Ok(true);
                        }
                        break;
                    }
                    left -= 1;
                }
                rest = self.kernel.store.inst(next, hole)?;
            }
            self.holes = before;
        }
        Ok(false)
    }

    /// Converts an argument to the type of its parameter.
    fn argument(&mut self, scope: &Scope, value: Typed, code: Option<Code<'_>>, domain: TermId, span: Span) -> Elab<Typed> {
        let value = self.instantiated(scope, value, Some(domain))?;
        if let Some(result) = self.try_convert(scope, value, domain)? {
            return Ok(result);
        }
        let domain = self.resolve(domain, scope.depth)?;
        if let (Some(code), false, true) = (code, self.is_open(domain), self.retries > 0) {
            self.retries -= 1;
            return self.check(scope, code, domain);
        }
        self.convert(scope, value, domain, span)
    }

    /// Calls a procedure. The arguments say what its type variables are. If the result does not fit then, the expected type is used first, and after that the
    /// common types.
    pub(super) fn apply(&mut self, scope: &Scope, name: &str, function: Typed, arguments: &[Argument<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let part = self.part_for(scope, name, function, arguments.len(), span)?;
        let takes_list = self.is_clauses_call(scope, function, part)?;
        let result = self.apply_part(scope, name, part, arguments, hint, span)?;
        if takes_list {
            self.with_rest_list(result)
        } else {
            Ok(result)
        }
    }

    fn apply_part(&mut self, scope: &Scope, name: &str, function: Typed, arguments: &[Argument<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let before = self.holes.clone();
        let first = self.apply_with(scope, name, function, arguments, hint, None, span);
        let fits = match (&first, hint) {
            (Ok(value), Some(hint)) => {
                let after = self.holes.clone();
                let fits = self.try_convert(scope, *value, hint)?.is_some();
                self.holes = after;
                fits
            }
            (result, _) => result.is_ok(),
        };
        let ty = self.exposed(scope, function.ty)?;
        let is_generic = matches!(self.kernel.store.get(ty), Term::Pi(Count::Erased, ..));
        if fits || !is_generic || matches!(first, Err(Failure::Refusal(_))) || self.retries == 0 {
            return first;
        }
        let after = std::mem::replace(&mut self.holes, before.clone());
        let mut starts = Vec::new();
        starts.extend(self.below(hint, scope, 0)?.map(Start::Result));
        if arguments.iter().all(|argument| matches!(argument, Argument::Ready(..))) {
            for index in 0..self.common_shapes.len() {
                for argument in arguments {
                    if let Argument::Ready(value, ..) = argument
                        && let Some(ty) = self.shaped(scope, *value, index)?
                        && !starts.iter().any(|start| matches!(start, Start::Variable(known) if *known == ty))
                    {
                        starts.push(Start::Variable(ty));
                    }
                }
            }
            starts.extend(self.common.iter().map(|ty| Start::Variable(*ty)));
            let any = self.add(Term::Base(Base::Any))?;
            starts.push(Start::Variable(any));
            if let Term::Pi(_, _, rest) = self.kernel.store.get(ty)
                && matches!(self.kernel.store.get(rest), Term::Pi(Count::Erased, ..))
            {
                starts.push(Start::Every(any));
            }
        }
        for start in starts {
            if self.retries == 0 {
                break;
            }
            self.retries -= 1;
            if let Ok(value) = self.apply_with(scope, name, function, arguments, hint, Some(start), span) {
                let now = self.holes.clone();
                let fits = match hint {
                    Some(hint) => self.try_convert(scope, value, hint)?.is_some(),
                    None => true,
                };
                self.holes = now;
                if fits {
                    return Ok(value);
                }
            }
            self.holes.clone_from(&before);
        }
        self.holes = after;
        first
    }

    #[expect(clippy::too_many_arguments, reason = "these are the parts of a call")]
    fn apply_with(&mut self, scope: &Scope, name: &str, function: Typed, arguments: &[Argument<'_>], hint: Option<TermId>, start: Option<Start>, span: Span) -> Elab<Typed> {
        let mut ty = self.exposed(scope, function.ty)?;
        if let Term::Base(Base::Any) = self.kernel.store.get(ty) {
            return self.apply_any(scope, function, arguments, ty);
        }
        let procedure = self.as_procedure_type(ty)?;
        let function = if procedure == ty {
            function
        } else {
            ty = procedure;
            Typed { term: self.add(Term::Up(ty, function.term))?, ty, mode: function.mode }
        };
        if !matches!(self.kernel.store.get(ty), Term::Pi(..) | Term::Ret(..)) {
            return Err(self.problem("not-procedure", &[("name", name.to_string()), ("got", self.show(scope, ty))], span).into());
        }
        let mut list: Vec<(Count, TermId)> = Vec::new();
        let mut later = Vec::new();
        let mut proofs = Vec::new();
        let mut mode = function.mode;
        let mut next = 0;
        let mut variable = None;
        if let Some(Start::Variable(ty) | Start::Every(ty)) = start {
            variable = Some(ty);
        }
        let result_hint = match start {
            Some(Start::Result(hint)) => Some(hint),
            _ => None,
        };
        let mut waiting = result_hint;
        let (ending, result) = loop {
            // All type variables come first, so the result can be compared as soon as they have holes.
            if let (Some(hint), false) = (waiting, matches!(self.kernel.store.get(ty), Term::Pi(Count::Erased, ..))) {
                waiting = None;
                if let Some(result) = self.result_of(ty)? {
                    self.unify(scope.context, scope.depth, result, hint)?;
                }
            }
            match self.kernel.store.get(ty) {
                Term::Pi(Count::Erased, domain, rest) => {
                    let hole = self.variable_hole(scope, rest)?;
                    if !self.is_sort(scope, domain)? {
                        proofs.push((list.len(), domain));
                    } else if let Some(ty) = variable {
                        self.unify(scope.context, scope.depth, hole, ty)?;
                        if !matches!(start, Some(Start::Every(_))) {
                            variable = None;
                        }
                    }
                    list.push((Count::Erased, hole));
                    ty = self.kernel.store.inst(rest, hole)?;
                }
                Term::Pi(count, domain, rest) => {
                    let Some(argument) = arguments.get(next) else {
                        return Err(self.wrong_arity(scope, name, function, arguments.len(), span)?);
                    };
                    next += 1;
                    let term = match argument {
                        Argument::Ready(value, span, code) => {
                            let value = self.argument(scope, *value, *code, domain, *span)?;
                            mode = mode.join(value.mode);
                            value.term
                        }
                        Argument::Later(code) => {
                            later.push((list.len(), *code, domain));
                            self.hole(scope)?
                        }
                    };
                    list.push((count, term));
                    ty = self.kernel.store.inst(rest, term)?;
                }
                Term::Ret(ending, result) => break (ending, result),
                _ => return Err(self.unsupported("a call of this procedure", span)),
            }
        };
        if next != arguments.len() {
            return Err(self.wrong_arity(scope, name, function, arguments.len(), span)?);
        }
        if let Some(hint) = hint {
            self.unify(scope.context, scope.depth, result, hint)?;
        }
        for (position, code, domain) in later {
            let value = self.check(scope, code, domain)?;
            mode = mode.join(value.mode);
            list[position].1 = value.term;
        }
        for (position, statement) in proofs {
            list[position].1 = self.prove(scope, statement, span)?;
        }
        let mode = mode.join(ending);
        let list = self.argument_list(&list)?;
        let result = self.resolve(result, scope.depth)?;
        Ok(Typed { term: self.add(Term::App(mode, function.term, list))?, ty: result, mode })
    }

    /// Returns the result type of a function type, if it does not depend on the arguments.
    pub(super) fn result_of(&mut self, ty: TermId) -> Elab<Option<TermId>> {
        let mut rest = ty;
        loop {
            match self.kernel.store.get(rest) {
                Term::Pi(_, _, next) => match self.kernel.store.lower(next)? {
                    Some(next) => rest = next,
                    None => return Ok(None),
                },
                Term::Ret(_, result) => return Ok(Some(result)),
                _ => return Ok(None),
            }
        }
    }

    /// Calls a procedure that only untyped code knows, which can fail when it runs.
    fn apply_any(&mut self, scope: &Scope, function: Typed, arguments: &[Argument<'_>], any: TermId) -> Elab<Typed> {
        let mut list = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let value = match argument {
                Argument::Ready(value, span, _) => self.convert(scope, *value, any, *span)?,
                Argument::Later(code) => self.check(scope, *code, any)?,
            };
            list.push((Count::Many, value.term));
        }
        let list = self.argument_list(&list)?;
        Ok(Typed { term: self.add(Term::AppAny(function.term, list))?, ty: any, mode: Mode::Prog })
    }

    fn wrong_arity(&mut self, scope: &Scope, name: &str, function: Typed, count: usize, span: Span) -> Elab<Failure> {
        let mut rest = self.exposed(scope, function.ty)?;
        let mut expected = 0;
        while let Term::Pi(param, _, next) = self.kernel.store.get(rest) {
            if param != Count::Erased {
                expected += 1;
            }
            rest = next;
        }
        Ok(self.problem("arity", &[("name", name.to_string()), ("expected", expected.to_string()), ("count", count.to_string())], span).into())
    }

    fn lambda(&mut self, scope: &Scope, params: &SExpr, body: Code<'_>, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let params = params.list("the parameters")?;
        let mut names = Vec::with_capacity(params.len());
        let mut untyped = None;
        for param in params {
            match param.items() {
                Some([name, _]) => names.push(name.name("a parameter")?),
                _ => {
                    let name = param.name("a parameter")?;
                    untyped = Some(name.clone());
                    names.push(name);
                }
            }
        }
        if let Some(hint) = hint
            && untyped.is_some()
        {
            let ty = self.exposed(scope, hint)?;
            if matches!(self.kernel.store.get(ty), Term::Pi(..) | Term::Ret(..)) {
                let term = self.function(scope, &names, body, ty, false)?;
                let ty = self.resolve(ty, scope.depth)?;
                return Ok(Typed { term, ty, mode: Mode::Total });
            }
        }
        if let Some(name) = untyped {
            return Err(self.problem("untyped-parameter", &[("name", name)], span).into());
        }
        let mut inside = scope.clone();
        let mut domains = Vec::with_capacity(params.len());
        for (param, name) in params.iter().zip(&names) {
            let Some([_, ty]) = param.items() else { continue };
            let ty = self.ty(&inside, ty)?;
            domains.push(ty);
            inside = self.extend(&inside, name, Entry::plain(Count::Many, ty))?;
        }
        let value = self.infer(&inside, body, None)?;
        let mut term = self.add(Term::Body(value.mode, value.term))?;
        let mut ty = self.add(Term::Ret(value.mode, value.ty))?;
        for domain in domains.into_iter().rev() {
            term = self.add(Term::Lam(Count::Many, domain, term))?;
            ty = self.add(Term::Pi(Count::Many, domain, ty))?;
        }
        Ok(Typed { term, ty, mode: Mode::Total })
    }

    /// Returns a function of the type `wanted`. `names` has the erased parameters only if `all_named` is set. Otherwise the function is made generic here, if
    /// its type is.
    pub(super) fn function(&mut self, scope: &Scope, names: &[String], body: Code<'_>, wanted: TermId, all_named: bool) -> Elab<TermId> {
        let wanted = self.exposed(scope, wanted)?;
        match self.kernel.store.get(wanted) {
            Term::Pi(count, domain, rest) => {
                let (name, names) = if count == Count::Erased && !all_named {
                    (String::new(), names)
                } else {
                    match names.split_first() {
                        Some((name, names)) => (name.clone(), names),
                        None => return Err(self.lambda_arity(scope, wanted, 0, body.span())),
                    }
                };
                let domain = self.resolve(domain, scope.depth)?;
                if self.is_open(domain) {
                    return Err(self.problem("untyped-parameter", &[("name", name)], body.span()).into());
                }
                let inside = self.extend(scope, &name, Entry::plain(count, domain))?;
                let rest = self.function(&inside, names, body, rest, all_named)?;
                self.add(Term::Lam(count, domain, rest))
            }
            Term::Ret(mode, result) => {
                if !names.is_empty() {
                    return Err(self.lambda_arity(scope, wanted, names.len(), body.span()));
                }
                let value = self.check(scope, body, result)?;
                if !value.mode.fits(mode) {
                    return Err(self.problem("not-total", &[("name", "this procedure".to_string())], body.span()).into());
                }
                self.add(Term::Body(mode, value.term))
            }
            _ => Err(self.unsupported("a procedure here", body.span())),
        }
    }

    /// `left` is the number of parameters that are too many, or 0 if some are missing.
    pub(super) fn lambda_arity(&mut self, scope: &Scope, rest: TermId, left: usize, span: Span) -> Failure {
        let mut missing = 0;
        let mut rest = rest;
        while let Term::Pi(count, _, next) = self.kernel.store.get(rest) {
            if count != Count::Erased {
                missing += 1;
            }
            rest = next;
        }
        let bound = scope.locals.iter().rev().take_while(|local| !local.name.is_empty()).count();
        let values = [("count", (bound + left).to_string()), ("expected", (bound + missing).to_string())];
        self.problem("lambda-arity", &values, span).into()
    }

    fn bindings(&mut self, scope: &Scope, bindings: &[SExpr], body: &SExpr, hint: Option<TermId>) -> Elab<Typed> {
        // The values are outside of the scope of the names, so all names are bound after the last value.
        let mut inside = scope.clone();
        let mut values = Vec::with_capacity(bindings.len());
        for (index, binding) in bindings.iter().enumerate() {
            let [name, value] = binding.list("`(name value)`")? else { return Err(binding.problem("expected `(name value)`").into()) };
            let typed = self.infer(scope, Code::Form(value), None)?;
            let term = self.resolve(typed.term, scope.depth)?;
            let ty = self.resolve(typed.ty, scope.depth)?;
            let below = index as u32;
            let typed = Typed { term: self.kernel.store.shift(term, below)?, ty: self.kernel.store.shift(ty, below)?, mode: typed.mode };
            let known = if typed.mode == Mode::Total {
                Some(typed.term)
            } else {
                None
            };
            inside = self.extend(&inside, &name.name("a variable")?, Entry { value: known, ..Entry::plain(Count::Many, typed.ty) })?;
            values.push((typed, false));
        }
        let hint = self.below(hint, scope, values.len() as u32)?;
        let body = self.infer(&inside, Code::Form(body), hint)?;
        self.wrapped(&inside, values, body)
    }

    /// Returns the expected type below `by` more variables, if it is known already.
    pub(super) fn below(&mut self, hint: Option<TermId>, scope: &Scope, by: u32) -> Elab<Option<TermId>> {
        let Some(hint) = hint else { return Ok(None) };
        let hint = self.resolve(hint, scope.depth)?;
        if self.is_open(hint) {
            return Ok(None);
        }
        Ok(Some(self.kernel.store.shift(hint, by)?))
    }

    /// Puts a `let` for each value around `body`, which is in the scope of all of them.
    /// A variable with the mark is one that a `set!` names.
    pub(super) fn wrapped(&mut self, inside: &Scope, values: Vec<(Typed, bool)>, body: Typed) -> Elab<Typed> {
        let mut body = Typed { term: self.resolve(body.term, inside.depth)?, ty: self.resolve(body.ty, inside.depth)?, mode: body.mode };
        for (value, assigned) in values.into_iter().rev() {
            let is_known = value.mode == Mode::Total && !assigned;
            let ty = match self.kernel.store.lower(body.ty)? {
                Some(ty) => ty,
                // The type mentions the variable, which stands for its value.
                None if is_known => self.kernel.store.inst(body.ty, value.term)?,
                None => return Err(ragwort_typekernel::Refusal::Rule("the type of this body mentions a variable that is out of scope").into()),
            };
            let term = if is_known {
                self.add(Term::Let(Count::Many, value.ty, value.term, body.term))?
            } else {
                self.add(Term::LetRun(Count::Many, assigned, value.ty, value.term, body.term))?
            };
            let own = if assigned {
                Mode::Prog
            } else {
                value.mode
            };
            body = Typed { term, ty, mode: body.mode.join(own) };
        }
        Ok(body)
    }

    fn sequence(&mut self, scope: &Scope, forms: &[SExpr], hint: Option<TermId>) -> Elab<Typed> {
        let codes: Vec<Code<'_>> = forms.iter().map(Code::Form).collect();
        self.in_sequence(scope, &codes, hint)
    }

    pub(super) fn in_sequence(&mut self, scope: &Scope, forms: &[Code<'_>], hint: Option<TermId>) -> Elab<Typed> {
        let Some((last, dropped)) = forms.split_last() else {
            return Err(self.unsupported("an empty `begin`", Span::default()));
        };
        let mut inside = scope.clone();
        let mut values = Vec::with_capacity(dropped.len());
        for form in dropped {
            let value = self.infer(&inside, *form, None)?;
            let term = self.resolve(value.term, inside.depth)?;
            let ty = self.resolve(value.ty, inside.depth)?;
            inside = self.extend(&inside, "", Entry::plain(Count::Many, ty))?;
            values.push((Typed { term, ty, mode: value.mode }, false));
        }
        let hint = self.below(hint, scope, values.len() as u32)?;
        let body = self.infer(&inside, *last, hint)?;
        self.wrapped(&inside, values, body)
    }

    // Branches

    /// Returns the types to try if no branch has one that fits all of them.
    fn common_types(&mut self, scope: &Scope, branches: &[Branch]) -> Elab<Vec<TermId>> {
        let (mut types, mut known) = (Vec::new(), HashSet::new());
        for index in 0..self.common_shapes.len() {
            for branch in branches {
                if let Some(ty) = self.shaped(&branch.scope, branch.value, index)?
                    && let Some(ty) = self.lowered(ty, branch.scope.depth - scope.depth)?
                    && known.insert(ty)
                {
                    types.push(ty);
                }
            }
        }
        types.extend(self.common.iter().copied());
        types.push(self.add(Term::Base(Base::Any))?);
        Ok(types)
    }

    /// Returns a type without the `count` innermost variables, or nothing if it mentions one.
    fn lowered(&mut self, ty: TermId, count: u32) -> Elab<Option<TermId>> {
        let mut ty = ty;
        for _ in 0..count {
            match self.kernel.store.lower(ty)? {
                Some(lowered) => ty = lowered,
                None => return Ok(None),
            }
        }
        Ok(Some(ty))
    }

    /// Returns the common type with type variables at `index` as the one that this value can have, such as `(ReadTable Symbol Int)` for a `(Table Symbol Int)`.
    fn shaped(&mut self, scope: &Scope, value: Typed, index: usize) -> Elab<Option<TermId>> {
        let before = self.holes.clone();
        let (count, mut ty) = self.common_shapes[index];
        for _ in 0..count {
            let hole = self.hole(scope)?;
            ty = self.kernel.store.inst(ty, hole)?;
        }
        let mut found = None;
        if self.try_convert(scope, value, ty)?.is_some() {
            found = Some(self.resolve(ty, scope.depth)?).filter(|ty| !self.is_open(*ty));
        }
        self.holes = before;
        Ok(found)
    }

    /// Gives all branches one type, and returns it. `hint` is the expected type below the variables of a branch, which are `own` many if all have the same number.
    pub(super) fn joined(&mut self, scope: &Scope, branches: &mut [Branch], own: u32, hint: Option<TermId>) -> Elab<TermId> {
        let mut candidates = Vec::new();
        if let Some(hint) = hint {
            let mut lowered = hint;
            for _ in 0..own {
                lowered = self.kernel.store.lower(lowered)?.ok_or(ragwort_typekernel::Refusal::Rule("unbound variable"))?;
            }
            candidates.push(lowered);
        }
        for branch in branches.iter() {
            let ty = self.resolve(branch.value.ty, branch.scope.depth)?;
            candidates.extend(self.lowered(ty, branch.scope.depth - scope.depth)?);
        }
        // A type that was tried once does not fit the second time. Most branches have the same one.
        let mut tried = HashSet::new();
        candidates.retain(|ty| tried.insert(*ty));
        if candidates.is_empty() {
            // Each type mentions a variable of its branch.
            candidates = self.common_types(scope, branches)?;
        }
        let own_types = tried.len();
        let mut next = 0;
        while let Some(candidate) = candidates.get(next).copied() {
            next += 1;
            let before = self.holes.clone();
            let mut converted = Vec::with_capacity(branches.len());
            for branch in branches.iter() {
                let wanted = self.kernel.store.shift(candidate, branch.scope.depth - scope.depth)?;
                match self.try_convert(&branch.scope, branch.value, wanted)? {
                    Some(value) => converted.push(value),
                    None => break,
                }
            }
            if converted.len() == branches.len() {
                for (branch, value) in branches.iter_mut().zip(converted) {
                    branch.value = value;
                }
                return self.resolve(candidate, scope.depth);
            }
            self.holes = before;
            if let Some(hint) = hint
                && !self.is_open(candidate)
            {
                // No other type helps, so the mistake is in a branch.
                for branch in branches.iter() {
                    let wanted = self.kernel.store.shift(hint, branch.scope.depth - scope.depth - own)?;
                    self.convert(&branch.scope, branch.value, wanted, branch.span)?;
                }
            }
            if next == own_types {
                candidates.extend(self.common_types(scope, branches)?);
            }
        }
        // The first two types are the ones to show.
        let found = self.show(&branches[branches.len() - 1].scope, branches[branches.len() - 1].value.ty);
        let expected = match hint {
            Some(hint) => self.show(&branches[0].scope, hint),
            None => self.show(&branches[0].scope, branches[0].value.ty),
        };
        Err(self.problem("mismatch", &[("expected", expected), ("got", found)], branches[branches.len() - 1].span).into())
    }

    /// Reads the arms of a `match` in a definition file.
    fn arm_sources(forms: &[SExpr]) -> Elab<Vec<ArmSource<'_>>> {
        let mut arms = Vec::with_capacity(forms.len());
        for form in forms {
            let [pattern, body] = form.list("an arm `[pattern body]`")? else { return Err(form.problem("expected an arm `[pattern body]`").into()) };
            let (name, vars) = match (pattern.symbol(), pattern.call()) {
                (Some(name), _) => (name, &[][..]),
                (None, Some(call)) => call,
                (None, None) => return Err(pattern.problem("expected a pattern").into()),
            };
            let mut fields = Vec::with_capacity(vars.len());
            for var in vars {
                fields.push((var.name("a variable")?, None));
            }
            let name = if name == "_" {
                None
            } else {
                Some(name.to_string())
            };
            arms.push(ArmSource { name, tested: None, fields, body: Code::Form(body), span: pattern.span });
        }
        Ok(arms)
    }

    pub(super) fn matching(&mut self, scope: &Scope, value: Code<'_>, sources: &[ArmSource<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let typed = self.infer(scope, value, None)?;
        let typed = if sources.iter().any(|source| source.tested.is_some()) {
            self.as_enum(scope, typed)?
        } else {
            typed
        };
        let term = self.resolve(typed.term, scope.depth)?;
        let ty = self.exposed(scope, typed.ty)?;
        if matches!(self.kernel.store.get(ty), Term::Base(Base::Any)) {
            let value = Typed { term, ty, mode: typed.mode };
            let inside = self.extend(scope, "", Self::entry(value))?;
            let hint = self.below(hint, scope, 1)?;
            let body = self.match_any(&inside, scope.depth, sources, hint, span)?;
            return self.wrapped(&inside, vec![(value, false)], body);
        }
        // A `match` on a record would see a value of another type when the program runs.
        let data = self.data_of(ty).filter(|data| !matches!(self.data[*data as usize].form, DataForm::Record | DataForm::Opaque | DataForm::Clauses | DataForm::Values));
        let (Some(data), Term::App(_, _, params)) = (data, self.kernel.store.get(ty)) else {
            return Err(self.problem("not-matched", &[("got", self.show(scope, ty))], value.span()).into());
        };
        if matches!(self.data[data as usize].form, DataForm::Enum | DataForm::Symbols) && matches!(value, Code::Term(..)) {
            return self.match_enum(scope, data, Typed { term, ty, mode: typed.mode }, sources, hint, span);
        }
        self.check_patterns(data, sources)?;
        let count = self.data[data as usize].variants.len();
        let has_cells = self.data[data as usize].variants.iter().any(|variant| variant.mutable.contains(&true));
        let known = if typed.mode == Mode::Total && !has_cells {
            Some(term)
        } else {
            None
        };
        let void = self.add(Term::Base(Base::Void))?;
        let mut branches = Vec::with_capacity(count);
        let mut domains = Vec::with_capacity(count);
        for ctor in 0..count {
            // Only the parameters of the arm are used here, and they do not depend on its result.
            let Some(arm_type) = self.kernel.arm_type(Mode::Total, data, ctor as u32, params, known, void)? else {
                return Err(self.unsupported("this `match`", span));
            };
            let arm = self.arm(scope, &self.data[data as usize].variants[ctor].name.clone(), sources, arm_type, hint, span)?;
            branches.push(arm.branch);
            domains.push(arm.domains);
        }
        let start = if has_cells {
            Mode::Prog
        } else {
            typed.mode
        };
        self.finished_match(scope, data, term, start, branches, domains, hint)
    }

    /// Returns the `match` with these branches, one for each constructor. `start` is the mode of the value, and `domains` has the parameters of the arms.
    #[expect(clippy::too_many_arguments, reason = "these are the parts of a `match`")]
    pub(super) fn finished_match(&mut self, scope: &Scope, data: u32, term: TermId, start: Mode, branches: Vec<Branch>, domains: Vec<Vec<(Count, TermId)>>, hint: Option<TermId>) -> Elab<Typed> {
        let mut branches = branches;
        let hint = self.below(hint, scope, 0)?;
        let result = self.joined(scope, &mut branches, 0, hint)?;
        let mode = branches.iter().fold(start, |mode, branch| mode.join(branch.value.mode));
        let ending = branches.iter().fold(Mode::Total, |mode, branch| mode.join(branch.value.mode));
        let mut cases = self.kernel.store.done();
        for (branch, domains) in branches.into_iter().zip(domains).rev() {
            let mut arm = self.add(Term::Body(ending, branch.value.term))?;
            for (count, domain) in domains.into_iter().rev() {
                arm = self.add(Term::Lam(count, domain, arm))?;
            }
            cases = self.add(Term::Case(arm, cases))?;
        }
        let term = self.add(Term::Match(self.data[data as usize].params as u32, term, cases))?;
        Ok(Typed { term: self.add(Term::The(result, term))?, ty: result, mode })
    }

    /// Tries one struct after the other for a value of the type `Any`, which is the variable `level`.
    fn match_any(&mut self, scope: &Scope, level: u32, sources: &[ArmSource<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let Some((source, others)) = sources.split_first() else {
            return Err(self.problem("missing-arm", &[("name", "_".to_string())], span).into());
        };
        let Some(name) = &source.name else { return self.infer(scope, source.body, hint) };
        let Some(data) = source.tested.or_else(|| self.pattern_data(name)) else {
            return Err(self.unsupported("this pattern for an `Any`", source.span));
        };
        if source.tested.is_none() {
            self.check_patterns(data, std::slice::from_ref(source))?;
        }
        let value = self.variable(scope, level)?;
        let test = self.test_of_data(scope, data, value, source.span)?.term;
        let (yes, no) = (self.kernel.store.gives(test, true)?, self.kernel.store.gives(test, false)?);
        let hint = self.below(hint, scope, 1)?;
        let mut then = self.extend(scope, "", Entry::plain(Count::Erased, yes))?;
        let (tested, proof) = (self.kernel.store.shift(test, 1)?, self.kernel.store.var(0)?);
        let fact = self.fact(&then, tested, true, proof)?;
        then.facts.extend(fact);
        let whole = self.read(&then, level)?;
        let (inside, fields) = if source.tested.is_none() {
            self.pattern_fields(&then, whole, source, data)?
        } else {
            (then.clone(), Vec::new())
        };
        let below = self.below(hint, &then, fields.len() as u32)?;
        let body = self.infer(&inside, source.body, below)?;
        let first = Branch { scope: then, value: self.wrapped(&inside, fields, body)?, span: source.body.span() };
        let other = self.extend(scope, "", Entry::plain(Count::Erased, no))?;
        let rest = self.match_any(&other, level, others, hint, span)?;
        let mut branches = [first, Branch { scope: other, value: rest, span }];
        let result = self.joined(scope, &mut branches, 1, hint)?;
        let mode = branches[0].value.mode.join(branches[1].value.mode);
        let term = self.add(Term::Ite(test, yes, branches[0].value.term, no, branches[1].value.term))?;
        Ok(Typed { term: self.add(Term::The(result, term))?, ty: result, mode })
    }

    pub(super) fn check_patterns(&self, data: u32, sources: &[ArmSource<'_>]) -> Elab<()> {
        let names = &self.data[data as usize];
        for source in sources {
            let Some(name) = &source.name else { continue };
            let Some(variant) = names.variants.iter().find(|variant| variant.name == *name) else {
                return Err(self.problem("unknown-variant", &[("name", name.clone()), ("type", names.name.clone())], source.span).into());
            };
            if variant.fields.len() != source.fields.len() {
                let values = [("name", name.clone()), ("expected", variant.fields.len().to_string()), ("count", source.fields.len().to_string())];
                return Err(self.problem("pattern-arity", &values, source.span).into());
            }
        }
        Ok(())
    }

    fn arm(&mut self, scope: &Scope, wanted: &str, sources: &[ArmSource<'_>], arm_type: TermId, hint: Option<TermId>, span: Span) -> Elab<Arm> {
        let Some(source) = sources.iter().find(|source| source.name.as_deref().is_none_or(|name| name == wanted)) else {
            return Err(self.problem("missing-arm", &[("name", wanted.to_string())], span).into());
        };
        let mut inside = scope.clone();
        let mut domains = Vec::new();
        let mut rest = arm_type;
        let mut names = source.fields.iter();
        while let Term::Pi(count, domain, next) = self.kernel.store.get(rest) {
            domains.push((count, domain));
            // The last parameter is the proof of which variant the value is.
            inside = match names.next() {
                Some((name, var)) => self.extend_as(&inside, name, *var, Entry::plain(count, domain))?,
                None => self.extend(&inside, "", Entry::plain(count, domain))?,
            };
            rest = next;
        }
        let hint = self.below(hint, scope, inside.depth - scope.depth)?;
        let value = self.infer(&inside, source.body, hint)?;
        Ok(Arm { domains, branch: Branch { scope: inside, value, span: source.body.span() } })
    }

    // Proofs

    /// `(absurd h)`: this code never runs, since `h` contradicts which variant a value is.
    fn absurd(&mut self, scope: &Scope, proof: &SExpr, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let name = proof.name("the name of a proof")?;
        let not_absurd = self.problem("not-absurd", &[("name", name.clone())], span);
        let Some(fact) = self.local(scope, &name)? else {
            return Err(self.problem("unbound", &[("name", name)], span).into());
        };
        let Some(hint) = self.below(hint, scope, 0)? else {
            return Err(self.problem("unknown-hole", &[], span).into());
        };
        let mut proof = fact.term;
        let mut statement = fact.ty;
        for index in 0..scope.depth - self.scope.depth {
            let Some(entry) = self.kernel.store.entry(scope.context, index) else { break };
            let ty = self.kernel.store.shift(entry.ty, index + 1)?;
            let (Count::Erased, Term::Eq(value_type, left, right)) = (entry.count, self.kernel.store.get(ty)) else { continue };
            let Term::Var(variable) = self.kernel.store.get(left) else { continue };
            let Some(family) = self.family(statement, variable, value_type)? else { continue };
            let equation = self.kernel.store.var(index)?;
            statement = self.kernel.store.call(family, &[right])?;
            proof = self.add(Term::Down(statement, proof, equation))?;
        }
        let exposed = self.kernel.exposed(scope.context, statement)?;
        let Term::Eq(_, left, right) = self.kernel.store.get(exposed) else { return Err(not_absurd.into()) };
        let left = self.kernel.compute_value(scope.context, left)?;
        let right = self.kernel.compute_value(scope.context, right)?;
        let (Term::Lit(Lit::Bool(left_value)), Term::Lit(Lit::Bool(right_value))) = (self.kernel.store.get(left), self.kernel.store.get(right)) else {
            return Err(not_absurd.into());
        };
        if left_value == right_value {
            return Err(not_absurd.into());
        }
        let falsum = self.falsum(left_value, proof)?;
        Ok(Typed { term: self.add(Term::Absurd(hint, falsum))?, ty: hint, mode: Mode::Total })
    }

    /// Returns a proof of `False` from a proof that `left` is the other `Bool`.
    pub(super) fn falsum(&mut self, left: bool, proof: TermId) -> Elab<TermId> {
        // A family that is true for `left` and false for the other one turns the equation into a proof of `False`.
        let family = self.true_only_for(left)?;
        let (left, right) = (self.kernel.store.bool(left)?, self.kernel.store.bool(!left)?);
        let trivially = self.kernel.store.call(family, &[left])?;
        let refl = self.add(Term::Refl)?;
        let start = self.add(Term::The(trivially, refl))?;
        let target = self.kernel.store.call(family, &[right])?;
        self.add(Term::Down(target, start, proof))
    }

    /// Returns `statement` as a function of the variable, or nothing if it does not mention it.
    fn family(&mut self, statement: TermId, variable: u32, ty: TermId) -> Elab<Option<TermId>> {
        let shifted = self.kernel.store.shift(statement, 1)?;
        let body = self.exchanged(shifted, variable + 1, 0)?;
        if body == shifted {
            return Ok(None);
        }
        let body = self.add(Term::Body(Mode::Total, body))?;
        Ok(Some(self.add(Term::Lam(Count::Many, ty, body))?))
    }

    /// Replaces the variable `from` by the variable 0. `depth` is the number of binders around the term.
    fn exchanged(&mut self, term: TermId, from: u32, depth: u32) -> Elab<TermId> {
        let shape = self.kernel.store.get(term);
        if let Term::Var(index) = shape {
            if index == from + depth {
                return Ok(self.kernel.store.var(depth)?);
            }
            return Ok(term);
        }
        let mut parts = [term; 5];
        for (position, (part, below)) in shape.parts().iter().enumerate() {
            parts[position] = self.exchanged(part, from, depth + below)?;
        }
        self.add(shape.with_parts(parts))
    }

    /// Returns the statement about a `Bool` that is `(= #t #t)` for `value`, and `False` for the other one.
    fn true_only_for(&mut self, value: bool) -> Elab<TermId> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let variable = self.kernel.store.var(0)?;
        let yes = self.kernel.store.bool(true)?;
        let truth = self.add(Term::Eq(bool_type, yes, yes))?;
        let falsum = self.add(Term::False)?;
        let (first, second) = if value {
            (truth, falsum)
        } else {
            (falsum, truth)
        };
        let is_true = self.kernel.store.gives(variable, true)?;
        let is_false = self.kernel.store.gives(variable, false)?;
        let choice = self.add(Term::Ite(variable, is_true, first, is_false, second))?;
        let sort = self.kernel.store.sort(Level::Prop(0))?;
        let choice = self.add(Term::The(sort, choice))?;
        let body = self.add(Term::Body(Mode::Total, choice))?;
        self.add(Term::Lam(Count::Many, bool_type, body))
    }

    /// Lets the kernel check a program without holes, and returns its type. Tests of the definitions use this.
    pub fn check_program(&mut self, source: &str) -> Result<String, Problem> {
        let forms = SExpr::read_all(source)?;
        let [form] = forms.as_slice() else {
            return Err(Problem { message: "expected one expression".to_string(), span: Span::default() });
        };
        self.holes.clear();
        let scope = self.scope.clone();
        match self.checked(&scope, form) {
            Ok(ty) => Ok(self.show(&scope, ty)),
            Err(failure) => Err(self.as_problem(failure, form.span)),
        }
    }

    /// Returns the integer or the `Bool` that types take a program for, or nothing if they know no such value. Tests compare it with the runtime.
    pub fn value_of(&mut self, source: &str) -> Option<String> {
        let forms = SExpr::read_all(source).ok()?;
        self.holes.clear();
        let scope = self.scope.clone();
        let value = self.infer(&scope, Code::Form(forms.first()?), None).ok()?;
        let term = self.finished(value.term, scope.depth, Span::default()).ok()?;
        let mut value = self.kernel.compute_value(scope.context, term).ok()?;
        while let Term::Up(_, inner) | Term::The(_, inner) = self.kernel.store.get(value) {
            value = inner;
        }
        match self.kernel.store.get(value) {
            Term::Lit(Lit::Int(value)) => Some(value.to_string()),
            Term::Lit(Lit::Big(digits)) => Some(self.kernel.store.get_text(digits).to_string()),
            Term::Lit(Lit::Bool(true)) => Some("#t".to_string()),
            Term::Lit(Lit::Bool(false)) => Some("#f".to_string()),
            _ => None,
        }
    }

    fn checked(&mut self, scope: &Scope, form: &SExpr) -> Elab<TermId> {
        let value = self.infer(scope, Code::Form(form), None)?;
        let term = self.finished(value.term, scope.depth, form.span)?;
        let ty = self.finished(value.ty, scope.depth, form.span)?;
        self.kernel.check(Place::Runtime, scope.context, term, ty)?;
        Ok(ty)
    }
}
