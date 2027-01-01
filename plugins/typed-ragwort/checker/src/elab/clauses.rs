//! Procedures that take several numbers of arguments: optional and rest parameters, and `case-lambda`.
//!
//! For the kernel, such a procedure is a value with one procedure for each number of arguments, and a last one that gets the rest arguments as a list. When the program runs
//! there is only the one procedure, so this value and the choice of a part do not exist then, as for a record. [`Dispatch`] says which clause runs.
//!
//! The kernel cannot see that a part still takes the other numbers of arguments when the program runs. Typed code never passes them, but untyped code can. So a procedure can
//! only lose parts if its new type never becomes an `Any`, or if untyped code can use the lost parts too. [`Definitions::hides`] is this rule, which the comparison with the
//! source also checks.

use ragwort_typekernel::{Base, Count, Entry, Mode, Refusal, Term, TermId};

use super::terms::Code;
use super::{DataForm, DataNames, Definitions, Elab, Scope, Typed, VariantNames};
use crate::term::{Dispatch, Lambda, Module, Range, Route, SignatureExpr, Span, TypeExpr, TypeExprKind};

/// The numbers of arguments that a procedure takes: each of `counts`, and any from `rest` on.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Shape {
    pub counts: Vec<usize>,
    pub rest: Option<usize>,
}

impl Shape {
    pub fn of(dispatch: &Dispatch) -> Self {
        Self { counts: dispatch.fixed.iter().map(|route| route.count).collect(), rest: dispatch.rest.map(|route| route.count) }
    }

    /// Returns what an error says about the number of arguments.
    fn expected(&self) -> String {
        let counts: Vec<String> = self.counts.iter().map(usize::to_string).collect();
        match self.rest {
            Some(rest) if self.counts.iter().enumerate().all(|(index, count)| count + self.counts.len() == rest + index) => format!("at least {}", rest - self.counts.len()),
            Some(rest) => format!("{} or at least {rest}", counts.join(", ")),
            None => counts.join(" or "),
        }
    }
}

/// One part of such a procedure.
#[derive(Clone, Copy, Debug)]
struct Part {
    /// How many arguments it takes. The list of the rest arguments does not count.
    count: usize,
    is_rest: bool,
    ty: TermId,
    /// The position among the fields.
    index: u32,
}

/// The parts of the type of a procedure. Each domain is below the ones before it.
struct Signature {
    vars: Vec<TermId>,
    domains: Vec<TermId>,
    result: TermId,
}

impl Definitions {
    // Types

    /// Returns the data type for procedures of this shape. Its parameters are the types of the parts.
    pub(super) fn clauses_data(&mut self, shape: &Shape, is_generic: bool) -> Elab<u32> {
        // The type of a generic procedure is too large to be a parameter of the other data type.
        let key = (shape.clone(), is_generic);
        if let Some(data) = self.shapes.get(&key) {
            return Ok(*data);
        }
        let count = shape.counts.len() + usize::from(shape.rest.is_some());
        let data = self.declare_product(count, true, u32::from(is_generic))?;
        let fields = (0..count).map(|index| format!("{index}")).collect();
        let variant = VariantNames { name: String::new(), native: None, fields, mutable: vec![false; count] };
        self.data.push(DataNames { name: "procedure".to_string(), form: DataForm::Clauses, owner: None, params: count, variants: vec![variant], safe: true });
        self.shapes.insert(key, data);
        Ok(data)
    }

    pub(super) fn shape_of(&self, data: u32) -> Option<&Shape> {
        self.shapes.iter().find(|(_, known)| **known == data).map(|((shape, _), _)| shape)
    }

    /// Returns the type of lists of a type.
    pub(super) fn list_of(&mut self, item: TermId) -> Elab<TermId> {
        let Some(data) = self.constructor_data("Cons") else { return Err(self.unsupported("rest parameters", Span::default())) };
        let function = self.add(Term::Data(data))?;
        let arguments = self.argument_list(&[(Count::Erased, item)])?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    /// Returns the type of the items of a list.
    fn item_of(&self, list: TermId) -> Option<TermId> {
        match self.kernel.store.get(list) {
            Term::App(_, _, arguments) if self.data_of(list) == self.constructor_data("Cons") => match self.kernel.store.get(arguments) {
                Term::Arg(_, item, _) => Some(item),
                _ => None,
            },
            _ => None,
        }
    }

    fn signature_parts(&self, ty: TermId) -> Option<Signature> {
        let (mut vars, mut domains) = (Vec::new(), Vec::new());
        let mut rest = ty;
        loop {
            match self.kernel.store.get(rest) {
                Term::Pi(Count::Erased, domain, next) if domains.is_empty() => {
                    vars.push(domain);
                    rest = next;
                }
                Term::Pi(_, domain, next) => {
                    domains.push(domain);
                    rest = next;
                }
                Term::Ret(_, result) => return Some(Signature { vars, domains, result }),
                _ => return None,
            }
        }
    }

    /// Returns a term for `count` variables less around it if `count` is negative, or more if it is positive.
    fn moved(&mut self, term: TermId, count: isize) -> Elab<TermId> {
        if count >= 0 {
            return Ok(self.kernel.store.shift(term, count as u32)?);
        }
        let mut term = term;
        for _ in 0..-count {
            term = self.kernel.store.lower(term)?.ok_or(Refusal::Rule("a type mentions a parameter that a call can leave out"))?;
        }
        Ok(term)
    }

    /// Returns the type of a part that takes `count` arguments, for a clause with the type `full` and these numbers of arguments.
    fn part_type(&mut self, full: TermId, range: Range, route: Route) -> Elab<TermId> {
        if route.count == range.most && (route.is_rest || !range.has_rest) {
            return Ok(full);
        }
        let Some(mut parts) = self.signature_parts(full) else { return Err(self.unsupported("this type of a procedure", Span::default())) };
        let whole = parts.domains.len() as isize;
        let list = if range.has_rest {
            parts.domains.pop()
        } else {
            None
        };
        parts.domains.truncate(route.count);
        if let Some(item) = list.and_then(|list| self.item_of(list)) {
            for extra in 0..route.count.saturating_sub(range.most) {
                let item = self.moved(item, extra as isize)?;
                parts.domains.push(item);
            }
        }
        let result = self.moved(parts.result, route.count as isize - whole)?;
        let mut ty = self.add(Term::Ret(Mode::Prog, result))?;
        for domain in parts.domains.into_iter().rev() {
            ty = self.add(Term::Pi(Count::Many, domain, ty))?;
        }
        for var in parts.vars.into_iter().rev() {
            ty = self.add(Term::Pi(Count::Erased, var, ty))?;
        }
        Ok(ty)
    }

    /// Returns the type of a procedure whose clauses have the types `fulls`.
    pub(super) fn clauses_type(&mut self, fulls: &[TermId], ranges: &[Range]) -> Elab<TermId> {
        let dispatch = Dispatch::of(ranges);
        let mut types = Vec::new();
        for route in dispatch.routes() {
            types.push((Count::Erased, self.part_type(fulls[route.clause], ranges[route.clause], route)?));
        }
        self.clauses_of(&Shape::of(&dispatch), &types)
    }

    fn clauses_of(&mut self, shape: &Shape, types: &[(Count, TermId)]) -> Elab<TermId> {
        let is_generic = types.iter().any(|(_, ty)| matches!(self.kernel.store.get(*ty), Term::Pi(Count::Erased, ..)));
        let data = self.clauses_data(shape, is_generic)?;
        let function = self.add(Term::Data(data))?;
        let arguments = self.argument_list(types)?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    /// Returns the type that is written with `#:opt`, `#:rest` or `case->`.
    pub(super) fn written_clauses(&mut self, scope: &Scope, signatures: &[SignatureExpr]) -> Elab<TermId> {
        let (mut fulls, mut ranges) = (Vec::with_capacity(signatures.len()), Vec::with_capacity(signatures.len()));
        for signature in signatures {
            let mut plain = SignatureExpr { optional: 0, rest: None, ..signature.clone() };
            if let Some(rest) = &signature.rest {
                plain.params.push((**rest).clone());
            }
            let mut full = self.written_signature(scope, &plain)?;
            if signature.rest.is_some() {
                full = self.with_list(full)?;
            }
            fulls.push(full);
            ranges.push(Range::of_signature(signature));
        }
        if let ([full], [range]) = (fulls.as_slice(), ranges.as_slice())
            && range.is_plain()
        {
            return Ok(*full);
        }
        self.clauses_type(&fulls, &ranges)
    }

    /// Returns the type of a procedure whose last parameter is a list of what it is in `ty`.
    fn with_list(&mut self, ty: TermId) -> Elab<TermId> {
        let Term::Pi(count, domain, rest) = self.kernel.store.get(ty) else { return Ok(ty) };
        if matches!(self.kernel.store.get(rest), Term::Pi(..)) {
            let rest = self.with_list(rest)?;
            return self.add(Term::Pi(count, domain, rest));
        }
        let list = self.list_of(domain)?;
        self.add(Term::Pi(count, list, rest))
    }

    /// Makes a type generic. Each part of a procedure with several gets the type variables for itself.
    pub(super) fn generalized(&mut self, ty: TermId, vars: usize, sort: TermId) -> Elab<TermId> {
        if let Some(parts) = self.parts_of(ty) {
            let mut types = Vec::with_capacity(parts.len());
            for part in parts {
                types.push((Count::Erased, self.generalized(part.ty, vars, sort)?));
            }
            let Some(shape) = self.data_of(ty).and_then(|data| self.shape_of(data)).cloned() else { return Ok(ty) };
            return self.clauses_of(&shape, &types);
        }
        let mut ty = ty;
        for _ in 0..vars {
            ty = self.add(Term::Pi(Count::Erased, sort, ty))?;
        }
        Ok(ty)
    }

    /// Declares the data types for all procedures with several numbers of arguments that a type mentions directly.
    pub(super) fn declare_shapes(&mut self, ty: &TypeExpr) -> Elab<()> {
        let (ty, is_generic) = match &ty.kind {
            TypeExprKind::Forall(vars, inner) => (&**inner, !vars.is_empty()),
            _ => (ty, false),
        };
        let signatures = match &ty.kind {
            TypeExprKind::Fn(signature) => std::slice::from_ref(signature),
            TypeExprKind::CaseFn(signatures) => signatures.as_slice(),
            _ => return Ok(()),
        };
        let ranges: Vec<Range> = signatures.iter().map(Range::of_signature).collect();
        if !matches!(ranges.as_slice(), [range] if range.is_plain()) {
            self.clauses_data(&Shape::of(&Dispatch::of(&ranges)), is_generic)?;
        }
        Ok(())
    }

    pub(super) fn is_clauses(&self, ty: TermId) -> bool {
        self.data_of(ty).is_some_and(|data| self.data[data as usize].form == DataForm::Clauses)
    }

    /// Returns the parts of a procedure with this type, or nothing if it is an ordinary one.
    fn parts_of(&self, ty: TermId) -> Option<Vec<Part>> {
        let data = self.data_of(ty).filter(|data| self.data[*data as usize].form == DataForm::Clauses)?;
        let shape = self.shape_of(data)?;
        let Term::App(_, _, arguments) = self.kernel.store.get(ty) else { return None };
        let mut parts = Vec::new();
        let mut rest = arguments;
        let counts = shape.counts.iter().map(|count| (*count, false)).chain(shape.rest.map(|count| (count, true)));
        for (index, (count, is_rest)) in (0..).zip(counts) {
            let Term::Arg(_, ty, next) = self.kernel.store.get(rest) else { return None };
            parts.push(Part { count, is_rest, ty, index });
            rest = next;
        }
        Some(parts)
    }

    // Lost parts

    /// Returns the parts of a procedure that untyped code can break, by their numbers of arguments and whether they get a list. An ordinary procedure has none.
    pub(super) fn guarded_parts(&self, ty: TermId) -> Vec<(usize, bool)> {
        let parts = self.parts_of(ty).unwrap_or_default();
        parts.iter().filter(|part| !self.takes_anything(part)).map(|part| (part.count, part.is_rest)).collect()
    }

    /// Returns whether untyped code can call a part without breaking a type. The runtime makes the list of the rest arguments itself.
    fn takes_anything(&self, part: &Part) -> bool {
        let Some(mut signature) = self.signature_parts(part.ty) else { return false };
        if part.is_rest {
            let item = signature.domains.pop().and_then(|list| self.item_of(list));
            if !item.is_some_and(|item| self.is_any(item)) {
                return false;
            }
        }
        signature.vars.is_empty() && signature.domains.iter().all(|domain| self.is_any(*domain)) && self.is_safe(signature.result)
    }

    /// Returns whether untyped code could reach a part in `guarded` that the type `kept` does not show.
    pub(super) fn hides(&self, guarded: &[(usize, bool)], kept: TermId) -> bool {
        let (shown, types) = match self.parts_of(kept) {
            Some(parts) => (parts.iter().map(|part| (part.count, part.is_rest)).collect(), parts.iter().map(|part| part.ty).collect()),
            None => {
                let count = self.signature_parts(kept).map_or(0, |signature| signature.domains.len());
                (vec![(count, false)], vec![kept])
            }
        };
        guarded.iter().any(|part| !shown.contains(part)) && types.iter().all(|ty| self.may_become_any(*ty))
    }

    /// Returns whether a procedure type can become an `Any`, also after its type variables get a value. Each parameter has to take an `Any` for that.
    fn may_become_any(&self, ty: TermId) -> bool {
        self.signature_parts(ty).is_none_or(|signature| signature.domains.iter().all(|domain| self.may_take_any(*domain)))
    }

    fn may_take_any(&self, domain: TermId) -> bool {
        match self.kernel.store.get(domain) {
            Term::Base(base) => matches!(base, Base::Any | Base::Other(_)),
            Term::Nullable(inner) => self.may_take_any(inner),
            Term::Pi(..) | Term::Ret(..) | Term::Data(_) => false,
            Term::App(..) => self.data_of(domain).is_none(),
            _ => true,
        }
    }

    // Procedures

    /// Returns the type of a procedure if all of it is written.
    pub(super) fn type_of_clauses(&mut self, scope: &Scope, lambdas: &[Lambda]) -> Elab<Option<TermId>> {
        let (mut fulls, mut ranges) = (Vec::with_capacity(lambdas.len()), Vec::with_capacity(lambdas.len()));
        for lambda in lambdas {
            let Some(full) = self.type_of_lambda(scope, lambda)? else { return Ok(None) };
            fulls.push(full);
            ranges.push(Range::of_lambda(lambda));
        }
        if let ([full], [range]) = (fulls.as_slice(), ranges.as_slice())
            && range.is_plain()
        {
            return Ok(Some(*full));
        }
        Ok(Some(self.clauses_type(&fulls, &ranges)?))
    }

    /// Elaborates a procedure with these clauses. The body of each clause is checked once: a part that takes fewer arguments works out the defaults and calls it.
    pub(super) fn clauses(&mut self, scope: &Scope, module: &Module, lambdas: &[Lambda], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let ranges: Vec<Range> = lambdas.iter().map(Range::of_lambda).collect();
        let dispatch = Dispatch::of(&ranges);
        let mut inside = scope.clone();
        let (mut values, mut fulls) = (Vec::with_capacity(lambdas.len()), Vec::with_capacity(lambdas.len()));
        for (index, (lambda, range)) in lambdas.iter().zip(&ranges).enumerate() {
            self.check_defaults(module, lambda, span)?;
            let wanted = match hint {
                Some(hint) => self.wanted_clause(scope, hint, *range)?,
                None => None,
            };
            // The result can still be unknown, and the clause then tells what it is.
            let wanted = if index == 0 {
                wanted
            } else {
                self.below(wanted, scope, index as u32)?
            };
            let full = self.whole_procedure(&inside, module, lambda, wanted, span)?;
            let full = Typed { term: self.resolve(full.term, inside.depth)?, ty: self.resolve(full.ty, inside.depth)?, mode: full.mode };
            if self.is_open(full.ty) {
                return Err(self.problem("unknown-hole", &[], span).into());
            }
            fulls.push(self.moved(full.ty, -(index as isize))?);
            inside = self.extend(&inside, "", Self::entry(full))?;
            values.push((full, false));
        }
        let ty = self.clauses_type(&fulls, &ranges)?;
        let below = self.kernel.store.shift(ty, lambdas.len() as u32)?;
        let mut parts = Vec::new();
        for (route, part) in dispatch.routes().zip(self.parts_of(below).unwrap_or_default()) {
            let full = self.variable(&inside, scope.depth + route.clause as u32)?;
            let range = ranges[route.clause];
            let value = if route.count == range.most && (route.is_rest || !range.has_rest) {
                full
            } else {
                self.shorter(&inside, module, &lambdas[route.clause], full, route.count)?
            };
            parts.push((Count::Many, self.convert(&inside, value, part.ty, span)?.term));
        }
        let made = self.made_of_parts(below, parts)?;
        self.wrapped(&inside, values, made)
    }

    /// A default is worked out before the body starts. The copy of a parameter that a `set!` changes would not be the one that the default saw.
    fn check_defaults(&self, module: &Module, lambda: &Lambda, span: Span) -> Elab<()> {
        let changes = lambda.params.iter().chain(&lambda.rest).any(|param| module.vars[param.var.0 as usize].assigned);
        let computed = lambda.params.iter().filter_map(|param| param.default).any(|default| !matches!(module.term(default), crate::term::Term::Literal(_)));
        if changes && computed {
            return Err(self.unsupported("a parameter that `set!` changes, next to a default that is no constant", span));
        }
        Ok(())
    }

    /// Returns what the expected type says about a clause. `Any` stays as it is, and lets each parameter be anything.
    fn wanted_clause(&mut self, scope: &Scope, hint: TermId, range: Range) -> Elab<Option<TermId>> {
        let mut wanted = self.exposed(scope, hint)?;
        if let Term::Nullable(inner) = self.kernel.store.get(wanted) {
            wanted = self.exposed(scope, inner)?;
        }
        if self.is_any(wanted) {
            return Ok(Some(wanted));
        }
        if let Some(parts) = self.parts_of(wanted) {
            return Ok(parts.iter().find(|part| part.count == range.most && part.is_rest == range.has_rest).map(|part| part.ty));
        }
        let fits = self.signature_parts(wanted).is_some_and(|parts| parts.domains.len() == range.most && !range.has_rest);
        if fits {
            Ok(Some(wanted))
        } else {
            Ok(None)
        }
    }

    /// Returns the procedure that takes `count` arguments and calls `full` with them, the defaults of the other parameters, and the list of the rest arguments.
    fn shorter(&mut self, scope: &Scope, module: &Module, lambda: &Lambda, full: Typed, count: usize) -> Elab<Typed> {
        let mut inside = scope.clone();
        let (mut domains, mut values, mut levels) = (Vec::new(), Vec::new(), Vec::new());
        let mut ty = full.ty;
        let mut names = lambda.type_vars.iter();
        while let Term::Pi(Count::Erased, domain, rest) = self.kernel.store.get(ty) {
            domains.push((Count::Erased, domain));
            levels.push((Count::Erased, inside.depth));
            inside = self.extend(&inside, names.next().map_or("", String::as_str), Entry::plain(Count::Erased, domain))?;
            ty = rest;
        }
        for (index, param) in lambda.params.iter().enumerate() {
            let Term::Pi(_, domain, rest) = self.kernel.store.get(ty) else { break };
            let name = &module.vars[param.var.0 as usize].name;
            levels.push((Count::Many, inside.depth));
            inside = if let (true, Some(default)) = (index >= count, param.default) {
                let value = self.check(&inside, Code::Term(module, default), domain)?;
                values.push((value, false));
                self.extend_as(&inside, name, Some(param.var), Self::entry(value))?
            } else {
                domains.push((Count::Many, domain));
                self.extend_as(&inside, name, Some(param.var), Entry::plain(Count::Many, domain))?
            };
            ty = rest;
        }
        self.calling(scope, inside, full, ty, (domains, values, levels), count.saturating_sub(lambda.params.len()))
    }

    /// Returns the procedure with the parameters `domains` that calls `full` with the variables at `levels`. If `full` takes a list, there are `extra` more parameters for its
    /// items. `ty` is the type of `full` after the other arguments.
    fn calling(&mut self, scope: &Scope, inside: Scope, full: Typed, ty: TermId, parts: Parts, extra: usize) -> Elab<Typed> {
        let (mut domains, values, levels) = parts;
        let mut inside = inside;
        let mut ty = ty;
        let first = inside.depth;
        let mut list = None;
        if let Term::Pi(_, domain, rest) = self.kernel.store.get(ty) {
            let Some(item) = self.item_of(domain) else { return Err(self.unsupported("this type of a procedure", Span::default())) };
            for index in 0..extra {
                let item = self.kernel.store.shift(item, index as u32)?;
                domains.push((Count::Many, item));
                inside = self.extend(&inside, "", Entry::plain(Count::Many, item))?;
            }
            let item = self.kernel.store.shift(item, extra as u32)?;
            let mut made = self.list_constructor("Nil", item, &[])?;
            for index in (0..extra as u32).rev() {
                let value = self.variable(&inside, first + index)?.term;
                made = self.list_constructor("Cons", item, &[value, made])?;
            }
            let rest = self.kernel.store.shift_from(rest, 1, extra as u32)?;
            ty = self.kernel.store.inst(rest, made)?;
            list = Some(made);
        }
        let Term::Ret(mode, result) = self.kernel.store.get(ty) else { return Err(self.unsupported("this type of a procedure", Span::default())) };
        let mut arguments = Vec::with_capacity(levels.len() + 1);
        for (count, level) in levels {
            arguments.push((count, self.variable(&inside, level)?.term));
        }
        arguments.extend(list.map(|list| (Count::Many, list)));
        let arguments = self.argument_list(&arguments)?;
        let function = self.kernel.store.shift(full.term, inside.depth - scope.depth)?;
        let mode = mode.join(full.mode);
        let call = Typed { term: self.add(Term::App(mode, function, arguments))?, ty: result, mode };
        let body = self.wrapped(&inside, values, call)?;
        let mut ty = self.add(Term::Ret(body.mode, body.ty))?;
        for (count, domain) in domains.iter().rev() {
            ty = self.add(Term::Pi(*count, *domain, ty))?;
        }
        Ok(Typed { term: self.wrapped_in_params(domains, body.mode, body)?, ty, mode: Mode::Total })
    }

    fn list_constructor(&mut self, name: &str, item: TermId, parts: &[TermId]) -> Elab<TermId> {
        let Some(super::Name::Constructor { data, ctor }) = self.names.get(name).cloned() else { return Err(self.unsupported("rest parameters", Span::default())) };
        let mut arguments = vec![(Count::Erased, item)];
        arguments.extend(parts.iter().map(|part| (Count::Many, *part)));
        let arguments = self.argument_list(&arguments)?;
        let constructor = self.add(Term::Ctor(data, ctor))?;
        self.add(Term::App(Mode::Total, constructor, arguments))
    }

    fn made_of_parts(&mut self, ty: TermId, parts: Vec<(Count, TermId)>) -> Elab<Typed> {
        let (Some(data), Term::App(_, _, types)) = (self.data_of(ty), self.kernel.store.get(ty)) else { return Err(self.unsupported("this type of a procedure", Span::default())) };
        let mut arguments = Vec::with_capacity(2 * parts.len());
        let mut rest = types;
        while let Term::Arg(count, part, next) = self.kernel.store.get(rest) {
            arguments.push((count, part));
            rest = next;
        }
        arguments.extend(parts);
        let arguments = self.argument_list(&arguments)?;
        let constructor = self.add(Term::Ctor(data, 0))?;
        Ok(Typed { term: self.add(Term::App(Mode::Total, constructor, arguments))?, ty, mode: Mode::Total })
    }

    // Uses

    /// Returns the part of a procedure for a call with `count` arguments. An ordinary procedure is returned as it is.
    pub(super) fn part_for(&mut self, scope: &Scope, name: &str, function: Typed, count: usize, span: Span) -> Elab<Typed> {
        let ty = self.exposed(scope, function.ty)?;
        let Some(parts) = self.parts_of(ty) else { return Ok(function) };
        if let Some(part) = self.part(scope, function, &parts, count)? {
            return Ok(part);
        }
        let expected = self.data_of(ty).and_then(|data| self.shape_of(data)).map(Shape::expected).unwrap_or_default();
        Err(self.problem("arity", &[("name", name.to_string()), ("expected", expected), ("count", count.to_string())], span).into())
    }

    /// Returns the part that takes `count` arguments, if there is one. Rest arguments become parameters of their own.
    fn part(&mut self, scope: &Scope, value: Typed, parts: &[Part], count: usize) -> Elab<Option<Typed>> {
        if let Some(part) = parts.iter().find(|part| part.count == count && !part.is_rest) {
            return Ok(Some(self.part_of(value, parts.len(), *part)?));
        }
        let Some(rest) = parts.iter().find(|part| part.is_rest && part.count <= count).copied() else { return Ok(None) };
        let full = self.part_of(value, parts.len(), rest)?;
        let mut inside = scope.clone();
        let (mut domains, mut levels) = (Vec::new(), Vec::new());
        let mut ty = full.ty;
        while let Term::Pi(count, domain, next) = self.kernel.store.get(ty) {
            // The last parameter is the list.
            if matches!(self.kernel.store.get(next), Term::Ret(..)) {
                break;
            }
            domains.push((count, domain));
            levels.push((count, inside.depth));
            inside = self.extend(&inside, "", Entry::plain(count, domain))?;
            ty = next;
        }
        Ok(Some(self.calling(scope, inside, full, ty, (domains, Vec::new(), levels), count - rest.count)?))
    }

    /// Returns whether `part` is a procedure that only makes a list of the rest arguments.
    pub(super) fn is_clauses_call(&mut self, scope: &Scope, function: Typed, part: Typed) -> Elab<bool> {
        let ty = self.exposed(scope, function.ty)?;
        Ok(self.is_clauses(ty) && matches!(self.kernel.store.get(part.term), Term::Lam(..) | Term::Body(..)))
    }

    /// Puts the arguments of a call into the procedure from [`Self::part`], which uses each of them once and in the same order. So the called procedure is worked out before
    /// them, as in the source.
    pub(super) fn with_rest_list(&mut self, call: Typed) -> Elab<Typed> {
        let Term::App(_, function, arguments) = self.kernel.store.get(call.term) else { return Ok(call) };
        let (mut body, mut rest) = (function, arguments);
        while let (Term::Lam(_, _, inner), Term::Arg(_, argument, next)) = (self.kernel.store.get(body), self.kernel.store.get(rest)) {
            body = self.kernel.store.inst(inner, argument)?;
            rest = next;
        }
        match self.kernel.store.get(body) {
            Term::Body(_, term) => Ok(Typed { term, ..call }),
            _ => Ok(call),
        }
    }

    fn part_of(&mut self, value: Typed, params: usize, part: Part) -> Elab<Typed> {
        Ok(Typed { term: self.add(Term::Field(params as u32 + part.index, value.term))?, ty: part.ty, mode: value.mode })
    }

    /// Returns the part that gets the rest arguments as a list, if it is the only one.
    pub(super) fn rest_part(&mut self, scope: &Scope, value: Typed) -> Elab<Option<Typed>> {
        let ty = self.exposed(scope, value.ty)?;
        match self.parts_of(ty).as_deref() {
            Some([part]) if part.is_rest => Ok(Some(self.part_of(Typed { ty, ..value }, 1, *part)?)),
            _ => Ok(None),
        }
    }

    /// Returns a procedure with several numbers of arguments as one that takes fewer of them, or nothing if it does not fit.
    pub(super) fn as_clauses(&mut self, scope: &Scope, value: Typed, wanted: TermId) -> Elab<Option<Typed>> {
        let source = self.exposed(scope, value.ty)?;
        let Some(parts) = self.parts_of(source) else { return Ok(None) };
        let wanted = self.exposed(scope, wanted)?;
        let guarded = self.guarded_parts(source);
        if self.is_any(wanted) {
            // The kernel refuses the part with the list, since it cannot know that only the runtime makes the list. Any other part will do.
            let Some(rest) = parts.iter().find(|part| part.is_rest).filter(|_| guarded.is_empty()) else { return Ok(None) };
            let value = Typed { ty: source, ..value };
            return self.any_of_parts(scope, value, rest.count, wanted);
        }
        let targets = self.parts_of(wanted);
        if targets.is_none() && self.signature_parts(wanted).is_none() {
            return Ok(None);
        }
        if self.nesting == Self::MAX_NESTING || self.conversions == 0 {
            return Err(Refusal::Limit.into());
        }
        self.conversions -= 1;
        self.nesting += 1;
        let result = if value.mode == Mode::Total && self.is_path(value.term) {
            self.with_parts(scope, value, &parts, wanted, targets.as_deref())
        } else {
            self.with_parts_of_value(scope, value, wanted)
        };
        self.nesting -= 1;
        // The conversion can say what the type variables are, so the rule comes after it.
        let wanted = self.resolve(wanted, scope.depth)?;
        if self.hides(&guarded, wanted) {
            return Ok(None);
        }
        result
    }

    fn any_of_parts(&mut self, scope: &Scope, value: Typed, count: usize, any: TermId) -> Elab<Option<Typed>> {
        let value = Typed { term: self.resolve(value.term, scope.depth)?, ty: self.resolve(value.ty, scope.depth)?, mode: value.mode };
        let inside = self.extend(scope, "", Self::entry(value))?;
        let variable = self.variable(&inside, scope.depth)?;
        let ty = self.exposed(&inside, variable.ty)?;
        let Some(parts) = self.parts_of(ty) else { return Ok(None) };
        let Some(part) = self.part(&inside, variable, &parts, count)? else { return Ok(None) };
        match self.widen(&inside, part, any)? {
            Some(made) => Ok(Some(self.wrapped(&inside, vec![(value, false)], made)?)),
            None => Ok(None),
        }
    }

    /// Puts the value into a variable first. It is used several times, or later.
    fn with_parts_of_value(&mut self, scope: &Scope, value: Typed, wanted: TermId) -> Elab<Option<Typed>> {
        let value = Typed { term: self.resolve(value.term, scope.depth)?, ty: self.resolve(value.ty, scope.depth)?, mode: value.mode };
        let inside = self.extend(scope, "", Self::entry(value))?;
        let wanted = self.shifted_open(wanted, scope, 1)?;
        let variable = self.variable(&inside, scope.depth)?;
        let ty = self.exposed(&inside, variable.ty)?;
        let Some(parts) = self.parts_of(ty) else { return Ok(None) };
        let targets = self.parts_of(wanted);
        match self.with_parts(&inside, variable, &parts, wanted, targets.as_deref())? {
            Some(made) => Ok(Some(self.wrapped(&inside, vec![(value, false)], made)?)),
            None => Ok(None),
        }
    }

    fn with_parts(&mut self, scope: &Scope, value: Typed, parts: &[Part], wanted: TermId, targets: Option<&[Part]>) -> Elab<Option<Typed>> {
        let Some(targets) = targets else {
            let Some(signature) = self.signature_parts(wanted) else { return Ok(None) };
            let Some(part) = self.part(scope, value, parts, signature.domains.len())? else { return Ok(None) };
            let part = self.instantiated(scope, part, Some(wanted))?;
            return self.try_convert(scope, part, wanted);
        };
        let mut made = Vec::with_capacity(targets.len());
        for target in targets {
            let part = if target.is_rest {
                match parts.iter().find(|part| part.is_rest && part.count == target.count) {
                    Some(part) => Some(self.part_of(value, parts.len(), *part)?),
                    None => None,
                }
            } else {
                self.part(scope, value, parts, target.count)?
            };
            let Some(part) = part else { return Ok(None) };
            let part = self.instantiated(scope, part, Some(target.ty))?;
            match self.try_convert(scope, part, target.ty)? {
                Some(part) if part.mode == Mode::Total => made.push((Count::Many, part.term)),
                _ => return Ok(None),
            }
        }
        let wanted = self.resolve(wanted, scope.depth)?;
        Ok(Some(self.made_of_parts(wanted, made)?))
    }

    // Messages

    /// Says why a procedure does not fit, if it is because of a part that untyped code could reach.
    pub(super) fn clauses_hint(&self, found: TermId, wanted: TermId, span: Span) -> Option<String> {
        let guarded = self.guarded_parts(found);
        if guarded.is_empty() || (!self.is_any(wanted) && (self.signature_parts(wanted).is_none() && self.parts_of(wanted).is_none() || !self.hides(&guarded, wanted))) {
            return None;
        }
        let takes_count = match self.signature_parts(wanted) {
            Some(signature) => self.parts_of(found)?.iter().any(|part| part.count == signature.domains.len() || (part.is_rest && part.count < signature.domains.len())),
            None => true,
        };
        if takes_count {
            Some(self.problem("hidden-arguments", &[], span).message)
        } else {
            None
        }
    }

    /// Returns the type as one signature with `#:opt` and `#:rest`, or as several. The number of type variables comes first.
    pub(super) fn signatures_back(&self, ty: TermId) -> Option<(usize, Vec<Written>)> {
        let parts = self.parts_of(ty)?;
        let mut read = Vec::with_capacity(parts.len());
        for part in &parts {
            let mut signature = self.signature_parts(part.ty)?;
            let rest = if part.is_rest {
                self.item_of(signature.domains.pop()?)
            } else {
                None
            };
            let depth = signature.domains.len() as u32 + u32::from(part.is_rest);
            read.push((signature.vars.len(), Written { params: signature.domains, optional: 0, rest, result: signature.result, depth }));
        }
        let vars = read.first()?.0;
        if read.iter().any(|(own, _)| *own != vars) {
            return None;
        }
        let mut signatures: Vec<Written> = read.into_iter().map(|(_, signature)| signature).collect();
        if let Some(whole) = self.one_signature(&signatures) {
            signatures = vec![whole];
        }
        Some((vars, signatures))
    }

    /// Returns the one signature with optional parameters that has the same parts, if there is one.
    fn one_signature(&self, signatures: &[Written]) -> Option<Written> {
        let (last, shorter) = signatures.split_last()?;
        for (index, signature) in shorter.iter().enumerate() {
            let missing = shorter.len() - index;
            let is_prefix = signature.params.len() + missing == last.params.len() && last.params.starts_with(&signature.params);
            if !is_prefix || !self.is_same_result(signature, last) {
                return None;
            }
        }
        Some(Written { optional: shorter.len(), ..last.clone() })
    }

    /// Compares two results that are below different numbers of parameters.
    fn is_same_result(&self, first: &Written, second: &Written) -> bool {
        self.is_shifted(first.result, second.result, second.depth - first.depth, 0)
    }

    /// Returns whether `second` is `first` with `by` more variables around it. `bound` variables are inside of both.
    fn is_shifted(&self, first: TermId, second: TermId, by: u32, bound: u32) -> bool {
        let (first, second) = (self.kernel.store.get(first), self.kernel.store.get(second));
        if let (Term::Var(index), Term::Var(other)) = (first, second) {
            return if index < bound {
                index == other
            } else {
                index + by == other
            };
        }
        let mut parts = [self.kernel.store.done(); 5];
        for (index, (part, _)) in second.parts().iter().enumerate() {
            parts[index] = part;
        }
        first.with_parts(parts) == second && first.parts().iter().zip(second.parts().iter()).all(|((part, below), (other, _))| self.is_shifted(part, other, by, bound + below))
    }
}

/// A signature as a program writes it. Each part is below the parameters before it, and the result below `depth` of them.
#[derive(Clone, Debug)]
pub(super) struct Written {
    pub params: Vec<TermId>,
    pub optional: usize,
    pub rest: Option<TermId>,
    pub result: TermId,
    pub depth: u32,
}

/// The parameters of a procedure, the values that it computes first, and the variables that it passes on.
type Parts = (Vec<(Count, TermId)>, Vec<(Typed, bool)>, Vec<(Count, u32)>);
