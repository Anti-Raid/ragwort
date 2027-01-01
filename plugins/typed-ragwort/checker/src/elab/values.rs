//! Procedures that return several values.
//!
//! For the kernel, the result of such a procedure is one struct with a field for each value, and `let-values` is a `match` on it. This struct does not exist when the program runs.
//! A place that needs one value raises an error there if it gets several, so the kernel's view can only allow too much, and never gives a value a wrong type. The checker
//! finds most of these mistakes itself: a [`Values`](TypeExprKind::Values) type is only the result of a procedure, and no variable, argument or type variable can have it.

use ragwort_typekernel::{Base, Count, Entry, Mode, Refusal, Term, TermId};

use super::terms::{Argument, Branch, Code};
use super::{DataForm, DataNames, Definitions, Elab, Scope, Typed, VariantNames};
use crate::sexpr::SExpr;
use crate::term::{self, Binding, Module, Procedures, Range, Span, TypeExpr, TypeExprKind, VarId};

/// How many values a place takes from untyped code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct Taken {
    /// Without those in the list.
    pub count: usize,
    /// Whether any further values come as a list.
    pub has_rest: bool,
}

impl Taken {
    /// Returns what a procedure with one clause takes, or nothing if it has optional parameters.
    fn of(range: Range) -> Option<Self> {
        if range.required == range.most {
            Some(Self { count: range.most, has_rest: range.has_rest })
        } else {
            None
        }
    }

    /// Returns the number of variables.
    pub fn vars(self) -> usize {
        self.count + usize::from(self.has_rest)
    }
}

/// Several values that can be taken apart.
struct Opened {
    data: u32,
    term: TermId,
    types: Vec<TermId>,
    mode: Mode,
}

impl Definitions {
    // Types

    /// Returns the data type for `count` values. Its parameters are their types.
    pub(super) fn values_data(&mut self, count: usize) -> Elab<u32> {
        if let Some(data) = self.several.get(&count) {
            return Ok(*data);
        }
        let data = self.declare_product(count, true, 0)?;
        let fields = (0..count).map(|index| format!("{index}")).collect();
        let variant = VariantNames { name: "values".to_string(), native: None, fields, mutable: vec![false; count] };
        self.data.push(DataNames { name: "Values".to_string(), form: DataForm::Values, owner: None, params: count, variants: vec![variant], safe: true });
        self.several.insert(count, data);
        Ok(data)
    }

    /// Returns the type of a result with these values. One value is no special case.
    fn values_type(&mut self, types: &[TermId]) -> Elab<TermId> {
        match types {
            [only] => Ok(*only),
            _ => self.struct_of_values(types),
        }
    }

    fn struct_of_values(&mut self, types: &[TermId]) -> Elab<TermId> {
        let data = self.values_data(types.len())?;
        let function = self.add(Term::Data(data))?;
        let arguments: Vec<(Count, TermId)> = types.iter().map(|ty| (Count::Erased, *ty)).collect();
        let arguments = self.argument_list(&arguments)?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    /// Returns the types of several values, or nothing if `ty` is the type of one.
    pub(super) fn types_of_values(&self, ty: TermId) -> Option<Vec<TermId>> {
        self.data_of(ty).filter(|data| self.data[*data as usize].form == DataForm::Values)?;
        let Term::App(_, _, mut rest) = self.kernel.store.get(ty) else { return None };
        let mut types = Vec::new();
        while let Term::Arg(_, ty, next) = self.kernel.store.get(rest) {
            types.push(ty);
            rest = next;
        }
        Some(types)
    }

    /// Returns the written type of a result, which is the only place for `Values`.
    pub(super) fn written_result(&mut self, scope: &Scope, ty: &TypeExpr) -> Elab<TermId> {
        let TypeExprKind::Values(items) = &ty.kind else { return self.written(scope, ty) };
        let mut types = Vec::with_capacity(items.len());
        for item in items {
            types.push(self.written(scope, item)?);
        }
        self.values_type(&types)
    }

    /// The same for a type in a definition file.
    pub(super) fn result_form(&mut self, scope: &Scope, form: &SExpr) -> Elab<TermId> {
        let Some(("Values", items)) = form.call() else { return self.ty(scope, form) };
        let mut types = Vec::with_capacity(items.len());
        for item in items {
            types.push(self.ty(scope, item)?);
        }
        self.values_type(&types)
    }

    /// Returns an error if `value` is several values.
    pub(super) fn require_one(&mut self, scope: &Scope, value: Typed, span: Span) -> Elab<()> {
        let ty = self.resolve(value.ty, scope.depth)?;
        if self.types_of_values(ty).is_some() {
            return Err(self.problem("several-values", &[("type", self.show(scope, ty))], span).into());
        }
        Ok(())
    }

    // Untyped code

    /// Adds the operations that take several values from untyped code. The program has none of them: the runtime checks the number of values where it takes them.
    pub(super) fn define_receivers(&mut self, module: &Module) -> Elab<()> {
        self.procedures = Procedures::of(module);
        let mut counts = std::collections::BTreeSet::new();
        for term in module.terms() {
            match term {
                term::Term::Receive { vars, .. } => {
                    if vars.len() != 1 {
                        counts.insert(Taken { count: vars.len(), has_rest: false });
                    }
                }
                term::Term::Call(callee, arguments) => {
                    if let (term::Term::Builtin(name), [_, consumer]) = (module.term(*callee), arguments.as_slice())
                        && self.special(name) == Some("receive")
                    {
                        counts.extend(self.taken_by(module, *consumer));
                    }
                }
                _ => {}
            }
        }
        let any = self.add(Term::Base(Base::Any))?;
        for taken in counts {
            let mut types = vec![any; taken.count];
            if taken.has_rest {
                types.push(self.list_of(any)?);
            }
            let result = self.struct_of_values(&types)?;
            let ty = self.kernel.store.function_type(&[(Count::Many, any)], Mode::Prog, result)?;
            let context = self.kernel.assume(self.scope.context, Count::Many, ty)?;
            // No program can write this name.
            let level = self.bind_variable(&format!("{} values {}", taken.count, taken.has_rest), context, Span::default())?;
            self.receivers.insert(taken, level);
        }
        Ok(())
    }

    /// Returns how many values a consumer takes, and that it refuses any other number. The type of a parameter does not say that: it can leave out that the procedure also
    /// takes other numbers of arguments, and the result for those can have another type.
    pub(super) fn taken_by(&self, module: &Module, consumer: term::TermId) -> Option<Taken> {
        match module.term(consumer) {
            term::Term::Builtin(name) => self.open_range(name).and_then(Taken::of),
            _ => self.procedures.range(module, consumer).and_then(Taken::of),
        }
    }

    // Programs

    /// `(values a b)`. With one argument, it is that value.
    pub(super) fn several(&mut self, scope: &Scope, module: &Module, arguments: &[term::TermId], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        if let [only] = arguments {
            let value = self.infer(scope, Code::Term(module, *only), hint)?;
            self.require_one(scope, value, module.span(*only))?;
            return Ok(value);
        }
        let list = self.arguments(scope, module, arguments)?;
        self.made_values(scope, &list, hint, span)
    }

    fn made_values(&mut self, scope: &Scope, arguments: &[Argument<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let data = self.values_data(arguments.len())?;
        let constructor = self.add(Term::Ctor(data, 0))?;
        let function = Typed { term: constructor, ty: self.type_of_constant(scope, constructor)?, mode: Mode::Total };
        self.apply(scope, "values", function, arguments, hint, span)
    }

    /// `(let-values (((a b) value)) body)`.
    pub(super) fn receive(&mut self, scope: &Scope, module: &Module, vars: &[VarId], values: term::TermId, body: term::TermId, hint: Option<TermId>) -> Elab<Typed> {
        if let [var] = vars {
            let layer = self.let_bindings(scope, module, &[Binding { var: *var, ty: None, value: values }])?;
            let hint = self.below(hint, scope, layer.inside.depth - scope.depth)?;
            let body = self.infer(&layer.inside, Code::Term(module, body), hint)?;
            let body = self.with_lemmas(layer.inside.depth, &layer.lemmas, body)?;
            return self.wrapped(&layer.inside, layer.values, body);
        }
        let value = self.infer(scope, Code::Term(module, values), None)?;
        let taken = Taken { count: vars.len(), has_rest: false };
        let opened = self.opened(scope, value, taken, module.span(values))?;
        let names: Vec<(String, Option<VarId>)> = vars.iter().map(|var| (module.vars[var.0 as usize].name.clone(), Some(*var))).collect();
        let (inside, domains) = self.with_values(scope, &opened, &names)?;
        let below = self.below(hint, scope, inside.depth - scope.depth)?;
        let body = Code::Term(module, body);
        let value = self.body(&inside, module, vars, body, below)?;
        let branch = Branch { scope: inside, value, span: body.span() };
        self.finished_match(scope, opened.data, opened.term, opened.mode, vec![branch], vec![domains], hint)
    }

    /// `(call-with-values producer consumer)`. Both are worked out before the first one is called.
    pub(super) fn receive_with(&mut self, scope: &Scope, module: &Module, producer: term::TermId, consumer: term::TermId, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let first = self.infer(scope, Code::Term(module, producer), None)?;
        self.require_one(scope, first, module.span(producer))?;
        let first = Typed { term: self.resolve(first.term, scope.depth)?, ty: self.resolve(first.ty, scope.depth)?, mode: first.mode };
        let inside = self.extend(scope, "", Self::entry(first))?;
        let function = self.variable(&inside, scope.depth)?;
        let made = self.apply(&inside, "the producer", function, &[], None, module.span(producer))?;
        let ty = self.exposed(&inside, made.ty)?;
        let (mut types, mut taken) = (self.types_of_values(ty).unwrap_or_else(|| vec![ty]), None);
        if self.is_any(ty) {
            let Some(found) = self.taken_by(module, consumer) else {
                let second = self.check(&inside, Code::Term(module, consumer), ty)?;
                let second = Typed { term: self.resolve(second.term, inside.depth)?, ..second };
                let both = self.extend(&inside, "", Self::entry(second))?;
                let value = self.all_untyped(&both, span)?;
                return self.wrapped(&both, vec![(first, false), (second, false)], value);
            };
            if found != (Taken { count: 1, has_rest: false }) {
                types = vec![ty; found.count];
                taken = Some(found);
            }
        }
        let range = match (taken, module.term(consumer)) {
            (Some(taken), _) => Some(Range { required: taken.count, most: taken.count, has_rest: taken.has_rest }),
            (None, term::Term::Lambda(lambda)) if lambda.is_bare() && lambda.params.len() <= types.len() => Some(Range::of_lambda(lambda)),
            _ => None,
        };
        let range = range.filter(|range| range.has_rest && range.required == range.most);
        let result = match self.below(hint, scope, 1)? {
            Some(hint) => hint,
            None => self.result_hole(&inside)?,
        };
        let wanted = self.consumer_type(&inside, range, &types, result)?;
        let second = self.check(&inside, Code::Term(module, consumer), wanted)?;
        let second = Typed { term: self.resolve(second.term, inside.depth)?, ty: self.resolve(second.ty, inside.depth)?, mode: second.mode };
        let both = self.extend(&inside, "", Self::entry(second))?;
        let hint = self.below(hint, scope, 2)?;
        let value = self.passed_on(&both, taken, hint, span)?;
        self.wrapped(&both, vec![(first, false), (second, false)], value)
    }

    /// Calls the last variable of `scope` with the values that the one before it returns.
    fn passed_on(&mut self, scope: &Scope, taken: Option<Taken>, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let producer = self.variable(scope, scope.depth - 2)?;
        let made = self.apply(scope, "the producer", producer, &[], None, span)?;
        let ty = self.exposed(scope, made.ty)?;
        let consumer = self.variable(scope, scope.depth - 1)?;
        let taken = match (taken, self.types_of_values(ty)) {
            (Some(taken), _) => taken,
            (None, Some(types)) => Taken { count: types.len(), has_rest: false },
            (None, None) => return self.apply(scope, "the consumer", consumer, &[Argument::Ready(made, span, None)], hint, span),
        };
        let opened = self.opened(scope, made, taken, span)?;
        let (arm, domains) = self.with_values(scope, &opened, &[])?;
        let mut consumer = self.variable(&arm, scope.depth - 1)?;
        if taken.has_rest {
            consumer = self.rest_part(&arm, consumer)?.ok_or(Refusal::Rule("this consumer takes no list"))?;
        }
        let mut arguments = Vec::with_capacity(taken.vars());
        for index in 0..taken.vars() as u32 {
            arguments.push(Argument::Ready(self.variable(&arm, scope.depth + index)?, span, None));
        }
        let below = self.below(hint, scope, arm.depth - scope.depth)?;
        let value = self.apply(&arm, "the consumer", consumer, &arguments, below, span)?;
        self.finished_match(scope, opened.data, opened.term, opened.mode, vec![Branch { scope: arm, value, span }], vec![domains], hint)
    }

    /// Calls `call-with-values` as untyped code does, with the last two variables. Then nobody has to know how many values there are, and the result can be anything.
    fn all_untyped(&mut self, scope: &Scope, span: Span) -> Elab<Typed> {
        let any = self.add(Term::Base(Base::Any))?;
        let name = self.specials.iter().find(|(_, form)| *form == "receive").map(|(name, _)| name.clone()).unwrap_or_default();
        let function = self.named(scope, &name, span)?;
        let mut arguments = Vec::with_capacity(2);
        for level in [scope.depth - 2, scope.depth - 1] {
            let value = self.variable(scope, level)?;
            arguments.push((Count::Many, self.convert(scope, value, any, span)?.term));
        }
        let arguments = self.argument_list(&arguments)?;
        Ok(Typed { term: self.add(Term::AppAny(function.term, arguments))?, ty: any, mode: Mode::Prog })
    }

    /// Returns the type that a procedure needs for values of these types. With a parameter for the rest of them, its type has to say how many come before the list.
    fn consumer_type(&mut self, scope: &Scope, range: Option<Range>, types: &[TermId], result: TermId) -> Elab<TermId> {
        let mut domains = types.to_vec();
        if let Some(range) = range {
            let rest = domains.split_off(range.most);
            let item = match rest.split_first() {
                Some((first, others)) if others.iter().all(|ty| ty == first) => *first,
                _ => self.add(Term::Base(Base::Any))?,
            };
            domains.push(self.list_of(item)?);
        }
        let mut params = Vec::with_capacity(domains.len());
        for (index, ty) in (0..).zip(&domains) {
            params.push((Count::Many, self.kernel.store.shift(*ty, index)?));
        }
        let below = self.shifted_result(result, scope, params.len() as u32)?;
        let full = self.kernel.store.function_type(&params, Mode::Prog, below)?;
        match range {
            Some(range) => self.clauses_type(&[full], &[range]),
            None => Ok(full),
        }
    }

    // As values

    /// Returns whether a library procedure is one that is handled here. Its type as a value follows from the place that needs it.
    pub(super) fn takes_its_type(&self, name: &str) -> bool {
        matches!(self.special(name), Some("values" | "receive"))
    }

    /// Returns `values` or `call-with-values` as a procedure of the type that is expected, or nothing if that is no procedure with a fixed number of parameters.
    pub(super) fn as_procedure(&mut self, scope: &Scope, name: &str, hint: TermId, span: Span) -> Elab<Option<Typed>> {
        let mut rest = self.exposed(scope, hint)?;
        let (mut inside, mut domains) = (scope.clone(), Vec::new());
        while let Term::Pi(Count::Many, domain, next) = self.kernel.store.get(rest) {
            if self.is_open(domain) {
                return Ok(None);
            }
            inside = self.extend(&inside, "", Entry::plain(Count::Many, domain))?;
            domains.push((Count::Many, domain));
            rest = next;
        }
        let Term::Ret(_, wanted) = self.kernel.store.get(rest) else { return Ok(None) };
        let value = match (self.special(name), domains.len()) {
            (Some("values"), 1) => self.variable(&inside, scope.depth)?,
            (Some("values"), count) => {
                let mut arguments = Vec::with_capacity(count);
                for index in 0..count as u32 {
                    arguments.push(Argument::Ready(self.variable(&inside, scope.depth + index)?, span, None));
                }
                self.made_values(&inside, &arguments, None, span)?
            }
            (Some("receive"), 2) => {
                let producer = self.variable(&inside, scope.depth)?;
                let made = self.apply(&inside, "the producer", producer, &[], None, span)?;
                let ty = self.exposed(&inside, made.ty)?;
                if self.is_any(ty) {
                    self.all_untyped(&inside, span)?
                } else {
                    self.passed_on(&inside, None, None, span)?
                }
            }
            _ => return Ok(None),
        };
        let value = if self.is_open(wanted) {
            value
        } else {
            self.convert(&inside, value, wanted, span)?
        };
        let mut ty = self.add(Term::Ret(value.mode, value.ty))?;
        for (count, domain) in domains.iter().rev() {
            ty = self.add(Term::Pi(*count, *domain, ty))?;
        }
        Ok(Some(Typed { term: self.wrapped_in_params(domains, value.mode, value)?, ty, mode: Mode::Total }))
    }

    /// Returns a result that has to be this many values.
    fn opened(&mut self, scope: &Scope, value: Typed, taken: Taken, span: Span) -> Elab<Opened> {
        let count = taken.vars();
        let data = self.values_data(count)?;
        let ty = self.exposed(scope, value.ty)?;
        let any = self.add(Term::Base(Base::Any))?;
        let found = self.types_of_values(ty);
        let made = if found.as_ref().is_some_and(|types| types.len() == count) {
            Some(Typed { ty, ..value })
        } else if found.is_some() {
            None
        } else if let (true, Some(level)) = (self.is_any(ty), self.receivers.get(&taken).copied()) {
            let function = self.variable(scope, level)?;
            let arguments = self.argument_list(&[(Count::Many, value.term)])?;
            let Some(ty) = self.result_of(function.ty)? else { return Err(Refusal::Rule("no such values").into()) };
            Some(Typed { term: self.add(Term::App(Mode::Prog, function.term, arguments))?, ty, mode: Mode::Prog })
        } else {
            // The result of a loop that is not known yet, or of code that never returns.
            let types = self.part_holes(ty, count)?.unwrap_or_else(|| vec![any; count]);
            let wanted = self.values_type(&types)?;
            self.widen(scope, value, wanted)?
        };
        let Some(made) = made else {
            let got = found.map_or(1, |types| types.len());
            return Err(self.problem("value-count", &[("expected", count.to_string()), ("count", got.to_string())], span).into());
        };
        let ty = self.resolve(made.ty, scope.depth)?;
        let types = self.types_of_values(ty).unwrap_or_default();
        Ok(Opened { data, term: self.resolve(made.term, scope.depth)?, types, mode: made.mode })
    }

    /// Returns the scope of an arm for the values, and the types of its parameters there. The values are the first of them, and a proof of what they are is the last.
    fn with_values(&mut self, scope: &Scope, opened: &Opened, vars: &[(String, Option<VarId>)]) -> Elab<(Scope, Vec<(Count, TermId)>)> {
        let params: Vec<(Count, TermId)> = opened.types.iter().map(|ty| (Count::Erased, *ty)).collect();
        let params = self.argument_list(&params)?;
        let known = if opened.mode == Mode::Total {
            Some(opened.term)
        } else {
            None
        };
        let void = self.add(Term::Base(Base::Void))?;
        // Only the parameters of the arm are used here, and they do not depend on its result.
        let Some(mut rest) = self.kernel.arm_type(Mode::Total, opened.data, 0, params, known, void)? else { return Err(Refusal::Rule("no such values").into()) };
        let mut inside = scope.clone();
        let mut domains = Vec::with_capacity(opened.types.len() + 1);
        while let Term::Pi(count, domain, next) = self.kernel.store.get(rest) {
            inside = match vars.get(domains.len()) {
                Some((name, var)) => self.extend_as(&inside, name, *var, Entry::plain(count, domain))?,
                None => self.extend(&inside, "", Entry::plain(count, domain))?,
            };
            domains.push((count, domain));
            rest = next;
        }
        Ok((inside, domains))
    }

    /// Converts each of several values.
    pub(super) fn as_values(&mut self, scope: &Scope, value: Typed, wanted: TermId) -> Elab<Option<Typed>> {
        let wanted = self.resolve(wanted, scope.depth)?;
        let Some(targets) = self.types_of_values(wanted) else { return Ok(None) };
        let ty = self.exposed(scope, value.ty)?;
        let Some(types) = self.types_of_values(ty).filter(|types| types.len() == targets.len()) else { return Ok(None) };
        if self.is_open(wanted) || self.is_open(ty) {
            return Ok(None);
        }
        let data = self.values_data(types.len())?;
        let opened = Opened { data, term: self.resolve(value.term, scope.depth)?, types, mode: value.mode };
        let (inside, domains) = self.with_values(scope, &opened, &[])?;
        let mut arguments = Vec::with_capacity(2 * targets.len());
        let below = inside.depth - scope.depth;
        for target in &targets {
            arguments.push((Count::Erased, self.kernel.store.shift(*target, below)?));
        }
        let mut mode = Mode::Total;
        for (index, target) in (0..).zip(&targets) {
            let target = self.kernel.store.shift(*target, below)?;
            let part = self.variable(&inside, scope.depth + index)?;
            let Some(part) = self.try_convert(&inside, part, target)? else { return Ok(None) };
            mode = mode.join(part.mode);
            arguments.push((Count::Many, self.resolve(part.term, inside.depth)?));
        }
        let arguments = self.argument_list(&arguments)?;
        let constructor = self.add(Term::Ctor(data, 0))?;
        let term = self.add(Term::App(mode, constructor, arguments))?;
        let ty = self.kernel.store.shift(wanted, below)?;
        let branch = Branch { scope: inside, value: Typed { term, ty, mode }, span: Span::default() };
        Ok(Some(self.finished_match(scope, data, opened.term, opened.mode, vec![branch], vec![domains], Some(wanted))?))
    }
}
