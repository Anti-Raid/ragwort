//! `if`, and what its branches learn from the test.
//!
//! A test made of `and`, `or`, `not` and `if` becomes several `if`s with one simple test each, so each branch sees all the facts that hold there. A branch that is
//! reached from several places becomes a procedure without arguments, so its code exists once.

use ragwort_typekernel::{Base, Count, Entry, Mode, Prim, Term, TermId};

use super::terms::{Branch, Code};
use super::{Definitions, Elab, Fact, Name, Scope, Typed};
use crate::term::{self, Literal, Module, Span};

/// Where a program goes on after a test.
#[derive(Clone, Debug)]
pub(super) enum Next<'a> {
    Code(Code<'a>),
    /// Calls the procedure in the variable with this level.
    Jump(u32),
    Always(bool),
    /// Goes on with another test.
    Test(Code<'a>, Box<Next<'a>>, Box<Next<'a>>),
}

/// The parts of a test that is made of other tests.
enum Parts<'a> {
    If(Code<'a>, Part<'a>, Part<'a>),
    Simple,
}

/// What a test goes on with.
#[derive(Clone, Copy, Debug)]
enum Part<'a> {
    Code(Code<'a>),
    /// `#t` or `#f`, as the answers of `not`.
    Always(bool),
    /// The value of the test itself, as in `(or test other)` and `(and test then)`.
    Same,
}

/// The arguments of a call, with their counts.
type Arguments = Vec<(Count, TermId)>;

impl Definitions {
    pub(super) fn conditional(&mut self, scope: &Scope, test: Code<'_>, then: Next<'_>, other: Next<'_>, hint: Option<TermId>) -> Elab<Typed> {
        let places = self.places(test);
        for (next, count) in [(&then, places.0), (&other, places.1)] {
            if let (Next::Code(code), 0) = (next, count) {
                // Its mistakes are reported even though it never runs.
                self.infer(scope, *code, hint)?;
            }
        }
        self.test(scope, test, then, other, hint)
    }

    /// Returns the parts of a test. A call of a procedure such as `not` has those of its definition. `(or a b)` arrives as `(let ((t a)) (if t t b))`, whose `t` is not needed here.
    fn parts<'a>(&self, test: Code<'a>) -> Parts<'a> {
        let Code::Term(module, id) = test else { return Parts::Simple };
        match module.term(id) {
            term::Term::If { test, then, other } => Parts::If(Code::Term(module, *test), Part::Code(Code::Term(module, *then)), Part::Code(Code::Term(module, *other))),
            term::Term::Let(bindings, body) => match Self::kept_test(module, bindings, *body) {
                Some((value, then, other)) => Parts::If(value, then, other),
                None => Parts::Simple,
            },
            term::Term::Call(callee, args) => match (module.term(*callee), args.as_slice()) {
                (term::Term::Builtin(name), [arg]) => match self.answers.get(name) {
                    Some((then, other)) => Parts::If(Code::Term(module, *arg), Part::Always(*then), Part::Always(*other)),
                    None => Parts::Simple,
                },
                _ => Parts::Simple,
            },
            _ => Parts::Simple,
        }
    }

    /// Returns the parts of `(let ((t test)) (if t then t))`, which is `(and test then)`, and of `(let ((t test)) (if t t other))`, which is `(or test other)`.
    fn kept_test<'a>(module: &'a Module, bindings: &[term::Binding], body: term::TermId) -> Option<(Code<'a>, Part<'a>, Part<'a>)> {
        let [binding] = bindings else { return None };
        // Nothing else can read a hidden variable.
        if binding.ty.is_some() || !module.vars[binding.var.0 as usize].hidden {
            return None;
        }
        let term::Term::If { test, then, other } = module.term(body) else { return None };
        if *module.term(*test) != term::Term::Local(binding.var) {
            return None;
        }
        let [then, other] = [*then, *other].map(|part| {
            if *module.term(part) == term::Term::Local(binding.var) {
                Part::Same
            } else {
                Part::Code(Code::Term(module, part))
            }
        });
        Some((Code::Term(module, binding.value), then, other))
    }

    /// Returns whether a part is always true or always false, if that is known. `came` is what the test before it gave.
    fn constant(part: Part<'_>, came: bool) -> Option<bool> {
        match part {
            Part::Always(value) => Some(value),
            Part::Same => Some(came),
            Part::Code(Code::Form(_)) => None,
            Part::Code(Code::Term(module, id)) => match module.term(id) {
                term::Term::Literal(literal) => Some(!literal.is_false()),
                _ => None,
            },
        }
    }

    /// Returns from how many places a test goes to its first branch, and to its second.
    fn places(&self, test: Code<'_>) -> (u32, u32) {
        match self.parts(test) {
            Parts::If(first, then, other) => {
                let (yes, no) = self.places(first);
                let (then, other) = (self.places_after(then, true, yes), self.places_after(other, false, no));
                (then.0.saturating_add(other.0), then.1.saturating_add(other.1))
            }
            Parts::Simple => (1, 1),
        }
    }

    /// Does the same for a test that is itself reached from `count` places.
    fn places_after(&self, part: Part<'_>, came: bool, count: u32) -> (u32, u32) {
        match (Self::constant(part, came), part) {
            (Some(true), _) => (count, 0),
            (Some(false), _) => (0, count),
            (None, Part::Code(test)) if count > 0 => self.places(test),
            _ => (0, 0),
        }
    }

    /// Returns whether a test that turns out as `outcome` has the value `#t` or `#f`, and no other true or false value.
    fn is_exact(&self, scope: &Scope, test: Code<'_>, outcome: bool) -> bool {
        let Parts::If(first, then, other) = self.parts(test) else { return self.gives_bool(scope, test) };
        for (part, came) in [(then, true), (other, false)] {
            let is_exact = match (Self::constant(part, came), part) {
                (Some(value), _) if value != outcome => true,
                (_, Part::Always(_)) => true,
                (_, Part::Same) => self.is_exact(scope, first, outcome),
                (Some(_), Part::Code(code)) => self.gives_bool(scope, code),
                (None, Part::Code(next)) => self.is_exact(scope, next, outcome),
            };
            if !is_exact {
                return false;
            }
        }
        true
    }

    /// Returns whether the `let` can be what `and` and `or` stand for, which [`Definitions::exact_test`] elaborates.
    pub(super) fn is_kept_test(module: &Module, bindings: &[term::Binding], body: term::TermId) -> bool {
        Self::kept_test(module, bindings, body).is_some()
    }

    /// Elaborates `(and test then)` and `(or test other)` as `(if test then #f)` and `(if test #t other)`, if the test gives a `Bool` there. Each part of the test then
    /// says something about the variables in it. Returns nothing for any other `let`.
    pub(super) fn exact_test(&mut self, scope: &Scope, module: &Module, bindings: &[term::Binding], body: term::TermId, hint: Option<TermId>) -> Elab<Option<Typed>> {
        let Some((test, then, other)) = Self::kept_test(module, bindings, body) else { return Ok(None) };
        let mut next = Vec::with_capacity(2);
        for (part, outcome) in [(then, true), (other, false)] {
            next.push(match part {
                Part::Code(code) => Next::Code(code),
                _ if self.is_exact(scope, test, outcome) => Next::Always(outcome),
                _ => return Ok(None),
            });
        }
        let (Some(other), Some(then)) = (next.pop(), next.pop()) else { return Ok(None) };
        Ok(Some(self.conditional(scope, test, then, other, hint)?))
    }

    /// Returns whether the value is a `Bool`, as far as that can be seen without elaborating it. Every test that says something about a variable can be seen.
    fn gives_bool(&self, scope: &Scope, code: Code<'_>) -> bool {
        let Code::Term(module, id) = code else { return false };
        match module.term(id) {
            term::Term::Literal(literal) => matches!(literal, Literal::Bool(_)),
            term::Term::Local(var) => match scope.locals.iter().rev().find(|local| local.var == Some(*var)) {
                Some(local) => self.kernel.store.entry(scope.context, scope.depth - 1 - local.level).is_some_and(|entry| self.is_bool(entry.ty)),
                None => false,
            },
            term::Term::Call(callee, _) => match module.term(*callee) {
                term::Term::Builtin(name) => match self.names.get(name) {
                    Some(Name::Overload(overload)) => overload.alternatives.iter().all(|alternative| self.names.get(alternative).is_some_and(|name| self.ends_in_bool(name))),
                    Some(name) => self.ends_in_bool(name),
                    None => false,
                },
                term::Term::Global(global) => match &self.globals[global.0 as usize] {
                    Some(super::Global::Test(_)) => true,
                    Some(super::Global::Variable(level)) => self.level_ends_in_bool(scope, *level),
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        }
    }

    fn ends_in_bool(&self, name: &Name) -> bool {
        match name {
            Name::Variable(level) => self.level_ends_in_bool(&self.scope, *level),
            Name::Constant(term) => matches!(
                self.kernel.store.get(*term),
                Term::Prim(Prim::Is(_) | Prim::IsNil | Prim::Arith(ragwort_typekernel::NumOp::Less | ragwort_typekernel::NumOp::Equal, _))
            ),
            _ => false,
        }
    }

    fn level_ends_in_bool(&self, scope: &Scope, level: u32) -> bool {
        let Some(entry) = self.kernel.store.entry(scope.context, scope.depth - 1 - level) else { return false };
        let mut rest = entry.ty;
        while let Term::Pi(_, _, next) = self.kernel.store.get(rest) {
            rest = next;
        }
        match self.kernel.store.get(rest) {
            Term::Ret(_, result) => self.is_bool(result),
            _ => false,
        }
    }

    fn is_bool(&self, ty: TermId) -> bool {
        matches!(self.kernel.store.get(ty), Term::Base(Base::Bool))
    }

    /// Returns a variable that holds a value, which types know if it is total.
    pub(super) fn entry(value: Typed) -> Entry {
        let known = if value.mode == Mode::Total {
            Some(value.term)
        } else {
            None
        };
        Entry { value: known, ..Entry::plain(Count::Many, value.ty) }
    }

    fn test(&mut self, scope: &Scope, test: Code<'_>, then: Next<'_>, other: Next<'_>, hint: Option<TermId>) -> Elab<Typed> {
        if self.nesting == Self::MAX_NESTING {
            return Err(ragwort_typekernel::Refusal::Limit.into());
        }
        self.nesting += 1;
        let result = self.test_inside(scope, test, then, other, hint);
        self.nesting -= 1;
        result
    }

    fn test_inside(&mut self, scope: &Scope, test: Code<'_>, then: Next<'_>, other: Next<'_>, hint: Option<TermId>) -> Elab<Typed> {
        match self.parts(test) {
            Parts::If(first, second, third) => {
                let places = self.places(first);
                let mut inside = scope.clone();
                let mut shared = Vec::new();
                // A branch that both ways reach is shared here. If only one does, what `first` says there still holds in the branch.
                let (yes, no) = (self.places_after(second, true, places.0), self.places_after(third, false, places.1));
                let mut then = then;
                if yes.0 > 0 && no.0 > 0 {
                    then = self.share(scope, &mut inside, then, 2, hint, test.span(), &mut shared)?;
                }
                let mut other = other;
                if yes.1 > 0 && no.1 > 0 {
                    other = self.share(scope, &mut inside, other, 2, hint, test.span(), &mut shared)?;
                }
                let mut next = Vec::with_capacity(2);
                for (part, came, count) in [(second, true, places.0), (third, false, places.1)] {
                    let branch = match (Self::constant(part, came), part) {
                        (Some(false), _) => other.clone(),
                        (Some(true), _) | (None, Part::Always(_) | Part::Same) => then.clone(),
                        (None, Part::Code(code)) => Next::Test(code, Box::new(then.clone()), Box::new(other.clone())),
                    };
                    next.push(self.share(scope, &mut inside, branch, count, hint, test.span(), &mut shared)?);
                }
                let no = next.pop().unwrap_or(other);
                let yes = next.pop().unwrap_or(then);
                let below = self.below(hint, scope, inside.depth - scope.depth)?;
                let body = self.test(&inside, first, yes, no, below)?;
                self.wrapped(&inside, shared, body)
            }
            Parts::Simple => {
                let value = self.infer(scope, test, None)?;
                self.require_one(scope, value, test.span())?;
                self.branches(scope, value, then, other, hint, test.span())
            }
        }
    }

    /// Puts a branch into a procedure if it is reached from several places. The procedure is a new variable of `inside`.
    #[expect(clippy::too_many_arguments, reason = "all of it is about one branch")]
    fn share<'a>(&mut self, scope: &Scope, inside: &mut Scope, next: Next<'a>, count: u32, hint: Option<TermId>, span: Span, shared: &mut Vec<(Typed, bool)>) -> Elab<Next<'a>> {
        if count < 2 || matches!(next, Next::Jump(_) | Next::Always(_)) {
            return Ok(next);
        }
        let hint = self.below(hint, scope, inside.depth - scope.depth)?;
        let body = self.next(inside, next, hint, span)?;
        let term = self.add(Term::Body(body.mode, body.term))?;
        let ty = self.add(Term::Ret(body.mode, body.ty))?;
        let procedure = Typed { term, ty, mode: Mode::Total };
        let level = inside.depth;
        *inside = self.extend(inside, "", Self::entry(procedure))?;
        shared.push((procedure, false));
        Ok(Next::Jump(level))
    }

    fn next(&mut self, scope: &Scope, next: Next<'_>, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        match next {
            Next::Code(code) => self.infer(scope, code, hint),
            Next::Always(value) => self.literal(scope, &Literal::Bool(value), span),
            Next::Jump(level) => {
                let procedure = self.variable(scope, level)?;
                let ty = self.exposed(scope, procedure.ty)?;
                match self.kernel.store.get(ty) {
                    Term::Ret(mode, result) => {
                        let done = self.kernel.store.done();
                        Ok(Typed { term: self.add(Term::App(mode, procedure.term, done))?, ty: result, mode })
                    }
                    _ => Err(self.unsupported("this test", span)),
                }
            }
            Next::Test(test, then, other) => self.test(scope, test, *then, *other, hint),
        }
    }

    /// Makes the `if` for one simple test.
    fn branches(&mut self, scope: &Scope, value: Typed, then: Next<'_>, other: Next<'_>, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let term = self.resolve(value.term, scope.depth)?;
        let ty = self.resolve(value.ty, scope.depth)?;
        let exposed = self.exposed(scope, ty)?;
        let is_bool = matches!(self.kernel.store.get(exposed), Term::Base(Base::Bool));
        let hint = self.below(hint, scope, 1)?;
        let mut statements = Vec::with_capacity(2);
        let mut branches = Vec::with_capacity(2);
        for (outcome, next) in [(true, then), (false, other)] {
            let statement = if value.mode == Mode::Prog {
                self.kernel.store.nothing()?
            } else if is_bool {
                self.kernel.store.gives(term, outcome)?
            } else {
                self.kernel.store.tested(ty, term, outcome)?
            };
            statements.push(statement);
            let mut inside = self.extend(scope, "", Entry::plain(Count::Erased, statement))?;
            if value.mode == Mode::Total && is_bool {
                let fact = self.fact(&inside, term, outcome)?;
                inside.facts.extend(fact);
                if !outcome {
                    self.rule_out(&mut inside, term)?;
                }
            } else if value.mode == Mode::Total {
                let fact = self.nil_or_not(&inside, term, exposed, outcome)?;
                inside.facts.extend(fact);
            }
            let span = match &next {
                Next::Code(code) => code.span(),
                _ => span,
            };
            let value = self.next(&inside, next, hint, span)?;
            branches.push(Branch { scope: inside, value, span });
        }
        let result = self.joined(scope, &mut branches, 1, hint)?;
        let mode = branches.iter().fold(value.mode, |mode, branch| mode.join(branch.value.mode));
        let term = self.add(Term::Ite(term, statements[0], branches[0].value.term, statements[1], branches[1].value.term))?;
        Ok(Typed { term: self.add(Term::The(result, term))?, ty: result, mode })
    }

    /// Returns the procedure and the arguments of a test, which is below the proof that is the innermost variable of `inside`.
    pub(super) fn tested_call(&mut self, inside: &Scope, test: TermId) -> Elab<Option<(TermId, Arguments)>> {
        let mut test = self.kernel.store.shift(test, 1)?;
        // A variable that holds the result of a test tells the same.
        while let Term::Var(index) = self.kernel.store.get(test) {
            match self.kernel.store.entry(inside.context, index).and_then(|entry| entry.value) {
                Some(value) => test = self.kernel.store.shift(value, index + 1)?,
                None => return Ok(None),
            }
        }
        let Term::App(Mode::Total, function, arguments) = self.kernel.store.get(test) else { return Ok(None) };
        let mut list = Vec::new();
        let mut rest = arguments;
        while let Term::Arg(count, argument, next) = self.kernel.store.get(rest) {
            list.push((count, argument));
            rest = next;
        }
        Ok(Some((function, list)))
    }

    /// Returns what a test says about a variable if it turns out as `outcome`. `inside` is the scope of the branch, whose innermost variable is the proof.
    pub(super) fn fact(&mut self, inside: &Scope, test: TermId, outcome: bool) -> Elab<Option<Fact>> {
        let Some((function, mut list)) = self.tested_call(inside, test)? else { return Ok(None) };
        let proof = self.kernel.store.var(0)?;
        let Some(&(_, value)) = list.last() else { return Ok(None) };
        let narrowed = match self.kernel.store.get(function) {
            Term::Prim(Prim::Is(base)) if outcome => {
                let ty = self.add(Term::Base(base))?;
                Typed { term: self.add(Term::Down(ty, value, proof))?, ty, mode: Mode::Total }
            }
            Term::Prim(Prim::IsNil) if !outcome => {
                let Term::Nullable(inner) = self.kernel.store.get(list[0].1) else { return Ok(None) };
                Typed { term: self.add(Term::Down(inner, value, proof))?, ty: inner, mode: Mode::Total }
            }
            Term::IsData(data) if outcome => {
                let any = self.add(Term::Base(Base::Any))?;
                let params = vec![(Count::Erased, any); self.data[data as usize].params];
                let params = self.argument_list(&params)?;
                let function = self.add(Term::Data(data))?;
                let ty = self.add(Term::App(Mode::Total, function, params))?;
                // An `Any` does not say what the fields hold, so using it as the type is a program for the kernel.
                Typed { term: self.add(Term::Down(ty, value, proof))?, ty, mode: Mode::Prog }
            }
            Term::Var(index) => {
                let level = inside.depth - 1 - index;
                let Some(narrow) = self.narrow_for(level, outcome) else { return Ok(None) };
                list.push((Count::Erased, proof));
                let function = self.variable(inside, narrow)?;
                let mut ty = function.ty;
                for (_, argument) in &list {
                    let Term::Pi(_, _, next) = self.kernel.store.get(ty) else { return Ok(None) };
                    ty = self.kernel.store.inst(next, *argument)?;
                }
                let Term::Ret(mode, ty) = self.kernel.store.get(ty) else { return Ok(None) };
                let arguments = self.argument_list(&list)?;
                Typed { term: self.add(Term::App(mode, function.term, arguments))?, ty, mode }
            }
            _ => return Ok(None),
        };
        self.new_fact(inside, value, narrowed)
    }

    /// Returns what the test `value` says about itself if its type `ty` is a `Nullable`. If it counts as true, it is not `#nil`. If it counts as false, it is `#nil`, unless the other values can
    /// count as false too. Both terms are outside of the proof.
    fn nil_or_not(&mut self, inside: &Scope, value: TermId, ty: TermId, outcome: bool) -> Elab<Option<Fact>> {
        let Term::Nullable(inner) = self.kernel.store.get(ty) else { return Ok(None) };
        // A type that is not known yet can still become `Bool`.
        if !outcome && (self.is_open(inner) || !self.kernel.is_always_true(inner)) {
            return Ok(None);
        }
        let inner = if outcome {
            inner
        } else {
            self.add(Term::Base(Base::Nil))?
        };
        let (value, inner) = (self.kernel.store.shift(value, 1)?, self.kernel.store.shift(inner, 1)?);
        let proof = self.kernel.store.var(0)?;
        let narrowed = Typed { term: self.add(Term::Down(inner, value, proof))?, ty: inner, mode: Mode::Total };
        self.new_fact(inside, value, narrowed)
    }

    /// Returns the fact that the variable `value` is `narrowed`, if that says something new.
    fn new_fact(&mut self, inside: &Scope, value: TermId, narrowed: Typed) -> Elab<Option<Fact>> {
        let Some(level) = self.tested_level(inside, value) else { return Ok(None) };
        // A fact that says less than what is known does not help.
        let known = self.read(inside, level)?;
        let known_type = self.resolve(known.ty, inside.depth)?;
        if narrowed.ty == known_type || self.kernel.fits(inside.context, known_type, narrowed.ty)?.is_some() {
            return Ok(None);
        }
        Ok(Some(Fact { level, value: narrowed, depth: inside.depth }))
    }

    /// Returns the level of the `narrow:` for the test at `level`.
    fn narrow_for(&self, level: u32, outcome: bool) -> Option<u32> {
        let narrow = self.narrows.iter().find(|narrow| narrow.result == outcome && matches!(self.names.get(&narrow.test), Some(Name::Variable(test)) if *test == level))?;
        Some(narrow.level)
    }

    /// Returns the variable that a tested value is, possibly as a value of another type.
    pub(super) fn tested_level(&self, scope: &Scope, value: TermId) -> Option<u32> {
        let mut value = value;
        loop {
            match self.kernel.store.get(value) {
                Term::Up(_, inner) | Term::Down(_, inner, _) | Term::The(_, inner) => value = inner,
                Term::Var(index) => {
                    let level = scope.depth - 1 - index;
                    let is_fixed = self.kernel.store.entry(scope.context, index).is_some_and(|entry| !entry.late);
                    return if is_fixed && level >= self.scope.depth {
                        Some(self.original(scope, level))
                    } else {
                        None
                    };
                }
                _ => return None,
            }
        }
    }

    /// Returns the variable that the one at `level` is another name for, or `level` itself. A `match` gives its value a name first, and tests that one.
    fn original(&self, scope: &Scope, level: u32) -> u32 {
        let mut level = level;
        while let Some(value) = self.kernel.store.entry(scope.context, scope.depth - 1 - level).and_then(|entry| entry.value)
            && let Term::Var(index) = self.kernel.store.get(value)
            // The value is outside of the scope of its variable.
            && level > index + self.scope.depth
        {
            level -= 1 + index;
        }
        level
    }

    /// Returns what the tests around the code say about a variable.
    pub(super) fn known_fact(&self, scope: &Scope, level: u32) -> Option<Fact> {
        let level = self.original(scope, level);
        scope.facts.iter().rev().find(|fact| fact.level == level).copied()
    }

    /// Returns the value of a variable as one of the narrowest type that is known here.
    pub(super) fn read(&mut self, scope: &Scope, level: u32) -> Elab<Typed> {
        let Some(fact) = self.known_fact(scope, level) else {
            return self.variable(scope, level);
        };
        let by = scope.depth - fact.depth;
        Ok(Typed { term: self.kernel.store.shift(fact.value.term, by)?, ty: self.kernel.store.shift(fact.value.ty, by)?, mode: fact.value.mode })
    }

    /// Returns the form of the language that a library procedure stands for.
    pub(super) fn special(&self, name: &str) -> Option<&str> {
        self.specials.get(name).map(String::as_str)
    }
}
