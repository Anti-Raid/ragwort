//! Holes: what a program leaves open, and how it is found.
//!
//! The kernel knows no holes. Here a hole is a basic type with a number that the kernel never gives out. It stands for a type or for a value, and it is
//! replaced before the kernel checks anything.

use std::collections::HashMap;

use ragwort_typekernel::{Base, Context, Count, Entry, Mode, Refusal, Term, TermId};

use super::{Definitions, Elab, Scope, Typed};
use crate::term::Span;

#[derive(Clone, Debug)]
pub(super) struct Hole {
    /// The number of variables in scope where the hole was made. Its solution can mention only these.
    depth: u32,
    solution: Option<TermId>,
    /// Whether it stands for the result of a procedure, which can be several values.
    is_result: bool,
}

impl Definitions {
    const FIRST_HOLE: u32 = 1 << 30;

    pub(super) fn hole(&mut self, scope: &Scope) -> Elab<TermId> {
        self.hole_for(scope, false)
    }

    /// Returns a hole for the result of a procedure.
    pub(super) fn result_hole(&mut self, scope: &Scope) -> Elab<TermId> {
        self.hole_for(scope, true)
    }

    /// Returns a hole for a type variable. `ty` is the type of the procedure below it.
    ///
    /// Only a procedure that passes on what another one returns can have several values for it, such as `dynamic-wind`. Its type shows that: the variable is only the result of
    /// procedures, and the procedure itself has that result too.
    pub(super) fn variable_hole(&mut self, scope: &Scope, ty: TermId) -> Elab<TermId> {
        let passes = self.is_only_result(ty, 0) && self.gives(ty, 0);
        self.hole_for(scope, passes)
    }

    fn is_only_result(&self, ty: TermId, var: u32) -> bool {
        match self.kernel.store.get(ty) {
            Term::Var(index) => index != var,
            Term::Ret(_, result) => self.is_only_result(result, var) || self.kernel.store.get(result) == Term::Var(var),
            other => other.parts().iter().all(|(part, below)| self.is_only_result(part, var + below)),
        }
    }

    /// Returns whether calling the procedure gives the variable, or a procedure that does.
    fn gives(&self, ty: TermId, var: u32) -> bool {
        match self.kernel.store.get(ty) {
            Term::Pi(_, _, rest) => self.gives(rest, var + 1),
            Term::Ret(_, result) => self.kernel.store.get(result) == Term::Var(var) || self.gives(result, var),
            _ => false,
        }
    }

    fn hole_for(&mut self, scope: &Scope, is_result: bool) -> Elab<TermId> {
        self.hole_at(scope.depth, is_result)
    }

    fn hole_at(&mut self, depth: u32, is_result: bool) -> Elab<TermId> {
        let number = Self::FIRST_HOLE + self.holes.len() as u32;
        self.holes.push(Hole { depth, solution: None, is_result });
        self.add(Term::Base(Base::Other(number)))
    }

    /// Returns holes for the parts of what the hole `whole` stands for, or nothing if it is no hole.
    pub(super) fn part_holes(&mut self, whole: TermId, count: usize) -> Elab<Option<Vec<TermId>>> {
        let Some(index) = self.hole_index(whole) else { return Ok(None) };
        let depth = self.holes[index].depth;
        let mut parts = Vec::with_capacity(count);
        for _ in 0..count {
            parts.push(self.hole_at(depth, false)?);
        }
        Ok(Some(parts))
    }

    fn hole_index(&self, term: TermId) -> Option<usize> {
        match self.kernel.store.get(term) {
            Term::Base(Base::Other(number)) if number >= Self::FIRST_HOLE => Some((number - Self::FIRST_HOLE) as usize),
            _ => None,
        }
    }

    /// Replaces all holes that have a solution. `depth` is the number of variables in scope.
    pub(super) fn resolve(&mut self, term: TermId, depth: u32) -> Elab<TermId> {
        if self.holes.iter().all(|hole| hole.solution.is_none()) {
            return Ok(term);
        }
        self.resolve_below(term, depth, &mut HashMap::new())
    }

    fn resolve_below(&mut self, term: TermId, depth: u32, known: &mut HashMap<(TermId, u32), TermId>) -> Elab<TermId> {
        if let Some(result) = known.get(&(term, depth)) {
            return Ok(*result);
        }
        let result = if let Some(index) = self.hole_index(term) {
            let hole = &self.holes[index];
            match hole.solution {
                Some(solution) => {
                    // The code around the hole has left the scope that its solution needs.
                    let below = depth.checked_sub(hole.depth).ok_or(Refusal::Rule("a type is not known where it is needed"))?;
                    let solution = self.kernel.store.shift(solution, below)?;
                    self.resolve_below(solution, depth, known)?
                }
                None => term,
            }
        } else {
            let shape = self.kernel.store.get(term);
            let mut parts = [term; 5];
            for (position, (part, below)) in shape.parts().iter().enumerate() {
                parts[position] = self.resolve_below(part, depth + below, known)?;
            }
            self.add(shape.with_parts(parts))?
        };
        known.insert((term, depth), result);
        Ok(result)
    }

    /// Returns whether a term that is resolved still has a hole.
    pub(super) fn is_open(&self, term: TermId) -> bool {
        if self.hole_index(term).is_some() {
            return true;
        }
        self.kernel.store.get(term).parts().iter().any(|(part, _)| self.is_open(part))
    }

    /// Returns the type with its form known.
    pub(super) fn exposed(&mut self, scope: &Scope, ty: TermId) -> Elab<TermId> {
        let ty = self.resolve(ty, scope.depth)?;
        Ok(self.kernel.exposed(scope.context, ty)?)
    }

    /// Gives a hole its solution, unless that mentions a variable which the hole cannot see.
    fn solve(&mut self, index: usize, solution: TermId, depth: u32) -> Elab<bool> {
        let mut lowered = solution;
        for _ in self.holes[index].depth..depth {
            match self.kernel.store.lower(lowered)? {
                Some(term) => lowered = term,
                None => return Ok(false),
            }
        }
        if self.is_open(lowered) && self.has_wrong_hole(lowered, index) {
            return Ok(false);
        }
        if !self.holes[index].is_result {
            if self.types_of_values(lowered).is_some() {
                return Ok(false);
            }
            if let Some(other) = self.hole_index(lowered) {
                self.holes[other].is_result = false;
            }
        }
        self.holes[index].solution = Some(lowered);
        Ok(true)
    }

    /// Returns whether a solution of the hole `index` has the hole itself, or one that is further inside.
    fn has_wrong_hole(&self, term: TermId, index: usize) -> bool {
        match self.hole_index(term) {
            Some(other) => other == index || self.holes[other].depth > self.holes[index].depth,
            None => self.kernel.store.get(term).parts().iter().any(|(part, _)| self.has_wrong_hole(part, index)),
        }
    }

    /// Fills holes so that the two terms get the same form, as far as that is clear. This decides nothing: [`Definitions::convert`] compares the terms after it.
    pub(super) fn unify(&mut self, context: Context, depth: u32, left: TermId, right: TermId) -> Elab<()> {
        let left = self.resolve(left, depth)?;
        let right = self.resolve(right, depth)?;
        if left == right {
            return Ok(());
        }
        if let (Some(first), Some(second)) = (self.hole_index(left), self.hole_index(right)) {
            // The one that is further inside can mention the other, and not the other way round.
            if self.holes[first].depth > self.holes[second].depth {
                self.solve(first, right, depth)?;
            } else {
                self.solve(second, left, depth)?;
            }
            return Ok(());
        }
        if let Some(index) = self.hole_index(right) {
            self.solve(index, left, depth)?;
            return Ok(());
        }
        if let Some(index) = self.hole_index(left) {
            self.solve(index, right, depth)?;
            return Ok(());
        }
        if !self.is_open(left) && !self.is_open(right) {
            return Ok(());
        }
        let left = self.kernel.exposed(context, left)?;
        let right = self.kernel.exposed(context, right)?;
        match (self.kernel.store.get(left), self.kernel.store.get(right)) {
            (Term::App(_, function, arguments), Term::App(_, other, others)) if function == other => self.unify_arguments(context, depth, arguments, others),
            (Term::Pi(count, domain, rest), Term::Pi(other, other_domain, other_rest)) if count == other => {
                self.unify(context, depth, domain, other_domain)?;
                let inside = self.kernel.extend(context, Entry::plain(count, domain))?;
                self.unify(inside, depth + 1, rest, other_rest)
            }
            (Term::Ret(_, result), Term::Ret(_, other)) | (Term::Nullable(result), Term::Nullable(other)) | (Term::BoxOf(result), Term::BoxOf(other)) => {
                self.unify(context, depth, result, other)
            }
            (Term::Effect(first, second), Term::Effect(other_first, other_second)) | (Term::Resumption(first, second), Term::Resumption(other_first, other_second)) => {
                self.unify(context, depth, first, other_first)?;
                self.unify(context, depth, second, other_second)
            }
            (Term::Lam(count, domain, body), Term::Lam(other, other_domain, other_body)) if count == other => {
                self.unify(context, depth, domain, other_domain)?;
                let inside = self.kernel.extend(context, Entry::plain(count, domain))?;
                self.unify(inside, depth + 1, body, other_body)
            }
            (Term::Body(_, result), Term::Body(_, other)) => self.unify(context, depth, result, other),
            (Term::Resumption(..), Term::Pi(..)) => {
                let left = self.as_procedure_type(left)?;
                self.unify(context, depth, left, right)
            }
            (_, Term::Nullable(other)) => self.unify(context, depth, left, other),
            _ => Ok(()),
        }
    }

    fn unify_arguments(&mut self, context: Context, depth: u32, left: TermId, right: TermId) -> Elab<()> {
        let mut pair = (left, right);
        while let (Term::Arg(_, left, rest), Term::Arg(_, right, other_rest)) = (self.kernel.store.get(pair.0), self.kernel.store.get(pair.1)) {
            self.unify(context, depth, left, right)?;
            pair = (rest, other_rest);
        }
        Ok(())
    }

    /// Returns the value as one of the type `wanted`, or nothing if it does not fit.
    pub(super) fn try_convert(&mut self, scope: &Scope, value: Typed, wanted: TermId) -> Elab<Option<Typed>> {
        if let Some(result) = self.widen(scope, value, wanted)? {
            return Ok(Some(result));
        }
        let before = self.holes.clone();
        if let Some(result) = self.as_record(scope, value, wanted)? {
            return Ok(Some(result));
        }
        self.holes.clone_from(&before);
        if let Some(result) = self.as_clauses(scope, value, wanted)? {
            return Ok(Some(result));
        }
        self.holes.clone_from(&before);
        if let Some(result) = self.as_values(scope, value, wanted)? {
            return Ok(Some(result));
        }
        self.holes = before;
        for index in 0..self.coercions.len() {
            let before = self.holes.clone();
            if let Some(result) = self.coerce(scope, value, wanted, index)? {
                return Ok(Some(result));
            }
            self.holes = before;
        }
        let exposed = self.exposed(scope, wanted)?;
        if let Term::Nullable(inner) = self.kernel.store.get(exposed)
            && let Some(result) = self.try_convert(scope, value, inner)?
        {
            return self.widen(scope, result, wanted);
        }
        Ok(None)
    }

    pub(super) fn widen(&mut self, scope: &Scope, value: Typed, wanted: TermId) -> Elab<Option<Typed>> {
        let before = self.holes.clone();
        self.unify(scope.context, scope.depth, value.ty, wanted)?;
        let found = self.resolve(value.ty, scope.depth)?;
        let wanted = self.resolve(wanted, scope.depth)?;
        if found == wanted {
            return Ok(Some(Typed { ty: wanted, ..value }));
        }
        // The kernel takes them for a value.
        if self.types_of_values(found).is_some() && self.types_of_values(wanted).is_none() {
            self.holes = before;
            return Ok(None);
        }
        match self.kernel.fits(scope.context, found, wanted)? {
            Some(mode) => Ok(Some(Typed { term: self.add(Term::Up(wanted, value.term))?, ty: wanted, mode: value.mode.join(mode) })),
            None => {
                // The kernel takes a total procedure for a program, or changes the types in it, but not both in one step.
                if let Some(program) = self.as_program(found)?
                    && let Some(mode) = self.kernel.fits(scope.context, program, wanted)?
                {
                    let term = self.add(Term::Up(program, value.term))?;
                    return Ok(Some(Typed { term: self.add(Term::Up(wanted, term))?, ty: wanted, mode: value.mode.join(mode) }));
                }
                self.holes = before;
                Ok(None)
            }
        }
    }

    /// Returns the type of a total procedure as that of one that may not end, or nothing for any other type.
    fn as_program(&mut self, ty: TermId) -> Elab<Option<TermId>> {
        match self.kernel.store.get(ty) {
            Term::Pi(count, domain, rest) => match self.as_program(rest)? {
                Some(rest) => Ok(Some(self.add(Term::Pi(count, domain, rest))?)),
                None => Ok(None),
            },
            Term::Ret(Mode::Total, result) => Ok(Some(self.add(Term::Ret(Mode::Prog, result))?)),
            _ => Ok(None),
        }
    }

    /// Tries the `coerce:` with the number `index`.
    fn coerce(&mut self, scope: &Scope, value: Typed, wanted: TermId, index: usize) -> Elab<Option<Typed>> {
        let coercion = self.coercions[index];
        let mut function = self.variable(scope, coercion.total)?;
        let mut ty = self.exposed(scope, function.ty)?;
        let mut arguments = Vec::new();
        while let Term::Pi(Count::Erased, _, rest) = self.kernel.store.get(ty) {
            let hole = self.hole(scope)?;
            arguments.push((Count::Erased, hole));
            ty = self.kernel.store.inst(rest, hole)?;
        }
        let Term::Pi(_, source, rest) = self.kernel.store.get(ty) else { return Ok(None) };
        let Some(mut rest) = self.kernel.store.lower(rest)? else { return Ok(None) };
        // The other parameters are procedures that convert the parts.
        let mut parts = Vec::new();
        while let Term::Pi(_, part, next) = self.kernel.store.get(rest) {
            parts.push(part);
            let Some(next) = self.kernel.store.lower(next)? else { return Ok(None) };
            rest = next;
        }
        let Term::Ret(_, target) = self.kernel.store.get(rest) else { return Ok(None) };
        if parts.is_empty() {
            // The type of the value comes first: a `(Table Symbol Int)` is a `(ReadTable Symbol Int)`, and that is a `(ReadTable Symbol Number)`.
            self.unify(scope.context, scope.depth, source, value.ty)?;
        }
        self.unify(scope.context, scope.depth, target, wanted)?;
        let Some(argument) = self.widen(scope, value, source)? else { return Ok(None) };
        arguments.push((Count::Many, argument.term));
        let mut converters = Vec::with_capacity(parts.len());
        let mut mode = Mode::Total;
        for part in parts {
            let Some((count, domain, result)) = self.converted_part(scope, part)? else { return Ok(None) };
            mode = mode.join(result.mode);
            converters.push((count, domain, result.term));
        }
        if mode == Mode::Prog {
            let Some(program) = coercion.program else { return Ok(None) };
            function = self.variable(scope, program)?;
        }
        for (count, domain, result) in converters {
            let body = self.add(Term::Body(mode, result))?;
            arguments.push((Count::Many, self.add(Term::Lam(count, domain, body))?));
        }
        let arguments = self.argument_list(&arguments)?;
        // A call with a program as its argument is one itself.
        let mode = mode.join(argument.mode);
        let term = self.add(Term::App(mode, function.term, arguments))?;
        self.widen(scope, Typed { term, ty: target, mode }, wanted)
    }

    /// Converts a part of a value, which is the innermost variable of the result. `ty` is the type of the procedure that does this.
    fn converted_part(&mut self, scope: &Scope, ty: TermId) -> Elab<Option<(Count, TermId, Typed)>> {
        let ty = self.resolve(ty, scope.depth)?;
        let Term::Pi(count, domain, rest) = self.kernel.store.get(ty) else { return Ok(None) };
        let Term::Ret(_, target) = self.kernel.store.get(rest) else { return Ok(None) };
        if self.is_open(domain) {
            return Ok(None);
        }
        if self.nesting == Self::MAX_NESTING || self.conversions == 0 {
            return Err(Refusal::Limit.into());
        }
        self.conversions -= 1;
        let inside = self.extend(scope, "", Entry::plain(count, domain))?;
        let value = self.variable(&inside, scope.depth)?;
        self.nesting += 1;
        let converted = self.try_convert(&inside, value, target);
        self.nesting -= 1;
        Ok(converted?.map(|value| (count, domain, value)))
    }

    /// Returns the value as one of the type `wanted`, or an error that names both types.
    pub(super) fn convert(&mut self, scope: &Scope, value: Typed, wanted: TermId, span: Span) -> Elab<Typed> {
        if let Some(result) = self.try_convert(scope, value, wanted)? {
            return Ok(result);
        }
        let found = self.resolve(value.ty, scope.depth)?;
        let wanted = self.resolve(wanted, scope.depth)?;
        let mut problem = self.problem("mismatch", &[("expected", self.show(scope, wanted)), ("got", self.show(scope, found))], span);
        if let Some(hint) = self.record_hint(found, wanted, span).or_else(|| self.clauses_hint(found, wanted, span)) {
            problem.message = format!("{}: {hint}", problem.message);
        } else if let Some(hint) = self.hint(found, wanted) {
            problem.message = format!("{}: {hint}", problem.message);
        }
        Err(problem.into())
    }

    pub(super) fn argument_list(&mut self, arguments: &[(Count, TermId)]) -> Elab<TermId> {
        let mut list = self.kernel.store.done();
        for (count, argument) in arguments.iter().rev() {
            list = self.add(Term::Arg(*count, *argument, list))?;
        }
        Ok(list)
    }

    /// Returns a term without holes, or an error that one is left.
    pub(super) fn finished(&mut self, term: TermId, depth: u32, span: Span) -> Elab<TermId> {
        let term = self.resolve(term, depth)?;
        if self.is_open(term) {
            return Err(self.problem("unknown-hole", &[], span).into());
        }
        Ok(term)
    }

    /// Finds a proof of `statement`: a fact that a test or a `match` around the code gave, or that both sides are the same.
    pub(super) fn prove(&mut self, scope: &Scope, statement: TermId, span: Span) -> Elab<TermId> {
        let statement = self.finished(statement, scope.depth, span)?;
        let mut candidates = vec![self.add(Term::Refl)?];
        for index in 0..scope.depth - self.scope.depth {
            if self.kernel.store.entry(scope.context, index).is_some_and(|entry| entry.count == Count::Erased) {
                candidates.push(self.kernel.store.var(index)?);
            }
        }
        for candidate in candidates {
            match self.kernel.check(ragwort_typekernel::Place::Erased, scope.context, candidate, statement) {
                Ok(running) if running.mode == Mode::Total => return Ok(candidate),
                Err(Refusal::Limit) => return Err(Refusal::Limit.into()),
                _ => {}
            }
        }
        Err(self.problem("unproven", &[("statement", self.show(scope, statement))], span).into())
    }
}
