//! What a branch learns from a test that is computed from other tests, as in `(let ((ok (and (int? x) (int? y)))) (if ok (+ x y) 0))`.
//!
//! Such a test is a tree of `if`s with simple tests. The search goes from one simple test to the next. If only one answer can lead to the outcome, that answer holds, and what is left of the test gives the
//! outcome. If both can, it finds the answers that all ways share. The proofs come from the lemmas of `cases.rs`.
//!
//! What a stored test such as `ok` says is found once, where the variable gets its value. Each use names these facts, so a test that is made of stored tests does not repeat their proofs.

use std::collections::{HashMap, HashSet};

use ragwort_typekernel::{Base, Context, Count, Entry, Lit, Mode, Place, Refusal, Term, TermId};

use super::cases::Choice;
use super::{Definitions, Elab, Failure, Scope, Typed};

/// The form of a test.
enum Form {
    Known(bool),
    /// A test that is no `if`, or a variable with a stored test.
    Simple(TermId),
    Choice(Choice),
}

/// The answer of a simple test. The test is outside of all proofs that the search added.
type Answer = (TermId, bool);

/// A statement with its proof.
pub(super) type Lemma = (TermId, TermId);

/// An answer that says something about a variable of the program.
struct Useful {
    simple: TermId,
    value: bool,
    proof: TermId,
    /// The number of variables around these terms.
    depth: u32,
}

/// What a branch knows, and the proofs for it. Each proof is a variable of the scope, below the ones before it.
pub(super) struct Learned {
    pub(super) scope: Scope,
    lemmas: Vec<Lemma>,
    /// The number of variables around the proofs.
    base: u32,
    /// The answers so far, each with its proof and the number of variables around that.
    answers: HashMap<TermId, (bool, TermId, u32)>,
    useful: Vec<Useful>,
    /// How many more steps the search can take. The number of ways through a test can double with each simple test.
    left: u32,
}

/// What a stored test says if it gives `outcome`. The terms are below the proof of that, and `depth` is the number of variables around it.
#[derive(Clone, Debug)]
pub(super) struct StoredFact {
    /// The level of the variable with the test.
    level: u32,
    outcome: bool,
    simple: TermId,
    value: bool,
    proof: TermId,
    depth: u32,
}

/// Where the variables of a proof are after it became a function of the outcome.
struct Moved<'a> {
    /// The levels of the functions for the proofs that were variables around the term.
    functions: &'a [Option<u32>],
    /// The number of variables around the test.
    outside: u32,
    /// The number of variables around the result, with the proof of the outcome as the innermost one.
    depth: u32,
}

impl Learned {
    /// Enough for a test with a few hundred parts.
    const MAX_STEPS: u32 = 20_000;
    /// A branch with more parts than this gets a name, since a proof mentions it several times.
    const SMALL: usize = 20;

    fn new(scope: Scope) -> Self {
        let base = scope.depth;
        Self { scope, lemmas: Vec::new(), base, answers: HashMap::new(), useful: Vec::new(), left: Self::MAX_STEPS }
    }

    fn spend(&mut self) -> bool {
        self.left = self.left.saturating_sub(1);
        self.left > 0
    }
}

impl Definitions {
    /// Returns the scope of a branch with all that its test says. The innermost variable of `inside` is the proof that `test`, which is outside of it, gave `outcome`.
    pub(super) fn learn(&mut self, inside: Scope, test: TermId, outcome: bool) -> Elab<Learned> {
        let mut known = Learned::new(inside);
        let (mut test, proof) = (self.kernel.store.shift(test, 1)?, self.kernel.store.var(0)?);
        if let Some(level) = self.stored_level(&known.scope, test)
            && !known.scope.stored.iter().any(|fact| fact.level == level)
            && let Some(value) = self.stored_test(known.scope.context, test)?
        {
            // Nothing was found out about it where it was stored.
            self.note(&mut known, test, outcome, proof)?;
            test = value;
        }
        self.search(&mut known, test, outcome, proof)?;
        Ok(known)
    }

    /// Adds what follows from `proof`, which says that `test` gave `outcome`. If that takes too much work, the branch knows only what was found before, and the program can still be right.
    fn search(&mut self, known: &mut Learned, test: TermId, outcome: bool, proof: TermId) -> Elab<()> {
        match self.learn_from(known, test, outcome, proof) {
            Err(Failure::Refusal(Refusal::Limit)) if self.kernel.store.steps_left() > 0 => Ok(()),
            result => result,
        }
    }

    fn learn_from(&mut self, known: &mut Learned, test: TermId, outcome: bool, proof: TermId) -> Elab<()> {
        let (mut test, mut proof) = (test, proof);
        loop {
            if !known.spend() {
                return Ok(());
            }
            let context = known.scope.context;
            let choice = match self.form_of(context, test)? {
                Form::Known(_) => return Ok(()),
                Form::Simple(simple) => return self.note(known, simple, outcome, proof),
                Form::Choice(choice) => choice,
            };
            let Some(value) = self.forced(known, context, known.scope.depth, &choice, outcome)? else {
                return self.learn_shared(known, test, outcome, proof);
            };
            let mut choice = choice;
            for index in 0..2 {
                if !choice.is_plain && self.is_long(choice.branches[index]) {
                    choice = self.name_branch(known, &choice, index)?;
                    proof = self.kernel.store.shift(proof, 1)?;
                }
            }
            let (context, depth) = (known.scope.context, known.scope.depth);
            let Some(answer) = self.forced_answer(known, context, depth, &choice, value, outcome, proof)? else { return Ok(()) };
            if !self.add_proof(known, (choice.test, value), answer)? {
                return Ok(());
            }
            let (answered, own) = (self.kernel.store.var(0)?, self.kernel.store.shift(choice.test, 1)?);
            let (choice, given) = (self.below_one(&choice)?, self.kernel.store.shift(proof, 1)?);
            let Some(mut left) = self.rest_of(depth + 1, &choice, value, outcome, given, answered)? else { return Ok(()) };
            let mut rest = self.rest_by_name(&choice, value, answered)?;
            self.learn_from(known, own, value, answered)?;
            if matches!(self.form_of(known.scope.context, rest)?, Form::Known(_)) {
                return Ok(());
            }
            let by = known.scope.depth - depth - 1;
            (rest, left) = (self.kernel.store.shift(rest, by)?, self.kernel.store.shift(left, by)?);
            if !self.add_proof(known, (rest, outcome), left)? {
                return Ok(());
            }
            (test, proof) = (self.kernel.store.shift(rest, 1)?, self.kernel.store.var(0)?);
        }
    }

    fn is_long(&self, term: TermId) -> bool {
        let (mut count, mut todo) = (0, vec![term]);
        while let Some(term) = todo.pop() {
            count += 1;
            if count > Learned::SMALL {
                return true;
            }
            todo.extend(self.kernel.store.get(term).parts().iter().map(|(part, _)| part));
        }
        false
    }

    /// Adds a variable for a branch of `choice`, and returns `choice` below it.
    fn name_branch(&mut self, known: &mut Learned, choice: &Choice, index: usize) -> Elab<Choice> {
        let given = self.kernel.store.gives(choice.test, index == 0)?;
        let result = self.kernel.store.shift(choice.ty, 1)?;
        let result = self.add(Term::Ret(Mode::Total, result))?;
        let ty = self.add(Term::Pi(Count::Erased, given, result))?;
        let function = self.branch_of(choice, index)?;
        known.scope = self.extend(&known.scope, "", Entry { value: Some(function), ..Entry::plain(Count::Erased, ty) })?;
        known.lemmas.push((ty, function));
        let mut choice = self.below_one(choice)?;
        choice.named[index] = Some(self.kernel.store.var(0)?);
        Ok(choice)
    }

    /// Returns what is left of the whole test, by the name of the branch if it has one.
    fn rest_by_name(&mut self, choice: &Choice, value: bool, answered: TermId) -> Elab<TermId> {
        let index = usize::from(!value);
        let Some(name) = choice.named[index] else { return Ok(self.kernel.store.inst(choice.rest[index], answered)?) };
        let branch = self.argument_list(&[(Count::Erased, answered)])?;
        let branch = self.add(Term::App(Mode::Total, name, branch))?;
        let Term::Lam(_, _, body) = self.kernel.store.get(choice.then) else { return Ok(branch) };
        let Term::Body(_, body) = self.kernel.store.get(body) else { return Ok(branch) };
        Ok(self.kernel.store.inst(body, branch)?)
    }

    /// Adds the answers that all ways to the outcome share, where the first test can have both answers.
    fn learn_shared(&mut self, known: &mut Learned, test: TermId, outcome: bool, proof: TermId) -> Elab<()> {
        let (context, depth) = (known.scope.context, known.scope.depth);
        for (simple, value) in self.shared(known, context, depth, test, outcome)? {
            let by = known.scope.depth - depth;
            let (test, proof) = (self.kernel.store.shift(test, by)?, self.kernel.store.shift(proof, by)?);
            let (context, depth) = (known.scope.context, known.scope.depth);
            let Some(found) = self.proof_of(known, context, depth, test, outcome, proof, (simple, value))? else { continue };
            let simple = self.kernel.store.shift(simple, depth - known.base)?;
            if self.add_proof(known, (simple, value), found)? {
                let (simple, proof) = (self.kernel.store.shift(simple, 1)?, self.kernel.store.var(0)?);
                self.note(known, simple, value, proof)?;
            }
        }
        Ok(())
    }

    /// Adds the proof that `test` gave `value` as the innermost variable. Returns whether the kernel accepts it. If not, the branch knows less, which is no mistake of the program.
    fn add_proof(&mut self, known: &mut Learned, (test, value): Answer, proof: TermId) -> Elab<bool> {
        let statement = self.kernel.store.gives(test, value)?;
        match self.kernel.check(Place::Erased, known.scope.context, proof, statement) {
            Ok(_) => {}
            Err(Refusal::Limit) => return Err(Refusal::Limit.into()),
            Err(_) => return Ok(false),
        }
        known.scope = self.extend(&known.scope, "", Entry::plain(Count::Erased, statement))?;
        known.lemmas.push((statement, proof));
        Ok(true)
    }

    /// Notes the answer of a simple test, with what it says about a variable of the program, and what a stored test says with it.
    fn note(&mut self, known: &mut Learned, simple: TermId, value: bool, proof: TermId) -> Elab<()> {
        for (simple, value, proof) in self.said_by(known, known.scope.depth, simple, value, proof)? {
            self.note_one(known, simple, value, proof)?;
        }
        Ok(())
    }

    fn note_one(&mut self, known: &mut Learned, simple: TermId, value: bool, proof: TermId) -> Elab<()> {
        let depth = known.scope.depth;
        if let Some(key) = self.outside(simple, depth - known.base)? {
            known.answers.entry(key).or_insert((value, proof, depth));
        }
        let fact = self.fact(&known.scope, simple, value, proof)?;
        let mut is_useful = fact.is_some();
        known.scope.facts.extend(fact);
        if !value {
            let excluded = known.scope.excluded.len();
            self.rule_out(&mut known.scope, simple, proof)?;
            is_useful |= known.scope.excluded.len() > excluded;
        }
        if is_useful {
            known.useful.push(Useful { simple, value, proof, depth });
        }
        Ok(())
    }

    // Forms of tests

    /// Returns the form of `test`.
    fn form_of(&mut self, context: Context, test: TermId) -> Elab<Form> {
        let exposed = self.kernel.exposed(context, test)?;
        let bare = self.without_type(exposed);
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let found = match self.kernel.store.get(bare) {
            Term::Lit(Lit::Bool(value)) => return Ok(Form::Known(value)),
            // A stored test counts as a simple one. If it is one, its name does not matter, so that two names for it have one answer.
            _ if matches!(self.kernel.store.get(test), Term::Var(_)) => {
                if let Some(value) = self.stored_test(context, test)?
                    && let Form::Simple(simple) = self.form_of(context, value)?
                {
                    return Ok(Form::Simple(simple));
                }
                return Ok(Form::Simple(test));
            }
            // Code that several branches share is a procedure, and this one only reads a variable.
            Term::Var(_) => return self.form_of(context, bare),
            Term::Ite(..) => {
                let itself = self.kernel.store.var(0)?;
                let itself = self.add(Term::Body(Mode::Total, itself))?;
                let then = self.add(Term::Lam(Count::Many, bool_type, itself))?;
                self.choice_of(bare, bool_type, then)?
            }
            Term::App(Mode::Total, function, arguments) if matches!(self.kernel.store.get(function), Term::Prim(_)) => {
                let Some(choice) = self.choice_in(context, function, arguments)? else { return Ok(Form::Simple(bare)) };
                Some(choice)
            }
            _ => None,
        };
        // What a definition such as `pair?` says is known by its name, and not by its body.
        Ok(found.map_or_else(|| Form::Simple(self.without_type(test)), Form::Choice))
    }

    fn without_type(&self, term: TermId) -> TermId {
        match self.kernel.store.get(term) {
            Term::The(_, inner) => inner,
            _ => term,
        }
    }

    /// Returns the parts of an `if` of the type `ty`, without what is left of the whole test. Nothing if its test is no `Bool`, which says something else about the value.
    fn choice_of(&mut self, term: TermId, ty: TermId, then: TermId) -> Elab<Option<Choice>> {
        let Term::Ite(test, yes, first, _, second) = self.kernel.store.get(term) else { return Ok(None) };
        let branches = [first, second];
        let is_plain = yes != self.kernel.store.gives(test, true)?;
        if is_plain {
            let bool_type = self.add(Term::Base(Base::Bool))?;
            if yes != self.kernel.store.tested(bool_type, test, true)? || self.kernel.store.lower(first)?.is_none() || self.kernel.store.lower(second)?.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(Choice { test, branches, named: [None; 2], ty, then, rest: branches, is_plain }))
    }

    /// Returns the `if` that is an argument of an operation, as in `(eq? (if b 'x 'y) 'x)`.
    fn choice_in(&mut self, context: Context, function: TermId, arguments: TermId) -> Elab<Option<Choice>> {
        let mut list = Vec::new();
        let mut rest = arguments;
        while let Term::Arg(count, argument, next) = self.kernel.store.get(rest) {
            list.push((count, argument));
            rest = next;
        }
        for index in 0..list.len() {
            let argument = self.kernel.exposed(context, list[index].1)?;
            let Term::The(ty, inner) = self.kernel.store.get(argument) else { continue };
            let Some(choice) = self.choice_of(inner, ty, function)? else { continue };
            let variable = self.kernel.store.var(0)?;
            let then = self.call_with(function, &list, index, variable)?;
            let then = self.add(Term::Body(Mode::Total, then))?;
            let then = self.add(Term::Lam(Count::Many, ty, then))?;
            let rest = [self.call_with(function, &list, index, choice.branches[0])?, self.call_with(function, &list, index, choice.branches[1])?];
            return Ok(Some(Choice { then, rest, ..choice }));
        }
        Ok(None)
    }

    /// Returns a call with another argument at `index`, which is below one more variable, as the result is.
    fn call_with(&mut self, function: TermId, list: &[(Count, TermId)], index: usize, argument: TermId) -> Elab<TermId> {
        let mut arguments = Vec::with_capacity(list.len());
        for (position, (count, other)) in list.iter().enumerate() {
            let value = if position == index {
                argument
            } else {
                self.kernel.store.shift(*other, 1)?
            };
            arguments.push((*count, value));
        }
        let arguments = self.argument_list(&arguments)?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    /// Returns the same `if` below one more variable.
    fn below_one(&mut self, choice: &Choice) -> Elab<Choice> {
        let mut moved = *choice;
        for part in [&mut moved.test, &mut moved.ty, &mut moved.then] {
            *part = self.kernel.store.shift(*part, 1)?;
        }
        for part in moved.named.iter_mut().flatten() {
            *part = self.kernel.store.shift(*part, 1)?;
        }
        for part in moved.branches.iter_mut().chain(&mut moved.rest) {
            *part = self.kernel.store.shift_from(*part, 1, 1)?;
        }
        Ok(moved)
    }

    // The search

    /// Returns a term without the `count` innermost variables, or nothing if it mentions one.
    fn outside(&mut self, term: TermId, count: u32) -> Elab<Option<TermId>> {
        let mut used = vec![false; count as usize];
        self.mark_used(term, 0, &mut used, &mut HashSet::new());
        if used.contains(&true) {
            return Ok(None);
        }
        self.without_unused(term, 0, &used, &mut HashMap::new()).map(Some)
    }

    /// Returns what the answer `value` of a simple test says, with the proofs: the answer itself, and what a stored test says with it.
    fn said_by(&mut self, known: &Learned, depth: u32, simple: TermId, value: bool, proof: TermId) -> Elab<Vec<(TermId, bool, TermId)>> {
        let mut said = vec![(simple, value, proof)];
        let Term::Var(index) = self.kernel.store.get(simple) else { return Ok(said) };
        let Some(level) = (depth - 1).checked_sub(index).filter(|level| *level < known.scope.depth) else { return Ok(said) };
        let level = self.original(&known.scope, level);
        for index in 0..known.scope.stored.len() {
            let fact = &known.scope.stored[index];
            if fact.level != level || fact.outcome != value {
                continue;
            }
            let (simple, own, answer, by) = (fact.simple, fact.proof, fact.value, depth + 1 - fact.depth);
            let (simple, own) = (self.kernel.store.shift_from(simple, 1, by)?, self.kernel.store.shift_from(own, 1, by)?);
            said.push((self.kernel.store.inst(simple, proof)?, answer, self.kernel.store.inst(own, proof)?));
        }
        Ok(said)
    }

    /// Returns the scope of a branch of the search, where the test of `choice` gave `value`. The second result has the answers that are in [`Learned::answers`] for that time.
    fn enter_branch(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, value: bool) -> Elab<(Context, Vec<TermId>)> {
        let statement = self.kernel.store.gives(choice.test, value)?;
        let inside = self.kernel.extend(context, Entry::plain(Count::Erased, statement))?;
        let (test, answered) = (self.kernel.store.shift(choice.test, 1)?, self.kernel.store.var(0)?);
        let mut found = Vec::new();
        if let Form::Simple(simple) = self.form_of(inside, test)? {
            for (simple, value, proof) in self.said_by(known, depth + 1, simple, value, answered)? {
                if let Some(key) = self.outside(simple, depth + 1 - known.base)? {
                    found.push((key, value, proof));
                }
            }
        } else {
            for goal in self.shared(known, context, depth, choice.test, value)? {
                if let Some(proof) = self.proof_of(known, inside, depth + 1, test, value, answered, goal)? {
                    found.push((goal.0, goal.1, proof));
                }
            }
        }
        let mut added = Vec::with_capacity(found.len());
        for (key, value, proof) in found {
            if let std::collections::hash_map::Entry::Vacant(place) = known.answers.entry(key) {
                place.insert((value, proof, depth + 1));
                added.push(key);
            }
        }
        Ok((inside, added))
    }

    fn leave_branch(known: &mut Learned, added: Vec<TermId>) {
        for key in added {
            known.answers.remove(&key);
        }
    }

    /// Returns the answer that is known for a simple test.
    fn known_answer(&mut self, known: &Learned, depth: u32, simple: TermId) -> Elab<Option<(bool, TermId)>> {
        let Some(key) = self.outside(simple, depth - known.base)? else { return Ok(None) };
        match known.answers.get(&key) {
            Some((value, proof, own)) => Ok(Some((*value, self.kernel.store.shift(*proof, depth - own)?))),
            None => Ok(None),
        }
    }

    /// Returns whether some way through `test` leads to the outcome. If the search takes too long, the answer is yes, which teaches nothing.
    fn can_give(&mut self, known: &mut Learned, context: Context, depth: u32, test: TermId, outcome: bool) -> Elab<bool> {
        if !known.spend() {
            return Ok(true);
        }
        let choice = match self.form_of(context, test)? {
            Form::Known(value) => return Ok(value == outcome),
            Form::Simple(simple) => return Ok(self.known_answer(known, depth, simple)?.is_none_or(|(value, _)| value == outcome)),
            Form::Choice(choice) => choice,
        };
        Ok(self.can_be(known, context, depth, &choice, true, outcome)? || self.can_be(known, context, depth, &choice, false, outcome)?)
    }

    /// Returns whether the test of `choice` can give `value` if the whole test gives the outcome.
    fn can_be(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, value: bool, outcome: bool) -> Elab<bool> {
        if !self.can_give(known, context, depth, choice.test, value)? {
            return Ok(false);
        }
        let (inside, added) = self.enter_branch(known, context, depth, choice, value)?;
        let result = self.can_give(known, inside, depth + 1, choice.rest[usize::from(!value)], outcome);
        Self::leave_branch(known, added);
        result
    }

    /// Returns the only answer of the test of `choice` that can lead to the outcome, if there is one.
    fn forced(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, outcome: bool) -> Elab<Option<bool>> {
        // A branch that is a constant shows at once whether it leads there. The other one can be long.
        let constant = self.without_type(choice.branches[0]);
        let first = matches!(self.kernel.store.get(constant), Term::Lit(_));
        for value in [first, !first] {
            if !self.can_be(known, context, depth, choice, value, outcome)? {
                return Ok(Some(!value));
            }
        }
        Ok(None)
    }

    /// Returns the proof that the test of `choice` gave `value`, since the other answer cannot lead to the outcome.
    #[expect(clippy::too_many_arguments, reason = "all of it is about one test")]
    fn forced_answer(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, value: bool, outcome: bool, proof: TermId) -> Elab<Option<TermId>> {
        let given = self.kernel.store.gives(choice.test, !value)?;
        let Some(falsum) = self.impossible(known, context, depth, choice, !value, outcome, proof)? else { return Ok(None) };
        let body = self.add(Term::Body(Mode::Total, falsum))?;
        let other = self.add(Term::Lam(Count::Erased, given, body))?;
        self.answer_of(depth, choice, value, outcome, proof, other)
    }

    /// Returns a proof of `False` below the proof that the test of `choice` gave `value`, which cannot lead to the outcome.
    #[expect(clippy::too_many_arguments, reason = "all of it is about one test")]
    fn impossible(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, value: bool, outcome: bool, proof: TermId) -> Elab<Option<TermId>> {
        let can_be = self.can_give(known, context, depth, choice.test, value)?;
        let (inside, added) = self.enter_branch(known, context, depth, choice, value)?;
        let (moved, proof, answered) = (self.below_one(choice)?, self.kernel.store.shift(proof, 1)?, self.kernel.store.var(0)?);
        let result = if can_be {
            self.rest_impossible(known, inside, depth + 1, &moved, value, outcome, proof)
        } else {
            // The answer that was just added is the one that is wrong.
            Self::leave_branch(known, added);
            return self.refuted(known, inside, depth + 1, moved.test, value, answered);
        };
        Self::leave_branch(known, added);
        result
    }

    /// The same where the answer is the innermost variable already, and what is left of the test cannot give the outcome.
    #[expect(clippy::too_many_arguments, reason = "all of it is about one test")]
    fn rest_impossible(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, value: bool, outcome: bool, proof: TermId) -> Elab<Option<TermId>> {
        let answered = self.kernel.store.var(0)?;
        let rest = self.kernel.store.inst(choice.rest[usize::from(!value)], answered)?;
        let statement = self.kernel.store.gives(rest, outcome)?;
        let Some(left) = self.rest_of(depth, choice, value, outcome, proof, answered)? else { return Ok(None) };
        let inside = self.kernel.extend(context, Entry::plain(Count::Erased, statement))?;
        let (rest, own) = (self.kernel.store.shift(rest, 1)?, self.kernel.store.var(0)?);
        let Some(falsum) = self.refuted(known, inside, depth + 1, rest, outcome, own)? else { return Ok(None) };
        self.add(Term::Let(Count::Erased, statement, left, falsum)).map(Some)
    }

    /// Returns a proof of `False` from `proof`, which says that `test` gave an outcome to which no way leads.
    fn refuted(&mut self, known: &mut Learned, context: Context, depth: u32, test: TermId, outcome: bool, proof: TermId) -> Elab<Option<TermId>> {
        if !known.spend() {
            return Ok(None);
        }
        let choice = match self.form_of(context, test)? {
            Form::Known(value) if value != outcome => return self.falsum(value, proof).map(Some),
            Form::Known(_) => return Ok(None),
            Form::Simple(simple) => {
                return match self.known_answer(known, depth, simple)? {
                    Some((value, answered)) if value != outcome => self.both_answers(simple, value, answered, proof).map(Some),
                    _ => Ok(None),
                };
            }
            Form::Choice(choice) => choice,
        };
        let mut proofs = [proof; 2];
        for (index, value) in [true, false].into_iter().enumerate() {
            let Some(falsum) = self.impossible(known, context, depth, &choice, value, outcome, proof)? else { return Ok(None) };
            proofs[index] = falsum;
        }
        let falsum = self.add(Term::False)?;
        self.by_answers(&choice, proofs, falsum).map(Some)
    }

    /// Returns the proof of `statement` from one for each answer of the test of `choice`.
    fn by_answers(&mut self, choice: &Choice, proofs: [TermId; 2], statement: TermId) -> Elab<TermId> {
        let (yes, no) = (self.kernel.store.gives(choice.test, true)?, self.kernel.store.gives(choice.test, false)?);
        let cases = self.add(Term::Ite(choice.test, yes, proofs[0], no, proofs[1]))?;
        self.add(Term::The(statement, cases))
    }

    /// Returns a proof of `False` from `answered`, which says that a test gave `value`, and `proof`, which says that it gave the other answer.
    fn both_answers(&mut self, simple: TermId, value: bool, answered: TermId, proof: TermId) -> Elab<TermId> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let variable = self.kernel.store.var(0)?;
        let is_other = self.kernel.store.gives(variable, !value)?;
        let is_other = self.add(Term::Body(Mode::Total, is_other))?;
        let family = self.add(Term::Lam(Count::Many, bool_type, is_other))?;
        let start = self.kernel.store.call(family, &[simple])?;
        let start = self.add(Term::The(start, proof))?;
        let answer = self.kernel.store.bool(value)?;
        let target = self.kernel.store.call(family, &[answer])?;
        let equal = self.add(Term::Down(target, start, answered))?;
        self.falsum(value, equal)
    }

    /// Returns the answers that all ways to the outcome share.
    fn shared(&mut self, known: &mut Learned, context: Context, depth: u32, test: TermId, outcome: bool) -> Elab<Vec<Answer>> {
        if !known.spend() {
            return Ok(Vec::new());
        }
        let choice = match self.form_of(context, test)? {
            Form::Known(_) => return Ok(Vec::new()),
            // A test that needs the proof of another answer makes sense on its own way only.
            Form::Simple(simple) => {
                let mut answers = Vec::new();
                for (simple, value, _) in self.said_by(known, depth, simple, outcome, simple)? {
                    answers.extend(self.outside(simple, depth - known.base)?.map(|simple| (simple, value)));
                }
                return Ok(answers);
            }
            Form::Choice(choice) => choice,
        };
        let mut found: Option<Vec<Answer>> = None;
        for value in [true, false] {
            if !self.can_be(known, context, depth, &choice, value, outcome)? {
                continue;
            }
            let mut own = self.shared(known, context, depth, choice.test, value)?;
            let (inside, added) = self.enter_branch(known, context, depth, &choice, value)?;
            let rest = self.shared(known, inside, depth + 1, choice.rest[usize::from(!value)], outcome);
            Self::leave_branch(known, added);
            own.extend(rest?);
            found = Some(match found {
                Some(mut found) => {
                    found.retain(|answer| own.contains(answer));
                    found
                }
                None => own,
            });
        }
        let mut found = found.unwrap_or_default();
        let mut seen = HashSet::new();
        found.retain(|answer| seen.insert(*answer) && !known.answers.contains_key(&answer.0));
        Ok(found)
    }

    /// Returns the proof of an answer that all ways to the outcome share.
    #[expect(clippy::too_many_arguments, reason = "all of it is about one test")]
    fn proof_of(&mut self, known: &mut Learned, context: Context, depth: u32, test: TermId, outcome: bool, proof: TermId, goal: Answer) -> Elab<Option<TermId>> {
        if !known.spend() {
            return Ok(None);
        }
        let choice = match self.form_of(context, test)? {
            Form::Known(_) => return Ok(None),
            Form::Simple(simple) => {
                for (simple, value, proof) in self.said_by(known, depth, simple, outcome, proof)? {
                    if value == goal.1 && self.outside(simple, depth - known.base)? == Some(goal.0) {
                        return Ok(Some(proof));
                    }
                }
                return Ok(None);
            }
            Form::Choice(choice) => choice,
        };
        if let Some(value) = self.forced(known, context, depth, &choice, outcome)? {
            let Some(answer) = self.forced_answer(known, context, depth, &choice, value, outcome, proof)? else { return Ok(None) };
            let Some(found) = self.proof_after(known, context, depth, &choice, value, outcome, proof, goal)? else { return Ok(None) };
            let statement = self.kernel.store.gives(choice.test, value)?;
            return self.add(Term::Let(Count::Erased, statement, answer, found)).map(Some);
        }
        let mut proofs = [proof; 2];
        for (index, value) in [true, false].into_iter().enumerate() {
            let Some(found) = self.proof_after(known, context, depth, &choice, value, outcome, proof, goal)? else { return Ok(None) };
            proofs[index] = found;
        }
        let simple = self.kernel.store.shift(goal.0, depth - known.base)?;
        let statement = self.kernel.store.gives(simple, goal.1)?;
        self.by_answers(&choice, proofs, statement).map(Some)
    }

    /// The same below the proof that the test of `choice` gave `value`. Either this answer says it, or what is left of the test does.
    #[expect(clippy::too_many_arguments, reason = "all of it is about one test")]
    fn proof_after(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, value: bool, outcome: bool, proof: TermId, goal: Answer) -> Elab<Option<TermId>> {
        let (inside, added) = self.enter_branch(known, context, depth, choice, value)?;
        let (moved, proof) = (self.below_one(choice)?, self.kernel.store.shift(proof, 1)?);
        let result = self.proof_below(known, inside, depth + 1, &moved, value, outcome, proof, goal);
        Self::leave_branch(known, added);
        result
    }

    #[expect(clippy::too_many_arguments, reason = "all of it is about one test")]
    fn proof_below(&mut self, known: &mut Learned, context: Context, depth: u32, choice: &Choice, value: bool, outcome: bool, proof: TermId, goal: Answer) -> Elab<Option<TermId>> {
        let answered = self.kernel.store.var(0)?;
        if let Some(found) = self.proof_of(known, context, depth, choice.test, value, answered, goal)? {
            return Ok(Some(found));
        }
        let rest = self.kernel.store.inst(choice.rest[usize::from(!value)], answered)?;
        let statement = self.kernel.store.gives(rest, outcome)?;
        let Some(left) = self.rest_of(depth, choice, value, outcome, proof, answered)? else { return Ok(None) };
        let inside = self.kernel.extend(context, Entry::plain(Count::Erased, statement))?;
        let (rest, own) = (self.kernel.store.shift(rest, 1)?, self.kernel.store.var(0)?);
        let Some(found) = self.proof_of(known, inside, depth + 1, rest, outcome, own, goal)? else { return Ok(None) };
        self.add(Term::Let(Count::Erased, statement, left, found)).map(Some)
    }

    // Stored tests

    /// Returns the test that a variable such as `ok` in `(let ((ok (and a b))) ...)` holds.
    fn stored_test(&mut self, context: Context, test: TermId) -> Elab<Option<TermId>> {
        let mut found = None;
        let mut test = test;
        while let Term::Var(index) = self.kernel.store.get(test)
            && let Some(value) = self.kernel.store.entry(context, index).and_then(|entry| entry.value)
        {
            test = self.kernel.store.shift(value, index + 1)?;
            found = Some(test);
        }
        Ok(found)
    }

    /// Returns the level of the variable that `test` is, or of the one that it is another name for.
    fn stored_level(&self, scope: &Scope, test: TermId) -> Option<u32> {
        match self.kernel.store.get(test) {
            Term::Var(index) => Some(self.original(scope, scope.depth - 1 - index)),
            _ => None,
        }
    }

    /// Finds out what the test in the variable `level` says for each outcome. The proofs become variables of `inside`, each a function of the proof of the outcome, and are added to `lemmas`.
    pub(super) fn describe_test(&mut self, inside: &mut Scope, level: u32, lemmas: &mut Vec<Lemma>) -> Elab<()> {
        let variable = self.kernel.store.var(inside.depth - 1 - level)?;
        let Some(test) = self.stored_test(inside.context, variable)? else { return Ok(()) };
        if !matches!(self.form_of(inside.context, test)?, Form::Choice(_)) {
            return Ok(());
        }
        for outcome in [true, false] {
            let variable = self.kernel.store.var(inside.depth - 1 - level)?;
            let given = self.kernel.store.gives(variable, outcome)?;
            let mut known = Learned::new(self.extend(inside, "", Entry::plain(Count::Erased, given))?);
            let Some(test) = self.stored_test(inside.context, variable)? else { return Ok(()) };
            let (test, proof) = (self.kernel.store.shift(test, 1)?, self.kernel.store.var(0)?);
            self.search(&mut known, test, outcome, proof)?;
            self.keep_facts(inside, level, outcome, given, known, lemmas)?;
        }
        Ok(())
    }

    /// Makes functions of the proofs in `known` that its useful answers need.
    fn keep_facts(&mut self, inside: &mut Scope, level: u32, outcome: bool, given: TermId, known: Learned, lemmas: &mut Vec<Lemma>) -> Elab<()> {
        let outside = inside.depth;
        let mut used = vec![false; known.lemmas.len()];
        for useful in &known.useful {
            let around = (useful.depth - known.base) as usize;
            for part in [useful.simple, useful.proof] {
                self.mark_used(part, 0, &mut used[..around], &mut HashSet::new());
            }
        }
        self.mark_needed(&known.lemmas, &mut used);
        let mut functions: Vec<Option<u32>> = Vec::with_capacity(used.len());
        for ((statement, proof), used) in known.lemmas.into_iter().zip(used) {
            if !used {
                functions.push(None);
                continue;
            }
            let moved = Moved { functions: &functions, outside, depth: inside.depth + 1 };
            let (statement, proof) = (self.out_of_proofs(statement, 0, &moved, &mut HashMap::new())?, self.out_of_proofs(proof, 0, &moved, &mut HashMap::new())?);
            let given = self.kernel.store.shift(given, inside.depth - outside)?;
            let statement = self.add(Term::Ret(Mode::Total, statement))?;
            let statement = self.add(Term::Pi(Count::Erased, given, statement))?;
            let proof = self.add(Term::Body(Mode::Total, proof))?;
            let proof = self.add(Term::Lam(Count::Erased, given, proof))?;
            functions.push(Some(inside.depth));
            *inside = self.extend(inside, "", Entry::plain(Count::Erased, statement))?;
            lemmas.push((statement, proof));
        }
        for useful in known.useful {
            let moved = Moved { functions: &functions[..(useful.depth - known.base) as usize], outside, depth: inside.depth + 1 };
            let (simple, proof) = (self.out_of_proofs(useful.simple, 0, &moved, &mut HashMap::new())?, self.out_of_proofs(useful.proof, 0, &moved, &mut HashMap::new())?);
            inside.stored.push(StoredFact { level, outcome, simple, value: useful.value, proof, depth: inside.depth + 1 });
        }
        Ok(())
    }

    /// Moves a term out of the proofs around it, which are functions now. `depth` is the number of binders inside of them.
    fn out_of_proofs(&mut self, term: TermId, depth: u32, places: &Moved<'_>, known: &mut HashMap<(TermId, u32), TermId>) -> Elab<TermId> {
        if self.kernel.store.free(term) <= depth {
            return Ok(term);
        }
        if let Some(result) = known.get(&(term, depth)) {
            return Ok(*result);
        }
        let shape = self.kernel.store.get(term);
        let result = if let Term::Var(index) = shape {
            let (index, count) = (index - depth, places.functions.len() as u32);
            if index == count {
                self.kernel.store.var(depth)?
            } else if index > count {
                let level = places.outside + count - index;
                self.kernel.store.var(depth + places.depth - 1 - level)?
            } else {
                let Some(level) = places.functions[(count - 1 - index) as usize] else { return Err(Refusal::Rule("a proof that is not there").into()) };
                let (function, given) = (self.kernel.store.var(depth + places.depth - 1 - level)?, self.kernel.store.var(depth)?);
                let arguments = self.argument_list(&[(Count::Erased, given)])?;
                self.add(Term::App(Mode::Total, function, arguments))?
            }
        } else {
            let mut parts = [term; 5];
            for (position, (part, below)) in shape.parts().iter().enumerate() {
                parts[position] = self.out_of_proofs(part, depth + below, places, known)?;
            }
            self.add(shape.with_parts(parts))?
        };
        known.insert((term, depth), result);
        Ok(result)
    }

    // Proofs around code

    /// Puts the proofs of a branch around its code.
    pub(super) fn with_proofs(&mut self, known: &Learned, body: Typed) -> Elab<Typed> {
        self.with_lemmas(known.scope.depth, &known.lemmas, body)
    }

    /// Puts proofs around `body`, as far as it uses them. `depth` is the number of variables around `body`.
    pub(super) fn with_lemmas(&mut self, depth: u32, lemmas: &[Lemma], body: Typed) -> Elab<Typed> {
        if lemmas.is_empty() {
            return Ok(body);
        }
        let mut body = Typed { term: self.resolve(body.term, depth)?, ty: self.resolve(body.ty, depth)?, mode: body.mode };
        // A type seldom has a proof in it. If it does, the proof takes the place of its variable.
        for (_, proof) in lemmas.iter().rev() {
            body.ty = self.kernel.store.inst(body.ty, *proof)?;
        }
        // A hole counts the variables around it, so they all stay if there is one left.
        let mut used = vec![self.is_open(body.term); lemmas.len()];
        self.mark_used(body.term, 0, &mut used, &mut HashSet::new());
        self.mark_needed(lemmas, &mut used);
        // All of them in one pass: taking out one variable at a time would walk through the whole branch for each of them.
        body.term = self.without_unused(body.term, 0, &used, &mut HashMap::new())?;
        for (index, (statement, proof)) in lemmas.iter().enumerate().rev() {
            if used[index] {
                let statement = self.without_unused(*statement, 0, &used[..index], &mut HashMap::new())?;
                let proof = self.without_unused(*proof, 0, &used[..index], &mut HashMap::new())?;
                body.term = self.add(Term::Let(Count::Erased, statement, proof, body.term))?;
            }
        }
        Ok(body)
    }

    /// Marks the proofs that the marked ones need.
    fn mark_needed(&self, lemmas: &[Lemma], used: &mut [bool]) {
        for (index, (statement, proof)) in lemmas.iter().enumerate().rev() {
            if used[index] {
                for part in [*statement, *proof] {
                    self.mark_used(part, 0, &mut used[..index], &mut HashSet::new());
                }
            }
        }
    }

    /// Marks which of the innermost variables around `term` it mentions. The last one of `used` is the innermost one, and `depth` is the number of binders inside of them.
    fn mark_used(&self, term: TermId, depth: u32, used: &mut [bool], seen: &mut HashSet<(TermId, u32)>) {
        if self.kernel.store.free(term) <= depth || !seen.insert((term, depth)) {
            return;
        }
        let shape = self.kernel.store.get(term);
        if let Term::Var(index) = shape {
            if let Some(position) = used.len().checked_sub(1 + (index - depth) as usize) {
                used[position] = true;
            }
            return;
        }
        for (part, below) in shape.parts().iter() {
            self.mark_used(part, depth + below, used, seen);
        }
    }

    /// Returns `term` without the variables that [`Definitions::mark_used`] did not mark.
    fn without_unused(&mut self, term: TermId, depth: u32, used: &[bool], known: &mut HashMap<(TermId, u32), TermId>) -> Elab<TermId> {
        if self.kernel.store.free(term) <= depth {
            return Ok(term);
        }
        if let Some(result) = known.get(&(term, depth)) {
            return Ok(*result);
        }
        let shape = self.kernel.store.get(term);
        let result = if let Term::Var(index) = shape {
            let inside = used.iter().rev().take((index - depth) as usize);
            let removed = inside.filter(|used| !**used).count() as u32;
            self.kernel.store.var(index - removed)?
        } else {
            let mut parts = [term; 5];
            for (position, (part, below)) in shape.parts().iter().enumerate() {
                parts[position] = self.without_unused(part, depth + below, used, known)?;
            }
            self.add(shape.with_parts(parts))?
        };
        known.insert((term, depth), result);
        Ok(result)
    }
}
