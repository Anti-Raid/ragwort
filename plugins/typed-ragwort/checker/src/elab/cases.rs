//! What the outcome of an `if` says about its test, as lemmas that the kernel checks once. Without them, each proof about a test would have to repeat how they are proven.
//!
//! They are about `(f (if p (first h) (second h)))`, where `f` gives a `Bool` and `h` is the proof of the answer of `p`:
//!
//! - **The answer:** if this gives an outcome, and `p` cannot give `#f` then, `p` gave `#t`. The same holds the other way round.
//! - **The rest:** if this gives an outcome, and `p` gave `#t`, then `(f (first h))` gives the outcome too.

use ragwort_typekernel::{Base, Count, Level, Mode, Term, TermId};

use super::{Definitions, Elab};

/// An `if` that decides a test.
#[derive(Clone, Copy, Debug)]
pub(super) struct Choice {
    pub(super) test: TermId,
    /// The branches, each below the proof of the answer.
    pub(super) branches: [TermId; 2],
    /// The variables that hold the branches as functions of that proof, for those that have one.
    pub(super) named: [Option<TermId>; 2],
    /// The type of the branches.
    pub(super) ty: TermId,
    /// What happens to the value of the `if`, as a function.
    pub(super) then: TermId,
    /// What is left of the whole test for each answer, below the proof of the answer.
    pub(super) rest: [TermId; 2],
    /// Whether the statements of the `if` say that the value of its test counts as true, and not that it is `#t`. The body of `not` is like that. The branches then use no proof.
    pub(super) is_plain: bool,
}

/// The levels of the lemmas, by [`Choice::is_plain`], the answer and the outcome.
#[derive(Clone, Debug, Default)]
pub(super) struct CaseLemmas {
    answer: [[[u32; 2]; 2]; 2],
    rest: [[[u32; 2]; 2]; 2],
}

/// The parameters of the lemmas.
const TYPE: u32 = 0;
const TEST: u32 = 1;
const FIRST: u32 = 2;
const THEN: u32 = 4;
const PROOF: u32 = 5;
const OTHER: u32 = 6;
const COUNT: u32 = 7;

impl Definitions {
    /// Returns the variable of a lemma with this level.
    fn parameter(&mut self, level: u32, depth: u32) -> Elab<TermId> {
        Ok(self.kernel.store.var(depth - 1 - level)?)
    }

    /// Returns a call with one argument, which is a proof if `count` is [`Count::Erased`].
    fn call_one(&mut self, function: TermId, count: Count, argument: TermId) -> Elab<TermId> {
        let arguments = self.argument_list(&[(count, argument)])?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    /// Adds the lemmas to the definitions.
    pub(super) fn define_cases(&mut self) -> Elab<()> {
        let mut lemmas = CaseLemmas::default();
        for is_plain in [false, true] {
            for value in [false, true] {
                for outcome in [false, true] {
                    let [plain, answer, result] = [is_plain, value, outcome].map(usize::from);
                    lemmas.answer[plain][answer][result] = self.define_case(is_plain, value, outcome, true)?;
                    lemmas.rest[plain][answer][result] = self.define_case(is_plain, value, outcome, false)?;
                }
            }
        }
        self.cases = Some(lemmas);
        Ok(())
    }

    /// Adds the lemma about the answer `value`, or about the rest after it.
    fn define_case(&mut self, is_plain: bool, value: bool, outcome: bool, is_answer: bool) -> Elab<u32> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let mut domains = vec![self.kernel.store.sort(Level::Type(0))?, bool_type];
        for (depth, answer) in [(2, true), (3, false)] {
            let ty = self.parameter(TYPE, depth)?;
            let test = self.parameter(TEST, depth)?;
            domains.push(if is_plain {
                ty
            } else {
                let given = self.kernel.store.gives(test, answer)?;
                let ty = self.parameter(TYPE, depth + 1)?;
                let result = self.add(Term::Ret(Mode::Total, ty))?;
                self.add(Term::Pi(Count::Erased, given, result))?
            });
        }
        let ty = self.parameter(TYPE, THEN)?;
        let result = self.add(Term::Ret(Mode::Total, bool_type))?;
        domains.push(self.add(Term::Pi(Count::Many, ty, result))?);
        let (test, proof) = (self.parameter(TEST, PROOF)?, self.kernel.store.var(0)?);
        let whole = self.case_of(PROOF, test, [proof, proof], is_plain)?;
        domains.push(self.kernel.store.gives(whole, outcome)?);
        let test = self.parameter(TEST, OTHER)?;
        let last = self.kernel.store.gives(test, value != is_answer)?;
        domains.push(if is_answer {
            let falsum = self.add(Term::False)?;
            let result = self.add(Term::Ret(Mode::Total, falsum))?;
            self.add(Term::Pi(Count::Erased, last, result))?
        } else {
            last
        });
        let (statement, body) = if is_answer {
            self.answer_lemma(value)?
        } else {
            self.rest_lemma(is_plain, value, outcome)?
        };
        let mut ty = self.add(Term::Ret(Mode::Total, statement))?;
        let mut term = self.add(Term::Body(Mode::Total, body))?;
        for domain in domains.into_iter().rev() {
            ty = self.add(Term::Pi(Count::Erased, domain, ty))?;
            term = self.add(Term::Lam(Count::Erased, domain, term))?;
        }
        let lemma = self.add(Term::The(ty, term))?;
        self.scope.context = self.kernel.define(self.scope.context, Count::Erased, lemma)?;
        self.scope.depth += 1;
        Ok(self.scope.depth - 1)
    }

    /// Returns `(f (if test (first h) (second h)))` below `depth` variables. `proofs` are what the branches get, each below the proof that the `if` itself gives them.
    fn case_of(&mut self, depth: u32, test: TermId, proofs: [TermId; 2], is_plain: bool) -> Elab<TermId> {
        let mut branches = [test; 2];
        for (level, (branch, proof)) in (FIRST..).zip(branches.iter_mut().zip(proofs)) {
            let own = self.parameter(level, depth + 1)?;
            *branch = if is_plain {
                own
            } else {
                self.call_one(own, Count::Erased, proof)?
            };
        }
        let [yes, no] = if is_plain {
            let bool_type = self.add(Term::Base(Base::Bool))?;
            [self.kernel.store.tested(bool_type, test, true)?, self.kernel.store.tested(bool_type, test, false)?]
        } else {
            [self.kernel.store.gives(test, true)?, self.kernel.store.gives(test, false)?]
        };
        let choice = self.add(Term::Ite(test, yes, branches[0], no, branches[1]))?;
        let ty = self.parameter(TYPE, depth)?;
        let choice = self.add(Term::The(ty, choice))?;
        let then = self.parameter(THEN, depth)?;
        self.call_one(then, Count::Many, choice)
    }

    /// Returns the statement and the proof of the lemma about the answer. The last parameter says that the other answer is impossible.
    fn answer_lemma(&mut self, value: bool) -> Elab<(TermId, TermId)> {
        let test = self.parameter(TEST, COUNT)?;
        let statement = self.kernel.store.gives(test, value)?;
        let wanted = self.kernel.store.shift(statement, 1)?;
        let (other, answered) = (self.parameter(OTHER, COUNT + 1)?, self.kernel.store.var(0)?);
        let falsum = self.call_one(other, Count::Erased, answered)?;
        let absurd = self.add(Term::Absurd(wanted, falsum))?;
        let [first, second] = if value { [answered, absurd] } else { [absurd, answered] };
        let (yes, no) = (self.kernel.store.gives(test, true)?, self.kernel.store.gives(test, false)?);
        let proof = self.add(Term::Ite(test, yes, first, no, second))?;
        Ok((statement, self.add(Term::The(statement, proof))?))
    }

    /// Returns the statement and the proof of the lemma about the rest. The last parameter is the proof of the answer.
    ///
    /// The answer cannot just take the place of the test, since the branches need a proof about the test itself. So the proof goes over a claim about all `x`: if the test is equal to `x`, then the `if` with
    /// `x` as its test gives the outcome. This holds for the test itself, and so for the answer.
    fn rest_lemma(&mut self, is_plain: bool, value: bool, outcome: bool) -> Elab<(TermId, TermId)> {
        let (test, answered, own) = (self.parameter(TEST, COUNT)?, self.parameter(OTHER, COUNT)?, self.kernel.store.var(0)?);
        let whole = self.case_of(COUNT, test, [own, own], is_plain)?;
        let given = self.kernel.store.gives(whole, outcome)?;
        let proof = self.parameter(PROOF, COUNT)?;
        let proof = self.add(Term::The(given, proof))?;
        // Below `x` and the proof that the test is equal to it
        let proofs = [self.answered(test, true)?, self.answered(test, false)?];
        let variable = self.kernel.store.var(1)?;
        let open = self.case_of(COUNT + 2, variable, proofs, is_plain)?;
        let claim = self.claim(test, open, outcome)?;
        let start = self.claimed(claim, test, proof)?;
        let answer = self.kernel.store.bool(value)?;
        let target = self.kernel.store.call(claim, &[answer])?;
        let moved = self.add(Term::Down(target, start, answered))?;
        let proof = self.call_one(moved, Count::Erased, answered)?;
        let mut branch = self.parameter(FIRST + u32::from(!value), COUNT)?;
        if !is_plain {
            branch = self.call_one(branch, Count::Erased, answered)?;
        }
        let then = self.parameter(THEN, COUNT)?;
        let rest = self.call_one(then, Count::Many, branch)?;
        let statement = self.kernel.store.gives(rest, outcome)?;
        Ok((statement, self.add(Term::The(statement, proof))?))
    }

    /// Returns the claim as a function of `x`. `open` is below `x` and the proof that `test` is equal to it.
    fn claim(&mut self, test: TermId, open: TermId, outcome: bool) -> Elab<TermId> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let (test, answer) = (self.kernel.store.shift(test, 1)?, self.kernel.store.var(0)?);
        let is_answer = self.add(Term::Eq(bool_type, test, answer))?;
        let statement = self.kernel.store.gives(open, outcome)?;
        let statement = self.add(Term::Ret(Mode::Total, statement))?;
        let statement = self.add(Term::Pi(Count::Erased, is_answer, statement))?;
        let statement = self.add(Term::Body(Mode::Total, statement))?;
        self.add(Term::Lam(Count::Many, bool_type, statement))
    }

    /// Returns the proof of the claim for the test itself.
    fn claimed(&mut self, claim: TermId, test: TermId, proof: TermId) -> Elab<TermId> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let proof = self.kernel.store.shift(proof, 1)?;
        let proof = self.add(Term::Body(Mode::Total, proof))?;
        let is_itself = self.add(Term::Eq(bool_type, test, test))?;
        let proof = self.add(Term::Lam(Count::Erased, is_itself, proof))?;
        let ty = self.kernel.store.call(claim, &[test])?;
        self.add(Term::The(ty, proof))
    }

    /// Returns the proof that `test` gave `value`, below a variable, the proof that `test` is equal to it, and the proof that the variable is `value`.
    fn answered(&mut self, test: TermId, value: bool) -> Elab<TermId> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let (test, variable) = (self.kernel.store.shift(test, 4)?, self.kernel.store.var(0)?);
        let is_equal = self.add(Term::Eq(bool_type, test, variable))?;
        let is_equal = self.add(Term::Body(Mode::Total, is_equal))?;
        let family = self.add(Term::Lam(Count::Many, bool_type, is_equal))?;
        let value = self.kernel.store.bool(value)?;
        let statement = self.kernel.store.call(family, &[value])?;
        let (equal, proof) = (self.kernel.store.var(1)?, self.kernel.store.var(0)?);
        self.add(Term::Down(statement, equal, proof))
    }

    // Uses of the lemmas

    /// Returns the proof that the test of `choice` gave `value`. `proof` says that the whole test gave `outcome`, and `other` is a function that turns a proof of the other answer into one of `False`.
    pub(super) fn answer_of(&mut self, depth: u32, choice: &Choice, value: bool, outcome: bool, proof: TermId, other: TermId) -> Elab<Option<TermId>> {
        let Some(level) = self.cases.as_ref().map(|cases| cases.answer[usize::from(choice.is_plain)][usize::from(value)][usize::from(outcome)]) else { return Ok(None) };
        self.use_lemma(depth, level, choice, proof, other).map(Some)
    }

    /// Returns the proof that what is left of the whole test gives `outcome`, where `answered` says that the test of `choice` gave `value`.
    pub(super) fn rest_of(&mut self, depth: u32, choice: &Choice, value: bool, outcome: bool, proof: TermId, answered: TermId) -> Elab<Option<TermId>> {
        let Some(level) = self.cases.as_ref().map(|cases| cases.rest[usize::from(choice.is_plain)][usize::from(value)][usize::from(outcome)]) else { return Ok(None) };
        self.use_lemma(depth, level, choice, proof, answered).map(Some)
    }

    /// Returns a branch as a function of the proof of the answer.
    pub(super) fn branch_of(&mut self, choice: &Choice, index: usize) -> Elab<TermId> {
        let given = self.kernel.store.gives(choice.test, index == 0)?;
        let body = self.add(Term::Body(Mode::Total, choice.branches[index]))?;
        self.add(Term::Lam(Count::Erased, given, body))
    }

    fn use_lemma(&mut self, depth: u32, level: u32, choice: &Choice, proof: TermId, last: TermId) -> Elab<TermId> {
        let mut branches = choice.branches;
        for (index, branch) in branches.iter_mut().enumerate() {
            *branch = if choice.is_plain {
                // No branch of such an `if` uses its proof.
                let done = self.kernel.store.done();
                self.kernel.store.inst(*branch, done)?
            } else if let Some(name) = choice.named[index] {
                name
            } else {
                self.branch_of(choice, index)?
            };
        }
        let arguments = [choice.ty, choice.test, branches[0], branches[1], choice.then, proof, last].map(|argument| (Count::Erased, argument));
        let arguments = self.argument_list(&arguments)?;
        let lemma = self.parameter(level, depth)?;
        self.add(Term::App(Mode::Total, lemma, arguments))
    }
}
