//! `if`, and what its branches learn from the test.
//!
//! In `(if (int? x) a b)`, `a` may use `x` as an `Int`. The kernel asks for a proof each time, and gets the statement that the `if` proves in `a`: the test is true.
//! A test made of `and`, `or`, `not` and `if` becomes several `if`s with one simple test each, so that each branch sees all the facts that hold there. A branch that
//! is reached from several places becomes a procedure without arguments, so its code exists once.

use ragwort_typekernel::{Base, Refusal, TermId as Type};

use crate::builtins::Operation;
use crate::term::{Literal, Span, Term, TermId, VarId};
use crate::ty::{Prim, TyKind};

use super::code::{CodeId, Expr, ListTest};
use super::terms::Want;
use super::types::{Shape, Structs};
use super::{Elaborator, Global, Step};

/// What a test says about a variable. It holds in one branch.
#[derive(Clone, Copy, Debug)]
pub(super) struct Fact {
    var: VarId,
    /// The variable as the test uses it.
    value: CodeId,
    ty: Type,
    /// The variable for the proof.
    proof: VarId,
    /// The test, if it was one of a list.
    list_test: Option<ListTest>,
}

/// Where a program goes on after a test.
#[derive(Clone, Debug)]
enum Branch {
    Term(TermId),
    /// Calls the procedure in this variable.
    Jump(VarId),
    /// Goes on with another test.
    Test(TermId, Box<Branch>, Box<Branch>),
}

/// The parts of a test that is made of other tests.
enum Parts {
    Not(TermId),
    /// `None` stands for a true value, as in `(or test other)`.
    If(TermId, Option<TermId>, TermId),
    Simple,
}

impl Elaborator<'_> {
    pub(super) fn condition(&mut self, test: TermId, then: TermId, other: TermId, want: Want, span: Span) -> Step<CodeId> {
        let places = self.places(test);
        for (term, count) in [(then, places.0), (other, places.1)] {
            if count == 0 {
                // Its mistakes are reported even though it never runs.
                self.visit(term, want)?;
            }
        }
        self.test(test, Branch::Term(then), Branch::Term(other), want, span)
    }

    /// Puts a branch into a procedure if it is reached from several places.
    fn share(&mut self, branch: Branch, count: u32, want: Want, span: Span, shared: &mut Vec<(VarId, CodeId)>) -> Step<Branch> {
        if count < 2 || matches!(branch, Branch::Jump(_)) {
            return Ok(branch);
        }
        let body = self.branch(branch, want, span)?;
        let ty = Structs::function(&mut self.kernel.store, &[], self.code.ty(body))?;
        let var = self.code.new_var(Some(ty), false);
        let procedure = self.code.add(Expr::Lambda { params: Vec::new(), body }, ty, span);
        shared.push((var, procedure));
        Ok(Branch::Jump(var))
    }

    fn with_shared(&mut self, shared: Vec<(VarId, CodeId)>, mut code: CodeId, span: Span) -> CodeId {
        for (var, procedure) in shared.into_iter().rev() {
            code = self.let_(var, procedure, code, span);
        }
        code
    }

    fn branch(&mut self, branch: Branch, want: Want, span: Span) -> Step<CodeId> {
        match branch {
            Branch::Term(term) => self.visit(term, want),
            Branch::Jump(var) => {
                let callee = self.local(var, span)?;
                let ty = match self.shape(self.code.ty(callee)) {
                    Shape::Function(_, result) => result,
                    _ => self.code.ty(callee),
                };
                Ok(self.code.add(Expr::Call { callee, args: Vec::new() }, ty, span))
            }
            Branch::Test(test, then, other) => self.test(test, *then, *other, want, span),
        }
    }

    /// Returns the parts of a test. `(or a b)` arrives as `(let ((t a)) (if t t b))`, whose `t` is not needed here.
    fn parts(&self, test: TermId) -> Parts {
        let module = self.module;
        match module.term(test) {
            Term::If { test, then, other } => Parts::If(*test, Some(*then), *other),
            Term::Let(bindings, body) => {
                if let [binding] = bindings.as_slice()
                    && binding.ty.is_none()
                    && let Term::If { test, then, other } = module.term(*body)
                    && let (Term::Local(tested), Term::Local(result)) = (module.term(*test), module.term(*then))
                    && *tested == binding.var
                    && *result == binding.var
                    && module.vars[binding.var.0 as usize].hidden
                {
                    return Parts::If(binding.value, None, *other);
                }
                Parts::Simple
            }
            Term::Call(callee, args) => match (module.term(*callee), args.as_slice()) {
                (Term::Builtin(id), [arg]) if self.builtins.get(*id).operation == Some(Operation::Not) => Parts::Not(*arg),
                _ => Parts::Simple,
            },
            _ => Parts::Simple,
        }
    }

    /// Returns the value of a literal as a test.
    fn constant(&self, term: Option<TermId>) -> Option<bool> {
        let Some(term) = term else { return Some(true) };
        match self.module.term(term) {
            Term::Literal(literal) => Some(!literal.is_false()),
            Term::WasFalse(_) => Some(false),
            _ => None,
        }
    }

    /// Elaborates `(and test then)` where the test may give a false value other than `#f`, so that value has to be kept.
    pub(super) fn and(&mut self, test: TermId, then: TermId, want: Want, span: Span) -> Step<CodeId> {
        let value = self.visit(test, Want::Infer)?;
        let ty = self.code.ty(value);
        let var = self.code.new_var(None, false);
        self.code.bind(var, ty);
        self.note_test(var, value);
        let tested = self.local(var, span)?;
        let proof = self.code.new_var(None, false);
        let (yes, no) = self.facts_of(tested, proof)?;
        let known = self.facts.len();
        self.facts.extend(yes);
        let then = self.visit(then, want)?;
        self.facts.truncate(known);
        let other = self.local(var, span)?;
        let other = self.fit(other, want)?;
        let proof = if yes.is_some() || no.is_some() {
            Some(proof)
        } else {
            None
        };
        let body = self.branches(tested, proof, then, other, span)?;
        Ok(self.let_(var, value, body, span))
    }

    /// Returns whether a test that turns out as `outcome` proves that `#f` is the value of the `and` around it. That is so if each simple test on the way there gives a
    /// `Bool`, or is under a `not`, which gives a new `#f`.
    pub(super) fn is_exact(&self, test: TermId, outcome: bool) -> bool {
        match self.parts(test) {
            Parts::Not(inner) => self.is_exact(inner, !outcome),
            Parts::If(first, then, other) => {
                let mut exact = true;
                for (next, came) in [(then, true), (Some(other), false)] {
                    exact &= match (self.constant(next), next) {
                        (Some(value), _) if value != outcome => true,
                        (Some(_), Some(next)) if !outcome && !self.is_plain_false(next) => false,
                        (Some(_), _) => self.is_exact(first, came),
                        (None, Some(next)) => self.is_exact(next, outcome),
                        (None, None) => true,
                    };
                }
                exact
            }
            Parts::Simple => outcome || self.gives_bool(test),
        }
    }

    fn is_bool(&self, ty: Type) -> bool {
        self.shape(ty) == Shape::Base(Base::Bool)
    }

    fn is_plain_false(&self, term: TermId) -> bool {
        matches!(self.module.term(term), Term::WasFalse(_) | Term::Literal(Literal::Bool(false)))
    }

    /// Returns whether the value is a `Bool`, as far as that can be seen without elaborating it. Every test that says something about a variable can be seen.
    fn gives_bool(&self, term: TermId) -> bool {
        let module = self.module;
        match module.term(term) {
            Term::Literal(literal) => matches!(literal, Literal::Bool(_)),
            Term::Local(var) => self.code.var_type(*var).is_some_and(|ty| self.is_bool(ty)),
            Term::Call(callee, _) => match module.term(*callee) {
                Term::Builtin(id) => match self.types.kind(self.builtins.get(*id).scheme.body) {
                    TyKind::Fn(signature) => Structs::base_of_kind(self.types.kind(signature.ret)) == Some(Base::Bool),
                    _ => false,
                },
                Term::Global(global) => match self.globals[global.0 as usize] {
                    Global::Test(_) => true,
                    Global::Variable(ty) => matches!(self.shape(ty), Shape::Function(_, result) if self.is_bool(result)),
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        }
    }

    /// Returns from how many places a test goes to its first branch, and to its second.
    fn places(&self, test: TermId) -> (u32, u32) {
        match self.parts(test) {
            Parts::Not(inner) => {
                let (yes, no) = self.places(inner);
                (no, yes)
            }
            Parts::If(first, then, other) => {
                let (yes, no) = self.places(first);
                let (then, other) = (self.places_after(then, yes), self.places_after(Some(other), no));
                (then.0 + other.0, then.1 + other.1)
            }
            Parts::Simple => (1, 1),
        }
    }

    /// Does the same for a test that is itself reached from `count` places.
    fn places_after(&self, test: Option<TermId>, count: u32) -> (u32, u32) {
        match (self.constant(test), test) {
            (Some(true), _) => (count, 0),
            (Some(false), _) => (0, count),
            (None, Some(test)) if count > 0 => self.places(test),
            _ => (0, 0),
        }
    }

    fn test(&mut self, test: TermId, then: Branch, other: Branch, want: Want, span: Span) -> Step<CodeId> {
        if self.depth == Self::MAX_DEPTH {
            return Err(Refusal::Limit.into());
        }
        self.depth += 1;
        let result = self.test_inside(test, then, other, want, span);
        self.depth -= 1;
        result
    }

    fn test_inside(&mut self, test: TermId, then: Branch, other: Branch, want: Want, span: Span) -> Step<CodeId> {
        match self.parts(test) {
            Parts::Not(inner) => self.test(inner, other, then, want, span),
            Parts::If(first, second, third) => {
                let places = self.places(first);
                let mut shared = Vec::new();
                // A branch that both ways reach is shared here. If only one does, what `first` says there still holds in the branch.
                let (yes, no) = (self.places_after(second, places.0), self.places_after(Some(third), places.1));
                let mut then = then;
                if yes.0 > 0 && no.0 > 0 {
                    then = self.share(then, 2, want, span, &mut shared)?;
                }
                let mut other = other;
                if yes.1 > 0 && no.1 > 0 {
                    other = self.share(other, 2, want, span, &mut shared)?;
                }
                let mut next = Vec::with_capacity(2);
                for (term, count) in [(second, places.0), (Some(third), places.1)] {
                    let branch = match (self.constant(term), term) {
                        (Some(true), _) | (None, None) => then.clone(),
                        (Some(false), _) => other.clone(),
                        (None, Some(term)) => Branch::Test(term, Box::new(then.clone()), Box::new(other.clone())),
                    };
                    next.push(self.share(branch, count, want, span, &mut shared)?);
                }
                let no = next.pop().unwrap_or(other);
                let yes = next.pop().unwrap_or(then);
                let code = self.test(first, yes, no, want, span)?;
                Ok(self.with_shared(shared, code, span))
            }
            Parts::Simple => {
                let code = self.visit(test, Want::Infer)?;
                let proof = self.code.new_var(None, false);
                let (yes, no) = self.facts_of(code, proof)?;
                let known = self.facts.len();
                self.facts.extend(yes);
                let then = self.branch(then, want, span)?;
                self.facts.truncate(known);
                self.facts.extend(no);
                let other = self.branch(other, want, span)?;
                self.facts.truncate(known);
                let proof = if yes.is_some() || no.is_some() {
                    Some(proof)
                } else {
                    None
                };
                self.branches(code, proof, then, other, span)
            }
        }
    }

    /// Returns what a test says if it is true, and if it is false.
    fn facts_of(&mut self, test: CodeId, proof: VarId) -> Step<(Option<Fact>, Option<Fact>)> {
        Ok(match self.code.expr(test).clone() {
            Expr::IsBase { value, narrow, .. } | Expr::IsStruct { value, narrow, .. } | Expr::IsPair { value, narrow, .. } => (self.fact(value, narrow, proof), None),
            Expr::IsNil { value } => match self.shape(self.code.ty(value)) {
                Shape::Nullable(inner) => (None, self.fact(value, inner, proof)),
                _ => (None, None),
            },
            Expr::TestList { value, test } => {
                let list = self.code.ty(value);
                let Shape::List(item) = self.shape(list) else { return Ok((None, None)) };
                let (null, pair) = (self.base(Structs::base_of(Prim::Null))?, Structs::pair(&mut self.kernel.store, item, list)?);
                let (mut empty, mut other) = (self.fact(value, null, proof), self.fact(value, pair, proof));
                for fact in [&mut empty, &mut other].into_iter().flatten() {
                    fact.list_test = Some(test);
                }
                match test {
                    ListTest::Null => (empty, other),
                    ListTest::Pair => (other, empty),
                }
            }
            // A variable that holds the result of a test tells the same.
            Expr::Local(var) => match self.tests.get(&var) {
                Some(test) => self.facts_of(*test, proof)?,
                None => (None, None),
            },
            _ => (None, None),
        })
    }

    /// Returns the fact that the variable in `value` has the type `ty`, if that is narrower than what is known.
    fn fact(&self, value: CodeId, ty: Type, proof: VarId) -> Option<Fact> {
        if !self.is_total(value) {
            return None;
        }
        let mut inner = value;
        while let Expr::Widen(code) | Expr::Narrow { value: code, .. } | Expr::NarrowList { value: code, .. } = self.code.expr(inner) {
            inner = *code;
        }
        let Expr::Local(var) = self.code.expr(inner) else { return None };
        let known = match self.fact_about(*var) {
            Some(fact) => fact.ty,
            None => self.code.var_type(*var)?,
        };
        if known == ty || !self.structs.fits(&self.kernel.store, ty, known) {
            return None;
        }
        Some(Fact { var: *var, value, ty, proof, list_test: None })
    }

    fn fact_about(&self, var: VarId) -> Option<Fact> {
        self.facts.iter().rev().find(|fact| fact.var == var).copied()
    }

    /// Returns the code for a variable, as one of the narrowest type that is known where it stands.
    pub(super) fn narrowed(&mut self, var: VarId, span: Span) -> Option<CodeId> {
        let fact = self.fact_about(var)?;
        let expr = match fact.list_test {
            Some(test) => Expr::NarrowList { value: fact.value, proof: fact.proof, test },
            None => Expr::Narrow { value: fact.value, proof: fact.proof },
        };
        Some(self.code.add(expr, fact.ty, span))
    }

    /// Returns whether running the code always gives the same value without an effect, as far as the kernel sees it. Only such code can be the subject of a proof.
    pub(super) fn is_total(&self, code: CodeId) -> bool {
        match self.code.expr(code) {
            Expr::Literal(_) => true,
            Expr::Local(var) => self.code.is_fixed(*var),
            Expr::IsBase { value, .. } | Expr::IsNil { value } | Expr::IsStruct { value, .. } | Expr::IsPair { value, .. } | Expr::TestList { value, .. } | Expr::NarrowList { value, .. } => {
                self.is_total(*value)
            }
            Expr::Widen(value) => match self.shape(self.code.ty(code)) {
                Shape::Base(_) => self.is_total(*value),
                Shape::Nullable(inner) => matches!(self.shape(inner), Shape::Base(_)) && self.is_total(*value),
                _ => false,
            },
            // An `Any` does not say what the fields of a struct or a pair hold, so using it as one is a program for the kernel.
            Expr::Narrow { value, .. } => {
                let has_fields = matches!(self.shape(self.code.ty(code)), Shape::Struct(_) | Shape::List(_) | Shape::Pair(..));
                let was_any = self.shape(self.code.ty(*value)) == Shape::Base(Base::Any);
                !(has_fields && was_any) && self.is_total(*value)
            }
            _ => false,
        }
    }

    /// Notes that a variable holds the result of a test, whose facts then hold where the variable is true.
    pub(super) fn note_test(&mut self, var: VarId, value: CodeId) {
        let is_test = matches!(self.code.expr(value), Expr::IsBase { .. } | Expr::IsNil { .. } | Expr::IsStruct { .. } | Expr::IsPair { .. } | Expr::TestList { .. });
        if is_test && self.code.is_fixed(var) && self.is_total(value) {
            self.tests.insert(var, value);
        }
    }

    /// Returns the basic type for which the library procedure is exactly the test.
    pub(super) fn tested_base(&self, id: crate::builtins::BuiltinId) -> Option<Base> {
        let Some(crate::narrow::Test::Kinds { yes, sure, .. }) = self.builtins.get(id).test else { return None };
        let kinds = self.types.kinds(yes);
        // `real?` is true only for some of the numbers.
        if kinds.without(crate::ty::Kinds::OTHER) != kinds || kinds != sure {
            return None;
        }
        Structs::base_of_kind(self.types.kind(yes))
    }
}
