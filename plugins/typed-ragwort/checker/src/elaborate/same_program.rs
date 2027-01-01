//! Checks that an elaborated program is still the one in the source.
//!
//! The kernel checks types only. If the elaborator exchanged two `Int` arguments, the types would still be right and the results wrong. So this goes through the
//! source and the elaborated program at the same time, and refuses every difference that it does not know. It uses nothing that finds types or rewrites programs.
//!
//! These differences are allowed:
//! - Casts, which change no value.
//! - `(and a b)` keeps the false value of `a` in a variable, or gives `#f` if `a` is a `Bool`.
//! - A dropped value, as in `(begin a b)`, may become `#<void>`.
//! - A test made of `and`, `or`, `not` and `if` may be several `if`s. A branch may be in a procedure without arguments that several places call.
//! - Arithmetic has two arguments at a time. `>`, `<=` and `>=` are made of `<` and `=`.
//! - A named `let` is a procedure that calls itself.
//! - A library procedure that is used as a value is a procedure that calls it with its arguments in the same order.

use std::collections::{HashMap, HashSet};

use ragwort_typekernel::{Base, Lit, NumOp, NumRow, Term as KernelTerm};

use crate::builtins::{BuiltinId, Builtins};
use crate::term::{Binding, FieldDecl, GlobalId, Item, Lambda, Literal, Module, Span, Term, TermId, TypeDecl, VarId};
use crate::ty::Prim;

use super::Elaborated;
use super::code::{CodeId, Expr, ListTest};
use super::types::{Shape, Structs};

/// Where the two programs differ.
#[derive(Clone, Copy, Debug)]
pub(super) struct Difference(pub Span);

type Same = Result<(), Difference>;

/// What happens to a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Use {
    Needed,
    Dropped,
}

/// An argument in the source, or the parameter that stands for it where a library procedure is used as a value.
#[derive(Clone, Copy, Debug)]
enum Arg {
    Term(TermId),
    Var(VarId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct GoalId(u32);

/// What the source does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Goal {
    Run(TermId, Use),
    /// Goes on with the first goal if the term is true, and otherwise with the second.
    Test(TermId, GoalId, GoalId),
}

/// How far the comparison of a procedure for a branch is.
#[derive(Clone, Copy, Debug)]
enum Progress {
    New(CodeId),
    /// A call now would be a call of itself.
    Started,
    Done(GoalId),
}

pub(super) struct Comparison<'a> {
    module: &'a Module,
    builtins: &'a Builtins,
    done: &'a Elaborated,
    /// Equal goals have equal numbers.
    goals: Vec<Goal>,
    goal_ids: HashMap<Goal, GoalId>,
    /// The procedures for branches.
    branches: HashMap<VarId, Progress>,
    /// The loops whose result nothing uses. Their calls may give `#<void>`.
    dropped_loops: HashSet<VarId>,
}

impl<'a> Comparison<'a> {
    pub fn new(module: &'a Module, builtins: &'a Builtins, done: &'a Elaborated) -> Self {
        Self { module, builtins, done, goals: Vec::new(), goal_ids: HashMap::new(), branches: HashMap::new(), dropped_loops: HashSet::new() }
    }

    /// Compares all items. A top-level expression may be missing, since untyped code is not elaborated.
    pub fn check(mut self) -> Same {
        let mut items = self.done.items.iter().peekable();
        for (item, index) in self.module.items.iter().zip(0..) {
            let found = items.next_if(|done| done.item == index);
            match (item, found) {
                (Item::Define { global, value, span, .. }, Some(done)) => match self.done.code.expr(done.code) {
                    Expr::SetGlobal(target, code) if target == global => self.value(*value, *code)?,
                    _ => return Err(Difference(*span)),
                },
                (Item::Expr { term: Ok(term), .. }, Some(done)) => {
                    let used = if self.done.kernel.store.get(self.done.code.ty(done.code)) == KernelTerm::Base(Base::Void) {
                        Use::Dropped
                    } else {
                        Use::Needed
                    };
                    self.run(*term, used, done.code)?;
                }
                (Item::Define { span, .. }, None) => return Err(Difference(*span)),
                (_, None) => {}
                (_, Some(done)) => return Err(Difference(done.span)),
            }
        }
        match items.next() {
            Some(done) => Err(Difference(done.span)),
            None => Ok(()),
        }
    }

    fn goal(&mut self, goal: Goal) -> GoalId {
        if let Some(id) = self.goal_ids.get(&goal) {
            return *id;
        }
        let id = GoalId(self.goals.len() as u32);
        self.goals.push(goal);
        self.goal_ids.insert(goal, id);
        id
    }

    fn is_builtin(&self, term: TermId, name: &str) -> bool {
        matches!(self.module.term(term), Term::Builtin(id) if self.builtins.get(*id).name == name)
    }

    /// Returns the code without its casts.
    fn bare(&self, mut code: CodeId) -> CodeId {
        while let Expr::Widen(inner) | Expr::Convert(inner) | Expr::Narrow { value: inner, .. } | Expr::NarrowList { value: inner, .. } = self.done.code.expr(code) {
            code = *inner;
        }
        code
    }

    fn require(&self, same: bool, term: TermId) -> Same {
        if same {
            Ok(())
        } else {
            Err(self.differ(term))
        }
    }

    fn differ(&self, term: TermId) -> Difference {
        Difference(self.module.span(term))
    }

    /// Returns whether the elaborator made the variable.
    fn is_made(&self, var: VarId) -> bool {
        var.0 as usize >= self.module.vars.len()
    }

    // Tests and branches

    /// Checks that `code` does what `goal` says. `place` is the term to report.
    fn reach(&mut self, goal: GoalId, code: CodeId, place: TermId) -> Same {
        let code = self.bare(code);
        if let Expr::Let { var, value, body } = self.done.code.expr(code)
            && self.is_made(*var)
            && let Expr::Lambda { params, body: branch } = self.done.code.expr(*value)
            && params.is_empty()
        {
            self.branches.insert(*var, Progress::New(*branch));
            self.reach(goal, *body, place)?;
            // Without this, a branch that nothing calls would be unnoticed.
            return self.require(matches!(self.branches.get(var), Some(Progress::Done(_))), place);
        }
        if let Expr::Call { callee, args } = self.done.code.expr(code)
            && let Expr::Local(var) = self.done.code.expr(self.bare(*callee))
            && let Some(progress) = self.branches.get(var).copied()
        {
            self.require(args.is_empty(), place)?;
            return match progress {
                Progress::Done(compared) => self.require(compared == goal, place),
                Progress::Started => Err(self.differ(place)),
                Progress::New(branch) => {
                    self.branches.insert(*var, Progress::Started);
                    self.reach(goal, branch, place)?;
                    self.branches.insert(*var, Progress::Done(goal));
                    Ok(())
                }
            };
        }
        match self.goals[goal.0 as usize] {
            Goal::Run(term, used) => self.run(term, used, code),
            Goal::Test(term, then, other) => self.test(term, then, other, code),
        }
    }

    fn test(&mut self, term: TermId, then: GoalId, other: GoalId, code: CodeId) -> Same {
        let module = self.module;
        match module.term(term) {
            Term::Call(callee, args) if args.len() == 1 && self.is_builtin(*callee, "not") => {
                let goal = self.goal(Goal::Test(args[0], other, then));
                self.reach(goal, code, term)
            }
            Term::If { test, then: second, other: third } => {
                let (yes, no) = (self.after(*second, then, other), self.after(*third, then, other));
                let goal = self.goal(Goal::Test(*test, yes, no));
                self.reach(goal, code, term)
            }
            // `(or value other)`. No other place can see its variable.
            Term::Let(bindings, body)
                if let [Binding { var, value, .. }] = bindings.as_slice()
                    && module.vars[var.0 as usize].hidden
                    && let Term::If { test, then: second, other: third } = module.term(*body)
                    && self.is_local(*test, *var)
                    && self.is_local(*second, *var)
                    && !matches!(self.done.code.expr(code), Expr::Let { var: bound, .. } if bound == var) =>
            {
                let no = self.after(*third, then, other);
                let goal = self.goal(Goal::Test(*value, then, no));
                self.reach(goal, code, term)
            }
            _ => {
                let Expr::If { test, then: first, other: second, .. } = self.done.code.expr(code) else { return Err(self.differ(term)) };
                self.value(term, *test)?;
                // The code for that goal is `#f`, so the test must not give another false value.
                self.require(!self.is_kept(other) || self.has_bool(*test), term)?;
                self.reach(then, *first, term)?;
                self.reach(other, *second, term)
            }
        }
    }

    /// Returns the goal for a test in a branch of another test. A constant leads to one of the two goals.
    fn after(&mut self, term: TermId, then: GoalId, other: GoalId) -> GoalId {
        match self.module.term(term) {
            // The value of an `and` around this is `#nil` for `#nil`, not `#f`.
            Term::Literal(literal) if literal.is_false() => match literal {
                Literal::Bool(_) => other,
                _ if self.is_kept(other) => self.goal(Goal::Run(term, Use::Needed)),
                _ => other,
            },
            Term::WasFalse(_) => other,
            Term::Literal(_) => then,
            _ => self.goal(Goal::Test(term, then, other)),
        }
    }

    /// Returns whether the goal is to give the false value that a test gave.
    fn is_kept(&self, goal: GoalId) -> bool {
        match self.goals[goal.0 as usize] {
            Goal::Run(term, Use::Needed) => matches!(self.module.term(term), Term::WasFalse(_)),
            _ => false,
        }
    }

    fn has_bool(&self, code: CodeId) -> bool {
        self.done.kernel.store.get(self.done.code.ty(code)) == KernelTerm::Base(Base::Bool)
    }

    fn is_local(&self, term: TermId, var: VarId) -> bool {
        matches!(self.module.term(term), Term::Local(found) if *found == var)
    }

    // Terms

    fn value(&mut self, term: TermId, code: CodeId) -> Same {
        self.run(term, Use::Needed, code)
    }

    fn arg(&mut self, arg: Arg, code: CodeId, place: TermId) -> Same {
        match arg {
            Arg::Term(term) => self.value(term, code),
            Arg::Var(var) => self.require(self.is_var(code, var), place),
        }
    }

    fn args(&mut self, args: &[Arg], codes: &[CodeId], place: TermId) -> Same {
        self.require(args.len() == codes.len(), place)?;
        for (arg, code) in args.iter().zip(codes) {
            self.arg(*arg, *code, place)?;
        }
        Ok(())
    }

    fn values(&mut self, terms: &[TermId], codes: &[CodeId], place: TermId) -> Same {
        self.require(terms.len() == codes.len(), place)?;
        for (term, code) in terms.iter().zip(codes) {
            self.value(*term, *code)?;
        }
        Ok(())
    }

    fn run(&mut self, term: TermId, used: Use, code: CodeId) -> Same {
        let (module, done) = (self.module, self.done);
        let code = self.bare(code);
        match module.term(term) {
            Term::If { test, then, other }
                if matches!(module.term(*other), Term::WasFalse(_))
                    && let Expr::Let { var, value, body } = done.code.expr(code)
                    && self.is_made(*var)
                    && let Expr::If { test: tested, then: first, other: second, .. } = done.code.expr(self.bare(*body))
                    && self.is_var(*tested, *var) =>
            {
                self.value(*test, *value)?;
                self.run(*then, used, *first)?;
                self.require(self.is_var(*second, *var), term)
            }
            Term::If { test, then, other } => {
                let (then, other) = (self.goal(Goal::Run(*then, used)), self.goal(Goal::Run(*other, used)));
                let goal = self.goal(Goal::Test(*test, then, other));
                self.reach(goal, code, term)
            }
            Term::Sequence(terms) => {
                let Some((last, dropped)) = terms.split_last() else { return Err(self.differ(term)) };
                let mut rest = code;
                for dropped in dropped {
                    let Expr::Then { first, second } = done.code.expr(self.bare(rest)) else { return Err(self.differ(term)) };
                    self.run(*dropped, Use::Dropped, *first)?;
                    rest = *second;
                }
                self.run(*last, used, rest)
            }
            Term::Let(bindings, body) => {
                let mut rest = code;
                for binding in bindings {
                    let Expr::Let { var, value, body } = done.code.expr(self.bare(rest)) else { return Err(self.differ(term)) };
                    self.require(*var == binding.var, term)?;
                    self.value(binding.value, *value)?;
                    rest = *body;
                }
                self.run(*body, used, rest)
            }
            Term::Letrec(bindings, body) => {
                let Expr::Letrec { bindings: found, body: found_body } = done.code.expr(code) else { return Err(self.differ(term)) };
                self.require(bindings.len() == found.len(), term)?;
                for (binding, (var, value)) in bindings.iter().zip(found) {
                    self.require(*var == binding.var, term)?;
                    self.value(binding.value, *value)?;
                }
                self.run(*body, used, *found_body)
            }
            Term::Loop { name, bindings, body } => {
                // The value of a loop whose body uses it is dropped only at the end.
                if used == Use::Dropped
                    && let Expr::Then { first, second } = done.code.expr(code)
                    && matches!(done.code.expr(*second), Expr::Literal(Lit::Void))
                {
                    return self.value(term, *first);
                }
                let Expr::Letrec { bindings: found, body: start } = done.code.expr(code) else { return Err(self.differ(term)) };
                let ([(var, procedure)], Expr::Call { callee, args }) = (found.as_slice(), done.code.expr(self.bare(*start))) else { return Err(self.differ(term)) };
                let Expr::Lambda { params, body: found_body } = done.code.expr(self.bare(*procedure)) else { return Err(self.differ(term)) };
                self.require(var == name && matches!(done.code.expr(self.bare(*callee)), Expr::Local(called) if called == name), term)?;
                self.require(params.len() == bindings.len() && args.len() == bindings.len(), term)?;
                for (binding, (param, arg)) in bindings.iter().zip(params.iter().zip(args)) {
                    self.require(*param == binding.var, term)?;
                    self.value(binding.value, *arg)?;
                }
                if used == Use::Dropped {
                    self.dropped_loops.insert(*name);
                }
                self.run(*body, used, *found_body)
            }
            _ if used == Use::Dropped => match done.code.expr(code) {
                Expr::Then { first, second } if matches!(done.code.expr(*second), Expr::Literal(Lit::Void)) => self.leaf(term, Use::Dropped, *first),
                _ => self.leaf(term, Use::Dropped, code),
            },
            _ => self.leaf(term, used, code),
        }
    }

    fn leaf(&mut self, term: TermId, used: Use, code: CodeId) -> Same {
        let (module, done) = (self.module, self.done);
        let code = self.bare(code);
        match (module.term(term), done.code.expr(code)) {
            (Term::Literal(literal), Expr::Literal(found)) => self.require(self.same_literal(literal, *found), term),
            // `test` checked that the value of the test is this one.
            (Term::WasFalse(_), Expr::Literal(found)) => self.require(*found == Lit::Bool(false), term),
            // A loop whose result is dropped gives another value than in the source, so no other place may see it.
            (Term::Local(var), Expr::Local(found)) => self.require(var == found && !self.dropped_loops.contains(var), term),
            (Term::Global(global), Expr::Global(found)) => self.require(global == found, term),
            (Term::Global(global), Expr::Maker(kind)) => self.require(self.made_by(*global) == Some(*kind), term),
            (Term::SetLocal(var, value), Expr::SetLocal(found, new)) => {
                self.require(var == found, term)?;
                self.value(*value, *new)
            }
            (Term::SetGlobal(global, value), Expr::SetGlobal(found, new)) => {
                self.require(global == found, term)?;
                self.value(*value, *new)
            }
            (Term::Lambda(lambda), Expr::Lambda { params, body }) => self.lambda(lambda, params, *body, term),
            (Term::Builtin(id), Expr::Lambda { params, body }) => {
                let distinct: HashSet<VarId> = params.iter().copied().collect();
                self.require(distinct.len() == params.len() && params.iter().all(|param| self.is_made(*param)), term)?;
                let args: Vec<Arg> = params.iter().map(|param| Arg::Var(*param)).collect();
                self.call_builtin(term, *id, &args, self.bare(*body))
            }
            (Term::Quoted(items, None), Expr::Items { items: found, tail: None }) => self.values(items, found, term),
            (Term::Quoted(items, Some(tail)), _) => {
                let [first] = items.as_slice() else { return Err(self.differ(term)) };
                self.cons(term, Arg::Term(*first), Arg::Term(*tail), code)
            }
            (Term::The(_, value), _) => self.value(*value, code),
            (Term::Call(callee, args), _) => self.call(term, *callee, args, used, code),
            _ => Err(self.differ(term)),
        }
    }

    fn lambda(&mut self, lambda: &Lambda, params: &[VarId], body: CodeId, term: TermId) -> Same {
        let mut same = lambda.params.len() == params.len() && lambda.rest.is_none();
        for (param, found) in lambda.params.iter().zip(params) {
            same &= param.var == *found && param.default.is_none();
        }
        self.require(same, term)?;
        self.value(lambda.body, body)
    }

    fn same_literal(&self, literal: &Literal, found: Lit) -> bool {
        let store = &self.done.kernel.store;
        match (literal, found) {
            (Literal::Int(value), Lit::Int(found)) => *value == found,
            (Literal::BigInt(text), Lit::Big(found)) | (Literal::Number(text), Lit::Number(found)) | (Literal::String(text), Lit::String(found)) => {
                store.get_text(found) == text
            }
            (Literal::Float(value), Lit::Float(bits)) => value.to_bits() == bits,
            (Literal::Bool(value), Lit::Bool(found)) => *value == found,
            (Literal::Char(value), Lit::Other(kind, found)) => kind == Prim::Char as u32 && u32::from(*value) == found,
            (Literal::Symbol(name), Lit::Other(kind, found)) => kind == Prim::Symbol as u32 && self.done.symbol(found) == Some(name),
            (Literal::Keyword(name), Lit::Other(kind, found)) => kind == Prim::Keyword as u32 && self.done.symbol(found) == Some(name),
            (Literal::Null, Lit::Other(kind, 0)) => kind == Prim::Null as u32,
            (Literal::Nil, Lit::Nil) | (Literal::None, Lit::None) | (Literal::Void, Lit::Void) => true,
            _ => false,
        }
    }

    // Structs

    /// Returns the number of the struct whose constructor is `global`.
    fn made_by(&self, global: GlobalId) -> Option<u32> {
        for (decl, number) in self.module.types.iter().zip(0..) {
            if matches!(decl, TypeDecl::Struct { maker, .. } if *maker == global) {
                return Some(number);
            }
        }
        None
    }

    fn tested_by(&self, global: GlobalId) -> Option<u32> {
        for (decl, number) in self.module.types.iter().zip(0..) {
            if matches!(decl, TypeDecl::Struct { predicate, .. } if *predicate == global) {
                return Some(number);
            }
        }
        None
    }

    /// Returns whether `key` is the name of the field `index` in the struct that `value` is.
    fn is_field(&self, value: CodeId, key: TermId, index: u32) -> bool {
        let store = &self.done.kernel.store;
        let (Shape::Struct(number), Term::Literal(Literal::Symbol(name))) = (Structs::shape(store, self.done.code.ty(value)), self.module.term(key)) else { return false };
        let Some(TypeDecl::Struct { fields, .. }) = self.module.types.get(number as usize) else { return false };
        fields.get(index as usize).is_some_and(|field: &FieldDecl| field.name == *name)
    }

    // Calls

    fn call(&mut self, term: TermId, callee: TermId, args: &[TermId], used: Use, code: CodeId) -> Same {
        let (module, done) = (self.module, self.done);
        match (module.term(callee), done.code.expr(code)) {
            (Term::Builtin(id), _) => {
                let args: Vec<Arg> = args.iter().map(|arg| Arg::Term(*arg)).collect();
                self.call_builtin(term, *id, &args, code)
            }
            (Term::Global(global), Expr::Make { kind, fields }) => {
                self.require(self.made_by(*global) == Some(*kind), term)?;
                self.values(args, fields, term)
            }
            (Term::Global(global), Expr::IsStruct { kind, value, .. }) => {
                self.require(self.tested_by(*global) == Some(*kind), term)?;
                self.values(args, &[*value], term)
            }
            // The value of this call may be another one, but nothing uses it.
            (Term::Local(var), Expr::Call { callee: found, args: codes }) if used == Use::Dropped && self.dropped_loops.contains(var) => {
                self.require(matches!(done.code.expr(self.bare(*found)), Expr::Local(called) if called == var), term)?;
                self.values(args, codes, term)
            }
            (_, Expr::Call { callee: found, args: codes } | Expr::CallAny { callee: found, args: codes }) => {
                self.value(callee, *found)?;
                self.values(args, codes, term)
            }
            _ => Err(self.differ(term)),
        }
    }

    /// Compares a call of a library procedure. `term` is the place to report.
    fn call_builtin(&mut self, term: TermId, id: BuiltinId, args: &[Arg], code: CodeId) -> Same {
        let (done, builtins) = (self.done, self.builtins);
        let name = builtins.get(id).name.as_str();
        match done.code.expr(code) {
            Expr::Builtin { id: found, args: codes } | Expr::Generic { id: found, args: codes, .. } => {
                self.require(id == *found, term)?;
                self.args(args, codes, term)
            }
            Expr::IsBase { id: found, value, .. } => {
                self.require(id == *found, term)?;
                self.args(args, &[*value], term)
            }
            Expr::IsPair { id: found, list, value, .. } => {
                self.require(id == *found && *list == (name == "list?"), term)?;
                self.args(args, &[*value], term)
            }
            _ => self.builtin(term, name, args, code),
        }
    }

    /// Compares `(cons first rest)`, which makes a pair or a list.
    fn cons(&mut self, term: TermId, first: Arg, rest: Arg, code: CodeId) -> Same {
        let done = self.done;
        let (found, found_rest) = match done.code.expr(code) {
            Expr::Pair { first, rest } => (*first, *rest),
            Expr::Items { items, tail: Some(tail) } if items.len() == 1 => (items[0], *tail),
            _ => return Err(self.differ(term)),
        };
        self.arg(first, found, term)?;
        self.arg(rest, found_rest, term)
    }

    /// Returns the letters between `c` and `r` in `car`, `cdr` and their combinations.
    fn halves(name: &str) -> Option<&str> {
        let letters = name.strip_prefix('c')?.strip_suffix('r')?;
        if letters.is_empty() || !letters.bytes().all(|letter| matches!(letter, b'a' | b'd')) {
            return None;
        }
        Some(letters)
    }

    /// Compares a call of a library procedure that has code of its own.
    fn builtin(&mut self, term: TermId, name: &str, args: &[Arg], code: CodeId) -> Same {
        let done = self.done;
        if let (Some(letters), [arg]) = (Self::halves(name), args) {
            let mut code = code;
            // The last letter is the first step.
            for letter in letters.bytes() {
                let Expr::Half { value, rest } = done.code.expr(self.bare(code)) else { return Err(self.differ(term)) };
                self.require(*rest == (letter == b'd'), term)?;
                code = *value;
            }
            return self.arg(*arg, code, term);
        }
        match (name, args, done.code.expr(code)) {
            ("null?", [arg], Expr::TestList { value, test: ListTest::Null }) | ("pair?", [arg], Expr::TestList { value, test: ListTest::Pair }) => self.arg(*arg, *value, term),
            ("cons", [first, rest], _) => self.cons(term, *first, *rest, code),
            ("list", _, Expr::Items { items, tail: None }) => self.args(args, items, term),
            ("nil?", [arg], Expr::IsNil { value }) => self.arg(*arg, *value, term),
            ("not", [arg], Expr::If { test, then, other, .. }) => {
                self.require(self.is_bool(*then, false) && self.is_bool(*other, true), term)?;
                self.arg(*arg, *test, term)
            }
            ("table-ref", [table, Arg::Term(key)], Expr::Field { value, index }) => {
                self.require(self.is_field(*value, *key, *index), term)?;
                self.arg(*table, *value, term)
            }
            ("table-set!", [table, Arg::Term(key), new], Expr::SetField { value, index, new: found }) => {
                self.require(self.is_field(*value, *key, *index), term)?;
                self.arg(*table, *value, term)?;
                self.arg(*new, *found, term)
            }
            ("+", ..) => self.arithmetic(term, NumOp::Add, args, code),
            ("-", ..) => self.arithmetic(term, NumOp::Sub, args, code),
            ("*", ..) => self.arithmetic(term, NumOp::Mul, args, code),
            ("/", ..) => self.arithmetic(term, NumOp::Div, args, code),
            ("=", [left, right], Expr::Number { op: NumOp::Equal, left: first, right: second, .. })
            | ("<", [left, right], Expr::Number { op: NumOp::Less, left: first, right: second, .. }) => {
                self.arg(*left, *first, term)?;
                self.arg(*right, *second, term)
            }
            (">" | "<=" | ">=", [left, right], Expr::Let { var: first, value: first_value, body }) => {
                let Expr::Let { var: second, value: second_value, body } = done.code.expr(self.bare(*body)) else { return Err(self.differ(term)) };
                self.require(self.is_made(*first) && self.is_made(*second), term)?;
                self.arg(*left, *first_value, term)?;
                self.arg(*right, *second_value, term)?;
                let body = self.bare(*body);
                let same = match name {
                    ">" => self.compares(body, NumOp::Less, *second, *first),
                    "<=" => self.is_less_or_equal(body, *first, *second),
                    _ => self.is_less_or_equal(body, *second, *first),
                };
                self.require(same, term)
            }
            _ => Err(self.differ(term)),
        }
    }

    fn is_bool(&self, code: CodeId, value: bool) -> bool {
        matches!(self.done.code.expr(self.bare(code)), Expr::Literal(Lit::Bool(found)) if *found == value)
    }

    fn is_var(&self, code: CodeId, var: VarId) -> bool {
        matches!(self.done.code.expr(self.bare(code)), Expr::Local(found) if *found == var)
    }

    /// Returns whether `code` is `(op left right)`.
    fn compares(&self, code: CodeId, op: NumOp, left: VarId, right: VarId) -> bool {
        match self.done.code.expr(code) {
            Expr::Number { op: found, left: first, right: second, .. } => *found == op && self.is_var(*first, left) && self.is_var(*second, right),
            _ => false,
        }
    }

    /// Returns whether `code` is `(if (< small large) #t (= small large))`.
    fn is_less_or_equal(&self, code: CodeId, small: VarId, large: VarId) -> bool {
        match self.done.code.expr(code) {
            Expr::If { test, then, other, .. } => {
                self.compares(self.bare(*test), NumOp::Less, small, large) && self.is_bool(*then, true) && self.compares(self.bare(*other), NumOp::Equal, small, large)
            }
            _ => false,
        }
    }

    /// Compares a sum of any number of arguments with steps that take two.
    fn arithmetic(&mut self, term: TermId, op: NumOp, args: &[Arg], code: CodeId) -> Same {
        let done = self.done;
        let is_sum = matches!(op, NumOp::Add | NumOp::Mul);
        match args {
            [] => {
                let start = i64::from(op == NumOp::Mul);
                self.require(is_sum && matches!(done.code.expr(code), Expr::Literal(Lit::Int(found)) if *found == start), term)
            }
            [only] if is_sum => self.arg(*only, code, term),
            [only] => {
                let Expr::Number { op: found, row, left, right } = done.code.expr(code) else { return Err(self.differ(term)) };
                // `(- 0.0 x)` is `0.0` for `0.0`, and `(- x)` is `-0.0`.
                let start = match (op, row) {
                    (NumOp::Div, NumRow::Float) => Lit::Float(1.0_f64.to_bits()),
                    (NumOp::Div, _) => Lit::Int(1),
                    (_, NumRow::Float) => Lit::Float((-0.0_f64).to_bits()),
                    // An exact 0 minus the float 0.0 is not the negative of it.
                    (_, NumRow::Number) => return Err(self.differ(term)),
                    _ => Lit::Int(0),
                };
                self.require(*found == op && matches!(done.code.expr(self.bare(*left)), Expr::Literal(found) if *found == start), term)?;
                self.arg(*only, *right, term)
            }
            [first, rest @ ..] => {
                let mut code = code;
                for arg in rest.iter().rev() {
                    let Expr::Number { op: found, left, right, .. } = done.code.expr(self.bare(code)) else { return Err(self.differ(term)) };
                    self.require(*found == op, term)?;
                    self.arg(*arg, *right, term)?;
                    code = *left;
                }
                self.arg(*first, code, term)
            }
        }
    }
}

#[cfg(test)]
#[path = "tests/same_program.rs"]
mod tests;
