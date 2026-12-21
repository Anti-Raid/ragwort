//! Optimizes `let` in cp0: binds each operand, learns what an unassigned variable holds, and drops the bindings nothing uses.

use super::*;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Pushes a new `let` frame for `binds` and begins optimizing its first binding.
    pub(super) fn open_let(&mut self, binds: Vec<BindIn<'s, 'd>>, body: Id<'s>, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        then.extend((0..binds.len()).map(Task::Bind));
        then.extend([Task::Expr(body), Task::Let]);
        self.lets.push(LetFrame { binds, kept: Vec::new() });
    }

    /// Optimizes binding `i` of the innermost `let` frame after all preceding bindings have been processed.
    pub(super) fn bind(&mut self, i: usize, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        let (var, mut init) = match self.frame().binds[i] {
            BindIn::Val(var, init) => (var, init),
            BindIn::Fix(group) => {
                for &(_, fun) in &self.src[group] {
                    then.extend(self.body_tasks(fun));
                }
                return then.push(Task::Fix(group));
            }
        };
        let operand = matches!(init, Init::Operand(_));
        if let Init::Operand(expr) = init {
            init = Init::Src(expr);
        }
        // Eliminates unused source lambdas. Single-call lambdas remain unoptimized in source form until inlined at their call site, avoiding redundant optimization passes. Compiler-generated variables are uncounted and bypassed.
        if !self.assigned.contains(&var)
            && let Init::Src(expr) = init
            && let Node::Lambda(fun) = self.src[expr]
            && let Some(&stats) = self.uses.get(&var)
        {
            if stats.total == 0 {
                return;
            }
            if self.is_join(fun, stats) {
                self.joins.insert(var);
                // The join's `lambda` and `let` become a block of the frame.
                self.uncount(2);
            }
            if stats.total == 1
                && stats.valid_calls == 1
                && !stats.kept
                && self.passes.contains(Cp0Passes::BETA)
                && self.src.chosen(fun, stats.call_arity).is_some()
            {
                self.single_use.insert(var, (fun, operand));
                return;
            }
        }
        match init {
            Init::Src(expr) => {
                let task = Task::Expr(expr);
                if operand {
                    then.extend([Task::OperandStart, task, Task::OperandEnd, Task::Val(var)]);
                } else {
                    then.extend([task, Task::Val(var)]);
                }
            }
            Init::Done(init) => self.bound(var, init),
            Init::Moved(moved) => _ = self.subst.insert(var, Subst::Node(moved)),
            Init::Operand(_) => unreachable!("an operand is a source lambda"),
        }
    }

    /// Returns whether a variable bound to `fun` with use counts `stats` is a join: `fun` takes no parameters, and every use of the
    /// variable is a call with no arguments, at least two of them.
    fn is_join(&self, fun: Fun<'s>, stats: UseStats) -> bool {
        let clauses = &self.src[self.src[fun].clauses];
        if clauses.len() != 1 || !self.src[clauses[0].params].is_empty() || clauses[0].rest.is_some() {
            return false;
        }
        stats.total >= 2 && stats.valid_calls == stats.total && stats.call_arity == 0
    }

    /// Records the optimized binding `var = init` in the innermost `let` frame and registers any newly learned value facts.
    pub(super) fn bound(&mut self, var: Var, mut init: Id<'d>) {
        if !self.assigned.contains(&var) {
            if self.passes.contains(Cp0Passes::FACTS) {
                init = self.learn_made(var, init);
            }
            match self.out[init] {
                Node::Quote(val) if self.passes.contains(Cp0Passes::PROPAGATE) => {
                    self.subst.insert(var, Subst::Quote(val));
                    return;
                }
                Node::Ref(aliased) if self.passes.contains(Cp0Passes::PROPAGATE) && !self.assigned.contains(&aliased) => {
                    self.subst.insert(var, Subst::Var(aliased));
                    return;
                }
                Node::Lambda(fun) => {
                    if self.uses.get(&var).is_some_and(|stats| stats.total == 1) {
                        self.lone_funcs.insert(var, (fun, self.lets.len() - 1));
                    }
                    self.local_funs.insert(var, fun);
                }
                Node::Intrinsic(..) if self.passes.contains(Cp0Passes::FACTS) => self.remember_made(var, init),
                _ => {}
            }
        }
        self.frame().kept.push(Bind::Val(var, init));
    }

    /// Learns what the unassigned `var = init` builds, and returns `init`, rebuilt where the facts need its parts as variables.
    pub(super) fn learn_made(&mut self, var: Var, mut init: Id<'d>) -> Id<'d> {
        if let Node::Intrinsic(Prim::Intrinsic(Intrinsic::TypeOf), args) = self.out[init]
            && let &[subject] = &self.out[args]
        {
            // Bind the argument of `(type-of expr)` to a variable so later tests on the kind name can test the value directly.
            let named = match self.out[subject] {
                Node::Ref(named) if !self.assigned.contains(&named) => named,
                _ => {
                    let part = self.supply.fresh_var();
                    self.frame().kept.push(Bind::Val(part, subject));
                    let reference = self.out.add(Node::Ref(part));
                    init = self.make(Prim::Intrinsic(Intrinsic::TypeOf), vec![reference]);
                    part
                }
            };
            self.known_kinds.insert(var, named);
        }
        if let Some(kind) = self.built(init) {
            self.learn(Subject::Local(var), kind, true);
            self.known_structs.insert(var, (kind, Vec::new()));
        }
        if let Some((kind, args)) = self.out.made_struct(self.mc, init) {
            // Ensures each struct field argument is a named variable or constant so subsequent field reads resolve cleanly; complex field expressions are bound to fresh variables.
            let mut args = self.out[args].to_vec();
            for arg in &mut args[1..] {
                if !self.copyable(*arg) {
                    let part = self.supply.fresh_var();
                    self.frame().kept.push(Bind::Val(part, *arg));
                    *arg = self.out.add(Node::Ref(part));
                }
            }
            let parts = args[1..].iter().map(|&arg| self.out[arg]).collect();
            self.known_structs.insert(var, (kind, parts));
            init = self.make(Prim::Intrinsic(Intrinsic::MakeStruct), args);
        }
        if let Some((shape, values)) = self.frozen_literal(init) {
            // Bind non-copyable table values to fresh variables (as for structs) so reads can copy them.
            let mut parts = Vec::with_capacity(values.len() + 1);
            parts.push(self.quote(shape));
            for value in values {
                if self.copyable(value) {
                    parts.push(value);
                } else {
                    let part = self.supply.fresh_var();
                    self.frame().kept.push(Bind::Val(part, value));
                    parts.push(self.out.add(Node::Ref(part)));
                }
            }
            let known = parts[1..].iter().map(|&part| self.out[part]).collect();
            self.known_tables.insert(var, (shape, known));
            let made = self.make(Prim::Intrinsic(Intrinsic::MakeShapedTable), parts);
            init = self.make(Prim::Intrinsic(Intrinsic::TableFreeze), vec![made]);
        }
        // Propagate frozen-table facts through module-slot loads (e.g. inlined procedure parameters).
        if let Node::Intrinsic(Prim::Slot(..), _) = self.out[init]
            && let Some(Frozen::Made(shape, parts)) = self.frozen(init)
        {
            self.known_tables.insert(var, (shape, parts));
        }
        init
    }

    /// Sequences `first` for side effects, followed by `second`, dropping `first` if it is pure.
    pub(super) fn seq(&mut self, first: Id<'d>, second: Id<'d>) -> Id<'d> {
        self.seq_all(vec![first], second)
    }

    /// Evaluates a list of prefix expressions in order for side effects before evaluating `second`, dropping pure expressions. Multiple effectful expressions are grouped into a single flat `Let` with unused dummy variables to avoid deep AST nesting.
    pub(super) fn seq_all(&mut self, firsts: Vec<Id<'d>>, second: Id<'d>) -> Id<'d> {
        let mut todo: Vec<Id<'d>> = firsts.into_iter().rev().collect();
        let mut effects = Vec::new();
        while let Some(expr) = todo.pop() {
            if self.out.is_pure(self.mc, expr) {
                continue;
            }
            match self.out[expr] {
                Node::Seq(prefix, inner) => todo.extend([inner, prefix]),
                Node::Intrinsic(prim @ (Prim::Intrinsic(_) | Prim::Machine(_) | Prim::Host { .. }), args) if prim.is_discardable() => todo.extend(self.out[args].iter().rev()),
                Node::If(test, consequent, other) if self.out.is_pure(self.mc, consequent) && self.out.is_pure(self.mc, other) => todo.push(test),
                Node::Switch(index, arms, other) if self.out[arms].iter().chain([&other]).all(|&arm| self.out.is_pure(self.mc, arm)) => todo.push(index),
                _ => effects.push(expr),
            }
        }
        if effects.len() < 2 {
            return match effects.pop() {
                Some(effect) => self.out.add(Node::Seq(effect, second)),
                None => second,
            };
        }
        let binds: Vec<Bind<'d>> = effects.into_iter().map(|effect| Bind::Val(self.supply.fresh_var(), effect)).collect();
        let binds = self.out.list(binds);
        self.out.add(Node::Let(binds, second))
    }

    /// Assembles the final `Let` node; dead binding elimination for unused variables is deferred to the subsequent [`prune`](crate::letrec::prune) pass.
    pub(super) fn finish_let(&mut self, kept: Vec<Bind<'d>>, body: Id<'d>) -> Id<'d> {
        if kept.is_empty() {
            return body;
        }
        let kept = self.out.list(kept);
        self.out.add(Node::Let(kept, body))
    }
}
