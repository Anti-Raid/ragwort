//! Optimizes calls in cp0: beta-reduces a lambda, integrates a known procedure, and resolves calls of small dispatchers.

use super::*;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Optimizes a source application `(f args...)`. Enclosing `Let` bindings and effect sequences (`Seq`) around the callee are floated outwards (e.g. `((let (...) f) x) -> (let (...) (f x))`). Directly applied lambdas and single-use procedures are inlined while body and arguments are still in source form, ensuring they are optimized only once in context.
    pub(super) fn app(&mut self, function: Id<'s>, args: Span<'s, Id<'s>>, site: u32, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        match self.src[function] {
            Node::Seq(first, second) => {
                let call = self.src.add(Node::App(second, args));
                return then.push(Task::Expr(self.src.add(Node::Seq(first, call))));
            }
            Node::Let(binds, body) => {
                let call = self.src.add(Node::App(body, args));
                return then.push(Task::Expr(self.src.add(Node::Let(binds, call))));
            }
            Node::Lambda(fun) if self.passes.contains(Cp0Passes::BETA) && let Some(index) = self.src.chosen(fun, self.src[args].len()) => {
                let clause = self.src[self.src[fun].clauses][index];
                let binds = self.bind_src(clause, args);
                self.inlined_src(self.src[fun].id, clause.body, site);
                return self.open_let(binds, clause.body, then);
            }
            _ => {}
        }
        then.extend([Task::Expr(function), Task::Callee(args, site)]);
    }

    /// Continues optimizing a call where the operator has already been lowered; handles inlining of single-use lambdas.
    pub(super) fn callee(&mut self, args: Span<'s, Id<'s>>, site: u32, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        let function = self.pop();
        let count = self.src[args].len();
        if let Node::Ref(var) = self.out[function]
            && let Some((fun, operand)) = self.single_use.remove(&var)
        {
            if operand {
                then.push(Task::OperandStart);
            }
            if let Some(index) = self.src.chosen(fun, count) {
                let clause = self.src[self.src[fun].clauses][index];
                let binds = self.bind_src(clause, args);
                self.inlined_src(self.src[fun].id, clause.body, site);
                self.open_let(binds, clause.body, then);
            } else {
                then.extend(self.body_tasks(fun).into_iter().chain([Task::Function(fun)]));
                then.extend(self.src[args].iter().map(|&arg| Task::Expr(arg)));
                then.extend([Task::At(site), Task::App(count)]);
            }
            if operand {
                then.push(Task::OperandEnd);
            }
            return;
        }
        if let Some((source, lazy)) = self.integrable(function, args) {
            self.vals.push(function);
            for (index, &arg) in self.src[args].iter().enumerate() {
                if index >= 64 || lazy >> index & 1 == 0 {
                    then.push(Task::Expr(arg));
                }
            }
            return then.push(Task::Integrate { source, args, site, lazy });
        }
        self.vals.push(function);
        then.extend(self.src[args].iter().map(|&arg| Task::Expr(arg)));
        then.extend([Task::At(site), Task::Call(count)]);
    }

    /// Schedules worklist tasks to optimize the body of `fun`: stashes module-slot facts before entry, evaluates the body, and rolls back local facts learned within it upon exit.
    pub(super) fn body_tasks(&self, fun: Fun<'s>) -> Vec<Task<'s, 'd, 'gc>> {
        let mut tasks = Vec::with_capacity(4 * self.src[self.src[fun].clauses].len());
        for &clause in &self.src[self.src[fun].clauses] {
            tasks.extend([Task::Hide, Task::Expr(clause.body), Task::Forget(self.learned.len()), Task::Show]);
        }
        tasks
    }

    /// Creates source-level `Let` bindings pairing the formal parameters of `clause` with actual argument expressions `args`.
    pub(super) fn bind_src(&mut self, clause: Clause<'s>, args: Span<'s, Id<'s>>) -> Vec<BindIn<'s, 'd>> {
        let func = clause;
        let params = self.src[func.params].to_vec();
        let mut args = self.src[args].to_vec();
        // Missing optional parameters are bound to `#<unsupplied>`, matching the VM calling convention.
        while args.len() < params.len() {
            args.push(self.src.add(Node::Quote(Value::UNSUPPLIED)));
        }
        let rest = func.rest.map(|rest| {
            let mut list = self.src.add(Node::Quote(Value::NULL));
            for item in args.split_off(params.len()).into_iter().rev() {
                let pair = self.src.list([item, list]);
                list = self.src.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Cons), pair));
            }
            (rest, list)
        });
        params.into_iter().zip(args).chain(rest).map(|(var, expr)| BindIn::Val(var, Init::Src(expr))).collect()
    }

    /// Creates target `Let` bindings pairing `params` and optional `rest` with already-optimized argument expressions `args`.
    pub(super) fn bind_done(&mut self, params: Vec<Var>, rest: Option<Var>, mut args: Vec<Id<'d>>) -> Vec<(Var, Id<'d>)> {
        while args.len() < params.len() {
            args.push(self.quote(Value::UNSUPPLIED));
        }
        let rest = rest.map(|rest| {
            let mut list = self.quote(Value::NULL);
            for item in args.split_off(params.len()).into_iter().rev() {
                list = self.opt_intrinsic(Prim::Intrinsic(Intrinsic::Cons), vec![item, list]);
            }
            (rest, list)
        });
        params.into_iter().zip(args).chain(rest).collect()
    }

    /// Strips leading `Seq`/`Let` wrappers from `expr`, pushing corresponding [`Task::Then`]/[`Task::Within`] entries onto `wraps` outermost-first.
    pub(super) fn peel(&self, mut expr: Id<'d>, wraps: &mut Vec<Task<'s, 'd, 'gc>>) -> Id<'d> {
        loop {
            match self.out[expr] {
                Node::Seq(prefix, inner) => {
                    wraps.push(Task::Then(prefix));
                    expr = inner;
                }
                Node::Let(binds, inner) => {
                    wraps.push(Task::Within(binds));
                    expr = inner;
                }
                _ => return expr,
            }
        }
    }

    /// Reapplies wrappers stripped by [`Cp0::peel`] innermost-first, dropping empty `Let`s.
    pub(super) fn rewrap(&mut self, wraps: Vec<Task<'s, 'd, 'gc>>, mut made: Id<'d>) -> Id<'d> {
        for wrap in wraps.into_iter().rev() {
            made = match wrap {
                Task::Then(prefix) => self.seq(prefix, made),
                Task::Within(binds) => {
                    if self.out[binds].is_empty() {
                        made
                    } else {
                        self.out.add(Node::Let(binds, made))
                    }
                }
                _ => unreachable!("only binding forms float out"),
            };
        }
        made
    }

    /// Optimizes an application where both the callee operator and all argument expressions have already been lowered.
    pub(super) fn opt_app(&mut self, mut function: Id<'d>, args: Vec<Id<'d>>, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        // Hoists any `Let` bindings or `Seq` expressions out of the operator expression, matching `app`.
        let mut wraps = Vec::new();
        function = self.peel(function, &mut wraps);
        if args.is_empty() {
            function = self.dispatched(function);
        }
        let made = match self.out[function] {
            // Direct beta-reduction of an already-optimized lambda: binds parameters to arguments around the existing body without re-optimizing it.
            Node::Lambda(fun) if self.passes.contains(Cp0Passes::BETA) && let Some(index) = self.out.chosen(fun, args.len()) => {
                let func = self.out[self.out[fun].clauses][index];
                let params = self.out[func.params].to_vec();
                self.inlined_out(self.out[fun].id, func.body, self.out.current());
                let binds = self.bind_done(params, func.rest, args).into_iter().map(|(var, expr)| Bind::Val(var, expr)).collect();
                // The pre-optimized lambda body may contain arbitrary calls with side effects; clear module-slot facts.
                self.slot_derived.clear();
                self.finish_let(binds, func.body)
            }
            // A call of a local procedure is integrated under a trial. The wrappers apply to what the trial builds.
            Node::Ref(var)
                if self.passes.contains(Cp0Passes::INLINE)
                    && !self.joins.contains(&var)
                    && let Some(&fun) = self.local_funs.get(&var)
                    && self.out.chosen(fun, args.len()).is_some() =>
            {
                let count = args.len();
                let site = self.out.current();
                self.vals.push(function);
                self.vals.extend(args);
                then.push(Task::Local(var, count, site));
                return then.extend(wraps.into_iter().rev());
            }
            _ => {
                // A call of a join is a jump: it does not count toward a trial.
                if matches!(self.out[function], Node::Ref(var) if self.joins.contains(&var)) {
                    self.uncount(2);
                }
                let args = self.out.list(args);
                self.slot_derived.clear();
                self.out.add(Node::App(function, args))
            }
        };
        self.vals.push(made);
        then.extend(wraps.into_iter().rev());
    }

    /// Resolves a call without operands of dispatcher `function` to the procedure that it would call, following chains of
    /// dispatchers, while the facts decide their tests.
    pub(super) fn dispatched(&mut self, mut function: Id<'d>) -> Id<'d> {
        while let Node::Ref(var) = self.out[function]
            && let Some(&fun) = self.local_funs.get(&var)
            && let Some(to) = self.picked(fun)
        {
            // The reference stays in the dispatcher's body, so the call gets a copy of it.
            function = self.out.add(self.out[to]);
        }
        function
    }

    /// Resolves nullary dispatcher function `fun` to the specific target procedure it selects, if all intervening branch conditions are statically decidable.
    ///
    /// For example, given `(lambda () (if (point? x) (matched) (next)))`, if `x` is known not to be a `point`, a call resolves directly to `(next)`.
    pub(super) fn picked(&self, fun: Fun<'d>) -> Option<Id<'d>> {
        let index = self.out.chosen(fun, 0)?;
        let func = self.out[self.out[fun].clauses][index];
        if !self.out[func.params].is_empty() || func.rest.is_some() {
            return None;
        }
        let mut expr = func.body;
        while let Node::If(test, consequent, other) = self.out[expr] {
            expr = if self.decided(test)? {
                consequent
            } else {
                other
            };
        }
        match self.out[expr] {
            Node::App(to, args) if self.out[args].is_empty() && matches!(self.out[to], Node::Ref(var) if !self.assigned.contains(&var)) => Some(to),
            _ => None,
        }
    }
}
