//! Optimizes the passing of several values in cp0: `receive`, consumers of `values`, and the spread of a list cp0 knows.

use super::*;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Simplifies `(receive consumer producer)` when `consumer` is pure and `producer` is a nullary
    /// lambda whose body ends in `(values e ...)` or a single-value expression (calling `consumer`
    /// directly), or in `(f a ...)` (rewriting to `(receive consumer f a ...)`). Leading `Let`/`Seq`
    /// wrappers float outside.
    pub(super) fn receive(&mut self, args: Vec<Id<'d>>) -> Id<'d> {
        if let Some(made) = self.collect(&args) {
            return made;
        }
        let prim = Prim::Request(Request::Receive);
        let direct = match *args.as_slice() {
            [consumer, producer] if self.reads_alike(consumer) => self.lambda(producer).and_then(|fun| {
                let function = self.out[self.out[fun].clauses][self.out.chosen(fun, 0)?];
                if self.out[function.params].is_empty() && function.rest.is_none() {
                    Some((consumer, producer, function.body))
                } else {
                    None
                }
            }),
            _ => None,
        };
        // The rules below move the producer's body into the new expression. They apply only if the end of the body is one of the forms matched by `known`.
        let end = direct.map(|(_, _, mut end)| {
            while let Node::Seq(_, inner) | Node::Let(_, inner) = self.out[end] {
                end = inner;
            }
            self.out[end]
        });
        // A primitive that calls no procedure returns one value, or the values of `values`.
        let known = match end {
            Some(Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) | Node::Set(..) | Node::App(..)) => true,
            Some(Node::Intrinsic(prim, _)) => !prim.calls(),
            Some(Node::ApplyIntrinsic(prim, _)) => prim == Prim::Values,
            _ => false,
        };
        let Some((consumer, producer, mut body)) = direct.filter(|_| known) else {
            let args = self.out.list(args);
            return self.out.add(Node::Intrinsic(prim, args));
        };
        self.taken(producer);
        let mut wraps = Vec::new();
        body = self.peel(body, &mut wraps);
        let made = match self.out[body] {
            Node::Intrinsic(Prim::Values, values) => {
                let values = self.out[values].to_vec();
                self.pass(consumer, values)
            }
            Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) | Node::Set(..) => self.pass(consumer, vec![body]),
            Node::Intrinsic(prim, _) if !prim.calls() => self.pass(consumer, vec![body]),
            // `(apply values a ... list)` passes its values to the consumer as `(apply consumer a ... list)`.
            Node::ApplyIntrinsic(_, values) => {
                let mut all = vec![consumer];
                all.extend_from_slice(&self.out[values]);
                let all = self.out.list(all);
                let apply = Prim::Request(Request::Apply);
                self.out.add(Node::Intrinsic(apply, all))
            }
            Node::App(function, passed) => match self.take(consumer, function, passed) {
                Some(taken) => taken,
                None => {
                    let mut all = vec![consumer, function];
                    all.extend_from_slice(&self.out[passed]);
                    let all = self.out.list(all);
                    self.out.add(Node::Intrinsic(prim, all))
                }
            },
            _ => unreachable!("the end of the body was checked"),
        };
        self.rewrap(wraps, made)
    }

    /// Simplifies a `receive` whose consumer is a lambda that takes all values as one list, and whose producer is a lambda that ends in a call or a resume.
    /// The consumer's body runs in place, and no closure is made for either:
    ///
    /// ```text
    /// (let ((xs (collect f a ...))) body)
    /// ```
    ///
    /// Returns `None` for any other consumer or producer.
    fn collect(&mut self, args: &[Id<'d>]) -> Option<Id<'d>> {
        let &[consumer, producer] = args else { return None };
        let taking = self.lambda(consumer)?;
        let making = self.lambda(producer)?;
        let &[taking] = &self.out[self.out[taking].clauses] else { return None };
        let list = taking.rest?;
        let making = self.out[self.out[making].clauses][self.out.chosen(making, 0)?];
        if !self.out[taking.params].is_empty() || !self.out[making.params].is_empty() || making.rest.is_some() {
            return None;
        }
        let mut wraps = Vec::new();
        let end = self.peel(making.body, &mut wraps);
        let made = match self.out[end] {
            Node::App(function, passed) => {
                let mut all = vec![function];
                all.extend_from_slice(&self.out[passed]);
                self.make(Prim::Request(Request::Collect), all)
            }
            Node::Intrinsic(Prim::Request(Request::Resume), passed) => self.out.add(Node::Intrinsic(Prim::Request(Request::ResumeList), passed)),
            Node::ApplyIntrinsic(Prim::Request(Request::Resume), passed) => self.out.add(Node::ApplyIntrinsic(Prim::Request(Request::ResumeList), passed)),
            _ => return None,
        };
        self.taken(consumer);
        self.taken(producer);
        let made = match self.passed_on(list, made, taking.body) {
            Some(passing) => passing,
            None => {
                let binds = self.out.list([Bind::Val(list, made)]);
                self.out.add(Node::Let(binds, taking.body))
            }
        };
        Some(self.rewrap(wraps, made))
    }

    /// Returns `body` with `made` in place of `list`, if it only passes the items of `list` on, after constants and variables that nothing assigns. Without the
    /// variable, the back ends see that nothing needs the list itself. A lambda among the operands could read `list`, so it is not accepted.
    fn passed_on(&mut self, list: Var, made: Id<'d>, body: Id<'d>) -> Option<Id<'d>> {
        let (Node::ApplyIntrinsic(prim, operands) | Node::Intrinsic(prim @ Prim::Request(Request::Apply), operands)) = self.out[body] else { return None };
        let mut operands = self.out[operands].to_vec();
        let last = operands.pop()?;
        if !matches!(self.out[last], Node::Ref(var) if var == list) {
            return None;
        }
        for &operand in &operands {
            match self.out[operand] {
                Node::Quote(_) => {}
                Node::Ref(var) if var != list && !self.assigned.contains(&var) => {}
                _ => return None,
            }
        }
        operands.push(made);
        let operands = self.out.list(operands);
        let node = match self.out[body] {
            Node::ApplyIntrinsic(..) => Node::ApplyIntrinsic(prim, operands),
            _ => Node::Intrinsic(prim, operands),
        };
        Some(self.out.add(node))
    }

    /// Matches the `receive` that the front end builds: `(let ((t (take-values n thunk))) (let ((a (taken t 0)) ...) body))`, where
    /// `thunk` is a lambda. Returns `t`, `n` and `thunk`.
    pub(super) fn receive_of(&self, binds: Span<'s, Bind<'s>>, body: Id<'s>) -> Option<(Var, usize, Id<'s>)> {
        let &[Bind::Val(held, init)] = &self.src[binds] else { return None };
        let Node::Intrinsic(Prim::Request(Request::Take), args) = self.src[init] else { return None };
        let &[count, thunk] = &self.src[args] else { return None };
        let Node::Quote(count) = self.src[count] else { return None };
        let count = usize::try_from(count.as_fixnum()?).ok()?;
        let Node::Lambda(_) = self.src[thunk] else { return None };
        let Node::Let(inner, _) = self.src[body] else { return None };
        if self.src[inner].len() != count {
            return None;
        }
        for (index, &bind) in self.src[inner].iter().enumerate() {
            let Bind::Val(_, read) = bind else { return None };
            let Node::Intrinsic(Prim::Taken, parts) = self.src[read] else { return None };
            let &[from, at] = &self.src[parts] else { return None };
            let from_held = matches!(self.src[from], Node::Ref(var) if var == held);
            let at_index = matches!(self.src[at], Node::Quote(value) if value.as_fixnum() == i64::try_from(index).ok());
            if !from_held || !at_index {
                return None;
            }
        }
        Some((held, count, thunk))
    }

    /// Finishes a `receive` of `count` values whose thunk is built, opening the thunk as [`Cp0::receive`] opens a producer. A thunk
    /// that ends in `(values e ...)` binds the variables to the values. One that ends in a call takes the values of that call. Leading
    /// `Let`/`Seq` wrappers float outside. Any other thunk is called.
    pub(super) fn received(&mut self, held: Var, count: usize, body: Id<'s>, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        let thunk = self.pop();
        let request = Prim::Request(Request::Take);
        let quoted = Value::fixnum(count as i64).expect("a small count is a fixnum");
        let opened = self.lambda(thunk).and_then(|fun| {
            let function = self.out[self.out[fun].clauses][self.out.chosen(fun, 0)?];
            if self.out[function.params].is_empty() && function.rest.is_none() {
                Some(function.body)
            } else {
                None
            }
        });
        let mut wraps = Vec::new();
        let end = opened.map(|end| self.peel(end, &mut wraps));
        // A thunk that ends in branches, as an inlined procedure often does: the body becomes a join, which each branch passes its
        // values to. The join is called only in tail position, so it runs in the frame.
        if let Some(end) = end
            && matches!(self.out[end], Node::If(..))
            && self.passes(count, end)
        {
            let Node::Let(inner, rest) = self.src[body] else { unreachable!("a receive binds its variables") };
            let mut params = Vec::with_capacity(count);
            for &bind in &self.src[inner] {
                if let Bind::Val(var, _) = bind {
                    params.push(var);
                }
            }
            let id = self.supply.fresh_lambda();
            if let Some(fun) = self.lambda(thunk) {
                self.names.copy(self.out[fun].id, id);
            }
            let params = self.src.list(params);
            let clauses = self.src.list([Clause { optional: 0, params, rest: None, body: rest }]);
            let fun = self.src.function(Function { id, clauses, join: false });
            let join = self.supply.fresh_var();
            then.extend(self.body_tasks(fun));
            then.extend([Task::Function(fun), Task::Joined { join, count, end }]);
            return then.extend(wraps.into_iter().rev());
        }
        match end.map(|end| self.out[end]) {
            Some(Node::Intrinsic(Prim::Values, values)) if self.out[values].len() == count => {
                let values = self.out[values].to_vec();
                let Node::Let(inner, rest) = self.src[body] else { unreachable!("a receive binds its variables") };
                let mut binds = Vec::with_capacity(count);
                for (&bind, value) in self.src[inner].iter().zip(values) {
                    if let Bind::Val(var, _) = bind {
                        binds.push(BindIn::Val(var, Init::Done(value)));
                    }
                }
                self.open_let(binds, rest, then);
            }
            Some(Node::App(function, passed)) => {
                let mut call = vec![self.quote(quoted), function];
                call.extend_from_slice(&self.out[passed]);
                let take = self.make(request, call);
                self.open_let(vec![BindIn::Val(held, Init::Done(take))], body, then);
            }
            _ => {
                wraps.clear();
                let count = self.quote(quoted);
                let take = self.make(request, vec![count, thunk]);
                self.open_let(vec![BindIn::Val(held, Init::Done(take))], body, then);
            }
        }
        then.extend(wraps.into_iter().rev());
    }

    /// Returns whether every branch of `end` ends in `(values e ...)` of `count` values or in a call, past `Let` and `Seq` wrappers.
    pub(super) fn passes(&self, count: usize, end: Id<'d>) -> bool {
        let mut todo = vec![end];
        while let Some(expr) = todo.pop() {
            match self.out[expr] {
                Node::If(_, consequent, other) => todo.extend([consequent, other]),
                Node::Let(_, inner) | Node::Seq(_, inner) => todo.push(inner),
                Node::Intrinsic(Prim::Values, values) if self.out[values].len() == count => {}
                Node::App(..) => {}
                _ => return false,
            }
        }
        true
    }

    /// Rebuilds `end`, which [`Cp0::passes`] accepted, so that each branch calls `join` with its values. A branch that ends in a call
    /// takes the call's values first.
    pub(super) fn passed_to(&mut self, join: Var, count: usize, end: Id<'d>) -> Id<'d> {
        enum Step<'d> {
            Visit(Id<'d>),
            If(Id<'d>),
            Let(Span<'d, Bind<'d>>),
            Seq(Id<'d>),
        }
        let mut todo = vec![Step::Visit(end)];
        let mut built: Vec<Id<'d>> = Vec::new();
        while let Some(step) = todo.pop() {
            match step {
                Step::Visit(expr) => match self.out[expr] {
                    Node::If(test, consequent, other) => todo.extend([Step::If(test), Step::Visit(other), Step::Visit(consequent)]),
                    Node::Let(binds, inner) => todo.extend([Step::Let(binds), Step::Visit(inner)]),
                    Node::Seq(prefix, inner) => todo.extend([Step::Seq(prefix), Step::Visit(inner)]),
                    Node::Intrinsic(Prim::Values, values) => {
                        let callee = self.out.add(Node::Ref(join));
                        built.push(self.out.add(Node::App(callee, values)));
                    }
                    Node::App(function, passed) => {
                        let request = Prim::Request(Request::Take);
                        let quoted = self.quote(Value::fixnum(count as i64).expect("a small count is a fixnum"));
                        let mut call = vec![quoted, function];
                        call.extend_from_slice(&self.out[passed]);
                        let take = self.make(request, call);
                        let held = self.supply.fresh_var();
                        let mut values = Vec::with_capacity(count);
                        for index in 0..count {
                            let read = self.out.add(Node::Ref(held));
                            let index = self.quote(Value::fixnum(index as i64).expect("a small index is a fixnum"));
                            values.push(self.make(Prim::Taken, vec![read, index]));
                        }
                        let callee = self.out.add(Node::Ref(join));
                        let values = self.out.list(values);
                        let call = self.out.add(Node::App(callee, values));
                        let binds = self.out.list([Bind::Val(held, take)]);
                        built.push(self.out.add(Node::Let(binds, call)));
                    }
                    _ => unreachable!("the branches were checked"),
                },
                Step::If(test) => {
                    let other = built.pop().expect("a branch is built");
                    let consequent = built.pop().expect("a branch is built");
                    built.push(self.out.add(Node::If(test, consequent, other)));
                }
                Step::Let(binds) => {
                    let inner = built.pop().expect("a body is built");
                    built.push(self.out.add(Node::Let(binds, inner)));
                }
                Step::Seq(prefix) => {
                    let inner = built.pop().expect("a body is built");
                    built.push(self.out.add(Node::Seq(prefix, inner)));
                }
            }
        }
        built.pop().expect("the end is built")
    }

    /// Builds `(call-with-values (lambda () (function passed ...)) consumer)` for a consumer that is a lambda with a fixed number
    /// of parameters. The call's values go straight into the parameters, and the lambda's body runs in place:
    ///
    /// ```text
    /// (let ((t (take-values 2 function passed ...)))
    ///   (let ((a (taken t 0)) (b (taken t 1)))
    ///     body))
    /// ```
    ///
    /// No closure is made for the consumer, and it is not called. A wrong number of values is an arity fault, as its call was.
    /// Returns `None` for any other consumer.
    pub(super) fn take(&mut self, consumer: Id<'d>, function: Id<'d>, passed: Span<'d, Id<'d>>) -> Option<Id<'d>> {
        let fun = self.lambda(consumer)?;
        let &[clause] = &self.out[self.out[fun].clauses] else { return None };
        let params = self.out[clause.params].to_vec();
        if clause.optional != 0 || clause.rest.is_some() || params.len() > MAX_TAKEN {
            return None;
        }
        self.taken(consumer);
        let count = Value::fixnum(params.len() as i64).expect("a small count is a fixnum");
        let mut call = vec![self.quote(count), function];
        call.extend_from_slice(&self.out[passed]);
        let request = Prim::Request(Request::Take);
        let temp = self.supply.fresh_var();
        let mut binds = vec![Bind::Val(temp, self.make(request, call))];
        for (index, param) in params.into_iter().enumerate() {
            let take = self.out.add(Node::Ref(temp));
            let index = self.quote(Value::fixnum(index as i64).expect("a small index is a fixnum"));
            binds.push(Bind::Val(param, self.make(Prim::Taken, vec![take, index])));
        }
        let binds = self.out.list(binds);
        Some(self.out.add(Node::Let(binds, clause.body)))
    }

    /// Returns whether `expr` gives the same value wherever it is read: a constant, a lambda, or a variable that nothing assigns.
    /// A `call-with-values` moves such a consumer past the code of its producer.
    pub(super) fn reads_alike(&self, expr: Id<'d>) -> bool {
        match self.out[expr] {
            Node::Lambda(_) | Node::Quote(_) => true,
            Node::Ref(var) => !self.assigned.contains(&var),
            _ => false,
        }
    }

    /// Returns the `Fun` if `expr` is a lambda or a single-reference variable in `lone_funcs`.
    pub(super) fn lambda(&self, expr: Id<'d>) -> Option<Fun<'d>> {
        match self.out[expr] {
            Node::Lambda(fun) => Some(fun),
            Node::Ref(var) => self.lone_funcs.get(&var).map(|&(fun, _)| fun),
            _ => None,
        }
    }

    /// Removes a consumed `lone_funcs` binding from its `let` frame after moving its body.
    pub(super) fn taken(&mut self, expr: Id<'d>) {
        let Node::Ref(var) = self.out[expr] else { return };
        let Some((_, frame)) = self.lone_funcs.remove(&var) else { return };
        self.local_funs.remove(&var);
        if self.trials.last().is_some_and(|trial| frame < trial.lets) {
            self.kept_log.push(KeptUndo::Restore(frame, self.lets[frame].kept.clone()));
        }
        self.lets[frame].kept.retain(|bind| !matches!(bind, Bind::Val(bound, _) if *bound == var));
    }

    /// Calls `consumer` with `values`, beta-reducing directly when `consumer` is an exact-arity plain lambda.
    pub(super) fn pass(&mut self, consumer: Id<'d>, values: Vec<Id<'d>>) -> Id<'d> {
        if let Some(fun) = self.lambda(consumer)
            && let Some(index) = self.out.chosen(fun, values.len())
        {
            let function = self.out[self.out[fun].clauses][index];
            if function.optional == 0 && function.rest.is_none() && self.out[function.params].len() == values.len() {
                self.taken(consumer);
                if values.is_empty() {
                    return function.body;
                }
                let params = self.out[function.params].to_vec();
                let binds = self.out.list(params.into_iter().zip(values).map(|(param, value)| Bind::Val(param, value)));
                return self.out.add(Node::Let(binds, function.body));
            }
        }
        let values = self.out.list(values);
        self.out.add(Node::App(consumer, values))
    }

    /// Returns the elements of `list` if it is a list whose pairs cp0 knows, such as the rest list of an integrated call. The
    /// elements are constants or variables, or the operands of `cons` calls that build the list in order.
    pub(super) fn spread(&mut self, list: Id<'d>) -> Option<Vec<Id<'d>>> {
        let mut items = Vec::new();
        let mut at = list;
        loop {
            if items.len() > MAX_REST_INLINE {
                return None;
            }
            match self.out[at] {
                Node::Quote(value) if value == Value::NULL => return Some(items),
                Node::Ref(var) => {
                    let [head, tail] = *self.known_pairs.get(&var)?;
                    items.push(self.out.add(head));
                    at = self.out.add(tail);
                }
                Node::Intrinsic(Prim::Intrinsic(Intrinsic::Cons), pair) => {
                    let &[head, tail] = &self.out[pair] else { return None };
                    items.push(head);
                    at = tail;
                }
                _ => return None,
            }
        }
    }
}
