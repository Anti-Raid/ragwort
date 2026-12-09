//! Trials: integrating a procedure's template at a call, and throwing the result away if it grows too big.
//!
//! A trial starts when cp0 integrates a template. It ends when the expansion is built. While a trial is open, every change to cp0's
//! maps is logged. If the trial goes over a limit, cp0 aborts it at once, as Chez does:
//! - the task stack and cp0's stacks go back to their lengths at the start;
//! - the logs are undone, newest first;
//! - the call is built as an ordinary call.
//!
//! Limits, as in Waddell and Dybvig's cp0:
//! - score: the nodes that the trial builds, not counting the nodes of aborted inner trials or of lazy operands;
//! - effort: the tasks that the trial runs, including the tasks of inner trials. Lazy operands do not count.
//!
//! A form may start only so many trials (see [`budget`]), so compile time stays linear in the form's size.

use std::hash::Hash;
use std::ops::Deref;

use ragwort_front::template::{Inline, Placer};
use ragwort_types::gc::Value;
use ragwort_types::string::Strings;
use ragwort_types::symbol::Symbols;
use ragwort_vm_core::CoreIntrinsic;

use super::{Arg, BindIn, Cp0, Init, KeptUndo, MAX_REST_INLINE, Source, Task, Trial, Who, count_uses};
use crate::hash::{HashMap, HashSet};
use crate::ir::l2::{Bind, Clause, Id, L2, Node, Span};
use crate::template::{self as templates, Origin};
use crate::{Prim, SlotOp, Var};

/// The most nodes that a trial may build.
pub(super) const MAX_SCORE: usize = 48;
/// The most tasks that a trial may run.
pub(super) const MAX_EFFORT: u64 = 1000;

/// Returns the number of trials that a form of `nodes` nodes may start.
pub(super) fn budget(nodes: usize) -> usize {
    16 + nodes / 2
}

/// What [`Cp0::prune`] knows about a parameter.
#[derive(Clone, Copy)]
enum Shape<'gc> {
    Value(Value<'gc>),
    /// A rest list that is not empty.
    Pair,
}

/// Returns the value of test `test` if it is a parameter in `known`, `null?` or `pair?` of one, or `not` of such a test.
fn decided<'s, 'gc>(tree: &L2<'s, 'gc>, test: Id<'s>, known: &HashMap<Var, Shape<'gc>>) -> Option<bool> {
    let mut negated = false;
    let mut at = test;
    // A template holds few nodes, so a chain of `not`s is short.
    while let Node::Intrinsic(Prim::Core(CoreIntrinsic::Not), args) = tree[at]
        && let &[arg] = &tree[args]
    {
        negated = !negated;
        at = arg;
    }
    let holds = match tree[at] {
        Node::Ref(var) => match *known.get(&var)? {
            Shape::Value(value) => !value.is_false(),
            Shape::Pair => true,
        },
        Node::Intrinsic(Prim::Core(intrinsic), args) => {
            let &[arg] = &tree[args] else { return None };
            let Node::Ref(var) = tree[arg] else { return None };
            let shape = *known.get(&var)?;
            match (intrinsic, shape) {
                (CoreIntrinsic::IsNull, Shape::Value(value)) => value == Value::NULL,
                (CoreIntrinsic::IsNull, Shape::Pair) => false,
                (CoreIntrinsic::IsPair, Shape::Pair) => true,
                (CoreIntrinsic::IsPair, Shape::Value(value)) if value == Value::NULL => false,
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(holds != negated)
}

/// Returns whether the code at `body` reads each of `heavy` once, in their order, before it does anything that another operand's
/// evaluation could observe, and not in a branch, a lambda or a guard. An operand of such a parameter can then move to its read: it
/// is evaluated at the same point relative to the others, and exactly once.
fn linear<'s>(tree: &L2<'s, '_>, body: Id<'s>, heavy: &[Var]) -> bool {
    enum Step<'s> {
        Node(Id<'s>, bool),
        /// Code with an effect has run.
        Effect,
    }
    let mut next = 0;
    let mut quiet = true;
    let mut todo = vec![Step::Node(body, false)];
    while let Some(step) = todo.pop() {
        let (id, branch) = match step {
            Step::Effect => {
                quiet = false;
                continue;
            }
            Step::Node(id, branch) => (id, branch),
        };
        match tree[id] {
            Node::Ref(var) => {
                if let Some(index) = heavy.iter().position(|&param| param == var) {
                    if branch || !quiet || index != next {
                        return false;
                    }
                    next += 1;
                }
            }
            Node::Quote(_) => {}
            Node::Lambda(_) => {
                if reads_any(tree, id, heavy) {
                    return false;
                }
            }
            Node::If(test, then, other) => todo.extend([Step::Node(other, true), Step::Node(then, true), Step::Effect, Step::Node(test, branch)]),
            Node::Switch(index, arms, other) => {
                todo.push(Step::Node(other, true));
                todo.extend(tree[arms].iter().rev().map(|&arm| Step::Node(arm, true)));
                todo.extend([Step::Effect, Step::Node(index, branch)]);
            }
            Node::Seq(first, second) => todo.extend([Step::Node(second, branch), Step::Node(first, branch)]),
            Node::Let(binds, inner) => {
                todo.push(Step::Node(inner, branch));
                for &bind in tree[binds].iter().rev() {
                    match bind {
                        Bind::Val(_, init) => todo.push(Step::Node(init, branch)),
                        Bind::Fix(group) => {
                            for &(_, fun) in &tree[group] {
                                for clause in &tree[tree[fun].clauses] {
                                    if reads_any(tree, clause.body, heavy) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Node::Set(var, value) => {
                if heavy.contains(&var) {
                    return false;
                }
                todo.extend([Step::Effect, Step::Node(value, branch)]);
            }
            Node::App(callee, args) => {
                todo.push(Step::Effect);
                todo.extend(tree[args].iter().rev().map(|&arg| Step::Node(arg, branch)));
                todo.push(Step::Node(callee, branch));
            }
            Node::Intrinsic(prim, args) => {
                if !prim.is_discardable() {
                    todo.push(Step::Effect);
                }
                todo.extend(tree[args].iter().rev().map(|&arg| Step::Node(arg, branch)));
            }
            Node::ApplyIntrinsic(_, args) => {
                todo.push(Step::Effect);
                todo.extend(tree[args].iter().rev().map(|&arg| Step::Node(arg, branch)));
            }
            // A guard could catch a fault of an operand that moved into its body.
            Node::Guard(_, _, body, handler) => todo.extend([Step::Node(handler, true), Step::Effect, Step::Node(body, true)]),
            Node::Outside(_, call) => todo.extend([Step::Effect, Step::Node(call, branch)]),
        }
    }
    next == heavy.len()
}

/// Returns whether the code at `root`, nested functions included, reads one of `vars`.
fn reads_any<'s>(tree: &L2<'s, '_>, root: Id<'s>, vars: &[Var]) -> bool {
    tree.deep(root).any(|id| matches!(tree[id], Node::Ref(var) | Node::Set(var, _) if vars.contains(&var)))
}

/// A map whose changes can be undone while logging is on.
pub(super) struct Logged<K, V> {
    map: HashMap<K, V>,
    /// Each change, as the key and the value it had before.
    log: Vec<(K, Option<V>)>,
    logging: bool,
}

impl<K, V> Default for Logged<K, V> {
    fn default() -> Self {
        Self { map: HashMap::default(), log: Vec::new(), logging: false }
    }
}

impl<K, V> Deref for Logged<K, V> {
    type Target = HashMap<K, V>;

    fn deref(&self) -> &HashMap<K, V> {
        &self.map
    }
}

impl<K: Copy + Eq + Hash, V: Clone> Logged<K, V> {
    pub(super) fn new(map: HashMap<K, V>) -> Self {
        Self { map, log: Vec::new(), logging: false }
    }

    pub(super) fn insert(&mut self, key: K, value: V) -> Option<V> {
        let old = self.map.insert(key, value);
        if self.logging {
            self.log.push((key, old.clone()));
        }
        old
    }

    pub(super) fn remove(&mut self, key: &K) -> Option<V> {
        let old = self.map.remove(key);
        if self.logging && old.is_some() {
            self.log.push((*key, old.clone()));
        }
        old
    }

    pub(super) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        if self.logging
            && let Some(value) = self.map.get(key)
        {
            self.log.push((*key, Some(value.clone())));
        }
        self.map.get_mut(key)
    }

    /// Returns the length of the log, for [`Logged::rewind`].
    pub(super) fn mark(&self) -> usize {
        self.log.len()
    }

    /// Undoes the changes logged since `mark`.
    pub(super) fn rewind(&mut self, mark: usize) {
        while self.log.len() > mark {
            let Some((key, old)) = self.log.pop() else { break };
            match old {
                Some(value) => _ = self.map.insert(key, value),
                None => _ = self.map.remove(&key),
            }
        }
    }

    /// Starts or stops logging. Stopping drops the log.
    pub(super) fn log(&mut self, on: bool) {
        self.logging = on;
        if !on {
            self.log.clear();
        }
    }
}

impl<K: Copy + Eq + Hash, V: Clone + Default> Logged<K, V> {
    /// Returns the value of `key`, inserting the default value first if there is none.
    pub(super) fn or_default(&mut self, key: K) -> &mut V {
        if self.logging {
            self.log.push((key, self.map.get(&key).cloned()));
        }
        self.map.entry(key).or_default()
    }
}

/// A set whose changes can be undone while logging is on.
pub(super) struct LoggedSet<K> {
    set: HashSet<K>,
    /// Each change, as the key and whether the set held it before.
    log: Vec<(K, bool)>,
    logging: bool,
}

impl<K> Deref for LoggedSet<K> {
    type Target = HashSet<K>;

    fn deref(&self) -> &HashSet<K> {
        &self.set
    }
}

impl<K: Copy + Eq + Hash> LoggedSet<K> {
    pub(super) fn new(set: HashSet<K>) -> Self {
        Self { set, log: Vec::new(), logging: false }
    }

    /// Adds `key`. Returns whether it is new.
    pub(super) fn insert(&mut self, key: K) -> bool {
        let added = self.set.insert(key);
        if self.logging && added {
            self.log.push((key, false));
        }
        added
    }

    /// Removes `key`. Returns whether the set held it.
    pub(super) fn remove(&mut self, key: &K) -> bool {
        let removed = self.set.remove(key);
        if self.logging && removed {
            self.log.push((*key, true));
        }
        removed
    }

    pub(super) fn mark(&self) -> usize {
        self.log.len()
    }

    pub(super) fn rewind(&mut self, mark: usize) {
        while self.log.len() > mark {
            let Some((key, held)) = self.log.pop() else { break };
            if held {
                self.set.insert(key);
            } else {
                self.set.remove(&key);
            }
        }
    }

    pub(super) fn log(&mut self, on: bool) {
        self.logging = on;
        if !on {
            self.log.clear();
        }
    }
}

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Returns the procedure whose template the call of `function` with `args` may integrate, and which operands stay lazy: bit `i`
    /// is set if operand `i` is a lambda that binds a fixed parameter. A guarded expansion has no lazy operands, since its fallback
    /// call reads every operand too.
    pub(super) fn integrable(&self, function: Id<'d>, args: Span<'s, Id<'s>>) -> Option<(Source<'gc>, u64)> {
        let count = self.src[args].len();
        let source = match self.out[function] {
            Node::Quote(value) => Source::Import(*self.imports.get(&value.to_bits())?),
            Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), _) => {
                if self.unit?.struct_call(slot, count).is_some() {
                    return Some((Source::Struct(slot), 0));
                }
                Source::Own(slot)
            }
            _ => return None,
        };
        let (fixed, guarded) = match source {
            Source::Import(import) => (import.template(self.mc, count)?.0.clause(count)?.params.len as usize, false),
            Source::Own(slot) => {
                let own = self.unit?.own_template(slot, count)?;
                (own.inline.clause(count)?.params.len as usize, own.guarded)
            }
            Source::Struct(_) => return None,
        };
        // Each element of a rest list is a `cons`.
        if count.saturating_sub(fixed) > MAX_REST_INLINE {
            return None;
        }
        let mut lazy = 0;
        if !guarded {
            for (index, &arg) in self.src[args].iter().enumerate().take(fixed.min(64)) {
                if matches!(self.src[arg], Node::Lambda(_)) {
                    lazy |= 1 << index;
                }
            }
        }
        Some((source, lazy))
    }

    /// Integrates the template of `source` at the call at `site`, whose callee and operands that are not lazy are built. See
    /// [`Cp0::integrable`].
    pub(super) fn integrate(&mut self, source: Source<'gc>, args: Span<'s, Id<'s>>, site: u32, lazy: u64, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        let count = self.src[args].len();
        let lazies = lazy.count_ones() as usize;
        let mut done = self.last(count - lazies).into_iter();
        let function = self.pop();
        let mut operands = Vec::with_capacity(count);
        for (index, &arg) in self.src[args].iter().enumerate() {
            if index < 64 && lazy >> index & 1 == 1 {
                operands.push(Arg::Lazy(arg));
            } else {
                operands.push(Arg::Done(done.next().expect("an operand built")));
            }
        }
        self.at(site);
        let unit = self.unit;
        let (inline, procedure, origin, guarded, who, name) = match source {
            Source::Struct(slot) => return self.integrate_struct(slot, function, operands, site, then),
            Source::Import(import) => {
                let Some((inline, procedure)) = import.template(self.mc, count) else { return self.residual(function, operands, site, then) };
                // An expansion of a wrapper records no inlined call, so it needs no name.
                let name = if inline.is_wrapper() {
                    None
                } else {
                    Symbols::of_arena(self.mc).ok().and_then(|symbols| symbols.intern_str(&Strings::new(self.mc), import.name).ok()).map(|symbol| symbol.value(self.mc))
                };
                (inline, Some(procedure), Origin::Import(import), false, Who::Value(procedure.to_bits()), name)
            }
            Source::Own(slot) => {
                let Some((unit, own)) = unit.and_then(|unit| Some((unit, unit.own_template(slot, count)?))) else {
                    return self.residual(function, operands, site, then);
                };
                (own.inline, own.procedure, Origin::Own(unit), own.guarded, Who::Slot(slot), unit.slot_name(self.mc, slot))
            }
        };
        if self.budget == 0 || self.trials.iter().any(|trial| trial.who == who) {
            return self.residual(function, operands, site, then);
        }
        self.budget -= 1;
        self.start_trial(who, function, operands.clone(), site);
        let own = matches!(source, Source::Own(_));
        let Some(clause) = self.expand(inline, &operands, origin, procedure, name, own, site) else { return self.abort(then) };
        if guarded && let Some(procedure) = procedure {
            self.guarded(clause, function, procedure, operands, then);
        } else {
            let binds = self.bind_operands(clause, operands);
            self.open_let(binds, clause.body, then);
        }
        then.push(Task::TrialEnd);
    }

    /// Integrates the template of struct procedure `slot`. It is one operation, so no trial is needed.
    fn integrate_struct(&mut self, slot: u32, function: Id<'d>, operands: Vec<Arg<'s, 'd>>, site: u32, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        let count = operands.len();
        let Some(unit) = self.unit else { return self.residual(function, operands, site, then) };
        let Some(call) = unit.struct_call(slot, count) else { return self.residual(function, operands, site, then) };
        let (inline, _, _) = call.parts();
        let Some(clause) = self.expand(&inline, &operands, Origin::Own(unit), None, None, false, site) else { return self.residual(function, operands, site, then) };
        let mut binds = Vec::with_capacity(count + 1);
        // A read of a variable that may be undefined still runs first, so the call fails as an ordinary call would.
        if !self.out.is_pure(self.mc, function) {
            binds.push(BindIn::Val(self.supply.fresh_var(), Init::Done(function)));
        }
        binds.extend(self.bind_operands(clause, operands));
        self.open_let(binds, clause.body, then);
    }

    /// Copies the clause of `inline` for `count` operands into `src`, records the inlined call, and counts the uses of its variables.
    #[allow(clippy::too_many_arguments)]
    fn expand(&mut self, inline: &Inline, operands: &[Arg<'s, 'd>], origin: Origin<'_, 'gc>, procedure: Option<Value<'gc>>, name: Option<Value<'gc>>, own: bool, site: u32) -> Option<Clause<'s>> {
        let mut placer = Placer::start(self.mc, &mut self.names.sites, inline, name, site, own).ok()?;
        let mut copy = templates::Copy { mc: self.mc, src: &mut *self.src, supply: &mut self.supply, names: &mut *self.names, imports: &mut *self.imports };
        let clause = templates::expand(&mut copy, inline, operands.len(), origin, procedure, placer.as_mut(), site).ok()??;
        self.at(site);
        self.prune(clause, operands);
        self.count_more(clause.body);
        Some(clause)
    }

    /// Drops the branches of the expansion `clause` that tests of constant operands decide, such as the test whether the rest list is
    /// empty. The uses of the parameters are counted after this, so a lambda operand called in one branch is called once.
    fn prune(&mut self, clause: Clause<'s>, operands: &[Arg<'s, 'd>]) {
        let params = self.src[clause.params].to_vec();
        let mut known = HashMap::default();
        for (index, &param) in params.iter().enumerate() {
            match operands.get(index) {
                Some(&Arg::Done(id)) => {
                    if let Node::Quote(value) = self.out[id] {
                        known.insert(param, Shape::Value(value));
                    }
                }
                Some(Arg::Lazy(_)) => {}
                None => _ = known.insert(param, Shape::Value(Value::UNSUPPLIED)),
            }
        }
        if let Some(rest) = clause.rest {
            let shape = if operands.len() > params.len() {
                Shape::Pair
            } else {
                Shape::Value(Value::NULL)
            };
            known.insert(rest, shape);
        }
        if known.is_empty() {
            return;
        }
        // A parameter that the code assigns is not known.
        for id in self.src.deep(clause.body) {
            if let Node::Set(var, _) = self.src[id] {
                known.remove(&var);
            }
        }
        let mut todo = vec![clause.body];
        while let Some(id) = todo.pop() {
            while let Node::If(test, then, other) = self.src[id]
                && let Some(holds) = decided(self.src, test, &known)
            {
                let chosen = if holds {
                    then
                } else {
                    other
                };
                let site = self.src.site(chosen);
                self.src.set(id, self.src[chosen]);
                self.src.set_site(id, site);
            }
            self.src.children(id, |child| todo.push(child));
            self.src.bodies(id, |child| todo.push(child));
        }
    }

    /// Binds the parameters of `clause` to `operands`: a lazy one stays in source form, a missing optional one is unsupplied, and the
    /// rest list is built from the operands left. Each pair of the rest list gets a variable, so `known_pairs` knows the whole list and
    /// an `apply` of it can spread it (see [`Cp0::spread`]).
    fn bind_operands(&mut self, clause: Clause<'s>, operands: Vec<Arg<'s, 'd>>) -> Vec<BindIn<'s, 'd>> {
        let params = self.src[clause.params].to_vec();
        let mut binds = Vec::with_capacity(params.len() + 1);
        // The parameters whose operands are not constants or variables, if each can move to its read.
        let mut heavy = Vec::new();
        for (&param, &operand) in params.iter().zip(&operands) {
            if let Arg::Done(id) = operand
                && !self.copyable(id)
            {
                heavy.push(param);
            }
        }
        let rest_quiet = operands.iter().skip(params.len()).all(|&operand| matches!(operand, Arg::Done(id) if self.copyable(id)));
        let moved = !heavy.is_empty() && rest_quiet && linear(self.src, clause.body, &heavy);
        let mut operands = operands.into_iter();
        for param in params {
            let init = match operands.next() {
                Some(Arg::Done(id)) if moved && heavy.contains(&param) => Init::Moved(id),
                Some(Arg::Done(id)) => Init::Done(id),
                Some(Arg::Lazy(id)) => Init::Operand(id),
                None => Init::Done(self.quote(Value::UNSUPPLIED)),
            };
            binds.push(BindIn::Val(param, init));
        }
        if let Some(rest) = clause.rest {
            let mut items = Vec::new();
            for operand in operands {
                match operand {
                    Arg::Done(id) => items.push(id),
                    Arg::Lazy(_) => unreachable!("a lazy operand binds a fixed parameter"),
                }
            }
            // The operands keep their order: one that is not a constant or a variable is bound first.
            for item in &mut items {
                if !self.copyable(*item) {
                    let var = self.supply.fresh_var();
                    binds.push(BindIn::Val(var, Init::Done(*item)));
                    *item = self.out.add(Node::Ref(var));
                }
            }
            let mut list = self.quote(Value::NULL);
            for (index, item) in items.into_iter().enumerate().rev() {
                let pair = self.opt_intrinsic(Prim::Core(CoreIntrinsic::Cons), vec![item, list]);
                if index == 0 {
                    list = pair;
                } else {
                    let var = self.supply.fresh_var();
                    binds.push(BindIn::Val(var, Init::Done(pair)));
                    list = self.out.add(Node::Ref(var));
                }
            }
            binds.push(BindIn::Val(rest, Init::Done(list)));
        }
        binds
    }

    /// Integrates `clause` behind a test that the callee is still `procedure`, as a program may assign the module's variable:
    ///
    /// ```text
    /// (f a)   =>   (let ((g f) (x a)) (if (eq? g 'procedure) body[x] (g x)))
    /// ```
    fn guarded(&mut self, clause: Clause<'s>, function: Id<'d>, procedure: Value<'gc>, operands: Vec<Arg<'s, 'd>>, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        let callee = self.supply.fresh_var();
        let mut binds = vec![BindIn::Val(callee, Init::Done(function))];
        let mut held = Vec::with_capacity(operands.len());
        for operand in operands {
            let Arg::Done(id) = operand else { unreachable!("a guarded call has no lazy operands") };
            let var = self.supply.fresh_var();
            binds.push(BindIn::Val(var, Init::Done(id)));
            held.push(var);
        }
        let src = &mut *self.src;
        let params = src[clause.params].to_vec();
        let mut inner = Vec::with_capacity(params.len() + 1);
        let mut values = Vec::with_capacity(params.len() + 1);
        for (index, &param) in params.iter().enumerate() {
            let value = match held.get(index) {
                Some(&var) => Node::Ref(var),
                None => Node::Quote(Value::UNSUPPLIED),
            };
            let value = src.add(value);
            values.push(value);
            inner.push(Bind::Val(param, value));
        }
        if let Some(rest) = clause.rest {
            let mut list = src.add(Node::Quote(Value::NULL));
            for &var in held.iter().skip(params.len()).rev() {
                let item = src.add(Node::Ref(var));
                let pair = src.list([item, list]);
                list = src.add(Node::Intrinsic(Prim::Core(CoreIntrinsic::Cons), pair));
            }
            values.push(list);
            inner.push(Bind::Val(rest, list));
        }
        let inner = src.list(inner);
        let expansion = src.add(Node::Let(inner, clause.body));
        let reference = src.add(Node::Ref(callee));
        let expected = src.add(Node::Quote(procedure));
        let operands = src.list([reference, expected]);
        let test = src.add(Node::Intrinsic(Prim::Core(CoreIntrinsic::Eq), operands));
        let reference = src.add(Node::Ref(callee));
        let refs: Vec<Id<'s>> = held.iter().map(|&var| src.add(Node::Ref(var))).collect();
        let refs = src.list(refs);
        let call = src.add(Node::App(reference, refs));
        let guard = src.add(Node::If(test, expansion, call));
        // The expansion is counted already.
        self.count_more(test);
        self.count_more(call);
        for value in values {
            self.count_more(value);
        }
        self.open_let(binds, guard, then);
    }

    /// Builds the call of `function` with `operands` as an ordinary call.
    pub(super) fn residual(&mut self, function: Id<'d>, operands: Vec<Arg<'s, 'd>>, site: u32, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        self.vals.push(function);
        let count = operands.len();
        for operand in operands {
            then.push(match operand {
                Arg::Done(id) => Task::Push(id),
                Arg::Lazy(id) => Task::Expr(id),
            });
        }
        then.extend([Task::At(site), Task::Call(count)]);
    }

    /// Adds the uses of the variables in the code at `root` in `src` to the counts.
    fn count_more(&mut self, root: Id<'s>) {
        let (mut uses, mut used, mut assigned) = (HashMap::default(), HashSet::default(), HashSet::default());
        count_uses(self.src, root, &mut uses, &mut used, &mut assigned);
        for (var, stats) in uses {
            let entry = self.uses.or_default(var);
            entry.total += stats.total;
            entry.valid_calls += stats.valid_calls;
            if stats.valid_calls > 0 {
                entry.call_arity = stats.call_arity;
            }
        }
        for var in used {
            self.used.insert(var);
        }
        for var in assigned {
            self.assigned.insert(var);
        }
    }

    /// Adds `bind` to the bindings of `let` frame `frame`, logging it if the frame is outside the innermost trial.
    pub(super) fn keep(&mut self, frame: usize, bind: Bind<'d>) {
        if self.trials.last().is_some_and(|trial| frame < trial.lets) {
            self.kept_log.push(KeptUndo::Truncate(frame, self.lets[frame].kept.len()));
        }
        self.lets[frame].kept.push(bind);
    }

    fn start_trial(&mut self, who: Who, function: Id<'d>, args: Vec<Arg<'s, 'd>>, site: u32) {
        if self.trials.is_empty() {
            self.log(true);
        }
        let in_operand = self.trials.last().is_some_and(|trial| trial.open_operands > 0);
        let trial = Trial {
            who,
            function,
            args,
            site,
            todo: self.todo_len,
            vals: self.vals.len(),
            arms: self.arms.len(),
            lets: self.lets.len(),
            small_bodies: self.small_bodies.len(),
            learned: self.learned.len(),
            hidden: self.hidden.len(),
            operands: self.operands.len(),
            logs: self.log_marks(),
            kept: self.kept_log.len(),
            src_sites: self.src_sites.len(),
            out_sites: self.out_sites.len(),
            sites: self.names.sites.mark(),
            next_var: self.supply.next_var,
            slot_derived: self.slot_derived.clone(),
            inline_depth: self.inline_depth,
            rule_depth: self.rule_depth,
            rule_budget: self.rule_budget,
            out: self.out.nodes().len(),
            effort: 0,
            uncounted: 0,
            open_operands: 0,
            in_operand,
        };
        self.trials.push(trial);
    }

    /// Ends the innermost trial, whose expansion is built. Its effort counts toward the trial around it.
    pub(super) fn end_trial(&mut self, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        if self.always_abort {
            return self.abort(then);
        }
        let Some(trial) = self.trials.pop() else { return };
        match self.trials.last_mut() {
            Some(outer) => {
                if !trial.in_operand {
                    outer.effort += trial.effort;
                }
            }
            None => self.log(false),
        }
    }

    /// Counts the task just run toward the innermost trial. Returns the task stack length to go back to if the trial is over a
    /// limit; the caller truncates the stack and calls [`Cp0::abort`].
    pub(super) fn over(&mut self) -> Option<usize> {
        let built = self.out.nodes().len();
        let trial = self.trials.last_mut()?;
        if trial.open_operands > 0 {
            return None;
        }
        trial.effort += 1;
        let score = (built - trial.out).saturating_sub(trial.uncounted);
        if trial.effort > MAX_EFFORT || score > MAX_SCORE {
            Some(trial.todo)
        } else {
            None
        }
    }

    /// Aborts the innermost trial: undoes what it changed, and builds its call as an ordinary call. The task stack must be back at the
    /// trial's start.
    pub(super) fn abort(&mut self, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        let Some(trial) = self.trials.pop() else { return };
        self.rewind_logs(&trial.logs);
        while self.kept_log.len() > trial.kept {
            let Some(undo) = self.kept_log.pop() else { break };
            match undo {
                KeptUndo::Truncate(frame, len) => self.lets[frame].kept.truncate(len),
                KeptUndo::Restore(frame, kept) => self.lets[frame].kept = kept,
            }
        }
        while self.src_sites.len() > trial.src_sites {
            let Some((id, site)) = self.src_sites.pop() else { break };
            self.src.set_site(id, site);
        }
        while self.out_sites.len() > trial.out_sites {
            let Some((id, site)) = self.out_sites.pop() else { break };
            self.out.set_site(id, site);
        }
        self.vals.truncate(trial.vals);
        self.arms.truncate(trial.arms);
        self.lets.truncate(trial.lets);
        self.small_bodies.truncate(trial.small_bodies);
        self.learned.truncate(trial.learned);
        self.hidden.truncate(trial.hidden);
        self.operands.truncate(trial.operands);
        self.names.sites.rewind(trial.sites);
        // Lambda IDs are not reused: the descriptions of the lambdas that the trial made stay, unused.
        self.supply.next_var = trial.next_var;
        self.slot_derived = trial.slot_derived;
        self.inline_depth = trial.inline_depth;
        self.rule_depth = trial.rule_depth;
        self.rule_budget = trial.rule_budget;
        let built = self.out.nodes().len();
        match self.trials.last_mut() {
            Some(outer) => {
                outer.uncounted += built - trial.out;
                if !trial.in_operand {
                    outer.effort += trial.effort;
                }
            }
            None => self.log(false),
        }
        self.at(trial.site);
        self.residual(trial.function, trial.args, trial.site, then);
    }

    /// Starts or stops logging the changes to cp0's maps. Stopping drops the logs.
    fn log(&mut self, on: bool) {
        self.uses.log(on);
        self.used.log(on);
        self.assigned.log(on);
        self.subst.log(on);
        self.truthy_vars.log(on);
        self.falsy_vars.log(on);
        self.pred_facts.log(on);
        self.single_use.log(on);
        self.small_funcs.log(on);
        self.lone_funcs.log(on);
        self.known_pairs.log(on);
        self.known_made.log(on);
        self.known_structs.log(on);
        self.known_kinds.log(on);
        self.known_tables.log(on);
        self.derived.log(on);
        if !on {
            self.kept_log.clear();
            self.src_sites.clear();
            self.out_sites.clear();
        }
    }

    /// Returns the lengths of the logs, in the order [`Cp0::rewind_logs`] reads them.
    fn log_marks(&self) -> Vec<usize> {
        vec![
            self.uses.mark(),
            self.used.mark(),
            self.assigned.mark(),
            self.subst.mark(),
            self.truthy_vars.mark(),
            self.falsy_vars.mark(),
            self.pred_facts.mark(),
            self.single_use.mark(),
            self.small_funcs.mark(),
            self.lone_funcs.mark(),
            self.known_pairs.mark(),
            self.known_made.mark(),
            self.known_structs.mark(),
            self.known_kinds.mark(),
            self.known_tables.mark(),
            self.derived.mark(),
        ]
    }

    fn rewind_logs(&mut self, marks: &[usize]) {
        let &[uses, used, assigned, subst, truthy, falsy, pred, single, small, lone, pairs, made, structs, kinds, tables, derived] = marks else {
            unreachable!("a mark per log")
        };
        self.uses.rewind(uses);
        self.used.rewind(used);
        self.assigned.rewind(assigned);
        self.subst.rewind(subst);
        self.truthy_vars.rewind(truthy);
        self.falsy_vars.rewind(falsy);
        self.pred_facts.rewind(pred);
        self.single_use.rewind(single);
        self.small_funcs.rewind(small);
        self.lone_funcs.rewind(lone);
        self.known_pairs.rewind(pairs);
        self.known_made.rewind(made);
        self.known_structs.rewind(structs);
        self.known_kinds.rewind(kinds);
        self.known_tables.rewind(tables);
        self.derived.rewind(derived);
    }
}
