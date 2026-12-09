//! Copies of built code: a call of a local procedure integrates a copy of the procedure's optimized clause (see
//! [`Cp0::integrate_local`]).
//!
//! The copy goes from `out` back to `src`, so cp0 optimizes it again with the call's operands. Every variable that the clause binds
//! gets a fresh one, and every lambda in it gets a fresh lambda ID with the same description. The copy is iterative: a node is
//! built after its children and the bodies of its functions.

use super::Cp0;
use crate::hash::HashMap;
use crate::ir::l2::{Bind, Clause, Fun, Function, Id, L2, Node};
use crate::Var;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Copies clause `index` of the built function `fun` into `src`, with fresh variables.
    pub(super) fn copy_clause(&mut self, fun: Fun<'d>, index: usize) -> Clause<'s> {
        let clause = self.out[self.out[fun].clauses][index];
        let mut fresh: HashMap<Var, Var> = HashMap::default();
        for &param in self.out[clause.params].iter().chain(&clause.rest) {
            fresh.insert(param, self.supply.fresh_var());
        }
        // Every variable bound in the clause, nested functions included, gets a fresh one before any read is copied.
        let mut bound = Vec::new();
        for id in self.out.deep(clause.body) {
            match self.out[id] {
                Node::Let(binds, _) => {
                    for &bind in &self.out[binds] {
                        match bind {
                            Bind::Val(var, _) => bound.push(var),
                            Bind::Fix(group) => {
                                for &(var, member) in &self.out[group] {
                                    bound.push(var);
                                    params_of(self.out, member, &mut bound);
                                }
                            }
                        }
                    }
                }
                Node::Lambda(member) => params_of(self.out, member, &mut bound),
                Node::Guard(var, ..) => bound.push(var),
                _ => {}
            }
        }
        for var in bound {
            fresh.insert(var, self.supply.fresh_var());
        }
        let mut built: HashMap<Id<'d>, Id<'s>> = HashMap::default();
        let mut todo = vec![(clause.body, false)];
        while let Some((id, ready)) = todo.pop() {
            if !ready {
                todo.push((id, true));
                self.out.children(id, |child| todo.push((child, false)));
                self.out.bodies(id, |body| todo.push((body, false)));
                continue;
            }
            let node = self.copied(id, &fresh, &built);
            self.src.at(self.out.site(id));
            let made = self.src.add(node);
            built.insert(id, made);
        }
        let params: Vec<Var> = self.out[clause.params].iter().map(|param| renamed(&fresh, *param)).collect();
        let params = self.src.list(params);
        let rest = clause.rest.map(|rest| renamed(&fresh, rest));
        Clause { optional: clause.optional, params, rest, body: built[&clause.body] }
    }

    /// Returns the copy of node `id`, whose children and function bodies are copied.
    fn copied(&mut self, id: Id<'d>, fresh: &HashMap<Var, Var>, built: &HashMap<Id<'d>, Id<'s>>) -> Node<'s, 'gc> {
        match self.out[id] {
            Node::Quote(value) => Node::Quote(value),
            Node::Ref(read) => Node::Ref(renamed(fresh, read)),
            Node::If(test, then, other) => Node::If(built[&test], built[&then], built[&other]),
            Node::Switch(index, arms, other) => {
                let arms: Vec<Id<'s>> = self.out[arms].iter().map(|arm| built[arm]).collect();
                Node::Switch(built[&index], self.src.list(arms), built[&other])
            }
            Node::Seq(first, second) => Node::Seq(built[&first], built[&second]),
            Node::Guard(bound, traced, body, handler) => Node::Guard(renamed(fresh, bound), traced, built[&body], built[&handler]),
            Node::Outside(guards, call) => Node::Outside(guards, built[&call]),
            Node::Let(binds, body) => {
                let mut copied = Vec::with_capacity(self.out[binds].len());
                for index in 0..self.out[binds].len() {
                    copied.push(match self.out[binds][index] {
                        Bind::Val(bound, init) => Bind::Val(renamed(fresh, bound), built[&init]),
                        Bind::Fix(group) => {
                            let mut members = Vec::with_capacity(self.out[group].len());
                            for member in 0..self.out[group].len() {
                                let (bound, fun) = self.out[group][member];
                                members.push((renamed(fresh, bound), self.copied_function(fun, fresh, built)));
                            }
                            Bind::Fix(self.src.list(members))
                        }
                    });
                }
                Node::Let(self.src.list(copied), built[&body])
            }
            Node::Set(assigned, value) => Node::Set(renamed(fresh, assigned), built[&value]),
            Node::App(callee, args) => {
                let args: Vec<Id<'s>> = self.out[args].iter().map(|arg| built[arg]).collect();
                Node::App(built[&callee], self.src.list(args))
            }
            Node::Lambda(fun) => Node::Lambda(self.copied_function(fun, fresh, built)),
            Node::Intrinsic(prim, args) => {
                let args: Vec<Id<'s>> = self.out[args].iter().map(|arg| built[arg]).collect();
                Node::Intrinsic(prim, self.src.list(args))
            }
            Node::ApplyIntrinsic(prim, args) => {
                let args: Vec<Id<'s>> = self.out[args].iter().map(|arg| built[arg]).collect();
                Node::ApplyIntrinsic(prim, self.src.list(args))
            }
        }
    }

    /// Returns the copy of function `fun`, whose clause bodies are copied. It gets a fresh lambda ID with the same description.
    fn copied_function(&mut self, fun: Fun<'d>, fresh: &HashMap<Var, Var>, built: &HashMap<Id<'d>, Id<'s>>) -> Fun<'s> {
        let mut clauses = Vec::with_capacity(self.out[self.out[fun].clauses].len());
        for index in 0..self.out[self.out[fun].clauses].len() {
            let clause = self.out[self.out[fun].clauses][index];
            let params: Vec<Var> = self.out[clause.params].iter().map(|param| renamed(fresh, *param)).collect();
            let params = self.src.list(params);
            let rest = clause.rest.map(|rest| renamed(fresh, rest));
            clauses.push(Clause { optional: clause.optional, params, rest, body: built[&clause.body] });
        }
        let id = self.supply.fresh_lambda();
        self.names.copy(self.out[fun].id, id);
        let clauses = self.src.list(clauses);
        self.src.function(Function { id, clauses })
    }
}

/// Returns the fresh variable of `var`, or `var` if the copied code does not bind it.
fn renamed(fresh: &HashMap<Var, Var>, var: Var) -> Var {
    fresh.get(&var).copied().unwrap_or(var)
}

/// Adds the parameters of every clause of `fun` to `bound`.
fn params_of<'d>(out: &L2<'d, '_>, fun: Fun<'d>, bound: &mut Vec<Var>) {
    for &clause in &out[out[fun].clauses] {
        bound.extend(out[clause.params].iter().chain(&clause.rest).copied());
    }
}
