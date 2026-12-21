//! Optional pass (`L2 -> L2`, after `cp0` and `prune`): type recovery, a small form of Chez Scheme's cptypes.
//!
//! The pass walks each function once, in evaluation order, and tracks the [`Kinds`] that each variable can hold. Only variables that
//! nothing assigns are tracked, so a fact about one holds wherever the variable is visible after the fact. Facts come from:
//! - a binding: the kinds that its expression returns, such as a number from `+` or a pair from `cons`;
//! - a branch: `(if (pair? x) a b)` knows that `x` is a pair in `a` and is not in `b`, and `(if x a b)` knows that `x` is false in `b`;
//! - a call that returns: after `(car x)`, `x` is a pair. A call with other arguments faults. See [`Needs`];
//! - a rest parameter, which holds a list.
//!
//! It then folds what the kinds decide:
//! - `(pair? x)` is `#t` if `x` holds only pairs, and `#f` if it holds no pairs;
//! - `(if x a b)` is `a` if `x` can't be false;
//! - `(not x)` is `#f` if `x` can't be false.
//!
//! ```text
//! (let ([n (+ a 1)]) (if (number? n) n 0))   =>   (let ([n (+ a 1)]) n)
//! (begin (car x) (if (pair? x) 1 2))         =>   (begin (car x) 1)
//! ```
//!
//! Facts learned in a branch, a guard body, a lambda body or a call argument end there. Facts from all the arguments of a call hold
//! after it: the back end may evaluate the arguments in any order.

use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_intrinsics::{Needs, Test};
use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_types::gc::Value;

use crate::hash::{HashMap, HashSet};
use crate::ir::l2::{Bind, Fun, Id, L2, Node, Span};
use crate::{Prim, Var};

/// The kinds of the false values.
const FALSE: Kinds = Kinds::of(Kind::Boolean).or(Kinds::of(Kind::Nil)).or(Kinds::of(Kind::None));

/// The false values that are not booleans. A value that passes a test can't be one of them, but can be `#t`.
const NOT_TRUE: Kinds = Kinds::of(Kind::Nil).or(Kinds::of(Kind::None));

/// What a variable holds on one side of a branch, if the test tells.
type Fact = Option<(Var, Kinds)>;

/// A step of the walk.
enum Task<'id> {
    /// Visits a node, before its children.
    Expr(Id<'id>),
    /// Finishes a node, after its children: folds it, records what it returns, and learns from its arguments.
    Done(Id<'id>),
    /// Records what a variable holds once its expression ran.
    Bound(Var, Id<'id>),
    /// Decides an `if` after its test ran.
    Test(Id<'id>),
    /// Walks the arms of a switch after its index ran.
    Switch(Id<'id>),
    /// Walks the clause bodies of a function. What it learns until then stays known in them.
    Functions(Fun<'id>),
    /// Starts an arm of a branch: forgets what earlier arms learned, then learns `fact`.
    Arm(Id<'id>, usize, Fact),
    /// Forgets the facts learned since the log had this length.
    Undo(usize),
    /// Starts gathering the facts of the arguments of a call.
    Open,
    /// Ends an argument: moves the facts that it learned to the gathered ones, and forgets them for the next argument.
    Gather(usize),
    /// Learns the facts gathered from all the arguments of a call.
    Close,
}

/// The state of the walk.
struct Types<'id> {
    /// The variables that some `set!` assigns. Nothing is known about them.
    assigned: HashSet<Var>,
    /// The kinds that each tracked variable can hold. A missing variable can hold any kind.
    known: HashMap<Var, Kinds>,
    /// Each change to `known`, with the kinds before it, so a branch can undo what it learned.
    log: Vec<(Var, Option<Kinds>)>,
    /// The kinds that each finished node returns, by node index.
    returns: Vec<Kinds>,
    /// The facts gathered from the arguments of the calls being walked, innermost last.
    gathered: Vec<Vec<(Var, Kinds)>>,
    todo: Vec<Task<'id>>,
    /// The kinds of the back end's object types. See [`BackendCompile::object_kinds`](ragwort_common_front::BackendCompile::object_kinds).
    objects: &'static [Kind],
}

impl<'id> L2<'id, '_> {
    /// Folds the type tests under `root` that the kinds of their arguments decide. `objects` are the kinds of the back end's
    /// object types.
    pub(crate) fn refine_types(&mut self, root: Id<'id>, objects: &'static [Kind]) {
        let mut assigned = HashSet::default();
        for node in self.nodes() {
            if let Node::Set(var, _) = node {
                assigned.insert(*var);
            }
        }
        let mut types = Types { assigned, known: HashMap::default(), log: Vec::new(), returns: vec![Kinds::ALL; self.nodes().len()], gathered: Vec::new(), todo: vec![Task::Expr(root)], objects };
        while let Some(task) = types.todo.pop() {
            types.step(self, task);
        }
    }
}

impl<'id> Types<'id> {
    /// Returns the kinds that `var` can hold.
    fn kinds_of(&self, var: Var) -> Kinds {
        self.known.get(&var).copied().unwrap_or(Kinds::ALL)
    }

    /// Learns that `var` holds one of `kinds`.
    fn narrow(&mut self, var: Var, kinds: Kinds) {
        if self.assigned.contains(&var) {
            return;
        }
        let before = self.kinds_of(var);
        let after = before.and(kinds);
        if after != before {
            let old = self.known.insert(var, after);
            self.log.push((var, old));
        }
    }

    /// Forgets the facts learned since the log had length `mark`.
    fn undo(&mut self, mark: usize) {
        while self.log.len() > mark {
            let Some((var, old)) = self.log.pop() else { break };
            match old {
                Some(kinds) => self.known.insert(var, kinds),
                None => self.known.remove(&var),
            };
        }
    }

    /// Returns the kinds that the finished node `id` returns.
    fn returned(&self, id: Id<'id>) -> Kinds {
        self.returns.get(id.index() as usize).copied().unwrap_or(Kinds::ALL)
    }

    fn set_returned(&mut self, id: Id<'id>, kinds: Kinds) {
        let at = id.index() as usize;
        if at >= self.returns.len() {
            self.returns.resize(at + 1, Kinds::ALL);
        }
        self.returns[at] = kinds;
    }

    /// Pushes the tasks that walk `callee`, if any, and `args` as the operands of one call, then `done`.
    fn arguments(&mut self, callee: Option<Id<'id>>, args: &[Id<'id>], done: Id<'id>) {
        let mark = self.log.len();
        self.todo.extend([Task::Done(done), Task::Close]);
        for &arg in args.iter().rev() {
            self.todo.extend([Task::Gather(mark), Task::Expr(arg)]);
        }
        if let Some(callee) = callee {
            self.todo.extend([Task::Gather(mark), Task::Expr(callee)]);
        }
        self.todo.push(Task::Open);
    }

    /// `#[inline]` keeps this in the codegen unit of the loop in [`L2::refine_types`], which is compiled with its tree type.
    #[inline]
    fn step<'gc>(&mut self, tree: &mut L2<'id, 'gc>, task: Task<'id>) {
        match task {
            Task::Expr(id) => self.enter(tree, id),
            Task::Done(id) => self.finish(tree, id),
            Task::Bound(var, init) => {
                let kinds = self.returned(init);
                self.narrow(var, kinds);
            }
            Task::Test(id) => self.branch_on_test(tree, id),
            Task::Switch(id) => {
                let Node::Switch(_, arms, other) = tree[id] else { return };
                let mark = self.log.len();
                self.todo.extend([Task::Done(id), Task::Undo(mark), Task::Arm(other, mark, None)]);
                for &arm in tree[arms].iter().rev() {
                    self.todo.push(Task::Arm(arm, mark, None));
                }
            }
            Task::Functions(fun) => self.functions(tree, fun),
            Task::Arm(body, mark, fact) => {
                self.undo(mark);
                if let Some((var, kinds)) = fact {
                    self.narrow(var, kinds);
                }
                self.todo.push(Task::Expr(body));
            }
            Task::Undo(mark) => self.undo(mark),
            Task::Open => self.gathered.push(Vec::new()),
            Task::Gather(mark) => {
                if self.log.len() > mark {
                    let mut learned = Vec::with_capacity(self.log.len() - mark);
                    for &(var, _) in &self.log[mark..] {
                        learned.push((var, self.kinds_of(var)));
                    }
                    self.undo(mark);
                    if let Some(gathered) = self.gathered.last_mut() {
                        gathered.extend(learned);
                    }
                }
            }
            Task::Close => {
                for (var, kinds) in self.gathered.pop().unwrap_or_default() {
                    self.narrow(var, kinds);
                }
            }
        }
    }

    /// Pushes the tasks that walk the children of `id`.
    fn enter<'gc>(&mut self, tree: &L2<'id, 'gc>, id: Id<'id>) {
        match tree[id] {
            Node::Quote(_) | Node::Ref(_) => self.todo.push(Task::Done(id)),
            Node::If(test, _, _) => self.todo.extend([Task::Test(id), Task::Expr(test)]),
            Node::Switch(index, _, _) => self.todo.extend([Task::Switch(id), Task::Expr(index)]),
            Node::Seq(first, second) => self.todo.extend([Task::Done(id), Task::Expr(second), Task::Expr(first)]),
            Node::Guard(_, _, body, handler) => {
                // The handler runs after part of the body, so it knows only what was known before the body.
                let mark = self.log.len();
                self.todo.extend([Task::Done(id), Task::Undo(mark), Task::Arm(handler, mark, None), Task::Arm(body, mark, None)]);
            }
            Node::Outside(_, call) => self.todo.extend([Task::Done(id), Task::Expr(call)]),
            Node::Let(binds, body) => {
                self.todo.extend([Task::Done(id), Task::Expr(body)]);
                for &bind in tree[binds].iter().rev() {
                    match bind {
                        Bind::Val(var, init) => self.todo.extend([Task::Bound(var, init), Task::Expr(init)]),
                        Bind::Fix(group) => {
                            for &(var, _) in &tree[group] {
                                self.narrow(var, Kinds::of(Kind::Procedure));
                            }
                            // The bodies are walked where the group is bound, after the bindings before it.
                            for &(_, fun) in tree[group].iter().rev() {
                                self.todo.push(Task::Functions(fun));
                            }
                        }
                    }
                }
            }
            Node::Set(_, value) => self.todo.extend([Task::Done(id), Task::Expr(value)]),
            Node::App(callee, args) => self.arguments(Some(callee), &tree[args], id),
            Node::Lambda(fun) => {
                self.todo.push(Task::Done(id));
                self.functions(tree, fun);
            }
            Node::Intrinsic(_, args) | Node::ApplyIntrinsic(_, args) => self.arguments(None, &tree[args], id),
        }
    }

    /// Pushes the tasks that walk the clause bodies of `fun`. What a body learns ends with it.
    fn functions<'gc>(&mut self, tree: &L2<'id, 'gc>, fun: Fun<'id>) {
        let mark = self.log.len();
        for clause in tree[tree[fun].clauses].iter().rev() {
            self.todo.extend([Task::Undo(mark), Task::Expr(clause.body)]);
            // A rest parameter holds a list. Only its body sees it, so the fact is not logged for an undo.
            if let Some(rest) = clause.rest
                && !self.assigned.contains(&rest)
            {
                self.known.insert(rest, Kinds::of(Kind::Null).or(Kinds::of(Kind::Pair)));
            }
        }
    }

    /// Decides the `if` at `id` once its test ran, or walks both arms with what the test tells each.
    fn branch_on_test<'gc>(&mut self, tree: &mut L2<'id, 'gc>, id: Id<'id>) {
        let Node::If(test, then, other) = tree[id] else { return };
        let returned = self.returned(test);
        let decided = match tree[test] {
            Node::Quote(value) => Some(!value.is_false()),
            _ if returned.and(FALSE).is_empty() => Some(true),
            _ if !returned.is_empty() && returned.without(NOT_TRUE).is_empty() => Some(false),
            _ => None,
        };
        if let Some(truth) = decided {
            let taken = if truth {
                then
            } else {
                other
            };
            tree.set(id, Node::Seq(test, taken));
            self.todo.extend([Task::Done(id), Task::Expr(taken)]);
            return;
        }
        let (passes, fails) = self.branch_facts(tree, test);
        let mark = self.log.len();
        self.todo.extend([Task::Done(id), Task::Undo(mark), Task::Arm(other, mark, fails), Task::Arm(then, mark, passes)]);
    }

    /// Returns what the variable that `test` tests holds when it passes, and when it fails.
    fn branch_facts<'gc>(&self, tree: &L2<'id, 'gc>, test: Id<'id>) -> (Fact, Fact) {
        match tree[test] {
            Node::Ref(var) => (Some((var, self.kinds_of(var).without(NOT_TRUE))), Some((var, self.kinds_of(var).and(FALSE)))),
            Node::Intrinsic(Prim::Intrinsic(Intrinsic::Not), args) if let &[inner] = &tree[args] => {
                let (passes, fails) = self.branch_facts(tree, inner);
                (fails, passes)
            }
            Node::Intrinsic(Prim::Intrinsic(intrinsic), args) => {
                let (var, sure, maybe) = match (intrinsic.test(), &tree[args]) {
                    (Some(test), &[value]) => {
                        let Node::Ref(var) = tree[value] else { return (None, None) };
                        (var, test.sure, test.maybe)
                    }
                    (None, &[value, set]) if intrinsic == Intrinsic::IsKindIn => {
                        let (Node::Ref(var), Node::Quote(set)) = (tree[value], tree[set]) else { return (None, None) };
                        let Some(set) = set.as_fixnum().and_then(Kinds::from_bits) else { return (None, None) };
                        (var, set, Kinds::NONE)
                    }
                    _ => return (None, None),
                };
                let known = self.kinds_of(var);
                (Some((var, known.and(sure.or(maybe)))), Some((var, known.without(sure))))
            }
            _ => (None, None),
        }
    }

    /// Finishes `id`: folds a test that the kinds decide, records what the node returns, and learns from a call that returned.
    fn finish<'gc>(&mut self, tree: &mut L2<'id, 'gc>, id: Id<'id>) {
        let returned = match tree[id] {
            Node::Quote(value) => Kinds::of(Kind::of_in(value, self.objects)),
            Node::Ref(var) => self.kinds_of(var),
            Node::Lambda(_) => Kinds::of(Kind::Procedure),
            Node::Seq(_, second) => self.returned(second),
            Node::Let(_, body) => self.returned(body),
            Node::If(_, then, other) => self.returned(then).or(self.returned(other)),
            Node::Switch(_, arms, other) => {
                let mut all = self.returned(other);
                for &arm in &tree[arms] {
                    all = all.or(self.returned(arm));
                }
                all
            }
            Node::Guard(..) | Node::Outside(..) | Node::App(..) => Kinds::ALL,
            Node::Set(..) => Kinds::of(Kind::Void),
            Node::ApplyIntrinsic(prim, _) => prim.returns(),
            Node::Intrinsic(prim, args) => {
                if let Some((arg, truth)) = self.evaluate_predicate(tree, prim, args) {
                    self.fold_test(tree, id, arg, truth);
                    self.set_returned(id, Kinds::of(Kind::Boolean));
                    return;
                }
                match prim.needs() {
                    Needs::Any => {}
                    Needs::First(kinds) => self.learn(tree, tree[args].first().copied(), kinds),
                    Needs::All(kinds) => {
                        for at in 0..tree[args].len() {
                            self.learn(tree, Some(tree[args][at]), kinds);
                        }
                    }
                }
                prim.returns()
            }
        };
        self.set_returned(id, returned);
    }

    /// Learns that the argument `arg` holds one of `kinds`, if it is a variable.
    fn learn<'gc>(&mut self, tree: &L2<'id, 'gc>, arg: Option<Id<'id>>, kinds: Kinds) {
        if let Some(arg) = arg
            && let Node::Ref(var) = tree[arg]
        {
            self.narrow(var, kinds);
        }
    }

    /// Returns the tested argument and the result of a call of `prim` with `args`, if the kinds of the argument decide it.
    fn evaluate_predicate<'gc>(&self, tree: &L2<'id, 'gc>, prim: Prim, args: Span<'id, Id<'id>>) -> Option<(Id<'id>, bool)> {
        let Prim::Intrinsic(intrinsic) = prim else { return None };
        let (arg, test) = match (&tree[args], intrinsic.test()) {
            (&[arg], test) => (arg, test),
            // `kind-in?` with a constant set of kinds tests the kind alone.
            (&[arg, set], None) if intrinsic == Intrinsic::IsKindIn => {
                let Node::Quote(set) = tree[set] else { return None };
                let set = Kinds::from_bits(set.as_fixnum()?)?;
                (arg, Some(Test { sure: set, maybe: Kinds::NONE, within: None }))
            }
            _ => return None,
        };
        let truth = self.decide_core_test(tree, intrinsic, arg, test)?;
        Some((arg, truth))
    }

    /// Returns the result of `intrinsic`, a type test `test` or `not`, of `arg`, if the kinds of `arg` decide it.
    fn decide_core_test<'gc>(&self, tree: &L2<'id, 'gc>, intrinsic: Intrinsic, arg: Id<'id>, test: Option<Test>) -> Option<bool> {
        let kinds = self.returned(arg);
        if kinds.is_empty() {
            return None;
        }
        if intrinsic == Intrinsic::Not {
            return if kinds.and(FALSE).is_empty() {
                Some(false)
            } else if kinds.without(NOT_TRUE).is_empty() {
                Some(true)
            } else {
                None
            };
        }
        let test = test?;
        // A call whose argument is a literal is cp0's to fold.
        if let Node::Quote(_) = tree[arg] {
            return None;
        }
        if kinds.without(test.sure).is_empty() {
            Some(true)
        } else if kinds.and(test.kinds()).is_empty() {
            Some(false)
        } else {
            None
        }
    }

    /// Replaces the call at `id` with `truth`, after its argument `arg`.
    fn fold_test<'gc>(&mut self, tree: &mut L2<'id, 'gc>, id: Id<'id>, arg: Id<'id>, truth: bool) {
        let value = if truth {
            Value::TRUE
        } else {
            Value::FALSE
        };
        if let Node::Ref(_) | Node::Quote(_) = tree[arg] {
            tree.set(id, Node::Quote(value));
        } else {
            let constant = tree.add(Node::Quote(value));
            tree.set(id, Node::Seq(arg, constant));
        }
    }
}
