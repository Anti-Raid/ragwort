//! Pass 5 (`L3 -> L3`): Contification optimization.
//!
//! Contification turns local functions into join points (intra-procedural continuations), replacing
//! function calls with direct jumps within the same stack frame.
//!
//! A function is eligible for contification when every reference to it is a full call (matching its arity),
//! and all such calls share a single common continuation point `P` (the lowest common ancestor in the
//! tail-call forest) with no intervening closures. Because all call sites return to `P`, the function's
//! body can be placed at `P` and callers can jump to it directly. Mutually recursive functions bound by a
//! `Fix` are contified together as a group when all external calls target `P` and internal recursive calls
//! are in tail position. A tail-recursive loop becomes a join point placed at the loop's initial entry call.
//! If all calls reside within an inner lambda nested under the binding site, the join point may be moved
//! into that inner lambda, provided doing so does not increase the net number of captured upvalues across
//! intermediate closures.
//!
//! The pass runs a bottom-up survey that tracks each expression's *tail chain* (the sequence of ancestors
//! in mutual tail position). When call sites share an ancestor chain, their common continuation `P` is the
//! deepest shared node. Functions are evaluated from innermost to outermost scope. After decisions are made,
//! call sites are rewritten to [`Node::Jump`]s, each target `P` is wrapped in a [`Node::Join`] node, and
//! the original function bindings are eliminated.
//!
//! A call in an [`Node::Outside`] is made after leaving the guards around it. Its site is that of the outermost guard it leaves, so
//! the join is placed at that guard or above it, and the code of the join is not guarded.

use crate::passes::hash::{HashMap, HashSet};

use crate::passes::Var;
use crate::passes::ir::l3::{Bind, Fun, Id, JoinCode, L3, Node};

/// Maximum aggregate number of parameters allowed for a group of join points, bounded by register capacity.
pub(crate) const MAX_PARAMS: usize = 32;

impl<'id> L3<'id, '_> {
    pub(crate) fn contify(&mut self, root: Id<'id>) {
        let mut survey = Survey {
            tree: self,
            candidates: HashMap::default(),
            funs: HashMap::default(),
            bodies: HashMap::default(),
            bindings: Vec::new(),
            mine: Vec::new(),
            chain: Vec::new(),
            base: 0,
            bases: Vec::new(),
            frame: 0,
            outer: Vec::new(),
            frames: Vec::new(),
            guards: Vec::new(),
        };
        let mut todo = vec![Task::Fresh(root)];
        while let Some(task) = todo.pop() {
            survey.run(task, &mut todo);
        }
        let plan = survey.decide();
        if plan.joins.is_empty() {
            return;
        }
        let Survey { candidates, bindings, .. } = survey;
        for var in &plan.joins {
            for call in &candidates[var].calls {
                let Node::App(_, args) = self[call.at] else { unreachable!("a call of a join") };
                self.set(call.at, Node::Jump(*var, args));
            }
        }
        // Maps each node that became a `Join` to the copy of its original content, which is now the scope of the `Join`.
        let mut moved = HashMap::default();
        for (at, groups) in plan.at {
            let codes: Vec<JoinCode<'id>> = groups.iter().flatten().map(|&var| JoinCode { id: var, fun: plan.funs[&var] }).collect();
            let (scope, codes) = (self.add(self[at]), self.list(codes));
            self.set(at, Node::Join(scope, codes));
            moved.insert(at, scope);
        }
        // Processes bindings innermost-first so that a `Let` with all bindings contified can be collapsed into its body.
        let mut done = HashSet::default();
        for binding in bindings.iter().filter(|group| plan.joins.contains(&group.members[0])) {
            if !done.insert(binding.at) {
                continue;
            }
            let at = moved.get(&binding.at).copied().unwrap_or(binding.at);
            let Node::Let(binds, body) = self[at] else { unreachable!("joins are bound by a let") };
            let kept: Vec<Bind<'id>> = self[binds]
                .iter()
                .copied()
                .filter(|&bind| match bind {
                    Bind::Val(var, _) => !plan.joins.contains(&var),
                    // All members of a mutually recursive `Fix` group are contified together, or none are.
                    Bind::Fix(group) => !plan.joins.contains(&self[group][0].0),
                })
                .collect();
            let node = if kept.is_empty() {
                self[body]
            } else {
                Node::Let(self.list(kept), body)
            };
            self.set(at, node);
        }
    }
}

/// Results of the contification analysis, specifying placement sites and functions to convert into joins.
struct Plan<'id> {
    /// Groups of contified functions to attach at each target node ID, ordered from innermost to outermost.
    at: HashMap<Id<'id>, Vec<Vec<Var>>>,
    joins: HashSet<Var>,
    /// Maps each contified function variable to its original function definition.
    funs: HashMap<Var, Fun<'id>>,
}

/// Analysis state for a candidate function eligible for contification.
struct Candidate<'id> {
    arity: usize,
    /// True if every observed use is an exact-arity direct call with no escaping references.
    called: bool,
    calls: Vec<Call<'id>>,
}

/// A call of a candidate.
struct Call<'id> {
    /// The tail chain of the call ends with the call. For the call of an [`Node::Outside`], it ends with the outermost guard that the
    /// call leaves.
    site: Site<Box<[Id<'id>]>>,
    /// The call, which becomes a jump.
    at: Id<'id>,
    /// The candidate whose body holds the call, for the call of an [`Node::Outside`] that leaves a guard of an outer frame. The
    /// call is only a jump if that candidate becomes a join of the guard's frame.
    within: Option<Var>,
}

/// A guard whose body the survey is in.
#[derive(Clone, Copy)]
struct Entered {
    /// The start of the guard's tail chain in [`Survey::chain`], and the end of the chain, which is the guard.
    base: usize,
    end: usize,
    frame: u32,
}

/// Location metadata for a call site or join placement: the tail chain of ancestor nodes and the enclosing stack frame.
struct Site<C> {
    chain: C,
    frame: u32,
}

/// Group of candidate functions bound at a single `Let` or `Fix` site, evaluated together for contification.
struct Binding<'id> {
    members: Vec<Var>,
    frame: u32,
    at: Id<'id>,
}

/// Represents a stack frame corresponding to a lambda body.
struct Frame<'id> {
    /// ID of the enclosing parent stack frame.
    outer: u32,
    lambda: Fun<'id>,
    /// Candidate function variable associated with this frame body, if any.
    of: Option<Var>,
}

/// A deferred worklist task for the bottom-up contification survey traversal.
enum Task<'id> {
    /// Visits an AST node that is in tail position relative to its parent.
    Tail(Id<'id>),
    /// Visits an AST node that begins a new tail chain (not in tail position of its parent).
    Fresh(Id<'id>),
    /// Pops the current node from the tail chain after traversing its children.
    Pop,
    /// Restores the previous tail chain base index after returning from a non-tail subtree.
    Restore,
    /// Enters the bodies of a function's clauses, each in a new stack frame.
    Body(Fun<'id>, Option<Var>),
    /// Enters the body of a clause of a function in a new stack frame, recording its candidate variable if applicable.
    Clause(Fun<'id>, Id<'id>, Option<Var>),
    Leave,
    /// Leaves the body of the innermost guard.
    Unguard,
    /// Processes a single `Let` or `Fix` binding after preceding bindings have been visited.
    Bind(Id<'id>, Bind<'id>),
    /// Finalizes candidate bindings for a `Let` expression after its body has been traversed.
    Bound,
}

struct Survey<'t, 'id, 'gc> {
    tree: &'t L3<'id, 'gc>,
    candidates: HashMap<Var, Candidate<'id>>,
    funs: HashMap<Var, Fun<'id>>,
    /// Maps each function body node ID to the candidate variable it implements.
    bodies: HashMap<Id<'id>, Var>,
    /// Collected candidate binding groups, ordered from innermost to outermost.
    bindings: Vec<Binding<'id>>,
    /// Candidate binding groups for each currently enclosing `Let` scope.
    mine: Vec<Vec<Binding<'id>>>,
    /// Current path of ancestor nodes; the active tail chain is `chain[base..]`.
    chain: Vec<Id<'id>>,
    base: usize,
    bases: Vec<usize>,
    frame: u32,
    outer: Vec<u32>,
    /// Frame descriptor arena, indexed as `frames[frame_id - 1]`.
    frames: Vec<Frame<'id>>,
    /// The guards whose bodies the survey is in, innermost last.
    guards: Vec<Entered>,
}

impl<'id> Survey<'_, 'id, '_> {
    /// `#[inline]` keeps this in the codegen unit of the loop in [`L3::contify`], which is compiled with its tree type.
    #[inline]
    fn run(&mut self, task: Task<'id>, todo: &mut Vec<Task<'id>>) {
        let at = todo.len();
        match task {
            Task::Tail(id) => {
                self.chain.push(id);
                self.node(id, todo);
                todo.push(Task::Pop);
            }
            Task::Fresh(id) => {
                self.bases.push(std::mem::replace(&mut self.base, self.chain.len()));
                todo.extend([Task::Tail(id), Task::Restore]);
            }
            Task::Pop => _ = self.chain.pop(),
            Task::Restore => self.base = self.bases.pop().expect("a chain was started"),
            Task::Body(fun, of) => {
                for clause in &self.tree[self.tree[fun].clauses] {
                    todo.push(Task::Clause(fun, clause.body, of));
                }
            }
            Task::Clause(fun, body, of) => {
                if let Some(var) = of {
                    self.bodies.insert(body, var);
                }
                self.frames.push(Frame { outer: self.frame, lambda: fun, of });
                self.outer.push(std::mem::replace(&mut self.frame, self.frames.len() as u32));
                todo.extend([Task::Fresh(body), Task::Leave]);
            }
            Task::Leave => self.frame = self.outer.pop().expect("a function was entered"),
            Task::Unguard => _ = self.guards.pop(),
            Task::Bind(at, bind) => self.bind(at, bind, todo),
            Task::Bound => {
                let mine = self.mine.pop().expect("a let was entered");
                // Reverse order ensures inner bindings are evaluated before outer ones.
                self.bindings.extend(mine.into_iter().rev());
            }
        }
        todo[at..].reverse();
    }

    /// Traverses child expressions of node `id`, pushing appropriate tail or non-tail worklist tasks.
    fn node(&mut self, id: Id<'id>, todo: &mut Vec<Task<'id>>) {
        let tree = self.tree;
        match tree[id] {
            Node::Quote(_) => {}
            Node::Ref(var) => self.disqualify(var),
            Node::Set(var, value) => {
                self.disqualify(var);
                todo.push(Task::Fresh(value));
            }
            Node::If(test, then, other) => todo.extend([Task::Fresh(test), Task::Tail(then), Task::Tail(other)]),
            Node::Switch(index, arms, other) => {
                todo.push(Task::Fresh(index));
                todo.extend(tree[arms].iter().chain([&other]).map(|&arm| Task::Tail(arm)));
            }
            Node::Seq(first, second) => todo.extend([Task::Fresh(first), Task::Tail(second)]),
            // The body is not in tail position, so a call in it never shares a join with a call outside it. Only a call that leaves the
            // guard does. See [`Survey::outside`].
            Node::Guard(_, _, body, handler) => {
                self.guards.push(Entered { base: self.base, end: self.chain.len(), frame: self.frame });
                todo.extend([Task::Fresh(body), Task::Unguard, Task::Tail(handler)]);
            }
            Node::Outside(guards, call) => self.outside(guards, call, todo),
            Node::Let(binds, body) => {
                self.mine.push(Vec::new());
                todo.extend(tree[binds].iter().map(|&bind| Task::Bind(id, bind)));
                todo.extend([Task::Tail(body), Task::Bound]);
            }
            Node::App(function, args) => {
                match tree[function] {
                    Node::Ref(var) if self.candidates.contains_key(&var) => {
                        let chain = self.chain[self.base..].into();
                        let candidate = self.candidates.get_mut(&var).expect("a candidate");
                        if candidate.arity == tree[args].len() {
                            candidate.calls.push(Call { site: Site { chain, frame: self.frame }, at: id, within: None });
                        } else {
                            candidate.called = false;
                        }
                    }
                    _ => todo.push(Task::Fresh(function)),
                }
                todo.extend(tree[args].iter().map(|&child| Task::Fresh(child)));
            }
            Node::Lambda(fun) => todo.push(Task::Body(fun, None)),
            Node::Intrinsic(_, args) | Node::ApplyIntrinsic(_, args) | Node::Jump(_, args) => todo.extend(tree[args].iter().map(|&child| Task::Fresh(child))),
            Node::Join(scope, codes) => {
                for code in &tree[codes] {
                    todo.extend(tree[tree[code.fun].clauses].iter().map(|clause| Task::Fresh(clause.body)));
                }
                todo.push(Task::Tail(scope));
            }
        }
    }

    /// Visits the call of an [`Node::Outside`] that leaves `guards` guards. A call of a candidate is recorded with the tail chain of the
    /// outermost of those guards, since the call is made where that guard ends. Any other call is visited as it is.
    fn outside(&mut self, guards: u32, call: Id<'id>, todo: &mut Vec<Task<'id>>) {
        let tree = self.tree;
        let entered = self.guards.len().checked_sub(guards as usize).and_then(|index| self.guards.get(index)).copied();
        // The guard is in an outer frame when the call is in the body of a local function, such as a loop in the guard's body.
        let owner = self.frame.checked_sub(1).and_then(|index| self.frames.get(index as usize)).and_then(|frame| frame.of);
        if let Node::App(function, args) = tree[call]
            && let Node::Ref(var) = tree[function]
            && let Some(entered) = entered.filter(|entered| entered.frame == self.frame || owner.is_some())
            && let Some(candidate) = self.candidates.get_mut(&var)
        {
            if candidate.arity == tree[args].len() {
                let chain = self.chain[entered.base..entered.end].into();
                let within = if entered.frame == self.frame {
                    None
                } else {
                    owner
                };
                candidate.calls.push(Call { site: Site { chain, frame: entered.frame }, at: call, within });
            } else {
                candidate.called = false;
            }
            todo.extend(tree[args].iter().map(|&arg| Task::Fresh(arg)));
            return;
        }
        todo.push(Task::Fresh(call));
    }

    /// Disqualifies candidate `var` if it is passed as a value, stored, or referenced other than in a direct call.
    fn disqualify(&mut self, var: Var) {
        if let Some(candidate) = self.candidates.get_mut(&var) {
            candidate.called = false;
        }
    }

    /// Registers `var` as a contification candidate if `fun` has one clause without rest or optional parameters, and fits parameter limits.
    fn register_candidate(&mut self, var: Var, fun: Fun<'id>) -> bool {
        let Some(function) = self.tree.single(fun) else { return false };
        let params = self.tree[function.params].len();
        let fits = function.rest.is_none() && function.optional == 0 && params <= MAX_PARAMS;
        if fits {
            self.candidates.insert(var, Candidate { arity: params, called: true, calls: Vec::new() });
            self.funs.insert(var, fun);
        }
        fits
    }

    /// Registers any eligible lambda bindings in `bind` (within `let` node `at`) as contification candidates and schedules their bodies.
    fn bind(&mut self, at: Id<'id>, bind: Bind<'id>, todo: &mut Vec<Task<'id>>) {
        let tree = self.tree;
        let frame = self.frame;
        match bind {
            Bind::Val(var, init) => match tree[init] {
                Node::Lambda(fun) => {
                    let fits = self.register_candidate(var, fun);
                    if fits {
                        self.mine.last_mut().expect("in a let").push(Binding { members: vec![var], frame, at });
                    }
                    let fitting = if fits {
                        Some(var)
                    } else {
                        None
                    };
                    todo.push(Task::Body(fun, fitting));
                }
                _ => todo.push(Task::Fresh(init)),
            },
            Bind::Fix(group) => {
                let group = &tree[group];
                let fits: Vec<bool> = group.iter().map(|&(var, fun)| self.register_candidate(var, fun)).collect();
                // Verifies that total parameters across all group members do not exceed available registers.
                let params: usize = group.iter().map(|&(_, fun)| tree[tree[fun].clauses].iter().map(|clause| tree[clause.params].len()).sum::<usize>()).sum();
                if fits.iter().all(|&fit| fit) && params <= MAX_PARAMS {
                    self.mine.last_mut().expect("in a let").push(Binding { members: group.iter().map(|&(var, _)| var).collect(), frame, at });
                }
                todo.extend(group.iter().zip(&fits).map(|(&(var, fun), &fits)| {
                    let fitting = if fits {
                        Some(var)
                    } else {
                        None
                    };
                    Task::Body(fun, fitting)
                }));
            }
        }
    }

    /// Computes the contification plan: for each eligible binding, finds the deepest common continuation site across its calls.
    fn decide(&self) -> Plan<'id> {
        let mut plan = Plan { at: HashMap::default(), joins: HashSet::default(), funs: HashMap::default() };
        // Tracks the chosen placement site and stack frame for each successfully contified function.
        let mut placed: HashMap<Var, Site<Vec<Id<'id>>>> = HashMap::default();
        for binding in &self.bindings {
            let members = &binding.members;
            if !members.iter().all(|member| self.candidates[member].called) {
                continue;
            }
            let mut common: Option<Site<Vec<Id<'id>>>> = None;
            let mut fits = true;
            'calls: for member in members {
                for call in &self.candidates[member].calls {
                    // The call leaves a guard of another frame. That is only possible from a join of that frame.
                    if let Some(owner) = call.within
                        && placed.get(&owner).is_none_or(|site| site.frame != call.site.frame)
                    {
                        fits = false;
                        break 'calls;
                    }
                    // `chain[0]` is the node where the call's tail chain starts. If that node is the body of a function that was already placed as a join, the call is in tail position of the join body.
                    // The call then continues the tail chain of the join's placement site, so prepend that chain and use its frame. Repeat, because the prepended chain may itself start at the body of another placed join.
                    let mut chain = call.site.chain.to_vec();
                    let mut frame = call.site.frame;
                    while let Some(join) = self.bodies.get(&chain[0]).and_then(|owner| placed.get(owner)) {
                        chain = join.chain.iter().chain(&chain).copied().collect();
                        frame = join.frame;
                    }
                    // Recursive self-calls or mutual calls within group members execute locally without changing the common continuation.
                    if self.bodies.get(&chain[0]).is_some_and(|owner| members.contains(owner)) {
                        continue;
                    }
                    match &mut common {
                        None => common = Some(Site { chain, frame }),
                        Some(Site { chain: shared, frame: other }) => {
                            if shared[0] != chain[0] || *other != frame {
                                fits = false;
                                break 'calls;
                            }
                            let length = shared.iter().zip(&chain).take_while(|(left, right)| left == right).count();
                            shared.truncate(length);
                        }
                    }
                }
            }
            let Some(Site { chain, frame }) = common.filter(|site| fits && (site.frame == binding.frame || self.can_sink_to_frame(binding, site.frame))) else {
                continue;
            };
            plan.at.entry(*chain.last().expect("a chain has its call")).or_default().push(members.clone());
            plan.joins.extend(members);
            for &member in members {
                plan.funs.insert(member, self.funs[&member]);
                placed.insert(member, Site { chain: chain.clone(), frame });
            }
        }
        plan
    }

    /// Checks whether `binding`'s functions can be placed into `frame` (nested inside their binding frame)
    /// without increasing the number of upvalues captured by intermediate closures.
    fn can_sink_to_frame(&self, binding: &Binding<'id>, frame: u32) -> bool {
        let (mut uses, mut bound) = (HashSet::default(), HashSet::default());
        for member in &binding.members {
            bound.insert(*member);
            self.collect_vars(self.funs[member], &mut uses, &mut bound);
        }
        let uses: Vec<Var> = uses.difference(&bound).copied().collect();
        let mut at = frame;
        while at != binding.frame {
            let Some(between) = at.checked_sub(1).and_then(|index| self.frames.get(index as usize)) else { return false };
            if between.of.is_some_and(|var| binding.members.contains(&var)) {
                return false;
            }
            let (mut captured, mut inside) = (HashSet::default(), HashSet::default());
            self.collect_vars(between.lambda, &mut captured, &mut inside);
            let gone = binding.members.iter().filter(|member| captured.contains(member)).count();
            let come = uses.iter().filter(|var| !captured.contains(var)).count();
            if come > gone {
                return false;
            }
            at = between.outer;
        }
        true
    }

    /// Collects all variables referenced by `fun` into `uses` and all variables locally bound within it into `bound`.
    fn collect_vars(&self, fun: Fun<'id>, uses: &mut HashSet<Var>, bound: &mut HashSet<Var>) {
        let tree = self.tree;
        bound.extend(tree.params(fun));
        for id in tree[tree[fun].clauses].iter().flat_map(|clause| tree.deep(clause.body)) {
            match tree[id] {
                Node::Ref(var) | Node::Set(var, _) => _ = uses.insert(var),
                Node::Let(binds, _) => {
                    for &bind in &tree[binds] {
                        bound.extend(tree.vars(bind));
                        if let Bind::Fix(group) = bind {
                            tree[group].iter().for_each(|&(_, inner)| bound.extend(tree.params(inner)));
                        }
                    }
                }
                Node::Join(_, codes) => {
                    for code in &tree[codes] {
                        bound.insert(code.id);
                        bound.extend(tree.params(code.fun));
                    }
                }
                Node::Lambda(inner) => bound.extend(tree.params(inner)),
                _ => {}
            }
        }
    }
}
