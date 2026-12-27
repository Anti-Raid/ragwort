//! Pass 4 (`L2 -> L3`): Assignment conversion, performed in two phases surrounding [`contify`](crate::passes::contify).
//!
//! [`lower`] (`L2 -> L3`) preserves `Set` expressions as [`l3::Node::Set`] so that contification
//! can analyze loop structure accurately. Afterwards, [`convert`] wraps assigned variables in heap
//! boxes (`MakeBox`, `Unbox`, `SetBox`) only when they cannot safely reside in stack-frame registers:
//! - A nested closure references the variable (references within join points do not require boxing
//!   because joins execute in the parent stack frame).
//! - The variable may be mutated after a continuation is captured subsequent to its binding (re-invoking
//!   a continuation restores a snapshot of the frame, whereas a heap box maintains shared mutable state).
//! - An argument reads the variable while a later argument in the same call assigns to it (preventing
//!   argument evaluation from observing unexpected in-place register mutations).
//!
//! All other assigned variables remain in registers without heap allocation.

use crate::passes::hash::{HashMap, HashSet};

use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::Mutation;
use ragwort_common_types::table::Shape;

use crate::passes::ir::l2::{self, L2};
use crate::passes::ir::l3::{self, Fun, Id, JoinCode, Node, Span};
use crate::passes::ir::Supply;
use crate::passes::{Prim, Var};

impl<'id, 'gc> l3::L3<'id, 'gc> {
    /// Lowers the L2 AST rooted at `root` in `from` into an L3 AST in this table, preserving
    /// assignment nodes (`Set`) and collecting the set of all assigned variables.
    pub(crate) fn lower<'s>(&mut self, mc: &Mutation<'gc>, from: &L2<'s, 'gc>, root: l2::Id<'s>) -> (Id<'id>, HashSet<Var>) {
        /// A task in the lowering worklist: either an L2 expression to traverse, or an action
        /// to assemble lowered child expressions into an L3 node.
        enum Task<'s> {
            Expr(l2::Id<'s>),
            Make(l2::Id<'s>),
        }
        let mut assigned = HashSet::default();
        let mut vals: std::vec::Vec<Id<'id>> = std::vec::Vec::new();
        let mut todo = vec![Task::Expr(root)];
        let mut then = std::vec::Vec::new();
        while let Some(task) = todo.pop() {
            let id = match task {
                Task::Expr(id) => id,
                Task::Make(id) => {
                    self.at(from.site(id));
                    let node = match from[id] {
                        l2::Node::If(..) => {
                            let other = vals.pop().expect("a lowered child");
                            let then = vals.pop().expect("a lowered child");
                            let test = vals.pop().expect("a lowered child");
                            Node::If(test, then, other)
                        }
                        l2::Node::Switch(_, arms, _) => {
                            let other = vals.pop().expect("a lowered child");
                            let arms = self.list(vals.drain(vals.len() - from[arms].len()..));
                            Node::Switch(vals.pop().expect("a lowered child"), arms, other)
                        }
                        l2::Node::Seq(..) => {
                            let second = vals.pop().expect("a lowered child");
                            let first = vals.pop().expect("a lowered child");
                            Node::Seq(first, second)
                        }
                        l2::Node::Set(var, _) => {
                            assigned.insert(var);
                            Node::Set(var, vals.pop().expect("a lowered child"))
                        }
                        l2::Node::Lambda(fun) => {
                            let bodies = vals.split_off(vals.len() - from[from[fun].clauses].len());
                            Node::Lambda(self.lowered_function(from, fun, bodies))
                        }
                        l2::Node::Guard(var, traced, ..) => {
                            let handler = vals.pop().expect("a lowered child");
                            Node::Guard(var, traced, vals.pop().expect("a lowered child"), handler)
                        }
                        l2::Node::Outside(guards, _) => Node::Outside(guards, vals.pop().expect("a lowered child")),
                        l2::Node::App(_, args) => {
                            let args = self.list(vals.drain(vals.len() - from[args].len()..));
                            Node::App(vals.pop().expect("a lowered callee"), args)
                        }
                        // A new table that is frozen at once is made with the frozen twin of its shape. Without memory for the twin, the
                        // table is frozen when the program runs, as any other.
                        l2::Node::Intrinsic(Prim::Intrinsic(Intrinsic::TableFreeze), _)
                            if let Some((true, args)) = from.made_table(mc, id)
                                && let l2::Node::Quote(shape) = from[from[args][0]]
                                && let Some(twin) = Shape::of(shape).and_then(|shape| shape.frozen(mc).ok()) =>
                        {
                            let made = vals.pop().expect("a lowered child");
                            let Node::Intrinsic(prim, lowered) = self[made] else { unreachable!("the table is made by an intrinsic") };
                            let mut lowered = self[lowered].to_vec();
                            lowered[0] = self.add(Node::Quote(twin.value(mc)));
                            Node::Intrinsic(prim, self.list(lowered))
                        }
                        l2::Node::Intrinsic(prim, args) => Node::Intrinsic(prim, self.list(vals.drain(vals.len() - from[args].len()..))),
                        l2::Node::ApplyIntrinsic(prim, args) => Node::ApplyIntrinsic(prim, self.list(vals.drain(vals.len() - from[args].len()..))),
                        l2::Node::Let(binds, _) => {
                            let body = vals.pop().expect("a lowered child");
                            let mut lowered = std::vec::Vec::with_capacity(from[binds].len());
                            for &bind in from[binds].iter().rev() {
                                lowered.push(match bind {
                                    l2::Bind::Val(var, _) => l3::Bind::Val(var, vals.pop().expect("a lowered init")),
                                    l2::Bind::Fix(group) => {
                                        let count: usize = from[group].iter().map(|&(_, fun)| from[from[fun].clauses].len()).sum();
                                        let mut bodies = vals.split_off(vals.len() - count).into_iter();
                                        let mut made = std::vec::Vec::with_capacity(from[group].len());
                                        for &(var, fun) in &from[group] {
                                            let taken: std::vec::Vec<Id<'id>> = bodies.by_ref().take(from[from[fun].clauses].len()).collect();
                                            made.push((var, self.lowered_function(from, fun, taken)));
                                        }
                                        l3::Bind::Fix(self.list(made))
                                    }
                                });
                            }
                            lowered.reverse();
                            Node::Let(self.list(lowered), body)
                        }
                        l2::Node::Quote(_) | l2::Node::Ref(_) => unreachable!("leaves are made as they're reached"),
                    };
                    vals.push(self.add(node));
                    continue;
                }
            };
            match from[id] {
                l2::Node::Quote(value) => vals.push(self.add(Node::Quote(value))),
                l2::Node::Ref(var) => vals.push(self.add(Node::Ref(var))),
                l2::Node::Lambda(fun) => {
                    then.extend(from[from[fun].clauses].iter().map(|clause| Task::Expr(clause.body)));
                    then.push(Task::Make(id));
                }
                l2::Node::Let(binds, body) => {
                    for &bind in &from[binds] {
                        match bind {
                            l2::Bind::Val(_, init) => then.push(Task::Expr(init)),
                            l2::Bind::Fix(group) => {
                                for &(_, fun) in &from[group] {
                                    then.extend(from[from[fun].clauses].iter().map(|clause| Task::Expr(clause.body)));
                                }
                            }
                        }
                    }
                    then.extend([Task::Expr(body), Task::Make(id)]);
                }
                _ => {
                    from.children(id, |child| then.push(Task::Expr(child)));
                    then.push(Task::Make(id));
                }
            }
            todo.extend(then.drain(..).rev());
        }
        (vals.pop().expect("the root's lowered"), assigned)
    }

    /// Wraps in heap boxes (`MakeBox`/`Unbox`/`SetBox`) any assigned variables in `root`
    /// that cannot safely reside in frame registers.
    pub(crate) fn box_assigned(&mut self, root: Id<'id>, assigned: &HashSet<Var>, supply: &mut Supply) {
        if assigned.is_empty() {
            return;
        }
        let mut boxed = HashSet::default();
        self.order_hazards(root, assigned, &mut boxed);
        let mut survey = Survey {
            tree: self,
            assigned,
            bound: HashMap::default(),
            frame: 0,
            frames: 0,
            captures: 0,
            outer: std::vec::Vec::new(),
            saved: std::vec::Vec::new(),
            boxed,
        };
        let mut todo = vec![Step::Expr(root, true)];
        while let Some(step) = todo.pop() {
            survey.step(step, &mut todo);
        }
        let boxed = survey.boxed;
        if !boxed.is_empty() {
            self.rewrite_boxed(root, &boxed, supply);
        }
    }
}

/// A step in the survey traversal: either an expression to inspect (marking whether it is
/// in tail position), or an action to update frame and continuation-capture state.
enum Step<'id> {
    Expr(Id<'id>, bool),
    Set(Var),
    Bind(Var),
    Capture,
    /// Pre-branch marker for `If`: records the current continuation capture count before traversing branches.
    Mark,
    /// Intermediate step between `If` branches: saves the capture count after the `then` branch and resets to the pre-branch count for the `else` branch.
    Branch,
    /// Post-branch merge for `If`: sets the current capture count to the maximum observed across both branches.
    Merge,
    /// Pre-arm marker for `Switch`: keeps two slots on top of `saved`, as [`Step::Joins`] does. `Rewind` before each arm reads the
    /// lower one, `Coded` after each arm updates the upper one, and `Joined` ends the switch.
    Fork,
    /// Starts an arm of a `Switch` from the capture count before the arms.
    Rewind,
    Enter(Fun<'id>),
    Leave,
    Joins(Span<'id, JoinCode<'id>>, bool),
    Code(Fun<'id>),
    Coded,
    Joined,
}

/// Analysis pass that traverses stack frames in execution order to identify which assigned variables must be boxed.
struct Survey<'s, 't, 'id, 'gc> {
    tree: &'t l3::L3<'id, 'gc>,
    assigned: &'s HashSet<Var>,
    bound: HashMap<Var, Bound>,
    frame: u32,
    frames: u32,
    /// The number of potential continuation-capture points encountered along the current execution path.
    captures: u32,
    /// Stack of `(frame_id, capture_count)` pairs for enclosing functions, ordered from outermost to innermost.
    outer: std::vec::Vec<(u32, u32)>,
    /// Saved capture counts for managing branching paths and loop join points currently being traversed.
    saved: std::vec::Vec<u32>,
    boxed: HashSet<Var>,
}

/// Binding site metadata for an assigned variable: its enclosing stack frame ID and the continuation capture count when it was bound.
#[derive(Clone, Copy)]
struct Bound {
    frame: u32,
    captures: u32,
}

impl<'id> Survey<'_, '_, 'id, '_> {
    fn bind(&mut self, var: Var) {
        if self.assigned.contains(&var) {
            self.bound.insert(var, Bound { frame: self.frame, captures: self.captures });
        }
    }

    fn uses(&mut self, var: Var) {
        if let Some(bound) = self.bound.get(&var)
            && bound.frame != self.frame
        {
            self.boxed.insert(var);
        }
    }

    fn save(&mut self) -> u32 {
        self.saved.pop().expect("noted before")
    }

    fn step(&mut self, step: Step<'id>, todo: &mut std::vec::Vec<Step<'id>>) {
        let tree = self.tree;
        match step {
            Step::Expr(id, tail) => self.expr(id, tail, todo),
            // An assignment in a guard's body needs no box. The handler reads the variable from its home. See [`crate::passes::l5`].
            Step::Set(var) => {
                self.uses(var);
                if let Some(bound) = self.bound.get(&var)
                    && self.captures > bound.captures
                {
                    self.boxed.insert(var);
                }
            }
            Step::Bind(var) => self.bind(var),
            Step::Capture => self.captures += 1,
            Step::Mark => self.saved.push(self.captures),
            Step::Branch => {
                let start = self.save();
                self.saved.push(std::mem::replace(&mut self.captures, start));
            }
            Step::Merge => {
                let after_then = self.save();
                self.captures = self.captures.max(after_then);
            }
            Step::Fork => self.saved.extend([self.captures, self.captures]),
            Step::Rewind => self.captures = self.saved[self.saved.len() - 2],
            // Entering a closure body, which executes in a new stack frame.
            Step::Enter(fun) => {
                self.frames += 1;
                self.outer.push((std::mem::replace(&mut self.frame, self.frames), std::mem::replace(&mut self.captures, 0)));
                tree.params(fun).for_each(|param| self.bind(param));
            }
            Step::Leave => (self.frame, self.captures) = self.outer.pop().expect("entered"),
            // Join points can be entered via jumps, and loops can repeat; therefore, if any join body
            // contains a continuation capture point, we treat it as preceding the entire join body.
            // A single pass suffices even when join points are nested.
            // The group keeps two slots on top of `saved` until `Step::Joined`. The lower slot is the capture count on entry to every join body.
            // The upper slot is the highest capture count reached at the end of the scope or of any join body.
            // `Step::Code` reads the lower slot, `Step::Coded` updates the upper slot, and `Step::Joined` pops both and continues with the count from the upper slot.
            Step::Joins(codes, tail) => {
                let again = tree[codes].iter().any(|code| tree[tree[code.fun].clauses].iter().any(|clause| tree.captures(clause.body, tail)));
                let start = self.captures + u32::from(again);
                self.saved.extend([start, start]);
            }
            Step::Code(fun) => {
                self.captures = self.saved[self.saved.len() - 2];
                tree.params(fun).for_each(|param| self.bind(param));
            }
            Step::Coded => {
                let end = self.saved.last_mut().expect("noted at the join");
                *end = (*end).max(self.captures);
            }
            Step::Joined => {
                self.captures = self.save();
                self.save();
            }
        }
    }

    /// Inspects leaf expressions immediately and pushes traversal steps for compound expressions onto the worklist in reverse order.
    fn expr(&mut self, id: Id<'id>, tail: bool, todo: &mut std::vec::Vec<Step<'id>>) {
        let tree = self.tree;
        let at = todo.len();
        match tree[id] {
            Node::Quote(_) => {}
            Node::Ref(var) => self.uses(var),
            Node::Set(var, value) => todo.extend([Step::Expr(value, false), Step::Set(var)]),
            Node::If(test, then, other) => {
                todo.extend([Step::Expr(test, false), Step::Mark, Step::Expr(then, tail), Step::Branch, Step::Expr(other, tail), Step::Merge]);
            }
            Node::Switch(index, arms, other) => {
                todo.extend([Step::Expr(index, false), Step::Fork]);
                for &arm in tree[arms].iter().chain([&other]) {
                    todo.extend([Step::Rewind, Step::Expr(arm, tail), Step::Coded]);
                }
                todo.push(Step::Joined);
            }
            Node::Seq(first, second) => todo.extend([Step::Expr(first, false), Step::Expr(second, tail)]),
            Node::Guard(var, _, body, handler) => {
                todo.extend([Step::Expr(body, false), Step::Bind(var), Step::Expr(handler, tail)]);
            }
            // The call becomes a jump. Nothing can capture the continuation there.
            Node::Outside(_, call) => todo.push(Step::Expr(call, true)),
            Node::Let(binds, body) => {
                for &bind in &tree[binds] {
                    match bind {
                        l3::Bind::Val(var, init) => todo.extend([Step::Expr(init, false), Step::Bind(var)]),
                        l3::Bind::Fix(group) => {
                            for &(_, fun) in &tree[group] {
                                for clause in &tree[tree[fun].clauses] {
                                    todo.extend([Step::Enter(fun), Step::Expr(clause.body, true), Step::Leave]);
                                }
                            }
                        }
                    }
                }
                todo.push(Step::Expr(body, tail));
            }
            // Each clause is entered as a frame of its own.
            Node::Lambda(fun) => {
                for clause in &tree[tree[fun].clauses] {
                    todo.extend([Step::Enter(fun), Step::Expr(clause.body, true), Step::Leave]);
                }
            }
            Node::App(function, args) => {
                let all: std::vec::Vec<Id<'id>> = std::iter::once(function).chain(tree[args].iter().copied()).collect();
                todo.extend(all.iter().map(|&child| Step::Expr(child, false)));
                if !tail {
                    todo.push(Step::Capture);
                }
            }
            Node::Intrinsic(prim, args) | Node::ApplyIntrinsic(prim, args) => {
                todo.extend(tree[args].iter().map(|&child| Step::Expr(child, false)));
                if !tail && prim.calls() {
                    todo.push(Step::Capture);
                }
            }
            Node::Jump(_, args) => {
                todo.extend(tree[args].iter().map(|&child| Step::Expr(child, false)));
            }
            Node::Join(scope, codes) => {
                todo.extend([Step::Expr(scope, tail), Step::Joins(codes, tail)]);
                for code in &tree[codes] {
                    for clause in &tree[tree[code.fun].clauses] {
                        todo.extend([Step::Code(code.fun), Step::Expr(clause.body, tail), Step::Coded]);
                    }
                }
                todo.push(Step::Joined);
            }
        }
        todo[at..].reverse();
    }
}

/// Trait for bitsets tracking reads and writes of assigned variables during argument order analysis.
trait VarSet: Clone + Default {
    fn new(words: usize) -> Self;
    fn insert(&mut self, idx: usize);
    fn union_with(&mut self, other: &Self);
    fn for_each_intersection(&self, other: &Self, callback: impl FnMut(usize));
}

impl VarSet for u64 {
    fn new(_words: usize) -> Self {
        0
    }

    fn insert(&mut self, idx: usize) {
        *self |= 1u64 << idx;
    }

    fn union_with(&mut self, other: &Self) {
        *self |= *other;
    }

    fn for_each_intersection(&self, other: &Self, mut callback: impl FnMut(usize)) {
        let mut both = *self & *other;
        while both != 0 {
            let tz = both.trailing_zeros() as usize;
            callback(tz);
            both &= both - 1;
        }
    }
}

#[derive(Clone, Default)]
struct LargeSet(Vec<u64>);

impl VarSet for LargeSet {
    fn new(words: usize) -> Self {
        LargeSet(vec![0; words])
    }

    fn insert(&mut self, idx: usize) {
        self.0[idx / 64] |= 1u64 << (idx % 64);
    }

    fn union_with(&mut self, other: &Self) {
        for (left, &right) in self.0.iter_mut().zip(&other.0) {
            *left |= right;
        }
    }

    fn for_each_intersection(&self, other: &Self, mut callback: impl FnMut(usize)) {
        for (i, (&left, &right)) in self.0.iter().zip(&other.0).enumerate() {
            let mut both = left & right;
            while both != 0 {
                let tz = both.trailing_zeros() as usize;
                callback(i * 64 + tz);
                both &= both - 1;
            }
        }
    }
}

struct Effect<S> {
    reads: S,
    writes: S,
}

enum OrderTask<'id> {
    Enter(Id<'id>),
    Leave(Id<'id>, usize),
}

impl<'id, 'gc> l3::L3<'id, 'gc> {
    /// Identifies variables in `assigned` that must be boxed because an earlier argument in a call
    /// reads the variable while a later argument in the same call assigns to it.
    fn order_hazards(&self, root: Id<'id>, assigned: &HashSet<Var>, boxed: &mut HashSet<Var>) {
        let var_list: Vec<Var> = assigned.iter().copied().collect();
        let var_map: HashMap<Var, usize> = var_list.iter().copied().enumerate().map(|(i, var)| (var, i)).collect();
        if assigned.len() <= 64 {
            self.survey_order::<u64>(root, 1, &var_map, &var_list, boxed);
        } else {
            let words = assigned.len().div_ceil(64);
            self.survey_order::<LargeSet>(root, words, &var_map, &var_list, boxed);
        }
    }

    fn survey_order<S: VarSet>(&self, root: Id<'id>, words: usize, var_map: &HashMap<Var, usize>, var_list: &[Var], boxed: &mut HashSet<Var>) {
        let mut results: Vec<Effect<S>> = Vec::new();
        let mut todo = vec![OrderTask::Enter(root)];
        let mut children_buf: Vec<Id<'id>> = Vec::new();

        while let Some(task) = todo.pop() {
            match task {
                OrderTask::Enter(id) => {
                    let start = results.len();
                    children_buf.clear();
                    self.children(id, |child| children_buf.push(child));
                    self.bodies(id, |body| children_buf.push(body));

                    if children_buf.is_empty() {
                        let mut reads = S::new(words);
                        let mut writes = S::new(words);
                        match self[id] {
                            Node::Ref(var) => {
                                if let Some(&idx) = var_map.get(&var) {
                                    reads.insert(idx);
                                }
                            }
                            Node::Set(var, _) => {
                                if let Some(&idx) = var_map.get(&var) {
                                    writes.insert(idx);
                                }
                            }
                            _ => {}
                        }
                        results.push(Effect { reads, writes });
                    } else {
                        todo.push(OrderTask::Leave(id, start));
                        for &child in children_buf.iter().rev() {
                            todo.push(OrderTask::Enter(child));
                        }
                    }
                }
                // Each child and each function body of `id` has pushed exactly one `Effect`, so `results[start..]` holds their effects in order. For a call, these are the effects of its operands in evaluation order.
                OrderTask::Leave(id, start) => {
                    let is_call = matches!(
                        self[id],
                        Node::App(..) | Node::Intrinsic(..) | Node::ApplyIntrinsic(..) | Node::Jump(..)
                    );
                    if is_call {
                        // An operand that writes a variable read by an earlier operand is a hazard. `seen_reads` holds the reads of the operands before `child`.
                        let mut seen_reads = S::new(words);
                        for child in &results[start..] {
                            child.writes.for_each_intersection(&seen_reads, |idx| {
                                boxed.insert(var_list[idx]);
                            });
                            seen_reads.union_with(&child.reads);
                        }
                    }
                    // Replace the effects of the children with their union, which becomes the effect of `id`.
                    let mut node_reads = S::new(words);
                    let mut node_writes = S::new(words);
                    for child in results.drain(start..) {
                        node_reads.union_with(&child.reads);
                        node_writes.union_with(&child.writes);
                    }
                    match self[id] {
                        Node::Ref(var) => {
                            if let Some(&idx) = var_map.get(&var) {
                                node_reads.insert(idx);
                            }
                        }
                        Node::Set(var, _) => {
                            if let Some(&idx) = var_map.get(&var) {
                                node_writes.insert(idx);
                            }
                        }
                        _ => {}
                    }
                    results.push(Effect { reads: node_reads, writes: node_writes });
                }
            }
        }
    }
}

impl<'id> l3::L3<'id, '_> {
    /// Checks whether expression `expr` contains any non-tail calls or operations that could capture a continuation,
    /// taking into account whether `expr` itself is in tail position.
    fn captures(&self, expr: Id<'id>, tail: bool) -> bool {
        let mut todo = vec![(expr, tail)];
        while let Some((id, tail)) = todo.pop() {
            match self[id] {
                Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) => {}
                Node::Set(_, value) => todo.push((value, false)),
                Node::If(test, then, other) => todo.extend([(test, false), (then, tail), (other, tail)]),
                Node::Switch(index, arms, other) => {
                    todo.push((index, false));
                    todo.extend(self[arms].iter().chain([&other]).map(|&arm| (arm, tail)));
                }
                Node::Seq(first, second) => todo.extend([(first, false), (second, tail)]),
                Node::Guard(_, _, body, handler) => todo.extend([(body, false), (handler, tail)]),
                Node::Outside(_, call) => todo.push((call, true)),
                Node::Let(binds, body) => {
                    todo.extend(self[binds].iter().filter_map(|bind| if let l3::Bind::Val(_, init) = *bind {
                        Some((init, false))
                    } else {
                        None
                    }));
                    todo.push((body, tail));
                }
                Node::App(function, operands) => {
                    if !tail {
                        return true;
                    }
                    todo.push((function, false));
                    todo.extend(self[operands].iter().map(|&arg| (arg, false)));
                }
                Node::Intrinsic(prim, operands) | Node::ApplyIntrinsic(prim, operands) => {
                    if !tail && prim.calls() {
                        return true;
                    }
                    todo.extend(self[operands].iter().map(|&arg| (arg, false)));
                }
                Node::Jump(_, operands) => todo.extend(self[operands].iter().map(|&arg| (arg, false))),
                Node::Join(scope, codes) => {
                    todo.push((scope, tail));
                    for code in &self[codes] {
                        todo.extend(self[self[code.fun].clauses].iter().map(|clause| (clause.body, tail)));
                    }
                }
            }
        }
        false
    }
}

/// Worklist task for rewriting expressions to use boxes; processes function bodies before
/// rebinding boxed parameters to fresh variables, and traverses join definitions before their scopes.
enum Redo<'id> {
    Node(Id<'id>),
    Function(Fun<'id>),
}

impl<'id, 'gc> l3::L3<'id, 'gc> {
    /// Rewrites the AST rooted at `root` in place, replacing accesses and assignments to variables in `boxed`
    /// with heap box operations (`MakeBox`, `Unbox`, and `SetBox`).
    fn rewrite_boxed(&mut self, root: Id<'id>, boxed: &HashSet<Var>, supply: &mut Supply) {
        let mut todo = vec![Redo::Node(root)];
        let mut then = std::vec::Vec::new();
        while let Some(redo) = todo.pop() {
            let id = match redo {
                Redo::Node(id) => id,
                Redo::Function(fun) => {
                    let clauses: std::vec::Vec<l3::Clause<'id>> = self[self[fun].clauses].to_vec();
                    let mut changed = false;
                    let mut rebuilt = std::vec::Vec::with_capacity(clauses.len());
                    for clause in clauses {
                        let mut binds = std::vec::Vec::new();
                        let params: std::vec::Vec<Var> = (0..self[clause.params].len()).map(|i| self.fresh_param(self[clause.params][i], boxed, supply, &mut binds)).collect();
                        let rest = clause.rest.map(|param| self.fresh_param(param, boxed, supply, &mut binds));
                        if binds.is_empty() {
                            rebuilt.push(clause);
                            continue;
                        }
                        changed = true;
                        let (params, binds) = (self.list(params), self.list(binds));
                        let body = self.add(Node::Let(binds, clause.body));
                        rebuilt.push(l3::Clause { params, rest, body, ..clause });
                    }
                    if changed {
                        self[fun].clauses = self.list(rebuilt);
                    }
                    continue;
                }
            };
            match self[id] {
                Node::Ref(var) if boxed.contains(&var) => {
                    let reference = self.add(Node::Ref(var));
                    let node = self.boxing(Intrinsic::Unbox, &[reference]);
                    self.set(id, node);
                }
                Node::Set(var, value) if boxed.contains(&var) => {
                    let reference = self.add(Node::Ref(var));
                    let node = self.boxing(Intrinsic::SetBox, &[reference, value]);
                    self.set(id, node);
                    then.push(Redo::Node(value));
                }
                Node::Let(binds, body_id) => {
                    for i in 0..self[binds].len() {
                        match self[binds][i] {
                            l3::Bind::Val(var, init) if boxed.contains(&var) => {
                                let value = self.add(self[init]);
                                let node = self.boxing(Intrinsic::MakeBox, &[value]);
                                self.set(init, node);
                                then.push(Redo::Node(value));
                            }
                            l3::Bind::Val(_, init) => then.push(Redo::Node(init)),
                            l3::Bind::Fix(group) => {
                                for j in 0..self[group].len() {
                                    then.extend(self.redo_function(self[group][j].1));
                                }
                            }
                        }
                    }
                    then.push(Redo::Node(body_id));
                }
                Node::Join(scope, codes) => {
                    for i in 0..self[codes].len() {
                        then.extend(self.redo_function(self[codes][i].fun));
                    }
                    then.push(Redo::Node(scope));
                }
                Node::Lambda(fun) => then.extend(self.redo_function(fun)),
                _ => self.children(id, |child| then.push(Redo::Node(child))),
            }
            todo.extend(then.drain(..).rev());
        }
    }

    /// Builds the function of `fun` with the lowered `bodies` of its clauses.
    fn lowered_function<'s>(&mut self, from: &L2<'s, 'gc>, fun: l2::Fun<'s>, bodies: std::vec::Vec<Id<'id>>) -> Fun<'id> {
        let mut clauses = std::vec::Vec::with_capacity(bodies.len());
        for (clause, body) in from[from[fun].clauses].iter().zip(bodies) {
            let params = self.list(from[clause.params].iter().copied());
            clauses.push(l3::Clause { optional: clause.optional, params, rest: clause.rest, body });
        }
        let clauses = self.list(clauses);
        self.function(l3::Function { id: from[fun].id, clauses })
    }

    /// Returns a call of `intrinsic` with `args`.
    fn boxing(&mut self, intrinsic: Intrinsic, args: &[Id<'id>]) -> Node<'id, 'gc> {
        let args = self.list(args.iter().copied());
        Node::Intrinsic(Prim::Intrinsic(intrinsic), args)
    }

    /// Returns the variable that takes the place of `param` in the parameter list. A boxed parameter gets a fresh variable, and `binds` gains a binding of `param` to a box that holds it.
    fn fresh_param(&mut self, param: Var, boxed: &HashSet<Var>, supply: &mut Supply, binds: &mut std::vec::Vec<l3::Bind<'id>>) -> Var {
        if !boxed.contains(&param) {
            return param;
        }
        let raw = supply.fresh_var();
        let reference = self.add(Node::Ref(raw));
        let init = self.boxing(Intrinsic::MakeBox, &[reference]);
        binds.push(l3::Bind::Val(param, self.add(init)));
        raw
    }

    /// Returns the tasks that rewrite the bodies of the clauses of `fun`, and then its parameters.
    fn redo_function(&self, fun: Fun<'id>) -> std::vec::Vec<Redo<'id>> {
        let mut redo: std::vec::Vec<Redo<'id>> = self[self[fun].clauses].iter().map(|clause| Redo::Node(clause.body)).collect();
        redo.push(Redo::Function(fun));
        redo
    }
}
