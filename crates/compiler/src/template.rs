//! Makes the template of a procedure from its finished `L2` code, and copies a template back into `L2` at a call. See
//! [`ragwort_front::template`].
//!
//! A template is a strict tree: a procedure whose code shares a node or a function gets none. So the nodes of a template, in the
//! order they were numbered, list each node before its children.

use ragwort_front::module::{Import, Unit, interface};
use ragwort_front::template::{Constant, Inline, Line, MAX_STORED, NO_BODY, Placer, Range, Recorder, Stored, StoredBind, StoredClause, StoredFunction, origin_of};
use ragwort_types::gc::{Mutation, Value};
use ragwort_types::vector::ImmutableVector;
use ragwort_vm_core::CoreIntrinsic;
use ragwort_vm_core::objects::{BytecodeFields, Closure, ClosureFields};

use crate::hash::{HashMap, HashSet};
use crate::ir::Origins;
use crate::ir::Supply;
use crate::ir::l2::{Bind, Clause, Fun, Function, Id, L2, Node};
use ragwort_front::Place;

use crate::{CompileError, Prim, SlotOp, Var};

/// The template of a procedure, and the constants that its [`Constant::Pooled`] entries stand for. The emitter puts the constants in
/// the form's constant pool and fills in [`Inline::pool`].
pub(crate) struct Snapshot<'gc> {
    pub(crate) slot: u32,
    pub(crate) inline: Inline,
    pub(crate) constants: Vec<Value<'gc>>,
    /// Whether the template keeps every traceback entry of the procedure's code.
    pub(crate) whole: bool,
}

/// Returns the lambda that the code at `root` stores in module variable `slot`, if it stores one. The store is `root` or in the
/// `let`s and sequences that `root` starts with, as a keyword procedure stores its core lambda and a struct form its procedures.
pub(crate) fn stored<'id>(tree: &L2<'id, '_>, root: Id<'id>, slot: u32) -> Option<Fun<'id>> {
    let mut todo = vec![root];
    let mut fixed = HashMap::default();
    while let Some(id) = todo.pop() {
        match tree[id] {
            Node::Let(binds, body) => {
                todo.push(body);
                for &bind in &tree[binds] {
                    match bind {
                        Bind::Val(_, value) => todo.push(value),
                        Bind::Fix(group) => fixed.extend(tree[group].iter().copied()),
                    }
                }
            }
            Node::Seq(first, second) => todo.extend([second, first]),
            Node::Intrinsic(Prim::Slot(SlotOp::Store | SlotOp::StoreChecked, stored), values) if stored == slot => {
                return match tree[*tree[values].first()?] {
                    Node::Lambda(fun) => Some(fun),
                    Node::Ref(var) => fixed.get(&var).copied(),
                    _ => None,
                };
            }
            _ => {}
        }
    }
    None
}

/// Makes the template of `fun`, the procedure that the form stores in variable `slot`. Returns `None` if the procedure's code is too
/// big, refers to variables outside it, assigns a module variable, or shares a node.
pub(crate) fn snapshot<'id, 'gc>(mc: &Mutation<'gc>, tree: &L2<'id, 'gc>, fun: Fun<'id>, slot: u32, names: &Origins<'gc>, unit: &Unit<'_, 'gc>) -> Option<Snapshot<'gc>> {
    let at = names.get(tree[fun].id).at;
    let mut made = Made {
        tree,
        unit,
        recorder: Recorder::new(mc, &names.sites, at),
        inline: Inline { origin: origin_of(mc, at), ..Inline::default() },
        nodes: Vec::new(),
        lines: Vec::new(),
        numbered: HashSet::default(),
        loads: HashMap::default(),
        aliases: HashMap::default(),
        todo: Vec::new(),
        functions: Vec::new(),
        locals: HashMap::default(),
        bound: HashSet::default(),
        constants: Vec::new(),
        constant_index: HashMap::default(),
        slots: Vec::new(),
    };
    made.function(fun)?;
    loop {
        if let Some((number, fun)) = made.functions.pop() {
            made.clauses(number, fun)?;
        } else if let Some((number, id)) = made.todo.pop() {
            made.node(number, id)?;
        } else {
            break;
        }
    }
    // A variable bound outside the procedure is a captured one: the procedure is a closure.
    if made.locals.keys().any(|var| !made.bound.contains(var)) {
        return None;
    }
    let Made { recorder, mut inline, nodes, lines, locals, constants, mut slots, .. } = made;
    let (frames, whole) = recorder.finish();
    slots.sort_unstable();
    slots.dedup();
    inline.nodes = nodes.into();
    inline.lines = lines.into();
    inline.locals = locals.len() as u32;
    inline.pool = vec![0; constants.len()].into();
    inline.frames = frames;
    inline.slots = slots.into();
    let first = inline.functions[0].clauses;
    if inline.clauses[first.indices()].iter().all(|clause| clause.body == NO_BODY) {
        return None;
    }
    inline.wrapper = first.len == 1 && inline.wraps(inline.clauses[first.start as usize].body);
    Some(Snapshot { slot, inline, constants, whole })
}

/// The state of [`snapshot`].
struct Made<'t, 'id, 'gc> {
    tree: &'t L2<'id, 'gc>,
    unit: &'t Unit<'t, 'gc>,
    recorder: Recorder<'t, 'gc>,
    /// The template's lists and functions as they are filled in.
    inline: Inline,
    nodes: Vec<Stored>,
    lines: Vec<Line>,
    numbered: HashSet<u32>,
    /// The nodes to fill in, by number.
    todo: Vec<(u32, Id<'id>)>,
    /// The functions whose clauses are to fill in, by number.
    functions: Vec<(u32, Fun<'id>)>,
    locals: HashMap<Var, u32>,
    bound: HashSet<Var>,
    constants: Vec<Value<'gc>>,
    constant_index: HashMap<u64, u32>,
    slots: Vec<u32>,
    /// The variables bound to a read of a module variable: the variable, the `let`, and the binding's index.
    loads: HashMap<Var, (u32, Id<'id>, usize)>,
    /// The callees of the fallback calls of guarded integrations, which the template reads as the module variable itself.
    aliases: HashMap<Var, u32>,
}

impl<'id, 'gc> Made<'_, 'id, 'gc> {
    /// Numbers node `id` and schedules it. Fails for a node seen before, or one too many.
    fn number(&mut self, id: Id<'id>) -> Option<u32> {
        if !self.numbered.insert(id.index()) || self.nodes.len() >= MAX_STORED {
            return None;
        }
        let number = self.nodes.len() as u32;
        self.nodes.push(Stored::Ref(0));
        self.lines.push(Line::default());
        self.todo.push((number, id));
        Some(number)
    }

    /// Numbers the nodes `ids` and returns their range in the template's ID list.
    fn numbers(&mut self, ids: &[Id<'id>]) -> Option<Range> {
        let mut numbers = Vec::with_capacity(ids.len());
        for &id in ids {
            numbers.push(self.number(id)?);
        }
        Some(push(&mut self.inline.ids, numbers))
    }

    /// Numbers function `fun` and schedules its clauses.
    fn function(&mut self, fun: Fun<'id>) -> Option<u32> {
        let number = self.inline.functions.len() as u32;
        let mut functions = std::mem::take(&mut self.inline.functions).into_vec();
        functions.push(StoredFunction { clauses: Range::default() });
        self.inline.functions = functions.into();
        self.functions.push((number, fun));
        Some(number)
    }

    fn local(&mut self, var: Var) -> u32 {
        let next = self.locals.len() as u32;
        *self.locals.entry(var).or_insert(next)
    }

    /// Returns the local of `var`, which the code binds here.
    fn binder(&mut self, var: Var) -> Option<u32> {
        if !self.bound.insert(var) {
            return None;
        }
        Some(self.local(var))
    }

    fn constant(&mut self, value: Value<'gc>) -> Constant {
        if let Some(immediate) = value.immediate() {
            return Constant::Immediate(immediate);
        }
        let next = self.constants.len() as u32;
        let index = *self.constant_index.entry(value.to_bits()).or_insert(next);
        if index == next {
            self.constants.push(value);
        }
        Constant::Pooled(index)
    }

    /// Fills in the clauses of function `number`, which is `fun`. A clause of the procedure itself that does not fit gets no body.
    fn clauses(&mut self, number: u32, fun: Fun<'id>) -> Option<()> {
        let tree = self.tree;
        let mut clauses = Vec::with_capacity(tree[tree[fun].clauses].len());
        let mut room = MAX_STORED;
        for clause in &tree[tree[fun].clauses] {
            let mut params = Vec::with_capacity(tree[clause.params].len());
            for &param in &tree[clause.params] {
                params.push(self.binder(param)?);
            }
            let params = push(&mut self.inline.vars, params);
            let rest = match clause.rest {
                Some(rest) => Some(self.binder(rest)?),
                None => None,
            };
            // A procedure with one clause needs no count: numbering fails if the clause does not fit.
            let size = if number == 0 && tree[tree[fun].clauses].len() > 1 {
                tree.deep(clause.body).take(room + 1).count()
            } else {
                0
            };
            let body = if size > room {
                NO_BODY
            } else {
                room = room.saturating_sub(size);
                self.number(clause.body)?
            };
            clauses.push(StoredClause { optional: clause.optional, params, rest, body });
        }
        let range = push(&mut self.inline.clauses, clauses);
        let mut functions = std::mem::take(&mut self.inline.functions).into_vec();
        functions[number as usize].clauses = range;
        self.inline.functions = functions.into();
        Some(())
    }

    /// Fills in node `number`, which is `id`.
    fn node(&mut self, number: u32, mut id: Id<'id>) -> Option<()> {
        let tree = self.tree;
        // A guarded integration keeps only its fallback call: an integration of the template integrates the procedure again. The
        // fallback's callee reads the module variable, so the integration sees which procedure it calls.
        while let Node::If(test, _, other) = tree[id]
            && let Node::Intrinsic(Prim::Core(CoreIntrinsic::Eq), operands) = tree[test]
            && let &[callee, expected] = &tree[operands]
            && let Node::Quote(procedure) = tree[expected]
            && self.unit.is_own_procedure(procedure)
        {
            if let Node::Ref(var) = tree[callee]
                && let Some(&(slot, binder, index)) = self.loads.get(&var)
                && self.quiet_after(binder, index)
            {
                self.aliases.insert(var, slot);
            }
            id = other;
        }
        // Only an operation that can raise keeps the inlined call that it is part of.
        let raises = match tree[id] {
            Node::App(..) | Node::ApplyIntrinsic(..) | Node::Guard(..) => true,
            Node::Intrinsic(prim, _) => !prim.is_discardable(),
            _ => false,
        };
        self.lines[number as usize] = self.recorder.line(tree.site(id), raises);
        let stored = match tree[id] {
            Node::Quote(value) => Stored::Quote(self.constant(value)),
            Node::Ref(var) => match self.aliases.get(&var) {
                Some(&slot) => {
                    self.slots.push(slot);
                    Stored::Slot(slot)
                }
                None => Stored::Ref(self.local(var)),
            },
            Node::If(test, then, other) => Stored::If(self.number(test)?, self.number(then)?, self.number(other)?),
            Node::Switch(index, arms, other) => {
                let index = self.number(index)?;
                let arms = self.numbers(&tree[arms])?;
                Stored::Switch(index, arms, self.number(other)?)
            }
            Node::Seq(first, second) => Stored::Seq(self.number(first)?, self.number(second)?),
            Node::Guard(var, traced, body, handler) => {
                let local = self.binder(var)?;
                Stored::Guard(local, traced, self.number(body)?, self.number(handler)?)
            }
            Node::Outside(guards, call) => Stored::Outside(guards, self.number(call)?),
            Node::Let(binds, body) => {
                let mut stored = Vec::with_capacity(tree[binds].len());
                for (index, &bind) in tree[binds].iter().enumerate() {
                    // A `let` is filled in before the code in its scope.
                    if let Bind::Val(var, init) = bind
                        && let Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), _) = tree[init]
                    {
                        self.loads.insert(var, (slot, id, index));
                    }
                    stored.push(match bind {
                        Bind::Val(var, init) => StoredBind::Val(self.binder(var)?, self.number(init)?),
                        Bind::Fix(group) => {
                            let mut members = Vec::with_capacity(tree[group].len());
                            for &(var, fun) in &tree[group] {
                                members.push((self.binder(var)?, self.function(fun)?));
                            }
                            StoredBind::Fix(push(&mut self.inline.groups, members))
                        }
                    });
                }
                let binds = push(&mut self.inline.binds, stored);
                Stored::Let(binds, self.number(body)?)
            }
            Node::Set(var, value) => Stored::Set(self.local(var), self.number(value)?),
            Node::App(callee, args) => {
                let callee = self.number(callee)?;
                Stored::App(callee, self.numbers(&tree[args])?)
            }
            Node::Lambda(fun) => Stored::Lambda(self.function(fun)?),
            // A template reads the variables of its module, and assigns none.
            Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), _) => {
                self.slots.push(slot);
                Stored::Slot(slot)
            }
            Node::Intrinsic(Prim::Slot(..), _) | Node::ApplyIntrinsic(Prim::Slot(..), _) => return None,
            Node::Intrinsic(prim, args) => Stored::Intrinsic(prim, self.numbers(&tree[args])?),
            Node::ApplyIntrinsic(prim, args) => Stored::ApplyIntrinsic(prim, self.numbers(&tree[args])?),
        };
        self.nodes[number as usize] = stored;
        Some(())
    }
}

impl<'id> Made<'_, 'id, '_> {
    /// Returns whether the bindings of `let` node `binder` after binding `index` run no other code. A read of the module variable that
    /// binding `index` reads can then move past them.
    fn quiet_after(&self, binder: Id<'id>, index: usize) -> bool {
        let tree = self.tree;
        let Node::Let(binds, _) = tree[binder] else { return false };
        for &bind in &tree[binds][index + 1..] {
            let Bind::Val(_, init) = bind else { continue };
            for id in tree.frame(init) {
                let quiet = match tree[id] {
                    Node::App(..) | Node::ApplyIntrinsic(..) | Node::Set(..) | Node::Guard(..) | Node::Outside(..) => false,
                    Node::Intrinsic(prim, _) => !prim.calls() && !matches!(prim, Prim::Slot(SlotOp::Store | SlotOp::StoreChecked, _)),
                    _ => true,
                };
                if !quiet {
                    return false;
                }
            }
        }
        true
    }
}

/// Appends `items` to the list `list` and returns their range.
fn push<T: Clone>(list: &mut Box<[T]>, items: Vec<T>) -> Range {
    let mut all = std::mem::take(list).into_vec();
    let range = Range { start: all.len() as u32, len: items.len() as u32 };
    all.extend(items);
    *list = all.into();
    range
}

/// Where a template comes from, which says how its reads of module variables are built.
#[derive(Clone, Copy)]
pub(crate) enum Origin<'u, 'gc> {
    /// A procedure of another module: a read is the variable's current value.
    Import(Import<'gc>),
    /// A procedure of the module being compiled: a read is a read of the variable, or its value if it is a known constant.
    Own(&'u Unit<'u, 'gc>),
}

/// What [`expand`] adds to a table.
pub(crate) struct Copy<'x, 's, 'gc> {
    pub(crate) mc: &'x Mutation<'gc>,
    pub(crate) src: &'x mut L2<'s, 'gc>,
    pub(crate) supply: &'x mut Supply,
    pub(crate) names: &'x mut Origins<'gc>,
    /// The procedures that the expansion's reads of module variables give, with their imports. A call of one may be integrated in
    /// turn. See [`Lowered::imports`](ragwort_front::Lowered::imports).
    pub(crate) imports: &'x mut HashMap<u64, Import<'gc>>,
}

/// Copies the clause of `inline` that a call with `count` arguments runs into `copy.src`, with fresh variables, and returns it. The
/// call is at site `call`. `placer` gives the sites of the copied code, if the call is recorded as an inlined call; otherwise the copy
/// is at the call's site. `procedure` is the procedure the template was made from; its code holds the template's constants.
///
/// Returns `None` if the template's constants or variables are not available.
pub(crate) fn expand<'s, 'gc>(copy: &mut Copy<'_, 's, 'gc>, inline: &Inline, count: usize, origin: Origin<'_, 'gc>, procedure: Option<Value<'gc>>, placer: Option<&mut Placer<'gc>>, call: u32) -> Result<Option<Clause<'s>>, CompileError> {
    let mc = copy.mc;
    let Some(&clause) = inline.clause(count) else { return Ok(None) };
    let mut constants = Vec::with_capacity(inline.pool.len());
    if !inline.pool.is_empty() {
        let pool = procedure.and_then(|procedure| procedure.downcast::<Closure>(mc)).and_then(|closure| closure.code(mc)).and_then(|code| ImmutableVector::of(code.constants(mc)));
        let Some(pool) = pool else { return Ok(None) };
        for &index in &inline.pool {
            let Some(value) = pool.get(mc, index as usize) else { return Ok(None) };
            constants.push(value);
        }
    }
    // Each node of the clause's body, in the order the nodes are numbered, with whether it is in a lambda of the template.
    let mut order = Vec::new();
    let joins = joins(inline);
    let mut todo = vec![(clause.body, false)];
    while let Some((number, in_lambda)) = todo.pop() {
        order.push((number, in_lambda));
        children(inline, &joins, number, in_lambda, &mut todo);
    }
    let locals: Vec<Var> = (0..inline.locals).map(|_| copy.supply.fresh_var()).collect();
    let mut built: Vec<Option<Id<'s>>> = vec![None; inline.nodes.len()];
    let mut placer = placer;
    let mut made = Vec::new();
    // A node's children come after it, so the copy goes backward.
    for &(number, in_lambda) in order.iter().rev() {
        let site = match placer.as_deref_mut() {
            Some(placer) => placer.site(mc, &mut copy.names.sites, inline.lines[number as usize], in_lambda).ok_or(CompileError::OutOfMemory)?,
            None => call,
        };
        copy.src.at(site);
        let node = match inline.nodes[number as usize] {
            Stored::Quote(Constant::Immediate(immediate)) => Node::Quote(immediate.value()),
            Stored::Quote(Constant::Pooled(index)) => Node::Quote(constants[index as usize]),
            Stored::Ref(local) => Node::Ref(locals[local as usize]),
            Stored::Slot(slot) => match read(copy, origin, slot) {
                Some(node) => node,
                None => return Ok(None),
            },
            Stored::If(test, then, other) => Node::If(get(&built, test), get(&built, then), get(&built, other)),
            Stored::Switch(index, arms, other) => {
                let arms: Vec<Id<'s>> = inline.ids[arms.indices()].iter().map(|&arm| get(&built, arm)).collect();
                let arms = copy.src.list(arms);
                Node::Switch(get(&built, index), arms, get(&built, other))
            }
            Stored::Seq(first, second) => Node::Seq(get(&built, first), get(&built, second)),
            Stored::Guard(local, traced, body, handler) => Node::Guard(locals[local as usize], traced, get(&built, body), get(&built, handler)),
            Stored::Outside(guards, call) => Node::Outside(guards, get(&built, call)),
            Stored::Let(binds, body) => {
                let mut copied = Vec::with_capacity(binds.len as usize);
                for &bind in &inline.binds[binds.indices()] {
                    copied.push(match bind {
                        StoredBind::Val(local, init) => Bind::Val(locals[local as usize], get(&built, init)),
                        StoredBind::Fix(group) => {
                            let mut members = Vec::with_capacity(group.len as usize);
                            for &(local, function) in &inline.groups[group.indices()] {
                                let fun = function_of(copy, inline, function, &locals, &built, &mut made);
                                members.push((locals[local as usize], fun));
                            }
                            Bind::Fix(copy.src.list(members))
                        }
                    });
                }
                let binds = copy.src.list(copied);
                Node::Let(binds, get(&built, body))
            }
            Stored::Set(local, value) => Node::Set(locals[local as usize], get(&built, value)),
            Stored::App(callee, args) => {
                let args: Vec<Id<'s>> = inline.ids[args.indices()].iter().map(|&arg| get(&built, arg)).collect();
                let args = copy.src.list(args);
                Node::App(get(&built, callee), args)
            }
            Stored::Lambda(function) => Node::Lambda(function_of(copy, inline, function, &locals, &built, &mut made)),
            Stored::Intrinsic(prim, args) => {
                let args: Vec<Id<'s>> = inline.ids[args.indices()].iter().map(|&arg| get(&built, arg)).collect();
                Node::Intrinsic(prim, copy.src.list(args))
            }
            Stored::ApplyIntrinsic(prim, args) => {
                let args: Vec<Id<'s>> = inline.ids[args.indices()].iter().map(|&arg| get(&built, arg)).collect();
                Node::ApplyIntrinsic(prim, copy.src.list(args))
            }
        };
        built[number as usize] = Some(copy.src.add(node));
    }
    if let Some(placer) = placer {
        for lambda in made {
            copy.names.made_in(lambda, placer.inlined());
        }
    }
    copy.src.at(call);
    let params: Vec<Var> = inline.vars[clause.params.indices()].iter().map(|&local| locals[local as usize]).collect();
    let rest = clause.rest.map(|local| locals[local as usize]);
    let body = built[clause.body as usize].expect("the body is copied");
    Ok(Some(Clause { optional: clause.optional, params: copy.src.list(params), rest, body }))
}

/// Returns the copy of template node `node`.
fn get<'s>(built: &[Option<Id<'s>>], node: u32) -> Id<'s> {
    built[node as usize].expect("a node's children are copied first")
}

/// Pushes the clause bodies of template function `function` onto `todo`. They are in a lambda.
fn bodies(inline: &Inline, function: u32, in_lambda: bool, todo: &mut Vec<(u32, bool)>) {
    let range = inline.functions[function as usize].clauses;
    for clause in &inline.clauses[range.indices()] {
        todo.push((clause.body, in_lambda));
    }
}

/// Returns the locals bound by `Fix` groups whose every read is a tail call from the group's body or from a member. Such a function
/// is a loop or a join, which runs in its caller's frame, so its code keeps the place of the code around it.
fn joins(inline: &Inline) -> HashSet<u32> {
    if inline.groups.is_empty() {
        return HashSet::default();
    }
    let mut reads: HashMap<u32, u32> = HashMap::default();
    for node in &inline.nodes {
        if let Stored::Ref(local) = *node {
            *reads.entry(local).or_default() += 1;
        }
    }
    let mut joins = HashSet::default();
    for node in &inline.nodes {
        let Stored::Let(binds, body) = *node else { continue };
        let mut members = HashMap::default();
        let mut roots = vec![body];
        for &bind in &inline.binds[binds.indices()] {
            if let StoredBind::Fix(group) = bind {
                for &(local, function) in &inline.groups[group.indices()] {
                    members.insert(local, 0u32);
                    let range = inline.functions[function as usize].clauses;
                    roots.extend(inline.clauses[range.indices()].iter().map(|clause| clause.body).filter(|&body| body != NO_BODY));
                }
            }
        }
        if members.is_empty() {
            continue;
        }
        // Counts the calls of members in tail position.
        while let Some(at) = roots.pop() {
            match inline.nodes[at as usize] {
                Stored::If(_, then, other) => roots.extend([then, other]),
                Stored::Switch(_, arms, other) => {
                    roots.extend_from_slice(&inline.ids[arms.indices()]);
                    roots.push(other);
                }
                Stored::Seq(_, second) => roots.push(second),
                Stored::Let(_, body) => roots.push(body),
                Stored::App(callee, _) => {
                    if let Stored::Ref(local) = inline.nodes[callee as usize]
                        && let Some(calls) = members.get_mut(&local)
                    {
                        *calls += 1;
                    }
                }
                _ => {}
            }
        }
        for (local, calls) in members {
            if reads.get(&local).copied().unwrap_or(0) == calls {
                joins.insert(local);
            }
        }
    }
    joins
}

/// Pushes the children of template node `number` onto `todo`, with whether each is in a lambda.
fn children(inline: &Inline, joins: &HashSet<u32>, number: u32, in_lambda: bool, todo: &mut Vec<(u32, bool)>) {
    match inline.nodes[number as usize] {
        Stored::Quote(_) | Stored::Ref(_) | Stored::Slot(_) => {}
        Stored::If(test, then, other) => todo.extend([(test, in_lambda), (then, in_lambda), (other, in_lambda)]),
        Stored::Switch(index, arms, other) => {
            todo.push((index, in_lambda));
            todo.extend(inline.ids[arms.indices()].iter().map(|&arm| (arm, in_lambda)));
            todo.push((other, in_lambda));
        }
        Stored::Seq(first, second) | Stored::Guard(_, _, first, second) => todo.extend([(first, in_lambda), (second, in_lambda)]),
        Stored::Outside(_, call) | Stored::Set(_, call) => todo.push((call, in_lambda)),
        Stored::Let(binds, body) => {
            for &bind in &inline.binds[binds.indices()] {
                match bind {
                    StoredBind::Val(_, init) => todo.push((init, in_lambda)),
                    StoredBind::Fix(group) => {
                        for &(local, member) in &inline.groups[group.indices()] {
                            bodies(inline, member, in_lambda || !joins.contains(&local), todo);
                        }
                    }
                }
            }
            todo.push((body, in_lambda));
        }
        Stored::App(callee, args) => {
            todo.push((callee, in_lambda));
            todo.extend(inline.ids[args.indices()].iter().map(|&arg| (arg, in_lambda)));
        }
        Stored::Lambda(member) => bodies(inline, member, true, todo),
        Stored::Intrinsic(_, args) | Stored::ApplyIntrinsic(_, args) => todo.extend(inline.ids[args.indices()].iter().map(|&arg| (arg, in_lambda))),
    }
}

/// Adds the copy of template function `function`, whose clause bodies are copied, and returns it. Records its lambda ID in `made`.
fn function_of<'s, 'gc>(copy: &mut Copy<'_, 's, 'gc>, inline: &Inline, function: u32, locals: &[Var], built: &[Option<Id<'s>>], made: &mut Vec<u32>) -> Fun<'s> {
    let range = inline.functions[function as usize].clauses;
    let mut clauses = Vec::with_capacity(range.len as usize);
    for clause in &inline.clauses[range.indices()] {
        let params: Vec<Var> = inline.vars[clause.params.indices()].iter().map(|&local| locals[local as usize]).collect();
        let params = copy.src.list(params);
        let rest = clause.rest.map(|local| locals[local as usize]);
        let body = built[clause.body as usize].expect("a function's bodies are copied first");
        clauses.push(Clause { optional: clause.optional, params, rest, body });
    }
    let id = copy.supply.fresh_lambda();
    made.push(id);
    let clauses = copy.src.list(clauses);
    copy.src.function(Function { id, clauses })
}

/// Returns the node that reads module variable `slot` of the template's module.
fn read<'s, 'gc>(copy: &mut Copy<'_, 's, 'gc>, origin: Origin<'_, 'gc>, slot: u32) -> Option<Node<'s, 'gc>> {
    match origin {
        Origin::Import(import) => {
            let value = import.variable(copy.mc, slot)?;
            // A variable that the module's interface keeps a template for may be called by the expansion.
            if let Some((name, export)) = interface(copy.mc, import.module).and_then(|interface| interface.at_slot(slot)) {
                copy.imports.insert(value.to_bits(), Import { module: import.module, export, name });
            }
            Some(Node::Quote(value))
        }
        Origin::Own(unit) => {
            // A struct type or a variant without fields is a constant.
            if let Some(value) = unit.constant(slot) {
                return Some(Node::Quote(value));
            }
            let op = match unit.place(slot) {
                Place::Slot { checked: true, .. } => SlotOp::LoadChecked,
                _ => SlotOp::Load,
            };
            let none = copy.src.list([]);
            Some(Node::Intrinsic(Prim::Slot(op, slot), none))
        }
    }
}
