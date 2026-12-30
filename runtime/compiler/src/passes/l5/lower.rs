//! Lowers L4 into L5: a [`Builder`] for each function turns its tree into blocks of SSA instructions.

use super::*;

impl<'a, 'gc> Program<'a, 'gc> {
    /// Lowers the L4 AST from `root` in `tree` into an [`L5`](super) SSA program.
    ///
    /// Each function is lowered independently by its own `Builder`. Closures are lowered in a stack-oriented,
    /// bottom-up order, with nested closure functions emitted ahead of the functions enclosing them.
    pub fn lower<'id>(arena: &'a Arena, mc: &Mutation<'gc>, tree: &L4<'id, 'gc>, root: Id<'id>) -> Result<Program<'a, 'gc>, CompileError> {
        let top = Formals { params: &[], optional: 0, rest: None };
        let mut stack = vec![(Builder::new(arena, mc, tree, None, top, 0, root), None)];
        let mut functions = std::vec::Vec::new();
        loop {
            let (builder, _) = stack.last_mut().expect("lowering until the code is done");
            if let Some((fun, upvalues)) = builder.run()? {
                let count = tree[tree[fun].clauses].len();
                if count == 0 {
                    let index = u32::try_from(functions.len()).map_err(|_| CompileError::TooLarge)?;
                    functions.push(Function::refusing(arena, tree[fun].id));
                    builder.give(index);
                    continue;
                }
                // The later clauses are lowered first, so the first clause can list them.
                let clauses = Clauses { fun, upvalues, clause: count - 1, more: std::vec::Vec::with_capacity(count - 1) };
                stack.push((clauses.builder(arena, mc, tree), Some(clauses)));
                continue;
            }
            let (builder, clauses) = stack.pop().expect("lowered");
            let mut function = builder.finish();
            let index = u32::try_from(functions.len()).map_err(|_| CompileError::TooLarge)?;
            if let Some(mut clauses) = clauses {
                if clauses.clause > 0 {
                    functions.push(function);
                    clauses.more.push(index);
                    clauses.clause -= 1;
                    stack.push((clauses.builder(arena, mc, tree), Some(clauses)));
                    continue;
                }
                function.more = clauses.more.into_iter().rev().collect_in(arena);
            }
            functions.push(function);
            match stack.last_mut() {
                Some((parent, _)) => parent.give(index),
                None => return Ok(Program { functions: functions.into_iter().collect_in(arena) }),
            }
        }
    }
}

/// State for lowering a multi-clause procedure in [`lower`] (clauses lowered last-to-first so the
/// first clause can list later clause indices in `more`).
struct Clauses<'id> {
    fun: Fun<'id>,
    upvalues: u32,
    clause: usize,
    more: std::vec::Vec<u32>,
}

impl<'id> Clauses<'id> {
    /// Constructs a [`Builder`] for the next clause in `clauses`.
    fn builder<'a, 't, 'gc>(&self, arena: &'a Arena, mc: &'t Mutation<'gc>, tree: &'t L4<'id, 'gc>) -> Builder<'a, 't, 'id, 'gc> {
        let clause = tree[tree[self.fun].clauses][self.clause];
        let formals = Formals { params: &tree[clause.params], optional: clause.optional, rest: clause.rest };
        Builder::new(arena, mc, tree, Some(tree[self.fun].id), formals, self.upvalues, clause.body)
    }
}

impl<'a, 'gc> Function<'a, 'gc> {
    /// Builds a stub [`Function`] for a zero-clause `case-lambda` (rejects all calls; body is unreachable).
    pub(crate) fn refusing(arena: &'a Arena, id: u32) -> Function<'a, 'gc> {
        let (this, void) = (Val(0), Val(1));
        let mut insts = arena.vec();
        insts.push(Inst::Const(void, Value::VOID));
        let block = BlockData { params: arena.vec(), insts, sites: vec![0], end: End::Return(void), end_site: 0, guard: None };
        let mut blocks = arena.vec();
        blocks.push(block);
        Function { id: Some(id), this, params: arena.vec(), optional: 0, rest: None, more: arena.vec(), takes_none: true, upvalues: 0, blocks, values: 2, guards: arena.vec(), waits: std::vec::Vec::new(), reps: std::vec::Vec::new() }
    }
}

impl<'a> Function<'a, '_> {
    /// Returns the code of a form that does nothing.
    pub(crate) fn idle(arena: &'a Arena) -> Self {
        Function { id: None, takes_none: false, ..Function::refusing(arena, 0) }
    }
}

impl Program<'_, '_> {
    /// Validates that `program` is well-formed, panicking on verification failure in debug builds.
    #[cfg(debug_assertions)]
    pub fn check(&self) {
        if let Err(error) = self.verify() {
            panic!("malformed L5: {error}\n{self}");
        }
    }
}

#[derive(Clone, Copy)]
struct Formals<'a> {
    params: &'a [Var],
    optional: u32,
    rest: Option<Var>,
}

impl<'id> L4<'id, '_> {
    /// Collects all local variables mutated (via `set!`) within the frame rooted at `root` into `sets`.
    fn sets_in(&self, root: Id<'id>, sets: &mut HashSet<Var>) {
        sets.extend(self.frame(root).filter_map(|id| if let Node::Set(var, _) = self[id] {
            Some(var)
        } else {
            None
        }));
    }
}

struct Building<'a, 'gc> {
    params: Vec<'a, Val>,
    insts: Vec<'a, Inst<'a, 'gc>>,
    sites: std::vec::Vec<u32>,
    end: Option<End<'a, 'gc>>,
    end_site: u32,
    guard: Option<u32>,
}

/// The continuation context for an expression's result: either continuing sequentially within the
/// current basic block (`Ctx::Value`), or returning from the function (`Ctx::Tail`).
///
/// `Ctx::Returned` is the body of a guard that is in tail position. The values of the expression are the function's values, as
/// in tail position. But the frame holds the guard, so a call there is not a tail call: it is made, and all that it returns is
/// returned ([`End::ReturnAll`]).
///
/// One value is expected in `Ctx::Value`. `values` gives its one argument there, and fails with any other number.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Ctx {
    Value,
    Tail,
    Returned,
}

/// A join point of an active join group. `block` is its target basic block, allocated on the first
/// incoming jump. `params` holds its declared parameters. `group` is the index of its group in `Builder::groups`.
/// The group lists the mutated in-scope variables that every jump passes as extra arguments. `guard` is the guard where the join node
/// is. The block is in it, even if the first jump comes from inside a guard in it.
struct Join<'a> {
    block: Option<Block>,
    params: Vec<'a, Var>,
    group: usize,
    guard: Option<u32>,
}

struct Builder<'a, 't, 'id, 'gc> {
    arena: &'a Arena,
    mc: &'t Mutation<'gc>,
    tree: &'t L4<'id, 'gc>,
    id: Option<u32>,
    params: Vec<'a, Val>,
    optional: u32,
    rest: Option<Val>,
    upvalues: u32,
    blocks: std::vec::Vec<Building<'a, 'gc>>,
    /// The basic block currently being constructed.
    cur: Block,
    next: u32,
    env: HashMap<Var, Val>,
    /// Local variables bound to the result of an assignment statement; they evaluate to void and
    /// are materialized as SSA values only if subsequently read.
    voids: HashSet<Var>,
    /// The values that each [`Inst::Take`] defined, by the value that its hidden variable holds. `taken` reads them.
    takes: HashMap<Val, std::vec::Vec<Val>>,
    /// The mutated local variables (`sets`) currently in scope, ordered from outermost to innermost.
    assigned: std::vec::Vec<Var>,
    /// The set of local variables that are mutated via `set!` anywhere within this function.
    sets: HashSet<Var>,
    joins: HashMap<Var, Join<'a>>,
    /// For each active join group, the list of in-scope mutated variables assigned within that group.
    groups: std::vec::Vec<std::vec::Vec<Var>>,
    this: Val,
    /// The stack of remaining lowering tasks to execute, processed in LIFO order (next task at the top).
    todo: std::vec::Vec<Task<'a, 'id, 'gc>>,
    /// The source site of the expression being lowered. Instructions built for the expression are recorded with this site.
    site: u32,
    /// The SSA value produced by the most recently lowered expression, or `None` if control diverged
    /// (e.g. jumped or returned). This value is consumed by the subsequent task on the work stack.
    ret: Option<Val>,
    guards: std::vec::Vec<Guard>,
    /// The innermost guard whose body is being lowered. New blocks are in it.
    guard: Option<u32>,
    /// The guards whose bodies are being lowered, innermost last: the guard around each, and the context of the guard.
    entered: std::vec::Vec<(Option<u32>, Ctx)>,
    /// The homes of the variables assigned in the bodies of those guards, innermost last. See [`Inst::Pin`].
    homes: HashMap<Var, std::vec::Vec<Val>>,
}

/// A step in lowering a function: either initiating lowering of an expression or continuing execution
/// using the result left in [`Builder::ret`].
enum Task<'a, 'id, 'gc> {
    Expr(Id<'id>, Ctx),
    /// Lowers the branches of an `if` expression after its condition test has been evaluated.
    Test { then: Id<'id>, other: Id<'id>, ctx: Ctx },
    /// Lowers the `else` branch (`other`) after the `then` branch has been lowered, restoring the
    /// mutated variable bindings to their state before the conditional.
    Then { other: Id<'id>, ctx: Ctx, b: Block, vars: std::vec::Vec<Var>, before: std::vec::Vec<Val> },
    /// Lowers a chain of tests as one switch, after the value it tests has been evaluated. See [`Builder::chain`].
    Switch { chain: Chain<'id, 'gc>, ctx: Ctx },
    /// Goes on with the arms of a switch. `at` arms are lowered. Each arm is merged with the arms after it as the `then` arm of an `if`
    /// is merged with its `else` arm, so the arms make the blocks of a chain of `if` expressions. `vars` and `before` are as for
    /// [`Task::Then`].
    Arms { arms: std::vec::Vec<(Id<'id>, Block)>, at: usize, default: (Id<'id>, Block), ctx: Ctx, vars: std::vec::Vec<Var>, before: std::vec::Vec<Val> },
    /// Merges the control flow of both arms of an `if` expression, reconciling their return values
    /// and any updated local variable bindings.
    Else { x: Option<Val>, end_a: Block, env_a: std::vec::Vec<Val>, vars: std::vec::Vec<Var> },
    /// Lowers the handler of a guard once its body is lowered. `block` is the handler's block, and `outer` the guard around the
    /// guard. `vars` and `before` are the mutated variables and their values at the start of the guard, as for [`Task::Then`].
    /// `pinned` holds the variables that have a home in the body, each with its home.
    Caught { var: Var, winders: Option<Val>, handler: Id<'id>, block: Block, outer: Option<u32>, ctx: Ctx, vars: std::vec::Vec<Var>, before: std::vec::Vec<Val>, pinned: std::vec::Vec<(Var, Val)> },
    /// Lowers the trailing expression of a sequence (`Seq`) after evaluating the leading expression.
    Seq(Id<'id>, Ctx),
    Bind(Rest<'id>),
    /// Binds variable `v` to the newly produced value (or marks it void if bound to an assignment),
    /// then proceeds with lowering `next`.
    Bound { v: Var, void: bool, next: Rest<'id> },
    /// Pops a `let` expression's bindings and resets the mutated variable tracking to restore the enclosing scope.
    Unbind { binds: Span<'id, Bind<'id>>, assigned: usize },
    Assign(Var),
    /// Produces a void value to represent the result of an assignment expression.
    Void,
    Return,
    /// Ends the block by returning every value of the call that produced the current value. See [`Ctx::Returned`].
    ReturnAll,
    /// Continues a join group after its scope or one of its join bodies has been lowered. `code` is `None` after the scope. After a join body, `code` holds the index of that body in `codes` and the length that `Builder::assigned` had before the body's parameters were bound.
    /// `carried` lists the mutated variables passed across the group's jumps, `rest` is the exit block once it exists, and `lowered` marks the join bodies already lowered.
    Join { codes: Span<'id, JoinCode<'id>>, carried: std::vec::Vec<Var>, rest: Option<Block>, lowered: std::vec::Vec<bool>, ctx: Ctx, code: Option<(usize, usize)> },
    /// Evaluates function call arguments after the callee expression has been evaluated.
    Callee { args: Span<'id, Id<'id>>, tail: bool, site: u32 },
    /// Evaluates the arguments of a call that is made in a new block of the guard `outer`. See [`Builder::outside`].
    OutsideCallee { args: Span<'id, Id<'id>>, outer: Option<u32>, tail: bool, site: u32 },
    /// Lowers the arguments `args` of the operation `then`, one argument per step. `at` is the number of arguments started so far, and `vals` collects their values.
    /// If `order` is given, the arguments are lowered in that order: `order[k]` is the index of the argument lowered at step `k`.
    /// `site` is the source site of the operation, which the instruction built for `then` reports.
    Args { args: Span<'id, Id<'id>>, order: Option<Vec<'a, usize>>, at: usize, vals: Vec<'a, Val>, then: Use, site: u32 },
    /// Manages mutually recursive closures for `funs` bound to `dsts`, tracking compiled function
    /// codes and environment captures as each closure is lowered.
    Closures { funs: std::vec::Vec<Fun<'id>>, dsts: Vec<'a, Val>, codes: Vec<'a, Code<'a>>, captures: Option<Vec<'a, Captured>> },
}

/// Maximum keys for linear-scan [`Keys::Of`] before switching to hash-table [`Keys::Table`].
const MAX_SCANNED: usize = 8;

impl<'a, 'gc> Keys<'a, 'gc> {
    /// Returns the keys and the targets of a switch over `keys`, each with the position in `arms` of the block that it selects.
    pub(crate) fn choose(arena: &'a Arena, mc: &Mutation<'gc>, keys: &[(Value<'gc>, usize)], arms: &[Block], default: Block, equal: bool) -> (Self, Vec<'a, Block>) {
        if let Some((low, size)) = Keys::dense(keys) {
            return Self::table(arena, keys, arms, default, low, size);
        }
        let targets = keys.iter().map(|&(_, arm)| arms[arm]).collect_in(arena);
        let keys: Vec<'a, Value<'gc>> = keys.iter().map(|&(key, _)| key).collect_in(arena);
        if keys.len() > MAX_SCANNED && Keys::tabled(mc, &keys, equal) {
            return (Keys::Table { keys, equal }, targets);
        }
        (Keys::Of { keys, equal }, targets)
    }

    /// Returns a table of `size` blocks for the fixnums from `low` on. Those that are not in `keys` select `default`.
    fn table(arena: &'a Arena, keys: &[(Value<'gc>, usize)], arms: &[Block], default: Block, low: i16, size: usize) -> (Self, Vec<'a, Block>) {
        let mut targets = arena.vec_of(default, size);
        for &(key, arm) in keys {
            let slot = key.as_fixnum().and_then(|key| usize::try_from(key - i64::from(low)).ok()).expect("a key of a dense table is in it");
            targets[slot] = arms[arm];
        }
        (Keys::From(low), targets)
    }
}

/// A switch to lower: [`Node::Switch`] or [`Node::Cases`].
struct Chain<'id, 'gc> {
    arms: std::vec::Vec<Id<'id>>,
    /// Each key and the arm that it selects.
    keys: std::vec::Vec<(Value<'gc>, usize)>,
    test: Match,
    default: Id<'id>,
}

/// Tracks the remaining bindings of a `let` expression starting at index `i`, followed by its body.
#[derive(Clone, Copy)]
struct Rest<'id> {
    binds: Span<'id, Bind<'id>>,
    i: usize,
    body: Id<'id>,
    ctx: Ctx,
}

/// Indicates the destination or calling convention for an evaluated argument list (e.g. primitive, call, or join jump).
#[derive(Clone, Copy)]
enum Use {
    Call(Val),
    TailCall(Val),
    Prim(Prim, bool),
    TailPrim(Prim, bool),
    ReturnValues(bool),
    /// Calls the second argument with the arguments after it, and takes this many values. See [`Inst::Take`].
    Take(u8),
    Jump(Var),
    /// Calls in a new block of the guard `outer`.
    Outside { callee: Val, outer: Option<u32>, tail: bool },
}

impl<'a, 't, 'id, 'gc> Builder<'a, 't, 'id, 'gc> {
    fn fresh(&mut self) -> Val {
        let value = Val(self.next);
        self.next = self.next.checked_add(1).expect("fewer than 2^32 values");
        value
    }

    fn block(&mut self, params: Vec<'a, Val>) -> Block {
        self.block_in(params, self.guard)
    }

    /// Makes a block in the guard `guard`.
    fn block_in(&mut self, params: Vec<'a, Val>, guard: Option<u32>) -> Block {
        let block = Block(u32::try_from(self.blocks.len()).expect("fewer than 2^32 blocks"));
        self.blocks.push(Building { params, insts: self.arena.vec(), sites: std::vec::Vec::new(), end: None, end_site: 0, guard });
        block
    }

    fn building(&mut self) -> &mut Building<'a, 'gc> {
        &mut self.blocks[self.cur.0 as usize]
    }

    fn push(&mut self, inst: Inst<'a, 'gc>) {
        let site = self.site;
        let block = self.building();
        block.insts.push(inst);
        block.sites.push(site);
    }

    fn def(&mut self, inst: impl FnOnce(Val) -> Inst<'a, 'gc>) -> Val {
        let dst = self.fresh();
        self.push(inst(dst));
        dst
    }

    fn end(&mut self, end: End<'a, 'gc>) {
        let site = self.site;
        let block = self.building();
        debug_assert!(block.end.is_none(), "a block ends once");
        block.end = Some(end);
        block.end_site = site;
    }

    fn bind(&mut self, var: Var) -> Val {
        let val = self.fresh();
        self.bind_to(var, val);
        val
    }

    fn bind_to(&mut self, var: Var, val: Val) {
        self.env.insert(var, val);
        if self.sets.contains(&var) {
            self.assigned.push(var);
        }
    }

    fn lookup(&mut self, var: Var) -> Result<Val, CompileError> {
        if self.voids.contains(&var) {
            return Ok(self.def(|dst| Inst::Const(dst, Value::VOID)));
        }
        self.env.get(&var).copied().ok_or(CompileError::Unbound(var))
    }

    /// Captures a snapshot of the current SSA values of the first `count` mutated local variables in `assigned`.
    fn snapshot(&self, count: usize) -> std::vec::Vec<Val> {
        self.assigned[..count].iter().map(|var| self.env[var]).collect()
    }

    fn restore(&mut self, vars: &[Var], vals: &[Val]) {
        for (&var, &val) in vars.iter().zip(vals) {
            self.env.insert(var, val);
        }
    }

    fn new(arena: &'a Arena, mc: &'t Mutation<'gc>, tree: &'t L4<'id, 'gc>, id: Option<u32>, formals: Formals<'_>, upvalues: u32, body: Id<'id>) -> Self {
        let mut sets = HashSet::default();
        tree.sets_in(body, &mut sets);
        let mut builder = Builder {
            arena,
            mc,
            tree,
            id,
            params: arena.vec(),
            optional: formals.optional,
            rest: None,
            upvalues,
            blocks: vec![Building { params: arena.vec(), insts: arena.vec(), sites: std::vec::Vec::new(), end: None, end_site: 0, guard: None }],
            site: 0,
            cur: Block(0),
            next: 0,
            env: HashMap::default(),
            voids: HashSet::default(),
            takes: HashMap::default(),
            assigned: std::vec::Vec::new(),
            sets,
            joins: HashMap::default(),
            groups: std::vec::Vec::new(),
            this: Val(0),
            todo: vec![Task::Expr(body, Ctx::Tail)],
            ret: None,
            guards: std::vec::Vec::new(),
            guard: None,
            entered: std::vec::Vec::new(),
            homes: HashMap::default(),
        };
        builder.this = builder.fresh();
        builder.params = formals.params.iter().map(|&param| builder.bind(param)).collect_in(arena);
        builder.rest = formals.rest.map(|rest| builder.bind(rest));
        builder
    }

    fn finish(self) -> Function<'a, 'gc> {
        let blocks = self.blocks.into_iter().map(|block| BlockData {
            params: block.params,
            insts: block.insts,
            sites: block.sites,
            end: block.end.expect("every block made ends"),
            end_site: block.end_site,
            guard: block.guard,
        });
        let (id, this, params, optional, rest, upvalues) = (self.id, self.this, self.params, self.optional, self.rest, self.upvalues);
        let guards = self.guards.into_iter().collect_in(self.arena);
        Function { id, this, params, optional, rest, more: self.arena.vec(), takes_none: false, upvalues, blocks: blocks.collect_in(self.arena), values: self.next, guards, waits: std::vec::Vec::new(), reps: std::vec::Vec::new() }
    }

    /// Drives lowering until the function is complete, or until compilation pauses because the code
    /// for a nested closure is required (subsequently supplied via [`Builder::give`]).
    fn run(&mut self) -> Result<Option<(Fun<'id>, u32)>, CompileError> {
        let (arena, tree) = (self.arena, self.tree);
        while let Some(task) = self.todo.pop() {
            match task {
                Task::Expr(expr, ctx) => {
                    self.site = tree.site(expr);
                    self.start(expr, ctx)?
                }
                Task::Test { then, other, ctx } => {
                    let Some(test) = self.ret else { continue };
                    let (then_block, other_block) = (self.block(arena.vec()), self.block(arena.vec()));
                    self.end(End::Branch { test, then: then_block, other: other_block });
                    let vars = self.assigned.clone();
                    let before = self.snapshot(vars.len());
                    self.cur = then_block;
                    self.todo.push(Task::Then { other, ctx, b: other_block, vars, before });
                    self.todo.push(Task::Expr(then, ctx));
                }
                Task::Then { other, ctx, b: other_block, vars, before } => {
                    let (value_a, end_a, env_a) = (self.ret, self.cur, self.snapshot(vars.len()));
                    self.restore(&vars, &before);
                    self.cur = other_block;
                    self.todo.push(Task::Else { x: value_a, end_a, env_a, vars });
                    self.todo.push(Task::Expr(other, ctx));
                }
                Task::Else { x: value_a, end_a, env_a, vars } => self.meet(value_a, end_a, &env_a, &vars),
                Task::Switch { chain, ctx } => {
                    let Some(mut index) = self.ret else { continue };
                    // A chain of tests of the kind switches on the number of the value's kind.
                    if chain.test == Match::Kind {
                        let mut args = arena.vec();
                        args.push(index);
                        index = self.def(|dst| Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::KindIndex), args, spread: false });
                    }
                    let mut arms = std::vec::Vec::with_capacity(chain.arms.len());
                    for &arm in &chain.arms {
                        arms.push((arm, self.block(arena.vec())));
                    }
                    let default = (chain.default, self.block(arena.vec()));
                    let blocks: std::vec::Vec<Block> = arms.iter().map(|&(_, block)| block).collect();
                    // The table of a chain of tests of the kind starts at kind 0 and ends at the last kind that a test holds for.
                    let (keys, targets) = if chain.test == Match::Kind {
                        let mut size = 0;
                        for &(key, _) in &chain.keys {
                            size = size.max(key.as_fixnum().and_then(|key| usize::try_from(key).ok()).map_or(0, |key| key + 1));
                        }
                        Keys::table(arena, &chain.keys, &blocks, default.1, 0, size)
                    } else {
                        Keys::choose(arena, self.mc, &chain.keys, &blocks, default.1, chain.test == Match::Equal)
                    };
                    self.end(End::Switch { index, keys, targets, default: default.1 });
                    let vars = self.assigned.clone();
                    let before = self.snapshot(vars.len());
                    self.todo.push(Task::Arms { arms, at: 0, default, ctx, vars, before });
                }
                Task::Arms { arms, at, default, ctx, vars, before } => {
                    if at > 0 {
                        let (value_a, end_a, env_a) = (self.ret, self.cur, self.snapshot(vars.len()));
                        self.restore(&vars, &before);
                        self.todo.push(Task::Else { x: value_a, end_a, env_a, vars: vars.clone() });
                    }
                    match arms.get(at) {
                        Some(&(arm, block)) => {
                            self.cur = block;
                            self.todo.push(Task::Arms { arms, at: at + 1, default, ctx, vars, before });
                            self.todo.push(Task::Expr(arm, ctx));
                        }
                        None => {
                            self.cur = default.1;
                            self.todo.push(Task::Expr(default.0, ctx));
                        }
                    }
                }
                Task::Caught { var, winders, handler, block, outer, ctx, vars, before, pinned } => {
                    self.guard = outer;
                    self.entered.pop();
                    let (value_a, end_a, env_a) = (self.ret, self.cur, self.snapshot(vars.len()));
                    self.restore(&vars, &before);
                    for (pinned_var, home) in pinned {
                        self.homes.get_mut(&pinned_var).expect("a pinned variable has homes").pop();
                        self.env.insert(pinned_var, home);
                    }
                    self.cur = block;
                    let caught = self.def(|dst| Inst::Caught { dst, winders });
                    self.bind_to(var, caught);
                    self.todo.push(Task::Else { x: value_a, end_a, env_a, vars });
                    self.todo.push(Task::Expr(handler, ctx));
                }
                Task::Seq(trailing, ctx) => {
                    if self.ret.is_some() {
                        self.todo.push(Task::Expr(trailing, ctx));
                    }
                }
                Task::Bind(rest) => self.bind_next(rest),
                Task::Bound { v: var, void, next } => {
                    let Some(val) = self.ret else { continue };
                    if void {
                        self.voids.insert(var);
                    } else {
                        self.bind_to(var, val);
                    }
                    self.todo.push(Task::Bind(next));
                }
                Task::Unbind { binds, assigned } => self.unbind(tree[binds].iter().flat_map(|&bind| tree.vars(bind)), assigned),
                Task::Assign(var) => {
                    let Some(val) = self.ret else { continue };
                    self.lookup(var)?;
                    self.env.insert(var, val);
                    let count = self.homes.get(&var).map_or(0, std::vec::Vec::len);
                    for index in 0..count {
                        let home = self.homes[&var][index];
                        self.push(Inst::Store { operands: [home, val] });
                    }
                }
                Task::Void => {
                    if self.ret.is_some() {
                        self.ret = Some(self.def(|dst| Inst::Const(dst, Value::VOID)));
                    }
                }
                Task::Return => {
                    if let Some(value) = self.ret.take() {
                        self.end(End::Return(value));
                    }
                }
                Task::ReturnAll => {
                    if let Some(value) = self.ret.take() {
                        self.end(End::ReturnAll(value));
                    }
                }
                Task::Join { codes, carried, rest, lowered, ctx, code } => self.join_next(codes, carried, rest, lowered, ctx, code),
                Task::Callee { args, tail, site } => {
                    let Some(callee) = self.ret else { continue };
                    self.site = site;
                    let usage = if tail {
                        Use::TailCall(callee)
                    } else {
                        Use::Call(callee)
                    };
                    self.args(args, None, usage);
                }
                Task::OutsideCallee { args, outer, tail, site } => {
                    let Some(callee) = self.ret else { continue };
                    self.site = site;
                    self.args(args, None, Use::Outside { callee, outer, tail });
                }
                Task::Args { args, order, at, mut vals, then, site } => {
                    if at > 0 {
                        let Some(val) = self.ret else { continue };
                        match &order {
                            Some(order) => vals[order[at - 1]] = val,
                            None => vals.push(val),
                        }
                    }
                    let list = &tree[args];
                    if at == list.len() {
                        self.site = site;
                        self.finish_args(then, vals)?;
                        continue;
                    }
                    let next = order.as_ref().map_or(at, |order| order[at]);
                    self.todo.push(Task::Args { args, order, at: at + 1, vals, then, site });
                    self.todo.push(Task::Expr(list[next], Ctx::Value));
                }
                Task::Closures { funs, dsts, codes, captures } => {
                    debug_assert!(captures.is_none(), "the code of a closure is given before going on");
                    let Some(&fun) = funs.get(codes.len()) else {
                        self.ret = dsts.first().copied();
                        self.push(Inst::Closures { dsts, codes });
                        continue;
                    };
                    let clos = tree[fun];
                    let mut captures = Vec::with_capacity_in(tree[clos.captures].len(), arena);
                    for &src in &tree[clos.captures] {
                        captures.push(match src {
                            UpvalSource::Local(var) => Captured::Val(self.lookup(var)?),
                            UpvalSource::Upvalue(index) => Captured::Upvalue(index),
                            UpvalSource::SelfClosure => Captured::Val(self.this),
                        });
                    }
                    let upvalues = u32::try_from(captures.len()).map_err(|_| CompileError::TooLarge)?;
                    self.todo.push(Task::Closures { funs, dsts, codes, captures: Some(captures) });
                    return Ok(Some((fun, upvalues)));
                }
            }
        }
        Ok(None)
    }

    /// Supplies the lowered function index for the nested closure requested during the last invocation of [`Builder::run`].
    fn give(&mut self, function: u32) {
        let Some(Task::Closures { codes, captures, .. }) = self.todo.last_mut() else {
            unreachable!("a closure's code is lowered when its closures want it")
        };
        codes.push(Code { function, captures: captures.take().expect("captured before its code was lowered") });
    }

    /// Initiates lowering of `expr`. If `ctx` requests a value and control flows through, the resulting
    /// SSA value will be delivered to the subsequent task on the work stack.
    fn start(&mut self, expr: Id<'id>, ctx: Ctx) -> Result<(), CompileError> {
        self.ret = None;
        match (self.tree[expr], ctx) {
            // A switch always jumps by a table, however many arms it has.
            (Node::Switch(index, arms, other), _) => {
                let tree = self.tree;
                let arms = tree[arms].to_vec();
                let mut keys = std::vec::Vec::with_capacity(arms.len());
                for position in 0..arms.len() {
                    let key = i64::try_from(position).ok().and_then(Value::fixnum).expect("an arm's position is a fixnum");
                    keys.push((key, position));
                }
                self.todo.push(Task::Switch { chain: Chain { arms, keys, test: Match::Eqv, default: other }, ctx });
                self.todo.push(Task::Expr(index, Ctx::Value));
            }
            (Node::Cases(value, cases, test, arms, other), _) => {
                let tree = self.tree;
                let mut keys = std::vec::Vec::with_capacity(tree[cases].len());
                for case in &tree[cases] {
                    keys.push((case.key, case.arm as usize));
                }
                self.todo.push(Task::Switch { chain: Chain { arms: tree[arms].to_vec(), keys, test, default: other }, ctx });
                self.todo.push(Task::Expr(value, Ctx::Value));
            }
            (Node::If(test, then, other), _) => {
                self.todo.push(Task::Test { then, other, ctx });
                self.todo.push(Task::Expr(test, Ctx::Value));
            }
            (Node::Seq(first, second), _) => {
                self.todo.push(Task::Seq(second, ctx));
                self.effect(first);
            }
            (Node::Let(binds, body), _) => {
                self.todo.push(Task::Unbind { binds, assigned: self.assigned.len() });
                self.todo.push(Task::Bind(Rest { binds, i: 0, body, ctx }));
            }
            (Node::Join(scope, codes), _) => self.join(codes, scope, ctx),
            (Node::Jump(id, args), _) => self.jump(id, args)?,
            (Node::Guard(var, traced, body, handler), _) => self.guard(var, traced, body, handler, ctx)?,
            (Node::Outside(guards, call), _) => self.outside(guards, call)?,
            (Node::App(callee, args), _) => {
                if ctx == Ctx::Returned {
                    self.todo.push(Task::ReturnAll);
                }
                self.todo.push(Task::Callee { args, tail: ctx == Ctx::Tail, site: self.site });
                self.todo.push(Task::Expr(callee, Ctx::Value));
            }
            // Where the function's values are expected, `values` returns its arguments as those values.
            (Node::Intrinsic(Prim::Values, args), Ctx::Tail | Ctx::Returned) => self.args(args, None, Use::ReturnValues(false)),
            (Node::ApplyIntrinsic(Prim::Values, args), Ctx::Tail | Ctx::Returned) => self.args(args, None, Use::ReturnValues(true)),
            (Node::Intrinsic(prim, args), Ctx::Tail) if prim.calls() => self.args(args, None, Use::TailPrim(prim, false)),
            (Node::ApplyIntrinsic(prim @ (Prim::Request(_) | Prim::Host { .. }), args), Ctx::Tail) => self.args(args, None, Use::TailPrim(prim, true)),
            (Node::Intrinsic(prim, args), Ctx::Returned) if prim.calls() => {
                self.todo.push(Task::ReturnAll);
                self.args(args, None, Use::Prim(prim, false));
            }
            (Node::ApplyIntrinsic(prim @ (Prim::Request(_) | Prim::Host { .. }), args), Ctx::Returned) => {
                self.todo.push(Task::ReturnAll);
                self.args(args, None, Use::Prim(prim, true));
            }
            (_, Ctx::Tail | Ctx::Returned) => {
                self.todo.push(Task::Return);
                self.todo.push(Task::Expr(expr, Ctx::Value));
            }
            // The compiler made these two for a `call-with-values` whose consumer is a lambda. See `Inst::Take`.
            (Node::Intrinsic(prim @ Prim::Request(crate::front::Request::Take), args), Ctx::Value) => {
                let count = match self.tree[args].first().map(|&count| self.tree[count]) {
                    Some(Node::Quote(count)) => count.as_fixnum().and_then(|count| u8::try_from(count).ok()),
                    _ => None,
                };
                let Some(count) = count.filter(|_| self.tree[args].len() >= 2) else {
                    return Err(CompileError::Arity { prim, expected: ragwort_common_core::ExpectedArity::AtLeast(2), got: self.tree[args].len() });
                };
                self.args(args, None, Use::Take(count));
            }
            (Node::Intrinsic(prim @ Prim::Taken, args), Ctx::Value) => {
                let found = match *self.tree[args].iter().map(|&arg| self.tree[arg]).collect::<std::vec::Vec<_>>().as_slice() {
                    [Node::Ref(VarRef::Local(take)), Node::Quote(index)] => {
                        let take = self.lookup(take)?;
                        let index = index.as_fixnum().and_then(|index| usize::try_from(index).ok());
                        index.and_then(|index| self.takes.get(&take).and_then(|taken| taken.get(index).copied()))
                    }
                    _ => None,
                };
                let Some(value) = found else {
                    return Err(CompileError::Arity { prim, expected: ragwort_common_core::ExpectedArity::AtLeast(2), got: self.tree[args].len() });
                };
                self.ret = Some(value);
            }
            // Where one value is expected, `(values x)` is `x`.
            (Node::Intrinsic(Prim::Values, args), Ctx::Value) if self.tree[args].len() == 1 => {
                let only = self.tree[args][0];
                self.todo.push(Task::Expr(only, Ctx::Value));
            }
            (Node::Quote(value), Ctx::Value) => self.ret = Some(self.def(|dst| Inst::Const(dst, value))),
            (Node::Ref(VarRef::Local(var)), Ctx::Value) => self.ret = Some(self.lookup(var)?),
            (Node::Ref(VarRef::Upvalue(index)), Ctx::Value) => self.ret = Some(self.def(|dst| Inst::Upvalue(dst, index))),
            (Node::Ref(VarRef::SelfClosure), Ctx::Value) => self.ret = Some(self.this),
            (Node::Set(var, value), Ctx::Value) => {
                self.todo.push(Task::Void);
                self.todo.push(Task::Assign(var));
                self.todo.push(Task::Expr(value, Ctx::Value));
            }
            (Node::Lambda(fun), Ctx::Value) => self.closures(vec![fun], &[]),
            (Node::Intrinsic(prim, args), Ctx::Value) => self.args(args, None, Use::Prim(prim, false)),
            (Node::ApplyIntrinsic(prim, args), Ctx::Value) => self.args(args, None, Use::Prim(prim, true)),
        }
        Ok(())
    }

    /// Lowers a guard. The current block ends with [`End::Guard`]. The body is lowered for its value, in blocks of the new guard. In
    /// tail position, the body's value is returned. The handler is lowered in `ctx`, after the body.
    fn guard(&mut self, var: Var, traced: bool, body: Id<'id>, handler: Id<'id>, ctx: Ctx) -> Result<(), CompileError> {
        let arena = self.arena;
        let mut sets = HashSet::default();
        self.tree.sets_in(body, &mut sets);
        let mut pinned = std::vec::Vec::new();
        for index in 0..self.assigned.len() {
            let assigned = self.assigned[index];
            if sets.contains(&assigned) && !pinned.iter().any(|&(other, _)| other == assigned) {
                let src = self.lookup(assigned)?;
                let home = self.def(|dst| Inst::Pin { dst, src });
                self.homes.entry(assigned).or_default().push(home);
                pinned.push((assigned, home));
            }
        }
        // Only a call can change the `dynamic-wind` state. The VM restores the state from this value when it catches a raise.
        let winders = if self.tree.makes_calls(body) {
            let args = arena.vec();
            Some(self.def(|dst| Inst::Prim { dst, prim: Prim::Machine(crate::front::MachineOp::Winders), args, spread: false }))
        } else {
            None
        };
        let outer = self.guard;
        let block = self.block(arena.vec());
        let index = u32::try_from(self.guards.len()).expect("fewer than 2^32 guards");
        self.guards.push(Guard { handler: block, traced });
        self.guard = Some(index);
        let first = self.block(arena.vec());
        self.end(End::Guard { body: first, handler: block });
        let vars = self.assigned.clone();
        let before = self.snapshot(vars.len());
        self.cur = first;
        self.entered.push((outer, ctx));
        self.todo.push(Task::Caught { var, winders, handler, block, outer, ctx, vars, before, pinned });
        // The values of a body in tail position are the function's values. The body itself is not in tail position: its frame holds the guard.
        let returned = if ctx == Ctx::Value {
            Ctx::Value
        } else {
            Ctx::Returned
        };
        self.todo.push(Task::Expr(body, returned));
        Ok(())
    }

    /// Lowers a [`Node::Outside`] call exiting `guards` enclosing guards: jumps target joins already
    /// outside; other calls evaluate callee and arguments inside the guards, then branch to a new
    /// block in the outer guard's context to make the call.
    fn outside(&mut self, guards: u32, call: Id<'id>) -> Result<(), CompileError> {
        match self.tree[call] {
            Node::Jump(id, args) => self.jump(id, args),
            Node::App(callee, args) => {
                let index = self.entered.len().checked_sub(guards as usize).expect("an outside call is in the bodies of the guards it leaves");
                let (outer, ctx) = self.entered[index];
                if ctx == Ctx::Returned {
                    self.todo.push(Task::ReturnAll);
                }
                self.todo.push(Task::OutsideCallee { args, outer, tail: ctx == Ctx::Tail, site: self.site });
                self.todo.push(Task::Expr(callee, Ctx::Value));
                Ok(())
            }
            _ => unreachable!("an outside node holds a call"),
        }
    }

    /// Lowers `expr` strictly for its side effects, discarding its value before continuing with the next task.
    fn effect(&mut self, expr: Id<'id>) {
        if let Node::Set(var, value) = self.tree[expr] {
            self.todo.push(Task::Assign(var));
            self.todo.push(Task::Expr(value, Ctx::Value));
        } else {
            self.todo.push(Task::Expr(expr, Ctx::Value));
        }
    }

    /// Lowers the binding at index `rest.i`, continuing past previously lowered bindings, or transitions
    /// to lowering the body once all bindings are processed.
    fn bind_next(&mut self, rest: Rest<'id>) {
        let tree = self.tree;
        let Some(&bind) = tree[rest.binds].get(rest.i) else {
            self.todo.push(Task::Expr(rest.body, rest.ctx));
            return;
        };
        let next = Rest { i: rest.i + 1, ..rest };
        match bind {
            Bind::Val(var, init) => match tree[init] {
                // The initializer is an assignment, as in a statement of a sequence that is evaluated for its side effect. Its value is void.
                // This arm applies only if `var` is never assigned. It records `var` in `voids` instead of binding it to a void constant. `lookup` builds the constant only if `var` is read.
                Node::Set(target, value) if !self.sets.contains(&var) => {
                    self.todo.push(Task::Bound { v: var, void: true, next });
                    self.todo.push(Task::Assign(target));
                    self.todo.push(Task::Expr(value, Ctx::Value));
                }
                _ => {
                    self.todo.push(Task::Bound { v: var, void: false, next });
                    self.todo.push(Task::Expr(init, Ctx::Value));
                }
            },
            Bind::Fix(group) => {
                self.todo.push(Task::Bind(next));
                let vars: std::vec::Vec<Var> = tree[group].iter().map(|&(var, _)| var).collect();
                self.closures(tree[group].iter().map(|&(_, fun)| fun).collect(), &vars);
            }
        }
    }

    fn unbind(&mut self, vars: impl IntoIterator<Item = Var>, assigned: usize) {
        for var in vars {
            self.env.remove(&var);
            self.voids.remove(&var);
        }
        self.assigned.truncate(assigned);
    }

    /// Initiates lowering for arguments in `args`, following permutation `order` if provided, to feed into `then`.
    fn args(&mut self, args: Span<'id, Id<'id>>, order: Option<Vec<'a, usize>>, then: Use) {
        let count = self.tree[args].len();
        let vals = if order.is_some() {
            self.arena.vec_of(self.this, count)
        } else {
            Vec::with_capacity_in(count, self.arena)
        };
        self.todo.push(Task::Args { args, order, at: 0, vals, then, site: self.site });
    }

    fn finish_args(&mut self, then: Use, args: Vec<'a, Val>) -> Result<(), CompileError> {
        self.ret = match then {
            Use::Call(callee) => Some(self.def(|dst| Inst::Call { dst, f: callee, args })),
            Use::TailCall(callee) => {
                self.end(End::TailCall { f: callee, args });
                None
            }
            Use::Prim(prim, spread) => Some(self.def(|dst| Inst::Prim { dst, prim, args, spread })),
            Use::TailPrim(prim, spread) => {
                self.end(End::TailPrim { prim, args, spread });
                None
            }
            Use::ReturnValues(spread) => {
                self.end(End::ReturnValues { args, spread });
                None
            }
            Use::Take(count) => {
                // The first argument is the count, which is known here. The second is the procedure.
                let callee = args[1];
                let passed: Vec<'a, Val> = args[2..].iter().copied().collect_in(self.arena);
                let mut taken = std::vec::Vec::with_capacity(usize::from(count));
                for _ in 0..count {
                    taken.push(self.fresh());
                }
                let dsts: Vec<'a, Val> = taken.iter().copied().collect_in(self.arena);
                self.push(Inst::Take { dsts, f: callee, args: passed });
                // The hidden variable holds the first value. A take of no values gives it void.
                let held = match taken.first() {
                    Some(&first) => first,
                    None => self.def(|dst| Inst::Const(dst, Value::VOID)),
                };
                self.takes.insert(held, taken);
                Some(held)
            }
            Use::Jump(id) => {
                self.jump_with(id, args)?;
                None
            }
            Use::Outside { callee, outer, tail } => {
                let block = self.block_in(self.arena.vec(), outer);
                self.end(End::Jump(block, self.arena.vec()));
                self.cur = block;
                if tail {
                    self.end(End::TailCall { f: callee, args });
                    None
                } else {
                    Some(self.def(|dst| Inst::Call { dst, f: callee, args }))
                }
            }
        };
        Ok(())
    }

    /// Emits a join block where both branches of an `if` converge: `end_a` is the exit block of the `then` branch
    /// (with result `value_a` and environment `env_a`), and the current block is the exit of the `else` branch.
    fn meet(&mut self, value_a: Option<Val>, end_a: Block, env_a: &[Val], vars: &[Var]) {
        let value_b = self.ret;
        let (end_b, env_b) = (self.cur, self.snapshot(vars.len()));
        let (value_a, value_b) = match (value_a, value_b) {
            (None, None) => return,
            (Some(value_a), None) => {
                self.cur = end_a;
                self.restore(vars, env_a);
                self.ret = Some(value_a);
                return;
            }
            (None, Some(_)) => return,
            (Some(value_a), Some(value_b)) => (value_a, value_b),
        };
        let mut params = self.arena.vec();
        let (mut from_a, mut from_b) = (self.arena.vec(), self.arena.vec());
        let result = if value_a == value_b {
            value_a
        } else {
            self.fresh()
        };
        if value_a != value_b {
            params.push(result);
            from_a.push(value_a);
            from_b.push(value_b);
        }
        let mut merged = std::vec::Vec::new();
        for (i, (&va, &vb)) in env_a.iter().zip(&env_b).enumerate() {
            if va != vb {
                let param = self.fresh();
                params.push(param);
                from_a.push(va);
                from_b.push(vb);
                merged.push((vars[i], param));
            }
        }
        let join = self.block(params);
        self.cur = end_a;
        self.end(End::Jump(join, from_a));
        self.cur = end_b;
        self.end(End::Jump(join, from_b));
        self.cur = join;
        for (var, param) in merged {
            self.env.insert(var, param);
        }
        self.ret = Some(result);
    }

    /// Lowers the enclosing `scope` followed by the bodies of all referenced join procedures in `codes`.
    /// When evaluated in value context, all branches jump to a shared exit block passing their result
    /// and mutated local variables.
    fn join(&mut self, codes: Span<'id, JoinCode<'id>>, scope: Id<'id>, ctx: Ctx) {
        let tree = self.tree;
        let group = &tree[codes];
        let carried: std::vec::Vec<Var> = if self.assigned.is_empty() {
            std::vec::Vec::new()
        } else {
            let mut sets = HashSet::default();
            tree.sets_in(scope, &mut sets);
            group.iter().for_each(|code| tree.sets_in(code.body, &mut sets));
            self.assigned.iter().copied().filter(|var| sets.contains(var)).collect()
        };
        let index = self.groups.len();
        self.groups.push(carried.clone());
        for code in group {
            let params = tree[code.params].iter().copied().collect_in(self.arena);
            self.joins.insert(code.id, Join { block: None, params, group: index, guard: self.guard });
        }
        let lowered = vec![false; group.len()];
        self.todo.push(Task::Join { codes, carried, rest: None, lowered, ctx, code: None });
        self.todo.push(Task::Expr(scope, ctx));
    }

    /// Continues processing a join group after compiling the scope or a join body: lowers the next
    /// reachable join routine or transitions to the join group's exit block.
    fn join_next(&mut self, codes: Span<'id, JoinCode<'id>>, carried: std::vec::Vec<Var>, mut rest: Option<Block>, mut lowered: std::vec::Vec<bool>, ctx: Ctx, code: Option<(usize, usize)>) {
        let tree = self.tree;
        let group = &tree[codes];
        if let Some((i, count)) = code {
            self.unbind(tree[group[i].params].iter().copied(), count);
        }
        self.go_on(self.ret, &carried, &mut rest);
        if let Some(i) = (0..group.len()).find(|&i| !lowered[i] && self.joins[&group[i].id].block.is_some()) {
            lowered[i] = true;
            let code = group[i];
            let block = self.joins[&code.id].block.expect("found jumped to");
            self.cur = block;
            let params = self.blocks[block.0 as usize].params.to_vec();
            let (declared, assigned) = params.split_at(tree[code.params].len());
            let count = self.assigned.len();
            self.restore(&carried, assigned);
            for (&var, &param) in tree[code.params].iter().zip(declared) {
                self.bind_to(var, param);
            }
            self.todo.push(Task::Join { codes, carried, rest, lowered, ctx, code: Some((i, count)) });
            self.todo.push(Task::Expr(code.body, ctx));
            return;
        }
        for code in group {
            self.joins.remove(&code.id);
        }
        self.ret = rest.map(|rest| {
            self.cur = rest;
            let params = self.blocks[rest.0 as usize].params.to_vec();
            self.restore(&carried, &params[1..]);
            params[0]
        });
    }

    /// If the current block does not diverge, emits a jump passing `out` and `carried` variables to `rest`
    /// (allocating `rest` if not already created).
    fn go_on(&mut self, out: Option<Val>, carried: &[Var], rest: &mut Option<Block>) {
        let Some(out) = out else { return };
        let to = match *rest {
            Some(to) => to,
            None => {
                let arena = self.arena;
                let params = (0..=carried.len()).map(|_| self.fresh()).collect_in(arena);
                let to = self.block(params);
                *rest = Some(to);
                to
            }
        };
        let args = iter::once(out).chain(carried.iter().map(|var| self.env[var])).collect_in(self.arena);
        self.end(End::Jump(to, args));
    }

    fn jump(&mut self, id: Var, args: Span<'id, Id<'id>>) -> Result<(), CompileError> {
        let tree = self.tree;
        let join = self.joins.get(&id).ok_or(CompileError::Unbound(id))?;
        let order = tree.jump_order(self.arena, &tree[args], &join.params);
        self.args(args, order, Use::Jump(id));
        Ok(())
    }

    /// Emits a jump to the join point identified by `id`, passing `vals` as block parameters along with any carried variables.
    fn jump_with(&mut self, id: Var, mut vals: Vec<'a, Val>) -> Result<(), CompileError> {
        let join = self.joins.get(&id).ok_or(CompileError::Unbound(id))?;
        let (block, params, group, guard) = (join.block, join.params.len(), join.group, join.guard);
        let carried = &self.groups[group];
        vals.extend(carried.iter().map(|var| self.env[var]));
        let to = match block {
            Some(to) => to,
            None => {
                let arena = self.arena;
                let params = (0..params + self.groups[group].len()).map(|_| self.fresh()).collect_in(arena);
                let to = self.block_in(params, guard);
                self.joins.get_mut(&id).expect("looked up").block = Some(to);
                to
            }
        };
        self.end(End::Jump(to, vals));
        Ok(())
    }

    /// Lowers a set of mutually recursive closures (`funs`) bound to `vars`, initializing closure allocations
    /// prior to capturing upvalues.
    fn closures(&mut self, funs: std::vec::Vec<Fun<'id>>, vars: &[Var]) {
        let arena = self.arena;
        let dsts: Vec<'a, Val> = funs.iter().map(|_| self.fresh()).collect_in(arena);
        for (&var, &dst) in vars.iter().zip(&dsts) {
            self.bind_to(var, dst);
        }
        let codes = Vec::with_capacity_in(funs.len(), arena);
        self.todo.push(Task::Closures { funs, dsts, codes, captures: None });
    }
}

impl<'id> L4<'id, '_> {
    /// Returns an evaluation order for the arguments `args` of a jump to a join with parameters `params`, or `None` if the arguments keep their written order.
    /// Where possible, the order evaluates an argument only after the other arguments that read its parameter. The argument can then be computed directly into the parameter's register, without overwriting a value that a later argument still needs.
    pub fn jump_order<'a>(&self, arena: &'a Arena, args: &[Id<'id>], params: &[Var]) -> Option<Vec<'a, usize>> {
        let count = args.len();
        if !(2..=16).contains(&count) || count != params.len() || !args.iter().all(|&arg| self.is_reorderable(arg)) {
            return None;
        }
        let mut done = arena.vec_of(false, count);
        let mut order = Vec::with_capacity_in(count, arena);
        while order.len() < count {
            // Pick the first pending argument whose parameter no other pending argument reads. If there is none, the reads form a cycle, as in a swap. Break the cycle by picking the first pending argument.
            let i = (0..count).find(|&i| !done[i] && !(0..count).any(|j| j != i && !done[j] && self.reads_local(args[j], params[i]))).or_else(|| (0..count).find(|&i| !done[i])).expect("one is left");
            done[i] = true;
            order.push(i);
        }
        Some(order)
    }

    /// Returns whether `expr` can change the `dynamic-wind` state in its own frame: it calls a procedure, or a primitive that can call
    /// one, or a primitive that changes the state of the task itself, as `set-winders!` does. See [`Prim::calls`] and
    /// [`Prim::is_dynamic`].
    pub(crate) fn makes_calls(&self, expr: Id<'id>) -> bool {
        self.frame(expr).any(|id| match self[id] {
            Node::App(..) => true,
            Node::Intrinsic(Prim::Machine(crate::front::MachineOp::Winders), _) => false,
            Node::Intrinsic(prim, _) | Node::ApplyIntrinsic(prim, _) => prim.calls() || prim.is_dynamic(),
            _ => false,
        })
    }

    /// Determines whether `expr` is pure and side-effect free, allowing its evaluation order to be reordered
    /// relative to other pure expressions.
    fn is_reorderable(&self, expr: Id<'id>) -> bool {
        self.frame(expr).all(|id| match self[id] {
            Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) | Node::If(..) | Node::Switch(..) | Node::Cases(..) | Node::Seq(..) => true,
            Node::Let(binds, _) => self[binds].iter().all(|bind| matches!(bind, Bind::Val(..))),
            Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, _), _) => true,
            Node::Intrinsic(prim @ (Prim::Intrinsic(_) | Prim::Machine(_) | Prim::Values | Prim::Taken | Prim::Host { .. }), _) => prim.is_reorderable(),
            _ => false,
        })
    }

    /// Returns whether `fun` captures local variable `target`.
    fn captures_local(&self, fun: Fun<'id>, target: Var) -> bool {
        self[self[fun].captures].contains(&UpvalSource::Local(target))
    }

    /// Determines whether `expr` references local variable `target` via read, mutation (`set!`), or closure capture.
    pub fn reads_local(&self, expr: Id<'id>, target: Var) -> bool {
        self.frame(expr).any(|id| match self[id] {
            Node::Ref(VarRef::Local(var)) | Node::Set(var, _) => var == target,
            Node::Lambda(fun) => self.captures_local(fun, target),
            Node::Let(binds, _) => self[binds].iter().any(|&bind| matches!(bind, Bind::Fix(group) if self[group].iter().any(|&(_, fun)| self.captures_local(fun, target)))),
            _ => false,
        })
    }
}
