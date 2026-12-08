//! Pass 7 (`L4 -> L5`): transforms each function into a control-flow graph of basic blocks in SSA form.
//!
//! Every SSA value ([`Val`]) is defined exactly once: at function entry, as a basic block parameter,
//! or as the destination of an instruction. Control-flow merges are represented using block parameters
//! passed by jump terminators (following Cranelift-style block arguments rather than traditional φ-nodes).
//! An unboxed `set!` assigns a fresh SSA value to its variable. Contified joins are lowered into basic
//! blocks that accept any variables mutated within their group as additional block parameters. Only jumps
//! can pass arguments to basic blocks; conditional branches target blocks without parameters.
//!
//! A block terminator that performs an operation capable of capturing the current continuation or modifying
//! continuation marks (such as a function call, VM request, or reply intrinsic) remains a tail call when in tail
//! position. In contrast, intrinsics and memory reads cannot capture continuations; in tail position, they
//! are lowered into an instruction followed by an explicit [`End::Return`].
//!
//! Chains of constant or type-kind tests on a single variable (at least [`MIN_ARMS`] keys; see
//! [`Builder::chain`]) and explicit switch nodes lower into [`End::Switch`] jump tables.
//!
//! Guards lower into dedicated blocks: the predecessor terminates with [`End::Guard`] targeting the
//! body entry and the handler block. Body blocks record their enclosing guard in [`BlockData::guard`].
//! The handler starts with [`Inst::Caught`] and is reachable only from the guard entry, so the
//! register allocator preserves pre-guard values across the entire body. Outer variables mutated
//! inside the body are pinned to a shared home via [`Inst::Pin`] before the guard, updated via
//! [`Inst::Store`] on each assignment, and read from that home in the handler.

use std::fmt;
use std::iter;

use ragwort_alloc::{Arena, CollectIn, Vec};
use ragwort_types::gc::{Mutation, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::string::Strings;
use ragwort_types::symbol::{Keyword, Symbol};

use crate::hash::{HashMap, HashSet};

use crate::ir::l4::{Bind, Fun, Id, JoinCode, L4, Node, Span};
use crate::ir::{UpvalSource, VarRef};
use crate::{CompileError, Prim, SlotOp, Var};
use ragwort_vm_core::CoreIntrinsic;
use ragwort_vm_core::kind::{Kind, Kinds};

#[cfg(test)]
#[path = "tests/l5.rs"]
mod tests;

/// An SSA value identifier within a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Val(pub(crate) u32);

/// A basic block identifier, representing an index into [`Function::blocks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Block(pub(crate) u32);

/// A compiled program consisting of a sequence of lowered functions.
///
/// The final function in the list represents the top-level program entry point. Earlier functions
/// define the bodies of closures created by subsequent functions, which reference them by their index.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Program<'a, 'gc> {
    pub(crate) functions: Vec<'a, Function<'a, 'gc>>,
}

impl<'a, 'gc> Program<'a, 'gc> {
    pub(crate) fn root(&self) -> &Function<'a, 'gc> {
        self.functions.last().expect("a program has the code's own function")
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Function<'a, 'gc> {
    /// The source lambda ID from which this function was derived, or `None` for top-level code.
    pub(crate) id: Option<u32>,
    /// The SSA value representing the currently executing closure object (`self`).
    pub(crate) this: Val,
    /// The formal parameter values. The caller may omit up to the last `optional` parameters.
    pub(crate) params: Vec<'a, Val>,
    pub(crate) optional: u32,
    /// The rest parameter holding any surplus arguments as a Scheme list, or `None` if absent.
    pub(crate) rest: Option<Val>,
    /// The functions of the later clauses of the procedure, as indices into [`Program::functions`]. This function is the first
    /// clause. The procedure's bytecode holds the code of every clause, in order.
    pub(crate) more: Vec<'a, u32>,
    /// Whether the procedure has no clauses and refuses every call. Its body is never run.
    pub(crate) takes_none: bool,
    /// The number of upvalues captured by closures of this function.
    pub(crate) upvalues: u32,
    /// The basic blocks forming the function's control flow graph.
    ///
    /// The first block (`blocks[0]`) is the entry block; it takes no parameters and has no incoming predecessors.
    pub(crate) blocks: Vec<'a, BlockData<'a, 'gc>>,
    /// The total number of SSA values allocated in this function. All valid `Val` IDs are strictly less than this.
    pub(crate) values: u32,
    /// The guards of the function. [`BlockData::guard`] numbers them.
    pub(crate) guards: Vec<'a, Guard>,
}

/// A guard of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Guard {
    /// The block that catches a raise in the guard's body. It starts with [`Inst::Caught`].
    pub(crate) handler: Block,
    /// Whether a value that the guard catches gets a traceback when it is raised.
    pub(crate) traced: bool,
}

impl Function<'_, '_> {
    /// Returns the handler that catches a raise in block `block`, if the block is in the body of a guard.
    pub(crate) fn handler_of(&self, block: usize) -> Option<Block> {
        let guard = self.blocks[block].guard?;
        Some(self.guards[guard as usize].handler)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct BlockData<'a, 'gc> {
    pub(crate) params: Vec<'a, Val>,
    pub(crate) insts: Vec<'a, Inst<'a, 'gc>>,
    /// The source site of each instruction, parallel to `insts`: a site number of the compilation's `Sites`, or 0.
    pub(crate) sites: std::vec::Vec<u32>,
    pub(crate) end: End<'a, 'gc>,
    /// The source site of `end`.
    pub(crate) end_site: u32,
    /// The innermost guard whose body the block is in, as an index of [`Function::guards`].
    pub(crate) guard: Option<u32>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Inst<'a, 'gc> {
    Const(Val, Value<'gc>),
    Upvalue(Val, u32),
    /// Applies primitive `prim` to `args`. If `spread` is true, the final argument is a list whose
    /// elements are unpacked. Storing into a module variable yields a void value.
    Prim { dst: Val, prim: Prim, args: Vec<'a, Val>, spread: bool },
    Call { dst: Val, f: Val, args: Vec<'a, Val> },
    /// Calls `f` with `args` and takes the values that it returns, which must be as many as `dsts`. Each value defines one of
    /// `dsts`, in order. It is the producer's call of a `call-with-values` whose consumer is a lambda: the lambda's body follows
    /// in place, with its parameters bound to `dsts`.
    Take { dsts: Vec<'a, Val>, f: Val, args: Vec<'a, Val> },
    /// Instantiates closures for each entry in `codes` and binds them to `dsts`. All closure objects
    /// are allocated before environment captures are resolved, enabling mutual recursion.
    Closures { dsts: Vec<'a, Val>, codes: Vec<'a, Code<'a>> },
    /// Receives the value that a guard caught. It is the first instruction of the guard's handler. `winders` holds the
    /// `dynamic-wind` state at the start of the guard. It is `None` if the body makes no call, as then the state cannot change.
    Caught { dst: Val, winders: Option<Val> },
    /// Copies `src` to `dst`, the home of a variable in a guard's body.
    Pin { dst: Val, src: Val },
    /// Writes the value `operands[1]` to the home `operands[0]`. It defines no value.
    Store { operands: [Val; 2] },
}

/// The specification for instantiating a closure: the index of its underlying [`Function`] in the
/// [`Program`], followed by its captured values in upvalue index order.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Code<'a> {
    pub(crate) function: u32,
    pub(crate) captures: Vec<'a, Captured>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Captured {
    Val(Val),
    Upvalue(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum End<'a, 'gc> {
    Jump(Block, Vec<'a, Val>),
    /// Branches conditionally: jumps to `other` if `test` evaluates to a false value (`#f`, `#nil` or `#none`), otherwise jumps to `then`.
    Branch { test: Val, then: Block, other: Block },
    /// Jumps to `targets[i]` if `keys` picks position `i` for `index`, and to `default` if they pick no position. No target takes
    /// parameters.
    Switch { index: Val, keys: Keys<'a, 'gc>, targets: Vec<'a, Block>, default: Block },
    /// Returns one value.
    Return(Val),
    /// Returns every value of the call that produced the value: the call is the block's last instruction. See [`Ctx::Returned`].
    ReturnAll(Val),
    TailCall { f: Val, args: Vec<'a, Val> },
    /// A VM request or reply intrinsic occurring in tail position.
    TailPrim { prim: Prim, args: Vec<'a, Val>, spread: bool },
    /// Starts a guard: goes on to `body`, the first block of its body. `handler` is the guard's handler. It is a successor of
    /// this block only.
    Guard { body: Block, handler: Block },
}

/// Dispatch strategy for [`End::Switch`].
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Keys<'a, 'gc> {
    /// Dense fixnum range: `low + i` selects `targets[i]`.
    From(i16),
    /// Linear scan over `keys` (fixnums, chars, symbols, keywords, strings); `equal` enables
    /// value-based string comparison (`equal?`/`member`).
    Of { keys: Vec<'a, Value<'gc>>, equal: bool },
    /// Hash-table dispatch over `keys` (same semantics as [`Keys::Of`]; string keys must be
    /// interned when `!equal`).
    Table { keys: Vec<'a, Value<'gc>>, equal: bool },
}

impl Inst<'_, '_> {
    pub(crate) fn defs(&self) -> &[Val] {
        match self {
            Inst::Const(dst, _) | Inst::Upvalue(dst, _) | Inst::Prim { dst, .. } | Inst::Call { dst, .. } | Inst::Caught { dst, .. } | Inst::Pin { dst, .. } => std::slice::from_ref(dst),
            Inst::Closures { dsts, .. } | Inst::Take { dsts, .. } => dsts,
            Inst::Store { .. } => &[],
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub(crate) fn uses(&self) -> std::vec::Vec<Val> {
        let mut uses = std::vec::Vec::new();
        self.each_use(|value| uses.push(value));
        uses
    }

    pub(crate) fn each_use(&self, mut visit: impl FnMut(Val)) {
        match self {
            Inst::Const(..) | Inst::Upvalue(..) => {}
            Inst::Caught { winders, .. } => winders.iter().for_each(|&value| visit(value)),
            Inst::Pin { src, .. } => visit(*src),
            Inst::Store { operands } => operands.iter().for_each(|&value| visit(value)),
            Inst::Prim { args, .. } => args.iter().for_each(|&value| visit(value)),
            Inst::Call { f: callee, args, .. } | Inst::Take { f: callee, args, .. } => iter::once(callee).chain(args).for_each(|&value| visit(value)),
            Inst::Closures { codes, .. } => {
                for captured in codes.iter().flat_map(|code| &code.captures) {
                    if let Captured::Val(value) = captured {
                        visit(*value);
                    }
                }
            }
        }
    }

    /// Invokes `visit` with a mutable reference to each SSA value read (used) by this instruction.
    pub(crate) fn each_use_mut(&mut self, mut visit: impl FnMut(&mut Val)) {
        match self {
            Inst::Const(..) | Inst::Upvalue(..) => {}
            Inst::Caught { winders, .. } => winders.iter_mut().for_each(visit),
            Inst::Pin { src, .. } => visit(src),
            Inst::Store { operands } => operands.iter_mut().for_each(visit),
            Inst::Prim { args, .. } => args.iter_mut().for_each(visit),
            Inst::Call { f: callee, args, .. } | Inst::Take { f: callee, args, .. } => iter::once(callee).chain(args).for_each(visit),
            Inst::Closures { codes, .. } => {
                for captured in codes.iter_mut().flat_map(|code| &mut code.captures) {
                    if let Captured::Val(value) = captured {
                        visit(value);
                    }
                }
            }
        }
    }
}

impl End<'_, '_> {
    pub(crate) fn successors(&self) -> impl Iterator<Item = Block> + '_ {
        let (to, table) = match self {
            End::Jump(to, _) => ([Some(*to), None], &[][..]),
            End::Branch { then, other, .. } => ([Some(*then), Some(*other)], &[][..]),
            End::Guard { body, handler } => ([Some(*body), Some(*handler)], &[][..]),
            End::Switch { targets, default, .. } => ([None, Some(*default)], targets.as_slice()),
            End::Return(_) | End::ReturnAll(_) | End::TailCall { .. } | End::TailPrim { .. } => ([None, None], &[][..]),
        };
        table.iter().copied().chain(to.into_iter().flatten())
    }

    #[cfg(any(debug_assertions, test))]
    pub(crate) fn uses(&self) -> std::vec::Vec<Val> {
        let mut uses = std::vec::Vec::new();
        self.each_use(|value| uses.push(value));
        uses
    }

    pub(crate) fn each_use(&self, mut visit: impl FnMut(Val)) {
        match self {
            End::Jump(_, args) | End::TailPrim { args, .. } => args.iter().for_each(|&value| visit(value)),
            End::Branch { test, .. } | End::Switch { index: test, .. } | End::Return(test) | End::ReturnAll(test) => visit(*test),
            End::TailCall { f: callee, args } => iter::once(callee).chain(args).for_each(|&value| visit(value)),
            End::Guard { .. } => {}
        }
    }

    /// Invokes `visit` with a mutable reference to each SSA value read (used) by this terminator.
    pub(crate) fn each_use_mut(&mut self, mut visit: impl FnMut(&mut Val)) {
        match self {
            End::Jump(_, args) | End::TailPrim { args, .. } => args.iter_mut().for_each(visit),
            End::Branch { test, .. } | End::Switch { index: test, .. } | End::Return(test) | End::ReturnAll(test) => visit(test),
            End::TailCall { f: callee, args } => iter::once(callee).chain(args).for_each(visit),
            End::Guard { .. } => {}
        }
    }
}

/// Lowers the L4 AST from `root` in `tree` into an [`L5`](self) SSA program.
///
/// Each function is lowered independently by its own [`Builder`]. Closures are lowered in a stack-oriented,
/// bottom-up order, with nested closure functions emitted ahead of the functions enclosing them.
pub(crate) fn lower<'a, 'id, 'gc>(arena: &'a Arena, mc: &Mutation<'gc>, tree: &L4<'id, 'gc>, root: Id<'id>) -> Result<Program<'a, 'gc>, CompileError> {
    let top = Formals { params: &[], optional: 0, rest: None };
    let mut stack = vec![(Builder::new(arena, mc, tree, None, top, 0, root), None)];
    let mut functions = std::vec::Vec::new();
    loop {
        let (builder, _) = stack.last_mut().expect("lowering until the code is done");
        if let Some((fun, upvalues)) = builder.run()? {
            let count = tree[tree[fun].clauses].len();
            if count == 0 {
                let index = u32::try_from(functions.len()).map_err(|_| CompileError::TooManyConstants)?;
                functions.push(refusing(arena, tree[fun].id));
                builder.give(index);
                continue;
            }
            // The later clauses are lowered first, so the first clause can list them.
            let clauses = Clauses { fun, upvalues, clause: count - 1, more: std::vec::Vec::with_capacity(count - 1) };
            stack.push((clause_builder(arena, mc, tree, &clauses), Some(clauses)));
            continue;
        }
        let (builder, clauses) = stack.pop().expect("lowered");
        let mut function = builder.finish();
        let index = u32::try_from(functions.len()).map_err(|_| CompileError::TooManyConstants)?;
        if let Some(mut clauses) = clauses {
            if clauses.clause > 0 {
                functions.push(function);
                clauses.more.push(index);
                clauses.clause -= 1;
                stack.push((clause_builder(arena, mc, tree, &clauses), Some(clauses)));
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

/// State for lowering a multi-clause procedure in [`lower`] (clauses lowered last-to-first so the
/// first clause can list later clause indices in `more`).
struct Clauses<'id> {
    fun: Fun<'id>,
    upvalues: u32,
    clause: usize,
    more: std::vec::Vec<u32>,
}

/// Constructs a [`Builder`] for the next clause in `clauses`.
fn clause_builder<'a, 't, 'id, 'gc>(arena: &'a Arena, mc: &'t Mutation<'gc>, tree: &'t L4<'id, 'gc>, clauses: &Clauses<'id>) -> Builder<'a, 't, 'id, 'gc> {
    let clause = tree[tree[clauses.fun].clauses][clauses.clause];
    let formals = Formals { params: &tree[clause.params], optional: clause.optional, rest: clause.rest };
    Builder::new(arena, mc, tree, Some(tree[clauses.fun].id), formals, clauses.upvalues, clause.body)
}

/// Builds a stub [`Function`] for a zero-clause `case-lambda` (rejects all calls; body is unreachable).
fn refusing<'a, 'gc>(arena: &'a Arena, id: u32) -> Function<'a, 'gc> {
    let (this, void) = (Val(0), Val(1));
    let mut insts = arena.vec();
    insts.push(Inst::Const(void, Value::VOID));
    let block = BlockData { params: arena.vec(), insts, sites: vec![0], end: End::Return(void), end_site: 0, guard: None };
    let mut blocks = arena.vec();
    blocks.push(block);
    Function { id: Some(id), this, params: arena.vec(), optional: 0, rest: None, more: arena.vec(), takes_none: true, upvalues: 0, blocks, values: 2, guards: arena.vec() }
}

/// Validates that `program` is well-formed, panicking on verification failure in debug builds.
#[cfg(debug_assertions)]
pub(crate) fn check(program: &Program<'_, '_>) {
    if let Err(error) = verify(program) {
        panic!("malformed L5: {error}\n{program}");
    }
}

#[derive(Clone, Copy)]
struct Formals<'a> {
    params: &'a [Var],
    optional: u32,
    rest: Option<Var>,
}

/// Collects all local variables mutated (via `set!`) within the frame rooted at `root` into `sets`.
fn sets_in<'id>(tree: &L4<'id, '_>, root: Id<'id>, sets: &mut HashSet<Var>) {
    sets.extend(tree.frame(root).filter_map(|id| if let Node::Set(var, _) = tree[id] {
        Some(var)
    } else {
        None
    }));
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
enum Ctx {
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

/// Minimum distinct keys required for [`Builder::chain`] to emit a switch instead of branches.
const MIN_ARMS: usize = 3;

/// Minimum kind-test arms required for [`Builder::kind_chain`] to emit a switch.
/// Benchmarks: a switch costs ~68 insns; a chain costs 43 / 98 / 168 by the arm that matches. With 2 arms the
/// chain wins whenever the first arm matches more than half the time, so switches start at 3.
const MIN_KIND_ARMS: usize = 3;

/// Maximum constant list length in a single `memv`/`memq`/`member` test before stopping chain collection.
const MAX_LISTED: usize = 256;

/// Maximum keys for linear-scan [`Keys::Of`] before switching to hash-table [`Keys::Table`].
const MAX_SCANNED: usize = 8;

/// Maximum keys supported by [`Keys::Of`] when [`Keys::Table`] cannot be used.
const MAX_KEYS: usize = 255;

/// Switch candidate extracted by [`Builder::chain`] or [`Builder::kind_chain`].
struct Chain<'id, 'gc> {
    arms: std::vec::Vec<Id<'id>>,
    /// `(constant_key, first_matching_arm_index)` pairs.
    keys: std::vec::Vec<(Value<'gc>, usize)>,
    /// String comparison mode (`Some(true)` for `equal?`/`member`, `Some(false)` for `eq?`/`eqv?`, `None` if no string keys).
    equal: Option<bool>,
    default: Id<'id>,
    /// `true` for a type-kind switch ([`Builder::kind_chain`]), where `keys` are fixnum kind indices.
    kinds: bool,
}

/// Returns the first fixnum and the size of a table for `keys`, if they are fixnums that fill at least half of it. The first fixnum
/// must fit an `i16`.
fn dense(keys: &[(Value<'_>, usize)]) -> Option<(i16, usize)> {
    let mut low = i64::MAX;
    let mut high = i64::MIN;
    for &(key, _) in keys {
        let key = key.as_fixnum()?;
        low = low.min(key);
        high = high.max(key);
    }
    let size = usize::try_from(high.checked_sub(low)?.checked_add(1)?).ok()?;
    if size > 2 * keys.len() {
        return None;
    }
    Some((i16::try_from(low).ok()?, size))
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
        sets_in(tree, body, &mut sets);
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
        Function { id, this, params, optional, rest, more: self.arena.vec(), takes_none: false, upvalues, blocks: blocks.collect_in(self.arena), values: self.next, guards }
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
                    if chain.kinds {
                        let mut args = arena.vec();
                        args.push(index);
                        index = self.def(|dst| Inst::Prim { dst, prim: Prim::Core(CoreIntrinsic::KindIndex), args, spread: false });
                    }
                    let mut arms = std::vec::Vec::with_capacity(chain.arms.len());
                    for &arm in &chain.arms {
                        arms.push((arm, self.block(arena.vec())));
                    }
                    let default = (chain.default, self.block(arena.vec()));
                    // The table of a chain of tests of the kind starts at kind 0 and ends at the last kind that a test holds for.
                    let filled = if chain.kinds {
                        let mut size = 0;
                        for &(key, _) in &chain.keys {
                            size = size.max(key.as_fixnum().and_then(|key| usize::try_from(key).ok()).map_or(0, |key| key + 1));
                        }
                        Some((0, size))
                    } else {
                        dense(&chain.keys)
                    };
                    let (keys, targets) = match filled {
                        Some((low, size)) => {
                            let mut targets = arena.vec_of(default.1, size);
                            for &(key, arm) in &chain.keys {
                                let slot = key.as_fixnum().and_then(|key| usize::try_from(key - i64::from(low)).ok()).expect("a key of a dense table is in it");
                                targets[slot] = arms[arm].1;
                            }
                            (Keys::From(low), targets)
                        }
                        None => {
                            let mut keys = arena.vec();
                            let mut targets = arena.vec();
                            for &(key, arm) in &chain.keys {
                                keys.push(key);
                                targets.push(arms[arm].1);
                            }
                            let equal = chain.equal.unwrap_or(false);
                            let keys = if keys.len() > MAX_SCANNED && self.tabled(&keys, equal) {
                                Keys::Table { keys, equal }
                            } else {
                                Keys::Of { keys, equal }
                            };
                            (keys, targets)
                        }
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
                    let upvalues = u32::try_from(captures.len()).map_err(|_| CompileError::TooManyConstants)?;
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

    /// Extracts a switchable `if`-else chain testing a single variable against constant keys
    /// (`eq?`/`eqv?`/`equal?` or `memq`/`memv`/`member` over fixnums, chars, symbols, keywords, or
    /// strings). Requires at least [`MIN_ARMS`] distinct keys, consistent string comparison mode,
    /// and a valid dispatch encoding (dense fixnum table, <= [`MAX_KEYS`], or [`Builder::tabled`]).
    fn chain(&self, expr: Id<'id>) -> Option<(Id<'id>, Chain<'id, 'gc>)> {
        let tree = self.tree;
        let mut value = None;
        let mut chain = Chain { arms: std::vec::Vec::new(), keys: std::vec::Vec::new(), equal: None, default: expr, kinds: false };
        let mut constants = std::vec::Vec::new();
        while let Node::If(test, then, other) = tree[chain.default] {
            constants.clear();
            let Some((reference, equal)) = self.tested(test, &mut constants) else { break };
            let other_value = value.is_some_and(|value| !matches!((tree[value], tree[reference]), (Node::Ref(first), Node::Ref(second)) if first == second));
            if other_value {
                break;
            }
            let strings = Strings::new(self.mc);
            if constants.iter().any(|&constant| strings.string(constant).is_some()) {
                if chain.equal.is_some_and(|before| before != equal) {
                    break;
                }
                chain.equal = Some(equal);
            }
            let arm = chain.arms.len();
            let before = chain.keys.len();
            for &key in &constants {
                if !chain.keys.iter().any(|&(seen, _)| seen == key) {
                    chain.keys.push((key, arm));
                }
            }
            if chain.keys.len() == before {
                break;
            }
            value = Some(reference);
            chain.arms.push(then);
            chain.default = other;
        }
        if chain.keys.len() < MIN_ARMS {
            return None;
        }
        if dense(&chain.keys).is_none() && chain.keys.len() > MAX_KEYS {
            let mut keys = std::vec::Vec::with_capacity(chain.keys.len());
            for &(key, _) in &chain.keys {
                keys.push(key);
            }
            if !self.tabled(&keys, chain.equal.unwrap_or(false)) {
                return None;
            }
        }
        Some((value?, chain))
    }

    /// Extracts a switchable `if`-else chain of type-kind tests on a single variable (at least
    /// [`MIN_KIND_ARMS`] arms; see [`Kinds::tested_by`]). Stops at non-kind tests, another variable,
    /// or redundant tests that cover no remaining kinds.
    fn kind_chain(&self, expr: Id<'id>) -> Option<(Id<'id>, Chain<'id, 'gc>)> {
        let tree = self.tree;
        let mut value = None;
        let mut chain = Chain { arms: std::vec::Vec::new(), keys: std::vec::Vec::new(), equal: None, default: expr, kinds: true };
        let mut taken = Kinds::NONE;
        while let Node::If(test, then, other) = tree[chain.default] {
            let Some((reference, kinds)) = self.kind_test(test) else { break };
            let other_value = value.is_some_and(|value| !matches!((tree[value], tree[reference]), (Node::Ref(first), Node::Ref(second)) if first == second));
            let fresh = kinds.without(taken);
            if other_value || fresh.is_empty() {
                break;
            }
            let arm = chain.arms.len();
            for &kind in Kind::ALL {
                if fresh.has(kind) {
                    chain.keys.push((Value::fixnum(i64::from(kind.number())).expect("the number of a kind is a fixnum"), arm));
                }
            }
            taken = taken.or(kinds);
            value = Some(reference);
            chain.arms.push(then);
            chain.default = other;
        }
        if chain.arms.len() < MIN_KIND_ARMS {
            return None;
        }
        Some((value?, chain))
    }

    /// Extracts `(tested_var, matching_kinds)` from a kind predicate ([`Kinds::tested_by`]),
    /// `kind-in?`, `not` of either, or an `or` (`(if a #t b)`) of such tests on one variable.
    fn kind_test(&self, test: Id<'id>) -> Option<(Id<'id>, Kinds)> {
        let tree = self.tree;
        let mut found: Option<(Id<'id>, Kinds)> = None;
        let mut at = test;
        loop {
            let (single, rest) = match tree[at] {
                Node::If(first, then, other) if matches!(tree[then], Node::Quote(Value::TRUE)) => (first, Some(other)),
                _ => (at, None),
            };
            let (reference, kinds) = self.one_kind_test(single)?;
            found = match found {
                None => Some((reference, kinds)),
                Some((seen, all)) => {
                    if !matches!((tree[seen], tree[reference]), (Node::Ref(first), Node::Ref(second)) if first == second) {
                        return None;
                    }
                    Some((seen, all.or(kinds)))
                }
            };
            match rest {
                Some(next) => at = next,
                None => return found,
            }
        }
    }

    /// Returns the reference and the kinds of one test of [`Builder::kind_test`] that is no `or`.
    fn one_kind_test(&self, test: Id<'id>) -> Option<(Id<'id>, Kinds)> {
        let tree = self.tree;
        let Node::Intrinsic(Prim::Core(intrinsic), args) = tree[test] else { return None };
        match (intrinsic, &tree[args]) {
            (CoreIntrinsic::Not, &[inner]) => {
                let Node::Intrinsic(Prim::Core(negated), _) = tree[inner] else { return None };
                if negated == CoreIntrinsic::Not {
                    return None;
                }
                let (reference, kinds) = self.one_kind_test(inner)?;
                Some((reference, kinds.not()))
            }
            (CoreIntrinsic::IsKindIn, &[value, set]) => {
                let (Node::Ref(_), Node::Quote(set)) = (tree[value], tree[set]) else { return None };
                Some((value, Kinds::from_bits(set.as_fixnum()?)?))
            }
            (predicate, &[value]) => {
                let Node::Ref(_) = tree[value] else { return None };
                Some((value, Kinds::tested_by(predicate)?))
            }
            _ => None,
        }
    }

    /// Returns `true` if `keys` can use hash-table dispatch ([`Keys::Table`]): requires all string
    /// keys to be interned when `!equal` (since tables hash strings by value).
    fn tabled(&self, keys: &[Value<'gc>], equal: bool) -> bool {
        if equal {
            return true;
        }
        let strings = Strings::new(self.mc);
        keys.iter().all(|&key| strings.string(key).is_none_or(|string| strings.is_interned(string)))
    }

    /// Returns the reference of `test` if it is a test of [`Builder::chain`], and whether it compares strings by their characters.
    /// Pushes the constants it holds for onto `constants`.
    fn tested(&self, test: Id<'id>, constants: &mut std::vec::Vec<Value<'gc>>) -> Option<(Id<'id>, bool)> {
        let tree = self.tree;
        let Node::Intrinsic(Prim::Core(intrinsic), args) = tree[test] else { return None };
        let &[first, second] = &tree[args] else { return None };
        let equal = matches!(intrinsic, CoreIntrinsic::Equal | CoreIntrinsic::Member);
        match (intrinsic, tree[first], tree[second]) {
            (CoreIntrinsic::Eq | CoreIntrinsic::Eqv | CoreIntrinsic::Equal, Node::Ref(_), Node::Quote(constant)) => {
                constants.push(self.key(constant)?);
                Some((first, equal))
            }
            (CoreIntrinsic::Eq | CoreIntrinsic::Eqv | CoreIntrinsic::Equal, Node::Quote(constant), Node::Ref(_)) => {
                constants.push(self.key(constant)?);
                Some((second, equal))
            }
            (CoreIntrinsic::Memq | CoreIntrinsic::Memv | CoreIntrinsic::Member, Node::Ref(_), Node::Quote(list)) => {
                let pairs = Pairs::new(self.mc);
                let length = usize::try_from(pairs.list_len(list)?).ok()?;
                if length > MAX_LISTED {
                    return None;
                }
                for element in pairs.elements(list) {
                    constants.push(self.key(element)?);
                }
                Some((first, equal))
            }
            _ => None,
        }
    }

    /// Returns `constant` if it can be a key of a chain: a fixnum, a character, a symbol, a keyword or a string.
    fn key(&self, constant: Value<'gc>) -> Option<Value<'gc>> {
        let mc = self.mc;
        let keyed = constant.as_fixnum().is_some() || constant.as_char().is_some() || Symbol::of(constant).is_some() || Keyword::of(constant).is_some() || Strings::new(mc).string(constant).is_some();
        if keyed {
            Some(constant)
        } else {
            None
        }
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
                self.todo.push(Task::Switch { chain: Chain { arms, keys, equal: None, default: other, kinds: false }, ctx });
                self.todo.push(Task::Expr(index, Ctx::Value));
            }
            (Node::If(test, then, other), _) => match self.kind_chain(expr).or_else(|| self.chain(expr)) {
                Some((value, chain)) => {
                    self.todo.push(Task::Switch { chain, ctx });
                    self.todo.push(Task::Expr(value, Ctx::Value));
                }
                None => {
                    self.todo.push(Task::Test { then, other, ctx });
                    self.todo.push(Task::Expr(test, Ctx::Value));
                }
            },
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
            (Node::Intrinsic(prim @ Prim::Core(CoreIntrinsic::Values), args), Ctx::Tail | Ctx::Returned) => self.args(args, None, Use::TailPrim(prim, false)),
            (Node::ApplyIntrinsic(prim @ Prim::Core(CoreIntrinsic::Values), args), Ctx::Tail | Ctx::Returned) => self.args(args, None, Use::TailPrim(prim, true)),
            (Node::Intrinsic(prim, args), Ctx::Tail) if prim.calls() => self.args(args, None, Use::TailPrim(prim, false)),
            (Node::ApplyIntrinsic(prim @ Prim::Request(_), args), Ctx::Tail) => self.args(args, None, Use::TailPrim(prim, true)),
            (Node::Intrinsic(prim, args), Ctx::Returned) if prim.calls() => {
                self.todo.push(Task::ReturnAll);
                self.args(args, None, Use::Prim(prim, false));
            }
            (Node::ApplyIntrinsic(prim @ Prim::Request(_), args), Ctx::Returned) => {
                self.todo.push(Task::ReturnAll);
                self.args(args, None, Use::Prim(prim, true));
            }
            (_, Ctx::Tail | Ctx::Returned) => {
                self.todo.push(Task::Return);
                self.todo.push(Task::Expr(expr, Ctx::Value));
            }
            // The compiler made these two for a `call-with-values` whose consumer is a lambda. See `Inst::Take`.
            (Node::Intrinsic(prim @ Prim::Request(ragwort_vm_core::Request::Take), args), Ctx::Value) => {
                let count = match self.tree[args].first().map(|&count| self.tree[count]) {
                    Some(Node::Quote(count)) => count.as_fixnum().and_then(|count| u8::try_from(count).ok()),
                    _ => None,
                };
                let Some(count) = count.filter(|_| self.tree[args].len() >= 2) else {
                    return Err(CompileError::Arity { prim, expected: ragwort_vm_core::ExpectedArity::AtLeast(2), got: self.tree[args].len() });
                };
                self.args(args, None, Use::Take(count));
            }
            (Node::Intrinsic(prim @ Prim::Core(CoreIntrinsic::Taken), args), Ctx::Value) => {
                let found = match *self.tree[args].iter().map(|&arg| self.tree[arg]).collect::<std::vec::Vec<_>>().as_slice() {
                    [Node::Ref(VarRef::Local(take)), Node::Quote(index)] => {
                        let take = self.lookup(take)?;
                        let index = index.as_fixnum().and_then(|index| usize::try_from(index).ok());
                        index.and_then(|index| self.takes.get(&take).and_then(|taken| taken.get(index).copied()))
                    }
                    _ => None,
                };
                let Some(value) = found else {
                    return Err(CompileError::Arity { prim, expected: ragwort_vm_core::ExpectedArity::AtLeast(2), got: self.tree[args].len() });
                };
                self.ret = Some(value);
            }
            // Where one value is expected, `(values x)` is `x`.
            (Node::Intrinsic(Prim::Core(CoreIntrinsic::Values), args), Ctx::Value) if self.tree[args].len() == 1 => {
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
        sets_in(self.tree, body, &mut sets);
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
        let winders = if makes_calls(self.tree, body) {
            let args = arena.vec();
            Some(self.def(|dst| Inst::Prim { dst, prim: Prim::Core(CoreIntrinsic::Winders), args, spread: false }))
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
            sets_in(tree, scope, &mut sets);
            group.iter().for_each(|code| sets_in(tree, code.body, &mut sets));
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
        let order = order(self.arena, tree, &tree[args], &join.params);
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

/// Returns an evaluation order for the arguments `args` of a jump to a join with parameters `params`, or `None` if the arguments keep their written order.
/// Where possible, the order evaluates an argument only after the other arguments that read its parameter. The argument can then be computed directly into the parameter's register, without overwriting a value that a later argument still needs.
fn order<'a, 'id>(arena: &'a Arena, tree: &L4<'id, '_>, args: &[Id<'id>], params: &[Var]) -> Option<Vec<'a, usize>> {
    let count = args.len();
    if !(2..=16).contains(&count) || count != params.len() || !args.iter().all(|&arg| reorderable(tree, arg)) {
        return None;
    }
    let mut done = arena.vec_of(false, count);
    let mut order = Vec::with_capacity_in(count, arena);
    while order.len() < count {
        // Pick the first pending argument whose parameter no other pending argument reads. If there is none, the reads form a cycle, as in a swap. Break the cycle by picking the first pending argument.
        let i = (0..count).find(|&i| !done[i] && !(0..count).any(|j| j != i && !done[j] && reads_local(tree, args[j], params[i]))).or_else(|| (0..count).find(|&i| !done[i])).expect("one is left");
        done[i] = true;
        order.push(i);
    }
    Some(order)
}

/// Returns whether `expr` can change the `dynamic-wind` state in its own frame: it calls a procedure, or a primitive that can call
/// one, or a primitive that changes the state of the task itself, as `set-winders!` does. See [`Prim::calls`] and
/// [`Prim::is_dynamic`].
fn makes_calls<'id>(tree: &L4<'id, '_>, expr: Id<'id>) -> bool {
    tree.frame(expr).any(|id| match tree[id] {
        Node::App(..) => true,
        Node::Intrinsic(Prim::Core(CoreIntrinsic::Winders), _) => false,
        Node::Intrinsic(prim, _) | Node::ApplyIntrinsic(prim, _) => prim.calls() || prim.is_dynamic(),
        _ => false,
    })
}

/// Determines whether `expr` is pure and side-effect free, allowing its evaluation order to be reordered
/// relative to other pure expressions.
pub(crate) fn reorderable<'id>(tree: &L4<'id, '_>, expr: Id<'id>) -> bool {
    tree.frame(expr).all(|id| match tree[id] {
        Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) | Node::If(..) | Node::Switch(..) | Node::Seq(..) => true,
        Node::Let(binds, _) => tree[binds].iter().all(|bind| matches!(bind, Bind::Val(..))),
        Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, _), _) => true,
        Node::Intrinsic(prim @ (Prim::Core(_) | Prim::Intrinsic(_)), _) => prim.is_reorderable(),
        _ => false,
    })
}

/// Determines whether `expr` references local variable `target` via read, mutation (`set!`), or closure capture.
pub(crate) fn reads_local<'id>(tree: &L4<'id, '_>, expr: Id<'id>, target: Var) -> bool {
    fn captures<'id>(tree: &L4<'id, '_>, fun: Fun<'id>, target: Var) -> bool {
        tree[tree[fun].captures].contains(&UpvalSource::Local(target))
    }
    tree.frame(expr).any(|id| match tree[id] {
        Node::Ref(VarRef::Local(var)) | Node::Set(var, _) => var == target,
        Node::Lambda(fun) => captures(tree, fun, target),
        Node::Let(binds, _) => tree[binds].iter().any(|&bind| matches!(bind, Bind::Fix(group) if tree[group].iter().any(|&(_, fun)| captures(tree, fun, target)))),
        _ => false,
    })
}

/// The definition site of an SSA value: identifies its basic block, along with an offset (0 for block parameters,
/// or `instruction_index + 1` for instructions).
#[cfg(any(debug_assertions, test))]
#[derive(Clone, Copy)]
struct Def {
    block: usize,
    after: usize,
}

/// A mapping tracking the definition site of every SSA value allocated within a function.
#[cfg(any(debug_assertions, test))]
struct Defs {
    values: u32,
    at: HashMap<Val, Def>,
}

#[cfg(any(debug_assertions, test))]
impl Defs {
    fn define(&mut self, value: Val, def: Def) -> Result<(), String> {
        if value.0 >= self.values {
            return Err(format!("{value} is past the function's values"));
        }
        if self.at.insert(value, def).is_some() {
            return Err(format!("{value} is defined twice"));
        }
        Ok(())
    }

    /// Verifies that value `value` dominates position `at` in block `block`, ensuring it is defined on all paths
    /// reaching this point using the immediate dominator tree `idom`.
    fn check(&self, idom: &[usize], value: Val, block: usize, at: usize) -> Result<(), String> {
        let def = self.at.get(&value).ok_or_else(|| format!("{value}, used in b{block}, isn't defined"))?;
        let ok = if def.block == block {
            def.after < at
        } else {
            dominates(idom, def.block, block)
        };
        if ok {
            Ok(())
        } else {
            Err(format!("{value}, used in b{block}, isn't defined on every way there"))
        }
    }
}

#[cfg(any(debug_assertions, test))]
/// Verifies that every function in `program` is well-formed and that each function (except the top-level entry
/// at the end) is referenced by a closure in a subsequent function.
pub(crate) fn verify(program: &Program<'_, '_>) -> Result<(), String> {
    let functions = &program.functions;
    if functions.is_empty() {
        return Err("no functions".into());
    }
    let mut made = vec![0usize; functions.len()];
    for (i, function) in functions.iter().enumerate() {
        verify_function(function, &functions[..i]).map_err(|error| format!("function {i}: {error}"))?;
        // The first clause of a procedure makes the functions of its later clauses part of its code.
        for &clause in &function.more {
            if clause as usize >= i {
                return Err(format!("function {i} has a later clause {clause} that comes after it"));
            }
            made[clause as usize] += 1;
        }
        for block in &function.blocks {
            for inst in &block.insts {
                if let Inst::Closures { codes, .. } = inst {
                    codes.iter().for_each(|code| made[code.function as usize] += 1);
                }
            }
        }
    }
    let last = functions.len() - 1;
    match made.iter().enumerate().find(|&(i, &count)| count != usize::from(i < last)) {
        Some((i, count)) => Err(format!("function {i} is the code of closures {count} functions make")),
        None => Ok(()),
    }
}

/// Verifies that function `checked` is well-formed and that any closures it instantiates reference functions
/// located within the preceding slice `before`.
#[cfg(any(debug_assertions, test))]
pub(crate) fn verify_function(checked: &Function<'_, '_>, before: &[Function<'_, '_>]) -> Result<(), String> {
    let count = checked.blocks.len();
    if count == 0 {
        return Err("no blocks".into());
    }
    if !checked.blocks[0].params.is_empty() {
        return Err("the entry takes parameters".into());
    }
    let mut defs = Defs { values: checked.values, at: HashMap::default() };
    for &value in iter::once(&checked.this).chain(&checked.params).chain(&checked.rest) {
        defs.define(value, Def { block: 0, after: 0 })?;
    }
    for (block_index, block) in checked.blocks.iter().enumerate() {
        for &param in &block.params {
            defs.define(param, Def { block: block_index, after: 0 })?;
        }
        for (i, inst) in block.insts.iter().enumerate() {
            for &def in inst.defs() {
                defs.define(def, Def { block: block_index, after: i + 1 })?;
            }
        }
    }
    let mut preds = vec![std::vec::Vec::new(); count];
    for (block_index, block) in checked.blocks.iter().enumerate() {
        for to in block.end.successors() {
            let target = checked.blocks.get(to.0 as usize).ok_or_else(|| format!("b{block_index} goes to {to}, which isn't a block"))?;
            if to.0 == 0 {
                return Err(format!("b{block_index} goes to the entry"));
            }
            preds[to.0 as usize].push(block_index);
            match &block.end {
                End::Jump(_, args) if args.len() != target.params.len() => {
                    return Err(format!("b{block_index} jumps to {to} with {} values, not {}", args.len(), target.params.len()));
                }
                End::Branch { .. } | End::Guard { .. } | End::Switch { .. } if !target.params.is_empty() => return Err(format!("b{block_index} branches to {to}, which takes parameters")),
                _ => {}
            }
        }
    }
    verify_guards(checked, &preds)?;
    let idom = dominators(&checked.blocks, &preds)?;
    // The register allocator processes blocks in topological/dominator order; every block must appear
    // after its immediate dominator (`idom[b] < b`).
    if let Some(block) = (1..count).find(|&block| idom[block] >= block) {
        return Err(format!("b{block} comes before b{}, which it's only reached through", idom[block]));
    }
    for (block_index, block) in checked.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            // Closures within a mutually recursive group may capture each other's allocated instances.
            let at = if let Inst::Closures { .. } = inst {
                i + 2
            } else {
                i + 1
            };
            for value in inst.uses() {
                defs.check(&idom, value, block_index, at)?;
            }
            match inst {
                Inst::Upvalue(_, index) if *index >= checked.upvalues => return Err(format!("b{block_index} loads upvalue {index} of {}", checked.upvalues)),
                Inst::Closures { dsts, codes } => {
                    if dsts.len() != codes.len() {
                        return Err(format!("b{block_index} makes {} closures into {} values", codes.len(), dsts.len()));
                    }
                    for code in codes {
                        if let Some(&Captured::Upvalue(upvalue)) = code.captures.iter().find(|captured| matches!(captured, Captured::Upvalue(upvalue) if *upvalue >= checked.upvalues)) {
                            return Err(format!("b{block_index} captures upvalue {upvalue} of {}", checked.upvalues));
                        }
                        let Some(function) = before.get(code.function as usize) else {
                            return Err(format!("a closure in b{block_index} has the code of function {}, which isn't before it", code.function));
                        };
                        if function.upvalues as usize != code.captures.len() {
                            return Err(format!("a closure in b{block_index} captures {} values for {} upvalues", code.captures.len(), function.upvalues));
                        }
                    }
                }
                _ => {}
            }
        }
        for value in block.end.uses() {
            defs.check(&idom, value, block_index, block.insts.len() + 1)?;
        }
    }
    Ok(())
}

/// Checks the guards of `checked`. A guard's handler starts with [`Inst::Caught`], and only the block that starts the guard goes
/// to it. The body is in the guard, and the handler in the guard around it. `Caught` is nowhere else.
#[cfg(any(debug_assertions, test))]
fn verify_guards(checked: &Function<'_, '_>, preds: &[std::vec::Vec<usize>]) -> Result<(), String> {
    let mut handlers = vec![false; checked.blocks.len()];
    for (block_index, block) in checked.blocks.iter().enumerate() {
        let End::Guard { body, handler } = block.end else { continue };
        let (body, handler) = (body.0 as usize, handler.0 as usize);
        let Some(guard) = checked.blocks[body].guard else {
            return Err(format!("b{block_index} starts a guard at b{body}, which is in none"));
        };
        if checked.guards.get(guard as usize).map(|guard| guard.handler.0 as usize) != Some(handler) {
            return Err(format!("b{block_index} starts a guard whose handler isn't b{handler}"));
        }
        if checked.blocks[handler].guard != block.guard {
            return Err(format!("the handler b{handler} isn't in the guard of b{block_index}"));
        }
        if preds[handler] != [block_index] {
            return Err(format!("the handler b{handler} is reached from more than b{block_index}"));
        }
        if !matches!(checked.blocks[handler].insts.first(), Some(Inst::Caught { .. })) {
            return Err(format!("the handler b{handler} doesn't start with caught"));
        }
        handlers[handler] = true;
    }
    for (block_index, block) in checked.blocks.iter().enumerate() {
        let start = usize::from(handlers[block_index]);
        if block.insts.iter().skip(start).any(|inst| matches!(inst, Inst::Caught { .. })) {
            return Err(format!("b{block_index} has caught where no handler starts"));
        }
    }
    Ok(())
}

/// The control flow of a function: the predecessors and the immediate dominator of each block, and the blocks that start loops.
/// Passes that keep the jumps of a function as they are share one.
pub(crate) struct Flow {
    pub(crate) preds: std::vec::Vec<std::vec::Vec<usize>>,
    pub(crate) idom: std::vec::Vec<usize>,
    /// Whether each block is a loop's header: it dominates a block that goes to it.
    pub(crate) headers: std::vec::Vec<bool>,
}

impl Flow {
    /// Returns the flow of `function`, or `None` if a block can't be reached.
    pub(crate) fn of(function: &Function<'_, '_>) -> Option<Self> {
        let count = function.blocks.len();
        let mut preds = vec![std::vec::Vec::new(); count];
        for (index, block) in function.blocks.iter().enumerate() {
            for to in block.end.successors() {
                preds[to.0 as usize].push(index);
            }
        }
        let idom = dominators(&function.blocks, &preds).ok()?;
        let mut flow = Flow { preds, idom, headers: vec![false; count] };
        for block in 0..count {
            flow.headers[block] = flow.preds[block].iter().any(|&pred| flow.dominates(block, pred));
        }
        Some(flow)
    }

    /// Returns whether block `above` dominates block `below`.
    pub(crate) fn dominates(&self, above: usize, mut below: usize) -> bool {
        loop {
            if below == above {
                return true;
            }
            if below == 0 {
                return false;
            }
            below = self.idom[below];
        }
    }
}

/// Computes the immediate dominator of each basic block using the iterative algorithm of Cooper, Harvey,
/// and Kennedy. Returns an error if any block is unreachable from the entry block.
pub(crate) fn dominators(blocks: &[BlockData<'_, '_>], preds: &[impl AsRef<[usize]>]) -> Result<std::vec::Vec<usize>, String> {
    let count = blocks.len();
    let mut order = std::vec::Vec::with_capacity(count);
    let mut seen = vec![false; count];
    let mut stack = vec![(0, 0)];
    seen[0] = true;
    while let Some(&mut (block, ref mut next)) = stack.last_mut() {
        if let Some(to) = blocks[block].end.successors().nth(*next) {
            *next += 1;
            let to = to.0 as usize;
            if !seen[to] {
                seen[to] = true;
                stack.push((to, 0));
            }
        } else {
            order.push(block);
            stack.pop();
        }
    }
    if let Some(block) = seen.iter().position(|&reached| !reached) {
        return Err(format!("b{block} can't be reached"));
    }
    order.reverse();
    let mut number = vec![0; count];
    for (i, &block) in order.iter().enumerate() {
        number[block] = i;
    }
    let mut idom: std::vec::Vec<Option<usize>> = vec![None; count];
    idom[0] = Some(0);
    let mut changed = true;
    while changed {
        changed = false;
        for &block in &order[1..] {
            let mut new = None;
            for &pred in preds[block].as_ref() {
                if idom[pred].is_none() {
                    continue;
                }
                new = Some(match new {
                    None => pred,
                    Some(mut current) => {
                        let mut pred = pred;
                        while pred != current {
                            while number[pred] > number[current] {
                                pred = idom[pred].expect("processed");
                            }
                            while number[current] > number[pred] {
                                current = idom[current].expect("processed");
                            }
                        }
                        pred
                    }
                });
            }
            if new.is_some() && idom[block] != new {
                idom[block] = new;
                changed = true;
            }
        }
    }
    Ok(idom.into_iter().map(|dominator| dominator.expect("every block reached")).collect())
}

#[cfg(any(debug_assertions, test))]
fn dominates(idom: &[usize], dominator: usize, mut block: usize) -> bool {
    loop {
        if dominator == block {
            return true;
        }
        if block == 0 {
            return false;
        }
        block = idom[block];
    }
}

impl fmt::Display for Val {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "v{}", self.0)
    }
}

impl fmt::Display for Block {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "b{}", self.0)
    }
}

pub(crate) struct Vals<'a>(pub(crate) &'a [Val]);

impl fmt::Display for Vals<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, value) in self.0.iter().enumerate() {
            let separator = if i == 0 {
                ""
            } else {
                " "
            };
            write!(formatter, "{}{value}", separator)?;
        }
        Ok(())
    }
}

pub(crate) struct Constant<'a, 'gc>(pub(crate) &'a Value<'gc>);

impl fmt::Display for Constant<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let value = *self.0;
        if let Some(number) = value.as_fixnum() {
            return write!(formatter, "{number}");
        }
        let name = [
            (Value::TRUE, "#t"),
            (Value::FALSE, "#f"),
            (Value::NIL, "#nil"),
            (Value::NONE, "#none"),
            (Value::NULL, "()"),
            (Value::VOID, "#<void>"),
            (Value::UNDEFINED, "#<undefined>"),
            (Value::UNSUPPLIED, "#<unsupplied>"),
        ];
        formatter.write_str(name.iter().find(|(constant, _)| *constant == value).map_or("#<object>", |(_, name)| name))
    }
}

pub(crate) struct PrimName(pub(crate) Prim);

impl fmt::Display for PrimName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Prim::Core(intrinsic) => formatter.write_str(intrinsic.name()),
            Prim::Request(request) => formatter.write_str(request.name()),
            Prim::Intrinsic(intrinsic) => write!(formatter, "{}/{}", intrinsic.table().name, intrinsic.name()),
            Prim::Slot(op, slot) => {
                let name = match op {
                    SlotOp::Load => "load-slot",
                    SlotOp::LoadChecked => "load-slot-checked",
                    SlotOp::Store => "store-slot",
                    SlotOp::StoreChecked => "store-slot-checked",
                };
                write!(formatter, "{name} {slot}")
            }
        }
    }
}

pub(crate) fn spread(spread: bool) -> &'static str {
    if spread {
        "apply "
    } else {
        ""
    }
}

pub(crate) fn args(args: &[Val]) -> String {
    if args.is_empty() {
        String::new()
    } else {
        format!(" {}", Vals(args))
    }
}

/// Formats the program for display by printing the top-level function followed by each nested closure
/// function in hierarchical order.
impl fmt::Display for Program<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut todo = vec![self.root()];
        while let Some(function) = todo.pop() {
            let at = todo.len();
            function.print(formatter, &self.functions, &mut todo)?;
            todo[at..].reverse();
        }
        Ok(())
    }
}

impl<'a, 'gc> Function<'a, 'gc> {
    /// Formats the function as human-readable SSA text and appends references to its nested closure functions
    /// to `nested` for subsequent printing.
    fn print<'p>(&self, formatter: &mut fmt::Formatter<'_>, functions: &'p [Function<'a, 'gc>], nested: &mut std::vec::Vec<&'p Function<'a, 'gc>>) -> fmt::Result {
        match self.id {
            Some(id) => write!(formatter, "function {id}")?,
            None => write!(formatter, "function")?,
        }
        if self.takes_none {
            return writeln!(formatter, " takes no arguments");
        }
        // The later clauses are printed right after the first.
        nested.extend(self.more.iter().map(|&clause| &functions[clause as usize]));
        let required = self.params.len() - self.optional as usize;
        write!(formatter, " ({}", Vals(&self.params[..required]))?;
        for param in &self.params[required..] {
            write!(formatter, " [{param}]")?;
        }
        if let Some(rest) = self.rest {
            write!(formatter, " . {rest}")?;
        }
        writeln!(formatter, ") closure {}:", self.this)?;
        for (block_index, block) in self.blocks.iter().enumerate() {
            if block.params.is_empty() {
                write!(formatter, "b{block_index}:")?;
            } else {
                write!(formatter, "b{block_index}({}):", Vals(&block.params))?;
            }
            match block.guard {
                Some(guard) => writeln!(formatter, " guard {guard}")?,
                None => writeln!(formatter)?,
            }
            for inst in &block.insts {
                match inst {
                    Inst::Const(dst, value) => writeln!(formatter, "  {dst} = {}", Constant(value))?,
                    Inst::Upvalue(dst, index) => writeln!(formatter, "  {dst} = upvalue {index}")?,
                    Inst::Prim { dst, prim, args: operands, spread: applied } => writeln!(formatter, "  {dst} = {}{}{}", spread(*applied), PrimName(*prim), args(operands))?,
                    Inst::Call { dst, f: callee, args: operands } => writeln!(formatter, "  {dst} = call {callee}{}", args(operands))?,
                    Inst::Take { dsts, f: callee, args: operands } => writeln!(formatter, "  {} = take {callee}{}", args(dsts).trim_start(), args(operands))?,
                    Inst::Caught { dst, winders: Some(winders) } => writeln!(formatter, "  {dst} = caught {winders}")?,
                    Inst::Caught { dst, winders: None } => writeln!(formatter, "  {dst} = caught")?,
                    Inst::Pin { dst, src } => writeln!(formatter, "  {dst} = pin {src}")?,
                    Inst::Store { operands: [home, value] } => writeln!(formatter, "  store {home} {value}")?,
                    Inst::Closures { dsts, codes } => {
                        write!(formatter, "  {} = closures", Vals(dsts))?;
                        for code in codes {
                            let function = &functions[code.function as usize];
                            write!(formatter, " [{}", function.id.unwrap_or(0))?;
                            for captured in &code.captures {
                                match captured {
                                    Captured::Val(value) => write!(formatter, " {value}")?,
                                    Captured::Upvalue(upvalue) => write!(formatter, " upvalue {upvalue}")?,
                                }
                            }
                            write!(formatter, "]")?;
                            nested.push(function);
                        }
                        writeln!(formatter)?;
                    }
                }
            }
            match &block.end {
                End::Jump(to, operands) => writeln!(formatter, "  jump {to}({})", Vals(operands))?,
                End::Branch { test, then, other } => writeln!(formatter, "  branch {test} {then} {other}")?,
                End::Switch { index, keys: on, targets, default } => {
                    write!(formatter, "  switch {index}")?;
                    if let Keys::Table { .. } = on {
                        write!(formatter, " table")?;
                    }
                    match on {
                        Keys::From(0) => {}
                        Keys::From(low) => write!(formatter, " from {low}")?,
                        Keys::Of { keys, equal } | Keys::Table { keys, equal } => {
                            let compared = if *equal {
                                "equal"
                            } else {
                                "eqv"
                            };
                            write!(formatter, " {compared}")?;
                            for key in keys {
                                write!(formatter, " {}", Constant(key))?;
                            }
                            write!(formatter, " to")?;
                        }
                    }
                    for target in targets {
                        write!(formatter, " {target}")?;
                    }
                    writeln!(formatter, " else {default}")?
                }
                End::Return(value) => writeln!(formatter, "  return {value}")?,
                End::ReturnAll(value) => writeln!(formatter, "  return-all {value}")?,
                End::TailCall { f: callee, args: operands } => writeln!(formatter, "  tail-call {callee}{}", args(operands))?,
                End::TailPrim { prim, args: operands, spread: applied } => writeln!(formatter, "  tail {}{}{}", spread(*applied), PrimName(*prim), args(operands))?,
                End::Guard { body, handler } => {
                    let traced = self.guards.iter().find(|guard| guard.handler == *handler).is_some_and(|guard| guard.traced);
                    let untraced = if traced {
                        ""
                    } else {
                        " no-traceback"
                    };
                    writeln!(formatter, "  guard {body} catch {handler}{untraced}")?;
                }
            }
        }
        Ok(())
    }
}
