//! Pass 1 (`Core -> L1`): Validates the input AST structure, resolves top-level bindings and imports,
//! expands optional/keyword lambdas and calls, expands struct and cross-module inline templates,
//! and lowers module-level variable references (`Place::Slot`) into explicit slot access primitives.
//!
//! # Loops
//!
//! A [`Core::Loop`] is lowered to forms that `L1` already has. The loop becomes a local procedure
//! of no parameters that is bound by a `letrec` and called once. Its body ends with a call of
//! itself. All the calls are tail calls:
//!
//! ```text
//! (loop L body)   =>   (letrec ((L (lambda () body' (L)))) (L))
//! (continue L)    =>   (L)
//! (break L)       =>   #<void>, as the value of the loop procedure
//! ```
//!
//! A `Break` or a `Continue` can be a statement in the middle of a block, where code follows it.
//! That code is the rest of a `let` whose binding holds the statement. It is put into a local
//! procedure, a *join*, and every way out of the statement that is not a jump calls the join:
//!
//! ```text
//! (let ((x (if c (break L) 1))) rest)   =>   (let ((j (lambda (x) rest'))) (if c #<void> (j 1)))
//! ```
//!
//! Every call that these rules add is a tail call of a local procedure, so the contification pass
//! turns the procedures into code of the enclosing frame, and the calls into jumps. No closure is
//! made and no frame is pushed. A front end could write the same `letrec` forms itself. The loop
//! forms spare it from that.
//!
//! # Blocks
//!
//! A [`Core::Block`] needs no procedure of its own. Its body is lowered in the place of the block,
//! and a `Break` of the block goes where the value of the block goes:
//!
//! ```text
//! (+ 1 (block B (let ((x (if c (break B 5) 1))) rest)))
//!     =>   (+ 1 (let ((j (lambda (x) rest'))) (if c 5 (j 1))))
//! ```
//!
//! A call of `call/cc` with a lambda becomes a block if the lambda's parameter, the continuation,
//! is only called with one argument where a `Break` could be, and never in a lambda inside it. Each
//! such call is a `Break` of the block:
//!
//! ```text
//! (call/cc (lambda (k) (when (bad? x) (k #f)) (work x)))
//!     =>   (block k (when (bad? x) (break k #f)) (work x))
//! ```
//!
//! The block can also carry a `letrec` of lambdas that are only called where a `Break` could be, such as
//! a named `let` that loops. A call of `k` in such a lambda is a `Break` too. The lambdas are lowered as
//! the body of a loop is, so their calls become jumps. See [`Escapes`].
//!
//! A call of `for-each` with a lambda becomes such a `letrec` before lowering, since the call is unfolded and the
//! lambda's body is put in the loop. See [`crate::unfold`]. The scan looks through [`Core::Unfolded`].
//!
//! # Guards
//!
//! A [`Core::Guard`] where a `Break` could be goes on as the place does. Its body and its handler are lowered in that place. A jump
//! in the body leaves the guard. A call of a join or of a loop procedure from inside guards that are not around it is put in an
//! [`Node::Outside`], which says how many guards it leaves:
//!
//! ```text
//! (let ((x (guard e (if c (break L) 1) h))) rest)
//!     =>   (let ((j (lambda (x) rest'))) (guard e (if c #<void> (outside 1 (j 1))) (j h)))
//! ```
//!
//! The code of `rest` is then not guarded, so a raise there does not reach the handler. A call of a lambda that a block carries is
//! made in the guard, as in Scheme. So [`Escapes`] does not carry a lambda that is called in a guard's body.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::{Keyword, Symbols};
use ragwort_types::syntax::{SyntaxSource, SyntaxSpan};
use ragwort_types::vector::AnyVector;
use ragwort_vm::frame::MAX_PARAMS;
use ragwort_vm::{Intrinsic, Request};

use crate::hash::{HashMap, HashSet};
use crate::ir::{Origins, Sites, Supply};
use crate::ir::l1::{Fun, Function, Id, L1, Node};
use crate::keyword::{self, CallShape};
use crate::module::{Binding, Import, Inline, Target, Unit, interned};
use crate::structs::Call;
use crate::{CaseLambda, CompileError, Core, GlobalError, Lambda, OptionalLambda, Place, Position, Prim, SlotOp, Unfolded, Var};

/// Lowers the input `core` AST into the IR `tree`, returning the lowered root node ID and a
/// fresh `Supply` configured for subsequent variable and lambda identifier allocations.
///
/// Implemented iteratively using explicit work and value stacks, preventing machine stack
/// overflow regardless of expression nesting depth.
pub(crate) fn lower<'id, 'gc>(
    mc: &Mutation<'gc>,
    tree: &mut L1<'id, 'gc>,
    core: &Core<'gc>,
    names: &mut Origins<'gc>,
    slot_names: Option<AnyVector<'gc>>,
    unit: Option<&Unit<'_, 'gc>>,
) -> Result<(Id<'id>, Supply, HashMap<Id<'id>, Id<'id>>), CompileError> {
    let mut pass = Lower {
        mc,
        root: core,
        scanned: false,
        tree,
        names,
        slot_names,
        unit,
        bound: HashSet::default(),
        scope: HashSet::default(),
        lambdas: HashSet::default(),
        max_var: 0,
        max_lambda: 0,
        keyword_procedures: HashMap::default(),
        keyword_cores: HashSet::default(),
        loops: HashMap::default(),
        hidden: Vec::new(),
        plain: HashMap::default(),
        blocks: HashSet::default(),
        escapes: HashSet::default(),
        escape_blocks: HashMap::default(),
        carriers: HashSet::default(),
        carried: HashSet::default(),
        guards: 0,
        depths: HashMap::default(),
    };
    let mut vals = Vec::new();
    // Each task carries the source site of the expression it belongs to. The nodes that the task adds are recorded with that site.
    let mut todo = vec![(Task::Expr(core), 0)];
    let mut then = Vec::new();
    while let Some((task, mut site)) = todo.pop() {
        pass.tree.at(site);
        match task {
            Task::Expr(core) => {
                if let Some(at) = core.position() {
                    site = pass.site(at, site);
                    pass.tree.at(site);
                }
                if let Core::Unfolded(unfolded) = core {
                    let inside = pass.unfolded(unfolded, site)?;
                    todo.push((Task::Expr(&unfolded.body), inside));
                    continue;
                }
                if let Some(leaf) = pass.enter(core, &mut then)? {
                    vals.push(pass.tree.add(leaf));
                }
                todo.extend(then.drain(..).rev().map(|task| (task, site)));
            }
            Task::Scope(binds) => pass.scope.extend(binds.iter().map(|&(var, _)| var)),
            Task::Bind(var) => {
                pass.scope.insert(var);
            }
            Task::Inline(import, inline, args) => {
                let args = vals.split_off(vals.len() - args);
                vals.push(pass.expand(import, inline, args)?);
            }
            Task::Own(slot, closure, args) => {
                let id = pass.own_call(slot, closure, args, &mut vals)?;
                vals.push(id);
            }
            Task::Optional(lambda) => {
                let id = pass.optional(lambda, &mut vals)?;
                vals.push(id);
            }
            Task::Clause(clause, wide) => {
                let id = pass.clause(clause, wide, &mut vals);
                vals.push(id);
            }
            Task::Case(case) => {
                let id = pass.case(case, &mut vals)?;
                vals.push(id);
            }
            Task::Struct(call, args) => {
                let args = vals.split_off(vals.len() - args);
                vals.push(pass.struct_call(call, args));
            }
            Task::Define(procedure, lambda) => {
                let value = vals.pop().expect("the core of a keyword procedure is lowered");
                vals.push(pass.define_keyword(procedure, lambda, value)?);
            }
            Task::Keyword(labels, direct) => {
                let id = pass.keyword_call(labels, direct, &mut vals)?;
                vals.push(id);
            }
            Task::Make(core) => {
                let node = pass.make(core, &mut vals)?;
                vals.push(pass.tree.add(node));
            }
            Task::Tail(Core::Unfolded(unfolded), exit) => {
                if let Some(at) = unfolded.at {
                    site = pass.site(at, site);
                }
                let inside = pass.unfolded(unfolded, site)?;
                todo.push((Task::Tail(&unfolded.body, exit), inside));
            }
            Task::Tail(core, exit) => {
                pass.tail(core, exit, &mut vals, &mut then)?;
                todo.extend(then.drain(..).rev().map(|task| (task, site)));
            }
            Task::Bindings(binds, body, exit) => {
                pass.bindings(binds, body, exit, &mut then);
                todo.extend(then.drain(..).rev().map(|task| (task, site)));
            }
            Task::Bound(var, init) => {
                let rest = vals.pop().expect("the rest of a let is lowered");
                let value = vals.pop().expect("an initial value is lowered");
                pass.scope.remove(&var);
                pass.name_bound(var, init);
                let binds = pass.tree.list([(var, value)]);
                vals.push(pass.tree.add(Node::Let(binds, rest)));
            }
            Task::Joined { join, param } => {
                let rest = vals.pop().expect("the rest of a let is lowered");
                let value = vals.pop().expect("an initial value is lowered");
                pass.scope.remove(&param);
                let params = pass.tree.list([param]);
                let code = pass.procedure_of(params, rest);
                let binds = pass.tree.list([(join, code)]);
                vals.push(pass.tree.add(Node::Let(binds, value)));
            }
            Task::Leave(exit) => {
                let value = vals.pop().expect("a part of a loop body is lowered");
                vals.push(pass.leave(exit, value));
            }
            Task::Looped(label) => {
                let body = vals.pop().expect("a loop body is lowered");
                pass.loops.remove(&label);
                let params = pass.tree.list([]);
                let code = pass.procedure_of(params, body);
                let start = pass.again(label);
                let binds = pass.tree.list([(label, code)]);
                vals.push(pass.tree.add(Node::Letrec(binds, start)));
            }
            Task::Carry(init, exit) => {
                pass.carry(init, exit, &mut then)?;
                todo.extend(then.drain(..).rev().map(|task| (task, site)));
            }
            Task::Blocked(label) => {
                pass.loops.remove(&label);
                pass.blocks.remove(&label);
                pass.escapes.remove(&label);
            }
            Task::Frame(true) => pass.hidden.push(std::mem::take(&mut pass.loops)),
            Task::Frame(false) => pass.loops = pass.hidden.pop().expect("a lambda in a loop hid the loops"),
            Task::Guarded(true) => pass.guards += 1,
            Task::Guarded(false) => pass.guards -= 1,
        }
    }
    let supply = Supply { next_var: pass.max_var, next_lambda: pass.max_lambda };
    Ok((vals.pop().expect("the root's lowered"), supply, pass.plain))
}

/// Returns the lambda that the lowered form `root` stores in module variable `slot`, or `None` if `root` does not define `slot` as a lambda.
///
/// A plain definition is a store of the lambda. The definition of a keyword procedure is a `let` whose first binding stores the core lambda, so that binding is checked too.
pub(crate) fn defined<'id>(tree: &L1<'id, '_>, root: Id<'id>, slot: u32) -> Option<Fun<'id>> {
    let set = match tree[root] {
        Node::Let(binds, _) => tree[binds].first()?.1,
        _ => root,
    };
    let Node::Intrinsic(Prim::Slot(SlotOp::Store, stored), value) = tree[set] else { return None };
    let Node::Lambda(fun) = tree[*tree[value].first()?] else { return None };
    if stored == slot {
        Some(fun)
    } else {
        None
    }
}

/// A deferred lowering task: an unlowered AST expression, a lexical scope boundary, or an
/// instruction to assemble a node from lowered subexpressions.
enum Task<'c, 'gc> {
    Expr(&'c Core<'gc>),
    /// Expands a call of an import from its inline template. Runs after the given number of arguments are lowered.
    Inline(Import<'gc>, &'gc Inline, usize),
    /// Expands a call of the module's own procedure in the given slot from its inline template. Runs after the given number of arguments
    /// are lowered. If the call is guarded, the callee is lowered before them, and the value is the closure that the guard expects. See
    /// [`Unit::own_inline`].
    Own(u32, Option<Value<'gc>>, usize),
    /// Introduces the bindings of a `let` expression into the active lexical scope for its body.
    Scope(&'c [(Var, Core<'gc>)]),
    /// Expands a call of a struct procedure of this module. Runs after the given number of arguments are lowered.
    Struct(Call<'gc>, usize),
    /// Builds the definition of a keyword procedure in the given slot. Runs after the lambda is lowered to the core procedure.
    Define(u32, &'c OptionalLambda<'gc>),
    /// Brings one parameter of an optional lambda into scope.
    Bind(Var),
    /// Builds an optional lambda. Runs after its defaults and body are lowered.
    Optional(&'c OptionalLambda<'gc>),
    /// Builds the lambda of one clause of a `case-lambda`. Runs after the clause's body is lowered. The flag says whether the `case-lambda` is wide. See [`Lower::wide`].
    Clause(&'c Lambda<'gc>, bool),
    /// Builds the procedure of a `case-lambda`. Runs after every clause is built.
    Case(&'c CaseLambda<'gc>),
    /// Builds a call with keyword arguments, or any call of a known keyword procedure. Runs after the arguments are lowered. The callee is lowered too, unless the call goes directly to a core procedure.
    ///
    /// The list has one entry per argument, in written order: the argument's keyword, or `None` for a positional argument.
    Keyword(Vec<Option<Keyword<'gc>>>, Option<Direct<'gc>>),
    Make(&'c Core<'gc>),
    /// Lowers a part of a loop body that is in a place where a `Break` or a `Continue` can be. A part that ends with a value goes on as the [`Exit`] says. See the [module docs](self).
    Tail(&'c Core<'gc>, Exit),
    /// Lowers a `let` in such a place, one binding at a time. The fields are the bindings that are left, the body, and how the `let` goes on.
    Bindings(&'c [(Var, Core<'gc>)], &'c Core<'gc>, Exit),
    /// Builds a `let` of one binding. Runs after the initial value and the rest of the `let` are lowered. The fields are the variable and its initial value as written.
    Bound(Var, &'c Core<'gc>),
    /// Builds a join for the rest of a `let`. Runs after the initial value and the rest of the `let` are lowered. The initial value calls `join` where it ends with a value, and the join binds that value to `param`.
    Joined { join: Var, param: Var },
    /// Makes the lowered value go on as the [`Exit`] says.
    Leave(Exit),
    /// Builds the loop with this label. Runs after its body is lowered.
    Looped(Var),
    /// Ends the block with this label. Runs after its body is lowered. The body is the block's value.
    Blocked(Var),
    /// Lowers a carried lambda. Its body goes on as the exit says. See [`Escapes`].
    Carry(&'c Core<'gc>, Exit),
    /// Hides the loops being lowered while a lambda inside one of them is lowered, if the field is `true`. Brings them back if it is `false`. A lambda runs in a frame of its own, so it cannot jump to a loop outside it.
    Frame(bool),
    /// Enters the body of a guard, if the field is `true`. Leaves it if it is `false`.
    Guarded(bool),
}

/// How a part of a loop body goes on when it ends with a value. A `Break` or a `Continue` in the part goes elsewhere.
#[derive(Clone, Copy)]
enum Exit {
    /// The value is the value of the enclosing expression.
    Return,
    /// The value is passed to this join, a local procedure that holds the code after the part.
    Call(Var),
    /// The value is dropped, and the loop with this label starts its next round.
    Again(Var),
}

/// Where a part of an expression is, for [`Escapes`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Spot {
    /// A place where a `Break` can be. See [`Core::Loop`]. Places with the same number go on the same way when they end with a value.
    Statement(u32),
    /// A place whose value is used.
    Value,
    /// A place inside a lambda.
    Lambda,
}

impl Spot {
    /// Returns the spot of a part of a whole at `self` whose value is used. A part of a lambda stays in the lambda.
    fn value(self) -> Spot {
        if self == Spot::Lambda {
            Spot::Lambda
        } else {
            Spot::Value
        }
    }
}

/// Returns the error for a jump to `label` at `span` that is in a place where it cannot be.
fn jump<'gc>(label: Var, span: SyntaxSpan<'gc>) -> CompileError {
    CompileError::Jump { label, start: span.start(), end: span.end() }
}

/// Returns whether `request` calls a procedure with the continuation of the call: `call/cc`, `call/ec` or `call/1cc`. Such a call can
/// become a block. See [`Lower::escape_block`].
fn captures(request: Request) -> bool {
    matches!(request, Request::CallCc | Request::CallEc | Request::CallOneShot)
}

/// Checks whether a `call/cc` can become a block. See [`Lower::escape_block`].
///
/// The body of the `call/cc`'s lambda may call the continuation, `escape`, only with one argument and only where a `Break` could be.
/// It may also do so inside the lambdas of a `letrec` that the block can carry. Such a `letrec` is in a place where a `Break` could be.
/// It binds only lambdas with plain parameters, and the program only calls its variables, each time where the `letrec` itself goes on
/// the same way as the call. A named `let` that loops is such a `letrec`. The lambdas then run in the frame, as the body of a loop does.
struct Escapes {
    escape: Var,
    /// The `letrec` groups that cannot be carried, by the ID of their first lambda.
    refused: HashSet<u32>,
    /// The variables of the `letrec` groups being carried, each with its group and the way the group goes on.
    members: HashMap<Var, (u32, u32)>,
    /// The groups refused in this pass. The next pass scans their lambdas as lambdas.
    newly_refused: Vec<u32>,
    /// The IDs of the lambdas of the carried groups.
    carried: Vec<u32>,
    /// The number of ways to go on handed out so far. The body of the block goes on as way 0.
    ways: u32,
}

impl Escapes {
    /// Returns the IDs of the lambdas that the block carries, or `None` if the `call/cc` cannot become a block.
    fn check(escape: Var, body: &Core<'_>) -> Option<Vec<u32>> {
        let mut refused = HashSet::default();
        loop {
            let mut pass = Escapes { escape, refused, members: HashMap::default(), newly_refused: Vec::new(), carried: Vec::new(), ways: 1 };
            if !pass.scan(body) {
                return None;
            }
            if pass.newly_refused.is_empty() {
                return Some(pass.carried);
            }
            refused = pass.refused;
            refused.extend(pass.newly_refused);
        }
    }

    /// Returns a new way to go on.
    fn fresh(&mut self) -> Spot {
        self.ways += 1;
        Spot::Statement(self.ways)
    }

    /// Returns the group of `binds` if it can be carried in a place at `spot`.
    fn group(&self, binds: &[(Var, Core<'_>)], spot: Spot) -> Option<u32> {
        let Spot::Statement(_) = spot else { return None };
        let mut first = None;
        for (_, init) in binds {
            let Core::Lambda(lambda) = init else { return None };
            if lambda.optional != 0 || lambda.rest.is_some() {
                return None;
            }
            first = first.or(Some(lambda.id));
        }
        first.filter(|id| !self.refused.contains(id))
    }

    /// Starts carrying the group `group` of `binds`. Pushes its lambdas' bodies onto `todo`.
    fn carry<'c, 'gc>(&mut self, group: u32, binds: &'c [(Var, Core<'gc>)], spot: Spot, todo: &mut Vec<(&'c Core<'gc>, Spot)>) {
        let Spot::Statement(way) = spot else { unreachable!("a carried group is in a statement") };
        for (var, init) in binds {
            let Core::Lambda(lambda) = init else { unreachable!("a carried group binds lambdas") };
            self.members.insert(*var, (group, way));
            self.carried.push(lambda.id);
            todo.push((&lambda.body, spot));
        }
    }

    /// Refuses the group of member `var`.
    fn refuse(&mut self, var: Var) {
        if let Some(&(group, _)) = self.members.get(&var)
            && !self.newly_refused.contains(&group)
        {
            self.newly_refused.push(group);
        }
    }

    /// Returns whether an initial value of a `let` is lowered as a statement. This mirrors [`Lower::jumps`], or answers `false` where
    /// that one may answer `true`.
    fn jumps(&self, init: &Core<'_>, spot: Spot) -> bool {
        match init {
            Core::Unfolded(unfolded) => self.jumps(&unfolded.body, spot),
            Core::If(..) | Core::Switch(..) | Core::Let(..) | Core::Letrec(..) | Core::Loop(..) | Core::Block(..) | Core::Break(..) | Core::Continue(..) | Core::Guard(_) => true,
            Core::App(function, ..) => match &**function {
                Core::Ref(Place::Local(var)) => *var == self.escape,
                Core::Letrec(binds, _) => self.group(binds, spot).is_some(),
                _ => false,
            },
            _ => false,
        }
    }

    /// Scans `body` once. Returns `false` if the continuation is used where no `Break` can be.
    fn scan(&mut self, body: &Core<'_>) -> bool {
        let mut parts = Vec::new();
        let mut todo = vec![(body, Spot::Statement(0))];
        while let Some((core, spot)) = todo.pop() {
            match core {
                Core::Ref(Place::Local(var)) | Core::Set(Place::Local(var), _) if *var == self.escape => return false,
                Core::Ref(Place::Local(var)) => self.refuse(*var),
                Core::App(function, args, _) if let Core::Ref(Place::Local(var)) = &**function && *var == self.escape => {
                    if !matches!(spot, Spot::Statement(_)) || args.len() != 1 {
                        return false;
                    }
                    // The value of the `Break` goes on as the block does.
                    todo.push((&args[0], Spot::Statement(0)));
                }
                Core::App(function, args, _) if let Core::Ref(Place::Local(var)) = &**function && let Some(&(_, way)) = self.members.get(var) => {
                    if spot != Spot::Statement(way) {
                        self.refuse(*var);
                    }
                    todo.extend(args.iter().map(|arg| (arg, spot.value())));
                }
                // A named `let` calls its `letrec`.
                Core::App(function, args, _) if let Core::Letrec(binds, call) = &**function
                    && let Core::Ref(Place::Local(var)) = &**call
                    && binds.iter().any(|(bound, _)| bound == var)
                    && let Some(group) = self.group(binds, spot) =>
                {
                    self.carry(group, binds, spot, &mut todo);
                    todo.extend(args.iter().map(|arg| (arg, spot.value())));
                }
                Core::Letrec(binds, body) if let Some(group) = self.group(binds, spot) => {
                    self.carry(group, binds, spot, &mut todo);
                    todo.push((body, spot));
                }
                Core::If(test, consequent, other) => todo.extend([(&**test, spot.value()), (&**consequent, spot), (&**other, spot)]),
                Core::Switch(index, arms, other) => {
                    todo.push((&**index, spot.value()));
                    todo.extend(arms.iter().map(|arm| (arm, spot)));
                    todo.push((&**other, spot));
                }
                Core::Let(binds, body) => {
                    for (_, init) in binds {
                        let init_spot = if matches!(spot, Spot::Statement(_)) && self.jumps(init, spot) {
                            self.fresh()
                        } else {
                            spot.value()
                        };
                        todo.push((init, init_spot));
                    }
                    todo.push((body, spot));
                }
                Core::Letrec(binds, body) => {
                    todo.extend(binds.iter().map(|(_, init)| (init, spot.value())));
                    todo.push((body, spot));
                }
                Core::Block(_, body) => todo.push((body, spot)),
                // A call of a carried lambda in the body would be made in the guard, so it is not a jump. A `Break` leaves the guard.
                Core::Guard(guard) => {
                    let body = if matches!(spot, Spot::Statement(_)) {
                        self.fresh()
                    } else {
                        spot.value()
                    };
                    todo.extend([(&guard.body, body), (&guard.handler, spot)]);
                }
                Core::Unfolded(unfolded) => todo.push((&unfolded.body, spot)),
                Core::Loop(_, body) | Core::Break(_, body, _) => {
                    let inner = if matches!(spot, Spot::Statement(_)) {
                        self.fresh()
                    } else {
                        spot.value()
                    };
                    todo.push((body, inner));
                }
                Core::Lambda(_) | Core::CaseLambda(_) | Core::OptionalLambda(_) => {
                    core.parts(&mut parts);
                    todo.extend(parts.drain(..).map(|part| (part, Spot::Lambda)));
                }
                _ => {
                    core.parts(&mut parts);
                    todo.extend(parts.drain(..).map(|part| (part, spot.value())));
                }
            }
        }
        true
    }
}

/// The module-level meaning of the callee expression of a call.
#[derive(Clone, Copy)]
enum Callee<'gc> {
    /// A variable of this module, by slot.
    Slot(u32),
    Import(Import<'gc>),
    /// Anything else: a local variable, or an expression that is not a name.
    Other,
}

/// Builds the error `kind` for the module-level name at `span`.
fn global_error(kind: GlobalError, span: SyntaxSpan<'_>) -> CompileError {
    CompileError::Global { kind, start: span.start(), end: span.end() }
}

/// A keyword procedure that the compiler can identify at a call site, with its call shape. A call that matches the shape passes its arguments directly to the core procedure.
enum Direct<'gc> {
    /// The core is read from this place. It is a local variable for a procedure bound by `letrec`, and a slot for a procedure of this module.
    Own(Place, CallShape<'gc>),
    /// The core is an export of another module.
    Import(Import<'gc>, CallShape<'gc>),
}

impl<'gc> Direct<'gc> {
    fn shape(&self) -> &CallShape<'gc> {
        let (Direct::Own(_, shape) | Direct::Import(_, shape)) = self;
        shape
    }
}

struct Lower<'t, 'id, 'gc> {
    mc: &'t Mutation<'gc>,
    /// The whole expression being lowered. It is scanned once, the first time lowering needs a fresh variable or the list of keyword procedures.
    root: &'t Core<'gc>,
    scanned: bool,
    tree: &'t mut L1<'id, 'gc>,
    names: &'t mut Origins<'gc>,
    /// The names of the module's variables, indexed by slot. A lambda that defines a variable takes its name from here.
    slot_names: Option<AnyVector<'gc>>,
    /// The module context, if the expression is a top-level form of a module.
    unit: Option<&'t Unit<'t, 'gc>>,
    bound: HashSet<Var>,
    scope: HashSet<Var>,
    lambdas: HashSet<u32>,
    max_var: u32,
    max_lambda: u32,
    /// Keyword procedures bound by a `letrec` in the expression. The key is the procedure's variable. The value is the variable that holds its core, and its call shape.
    ///
    /// A variable that the expression assigns is left out, because a call of it may reach a different procedure.
    keyword_procedures: HashMap<Var, (Var, CallShape<'gc>)>,
    /// The lambda IDs of the procedures in `keyword_procedures`. Each of these lambdas is lowered to its core procedure only.
    keyword_cores: HashSet<u32>,
    /// The loops whose bodies are being lowered, by label. The value is how the loop itself goes on when it ends, which is where a `Break` of it goes.
    loops: HashMap<Var, Exit>,
    /// The values of `loops` set aside while lambdas inside loops are lowered, innermost last. See [`Task::Frame`].
    hidden: Vec<HashMap<Var, Exit>>,
    /// The inlined calls of the module's own procedures, each with the plain call that it stands for. The plain call is in no tree. An
    /// inline template is built with the plain calls. See [`Lower::own_call`].
    plain: HashMap<Id<'id>, Id<'id>>,
    /// The labels in `loops` that are blocks. A `Continue` cannot name them.
    blocks: HashSet<Var>,
    /// The labels of the blocks made from `call/cc`. A call of such a label is a `Break`. See [`Lower::escape_block`].
    escapes: HashSet<Var>,
    /// For each lambda passed to `call/cc` that has been checked, by lambda ID: the lambdas that its block carries, if it becomes a
    /// block. See [`Lower::escape_block`].
    escape_blocks: HashMap<u32, Option<Vec<u32>>>,
    /// The lambdas that the blocks made from `call/cc` carry. Each is lowered as the body of a loop is. See [`Escapes`].
    carriers: HashSet<u32>,
    /// The variables of the carried lambdas. A call of one is a jump.
    carried: HashSet<Var>,
    /// The number of guards whose bodies are being lowered.
    guards: u32,
    /// The number of guards around each join and loop. A call of one from inside more guards leaves the extra ones. See
    /// [`Lower::outside`].
    depths: HashMap<Var, u32>,
}

impl<'id, 'gc> Lower<'_, 'id, 'gc> {
    /// Validates `core` upon initial visit. If `core` is a leaf expression, lowers it immediately;
    /// otherwise, pushes tasks onto `then` to lower its subexpressions followed by a task to assemble the parent node.
    fn enter<'c>(&mut self, core: &'c Core<'gc>, then: &mut Vec<Task<'c, 'gc>>) -> Result<Option<Node<'id, 'gc>>, CompileError> {
        fn all<'c, 'gc>(args: &'c [Core<'gc>], then: &mut Vec<Task<'c, 'gc>>) {
            then.extend(args.iter().map(Task::Expr));
        }
        match core {
            Core::Quote(value) => return Ok(Some(Node::Quote(*value))),
            Core::Ref(Place::Local(var)) => {
                self.check_bound(*var)?;
                return Ok(Some(Node::Ref(*var)));
            }
            Core::Ref(Place::Slot { slot, checked }) => {
                let op = if *checked {
                    SlotOp::LoadChecked
                } else {
                    SlotOp::Load
                };
                return Ok(Some(Node::Intrinsic(Prim::Slot(op, *slot), self.tree.list([]))));
            }
            // A loop or a block is a statement of its own body. So is a call of `call/cc` that becomes a block. Its value is used, so
            // no jump inside it can leave an outer loop or block.
            Core::Loop(..) | Core::Block(..) => {
                self.statement(core, then);
                return Ok(None);
            }
            Core::App(..) | Core::Intrinsic(..) if self.escape_block(core).is_some() => {
                self.statement(core, then);
                return Ok(None);
            }
            // A jump that is reached here is in a part that is evaluated for its value, or in no loop at all.
            Core::Break(label, _, span) | Core::Continue(label, span) => return Err(jump(*label, *span)),
            Core::Unfolded(_) => unreachable!("the lowering loop lowers an unfolded call as its body"),
            // The body and the handler are lowered for their values. So a jump in either cannot leave the guard. The expander binds the
            // guard's variable only in the handler, so the variable is in scope for both.
            Core::Guard(guard) => {
                self.reserve_var(guard.var)?;
                self.scope.insert(guard.var);
                then.extend([Task::Expr(&guard.body), Task::Expr(&guard.handler)]);
            }
            Core::If(test, consequent, other) => then.extend([Task::Expr(test), Task::Expr(consequent), Task::Expr(other)]),
            Core::Switch(index, arms, other) => {
                then.push(Task::Expr(index));
                all(arms, then);
                then.push(Task::Expr(other));
            }
            Core::Let(binds, body) => {
                for &(var, _) in binds {
                    self.reserve_var(var)?;
                }
                then.extend(binds.iter().map(|(_, init)| Task::Expr(init)));
                then.extend([Task::Scope(binds), Task::Expr(body)]);
            }
            Core::Letrec(binds, body) => {
                // Find the keyword procedures that this `letrec` binds before lowering any call inside it.
                if binds.iter().any(|(_, init)| matches!(init, Core::OptionalLambda(_))) {
                    self.scan();
                }
                for &(var, _) in binds {
                    self.reserve_var(var)?;
                    self.scope.insert(var);
                }
                then.extend(binds.iter().map(|(_, init)| Task::Expr(init)));
                then.push(Task::Expr(body));
            }
            Core::Set(place, value) => {
                if let Place::Local(var) = place {
                    self.check_bound(*var)?;
                }
                // A definition of a keyword procedure also stores the core procedure in its own slot.
                if let (Place::Slot { slot, .. }, Core::OptionalLambda(lambda)) = (place, &**value)
                    && lambda.params.iter().any(|formal| formal.keyword.is_some())
                    && self.unit.is_some_and(|unit| unit.keyword_definition(*slot).is_some())
                {
                    self.keyword_cores.insert(lambda.id);
                    then.extend([Task::Expr(value), Task::Define(*slot, lambda)]);
                    return Ok(None);
                }
                then.push(Task::Expr(value));
            }
            Core::App(function, args, _) => {
                let callee = self.callee(function)?;
                if let (Callee::Slot(slot), Some(unit)) = (callee, self.unit)
                    && let Some(call) = unit.struct_call(slot, args.len())
                {
                    all(args, then);
                    then.push(Task::Struct(call, args.len()));
                    return Ok(None);
                }
                // A call of a known keyword procedure takes the keyword-call path, even though it has no keyword arguments.
                if let Some(known) = self.known(function, callee) {
                    let direct = Some(known).filter(|known| known.shape().matches(&[], args.len()));
                    if direct.is_none() {
                        then.push(Task::Expr(function));
                    }
                    all(args, then);
                    then.push(Task::Keyword(vec![None; args.len()], direct));
                    return Ok(None);
                }
                // A call that is inlined from an import's template does not evaluate the callee.
                if let Callee::Import(import) = callee
                    && let Some(inline) = import.inlined(self.mc, args.len())
                {
                    all(args, then);
                    then.push(Task::Inline(import, inline, args.len()));
                    return Ok(None);
                }
                // A call of the module's own procedure is inlined too. A guarded call evaluates the callee for its check.
                if let (Callee::Slot(slot), Some(unit)) = (callee, self.unit)
                    && let Some((_, closure)) = unit.own_inline(slot, args.len())
                {
                    if closure.is_some() {
                        then.push(Task::Expr(function));
                    }
                    all(args, then);
                    then.push(Task::Own(slot, closure, args.len()));
                    return Ok(None);
                }
                then.push(Task::Expr(function));
                all(args, then);
            }
            Core::Import(import) => return self.import_node(*import).map(Some),
            Core::Global(name, span) => {
                let node = match self.global(*name, *span)? {
                    Binding::Slot(slot) => {
                        let unit = self.unit.expect("a name is bound in a module");
                        match unit.constant(slot) {
                            Some(value) => Node::Quote(value),
                            None => return Ok(Some(self.read_node(unit.place(slot)))),
                        }
                    }
                    Binding::Import(import) => self.import_node(import).map_err(|error| match error {
                        CompileError::Import(unusable) => global_error(GlobalError::Import(unusable), *span),
                        other => other,
                    })?,
                };
                return Ok(Some(node));
            }
            Core::SetGlobal(name, value, span) => {
                let assignable = match self.global(*name, *span)? {
                    Binding::Slot(slot) => self.unit.is_some_and(|unit| unit.assign(slot)),
                    Binding::Import(_) => false,
                };
                if !assignable {
                    return Err(global_error(GlobalError::Immutable, *span));
                }
                then.push(Task::Expr(value));
            }
            Core::OptionalLambda(lambda) => {
                if !self.lambdas.insert(lambda.id) {
                    return Err(CompileError::SameLambda(lambda.id));
                }
                self.max_lambda = self.max_lambda.max(lambda.id.saturating_add(1));
                let framed = !self.loops.is_empty();
                if framed {
                    then.push(Task::Frame(true));
                }
                let mut optional = false;
                for (index, formal) in lambda.params.iter().enumerate() {
                    let repeated = formal.keyword.is_some() && lambda.params[..index].iter().any(|other| other.keyword == formal.keyword);
                    let misplaced = formal.keyword.is_none() && formal.default.is_none() && optional;
                    if repeated || misplaced {
                        return Err(CompileError::Formals(lambda.id));
                    }
                    optional |= formal.keyword.is_none() && formal.default.is_some();
                    self.reserve_var(formal.var)?;
                    // A parameter enters scope after its default is lowered. A default can therefore refer only to earlier parameters.
                    then.extend(formal.default.as_ref().map(Task::Expr));
                    then.push(Task::Bind(formal.var));
                }
                if let Some(rest) = lambda.rest {
                    self.reserve_var(rest)?;
                    then.push(Task::Bind(rest));
                }
                then.push(Task::Expr(&lambda.body));
                if framed {
                    then.push(Task::Frame(false));
                }
                then.push(Task::Optional(lambda));
                return Ok(None);
            }
            Core::KeywordApp(function, args, _) => {
                let labels: Vec<Option<Keyword<'gc>>> = args.iter().map(|arg| arg.keyword).collect();
                if labels.iter().enumerate().any(|(index, label)| label.is_some() && labels[..index].contains(label)) {
                    return Err(CompileError::SameKeyword);
                }
                let mut given: Vec<Keyword<'gc>> = labels.iter().flatten().copied().collect();
                keyword::sort(self.mc, &mut given);
                let callee = self.callee(function)?;
                let direct = self.known(function, callee).filter(|known| known.shape().matches(&given, labels.len() - given.len()));
                if direct.is_none() {
                    then.push(Task::Expr(function));
                }
                then.extend(args.iter().map(|arg| Task::Expr(&arg.value)));
                then.push(Task::Keyword(labels, direct));
                return Ok(None);
            }
            Core::CaseLambda(case) => {
                if !self.lambdas.insert(case.id) {
                    return Err(CompileError::SameLambda(case.id));
                }
                self.max_lambda = self.max_lambda.max(case.id.saturating_add(1));
                if case.clauses.is_empty() {
                    return Err(CompileError::Formals(case.id));
                }
                let framed = !self.loops.is_empty();
                let wide = is_wide(case);
                for clause in &case.clauses {
                    if !self.lambdas.insert(clause.id) {
                        return Err(CompileError::SameLambda(clause.id));
                    }
                    // A clause has no optional parameters: the clauses say which numbers of arguments the procedure takes.
                    if clause.optional != 0 {
                        return Err(CompileError::Formals(clause.id));
                    }
                    self.max_lambda = self.max_lambda.max(clause.id.saturating_add(1));
                    for &var in clause.params.iter().chain(&clause.rest) {
                        self.reserve_var(var)?;
                        then.push(Task::Bind(var));
                    }
                    if framed {
                        then.extend([Task::Frame(true), Task::Expr(&clause.body), Task::Frame(false)]);
                    } else {
                        then.push(Task::Expr(&clause.body));
                    }
                    then.push(Task::Clause(clause, wide));
                }
                then.push(Task::Case(case));
                return Ok(None);
            }
            Core::Lambda(lambda) => {
                if !self.lambdas.insert(lambda.id) {
                    return Err(CompileError::SameLambda(lambda.id));
                }
                if lambda.optional as usize > lambda.params.len() {
                    return Err(CompileError::TooManyOptional(lambda.id));
                }
                self.max_lambda = self.max_lambda.max(lambda.id.saturating_add(1));
                for &var in lambda.params.iter().chain(&lambda.rest) {
                    self.reserve_var(var)?;
                    self.scope.insert(var);
                }
                if self.loops.is_empty() {
                    then.push(Task::Expr(&lambda.body));
                } else {
                    then.extend([Task::Frame(true), Task::Expr(&lambda.body), Task::Frame(false)]);
                }
            }
            Core::Intrinsic(prim, args, _) => {
                let expected = match *prim {
                    Prim::Intrinsic(intrinsic) => intrinsic.arity().map(|arity| ragwort_vm::ExpectedArity::Exactly(u32::from(arity))),
                    Prim::Request(request) => Some(request.expected_arity()),
                    Prim::Host(host) => Some(host.expected_arity()),
                    Prim::Slot(op, _) => Some(ragwort_vm::ExpectedArity::Exactly(op.arity() as u32)),
                };
                if let Some(expected) = expected
                    && !expected.takes(args.len())
                {
                    return Err(CompileError::Arity { prim: *prim, expected, got: args.len() });
                }
                all(args, then);
            }
            Core::ApplyIntrinsic(prim, args, _) => {
                // Host functions and slot primitives cannot be invoked via dynamic apply intrinsics; arguments must fit a VM call frame.
                if args.is_empty() || matches!(prim, Prim::Host(_) | Prim::Slot(..)) {
                    let expected = match *prim {
                        Prim::Host(host) => host.expected_arity(),
                        Prim::Slot(op, _) => ragwort_vm::ExpectedArity::Exactly(op.arity() as u32),
                        _ => ragwort_vm::ExpectedArity::AtLeast(1),
                    };
                    return Err(CompileError::Arity { prim: *prim, expected, got: args.len() });
                }
                all(args, then);
            }
        }
        then.push(Task::Make(core));
        Ok(None)
    }

    /// Constructs the lowered L1 node for `core` by popping its lowered child IDs from `vals`, and
    /// removes any variables introduced by this binding form from the active lexical scope.
    fn make(&mut self, core: &Core<'gc>, vals: &mut Vec<Id<'id>>) -> Result<Node<'id, 'gc>, CompileError> {
        fn last<'id>(vals: &mut Vec<Id<'id>>, count: usize) -> Vec<Id<'id>> {
            vals.split_off(vals.len() - count)
        }
        Ok(match core {
            Core::If(..) => {
                let [test, consequent, other] = last(vals, 3)[..] else { unreachable!("an if has three parts") };
                Node::If(test, consequent, other)
            }
            Core::Switch(_, arms, _) => {
                let parts = last(vals, arms.len() + 2);
                let (index, arms, other) = (parts[0], &parts[1..parts.len() - 1], parts[parts.len() - 1]);
                Node::Switch(index, self.tree.list(arms.iter().copied()), other)
            }
            // The guard catches into a variable of its own, and the handler binds the guard's variable to it. So the variable that
            // the guard itself binds is never assigned, and a later pass never has to box it.
            Core::Guard(guard) => {
                let [body, handler] = last(vals, 2)[..] else { unreachable!("a guard has two parts") };
                self.scope.remove(&guard.var);
                let raised = self.fresh_var();
                let reference = self.tree.add(Node::Ref(raised));
                let binds = self.tree.list([(guard.var, reference)]);
                let handler = self.tree.add(Node::Let(binds, handler));
                Node::Guard(raised, guard.traced, body, handler)
            }
            Core::Let(binds, _) | Core::Letrec(binds, _) => {
                let mut ids = last(vals, binds.len() + 1);
                let body = ids.pop().expect("a body");
                let mut made = Vec::with_capacity(binds.len());
                for ((var, init), id) in binds.iter().zip(ids) {
                    self.scope.remove(var);
                    self.name_bound(*var, init);
                    // For a keyword procedure, `id` is the core procedure. Bind the core first so that calls can reach it, then build the keyword procedure around it.
                    let core = match init {
                        Core::OptionalLambda(lambda) if self.keyword_cores.contains(&lambda.id) => self.keyword_procedures.get(var).cloned(),
                        _ => None,
                    };
                    match core {
                        Some((core, shape)) => {
                            made.push((core, id));
                            made.push((*var, self.procedure(&shape, Place::Local(core))?));
                        }
                        None => made.push((*var, id)),
                    }
                }
                let binds = self.tree.list(made);
                if matches!(core, Core::Let(..)) {
                    Node::Let(binds, body)
                } else {
                    Node::Letrec(binds, body)
                }
            }
            Core::Set(Place::Local(var), _) => Node::Set(*var, last(vals, 1)[0]),
            Core::Set(Place::Slot { slot, checked }, value) => {
                // An unnamed lambda takes the name of the module variable that it defines.
                let unnamed = match &**value {
                    Core::Lambda(lambda) if lambda.name.is_none() => Some(lambda.id),
                    Core::OptionalLambda(lambda) if lambda.name.is_none() => Some(lambda.id),
                    Core::CaseLambda(case) if case.name.is_none() => Some(case.id),
                    _ => None,
                };
                if let Some(id) = unnamed
                    && let Some(name) = self.slot_name(*slot)
                {
                    self.names.name(id, name);
                }
                let op = if *checked {
                    SlotOp::StoreChecked
                } else {
                    SlotOp::Store
                };
                let value = last(vals, 1);
                Node::Intrinsic(Prim::Slot(op, *slot), self.tree.list(value))
            }
            Core::App(_, args, _) => {
                let mut ids = last(vals, args.len() + 1);
                let args = self.tree.list(ids.drain(1..));
                Node::App(ids[0], args)
            }
            Core::Lambda(lambda) => {
                let body = last(vals, 1)[0];
                for &var in lambda.params.iter().chain(&lambda.rest) {
                    self.scope.remove(&var);
                }
                let params = self.tree.list(lambda.params.iter().copied());
                self.names.describe(lambda.id, lambda.name, lambda.at);
                Node::Lambda(self.tree.function(Function { id: lambda.id, params, optional: lambda.optional, refused: 0, rest: lambda.rest, body }))
            }
            Core::Intrinsic(prim, args, _) => Node::Intrinsic(*prim, self.tree.list(last(vals, args.len()))),
            Core::ApplyIntrinsic(prim, args, _) => Node::ApplyIntrinsic(*prim, self.tree.list(last(vals, args.len()))),
            Core::SetGlobal(name, ..) => {
                let (Some(unit), Some(Binding::Slot(slot))) = (self.unit, self.unit.and_then(|unit| unit.binding(*name))) else { unreachable!("an assigned name is a variable of the module") };
                let Place::Slot { slot, checked } = unit.place(slot) else { unreachable!("a module variable has a slot") };
                let op = if checked {
                    SlotOp::StoreChecked
                } else {
                    SlotOp::Store
                };
                let value = last(vals, 1);
                Node::Intrinsic(Prim::Slot(op, slot), self.tree.list(value))
            }
            Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) => unreachable!("leaves are lowered as they're reached"),
            Core::OptionalLambda(_) | Core::KeywordApp(..) | Core::CaseLambda(_) => unreachable!("optional lambdas, case lambdas and keyword calls have tasks of their own"),
            Core::Loop(..) | Core::Block(..) | Core::Break(..) | Core::Continue(..) => unreachable!("loops, blocks and jumps have tasks of their own"),
            Core::Unfolded(_) => unreachable!("an unfolded call is lowered as its body"),
        })
    }

    /// Names the lambda `init` after the variable `var` that it is bound to, if the lambda has no name of its own.
    fn name_bound(&mut self, var: Var, init: &Core<'gc>) {
        let unnamed = match init {
            Core::Lambda(lambda) if lambda.name.is_none() => Some(lambda.id),
            Core::OptionalLambda(lambda) if lambda.name.is_none() => Some(lambda.id),
            Core::CaseLambda(case) if case.name.is_none() => Some(case.id),
            _ => None,
        };
        if let Some(lambda) = unnamed
            && let Some(name) = self.unit.and_then(|unit| unit.local_name(var))
        {
            self.names.name(lambda, name);
        }
    }

    /// Starts lowering `core`, a part of a loop body in a place where a `Break` or a `Continue` can be. Pushes the tasks for it onto `then`, or its lowered node onto `vals`. See [`Task::Tail`].
    fn tail<'c>(&mut self, core: &'c Core<'gc>, exit: Exit, vals: &mut Vec<Id<'id>>, then: &mut Vec<Task<'c, 'gc>>) -> Result<(), CompileError> {
        match core {
            // The value of a `Break` goes on as the loop or block itself goes on.
            Core::Break(label, value, span) => {
                let out = *self.loops.get(label).ok_or(jump(*label, *span))?;
                then.push(Task::Tail(value, out));
            }
            // A call of the continuation of a `call/cc` that became a block is a `Break` of the block.
            Core::App(function, args, _) if matches!(**function, Core::Ref(Place::Local(var)) if self.escapes.contains(&var)) => {
                let (Core::Ref(Place::Local(label)), [value]) = (&**function, args.as_slice()) else { unreachable!("a continuation that became a block is called with one argument") };
                let out = *self.loops.get(label).ok_or(jump(*label, SyntaxSpan::default()))?;
                then.push(Task::Tail(value, out));
            }
            Core::App(..) | Core::Intrinsic(..) if let Some(lambda) = self.escape_block(core) => {
                let label = lambda.params[0];
                self.escapes.insert(label);
                if let Some(Some(carried)) = self.escape_blocks.get(&lambda.id) {
                    self.carriers.extend(carried.iter().copied());
                }
                self.block(label, &lambda.body, exit, then)?;
            }
            // A call of a carried lambda is a jump. The lambda goes on as the call would.
            Core::App(function, ..) if matches!(**function, Core::Ref(Place::Local(var)) if self.carried.contains(&var)) => then.push(Task::Expr(core)),
            // A named `let` whose lambda is carried.
            Core::App(function, args, _) if let Core::Letrec(binds, call) = &**function && self.is_carried(binds) => {
                self.carry_group(binds)?;
                then.extend(binds.iter().map(|(_, init)| Task::Carry(init, exit)));
                then.push(Task::Expr(call));
                then.extend(args.iter().map(Task::Expr));
                then.extend([Task::Make(core), Task::Make(function)]);
            }
            Core::Letrec(binds, body) if self.is_carried(binds) => {
                self.carry_group(binds)?;
                then.extend(binds.iter().map(|(_, init)| Task::Carry(init, exit)));
                then.extend([Task::Tail(body, exit), Task::Make(core)]);
            }
            Core::Block(label, body) => self.block(*label, body, exit, then)?,
            Core::Continue(label, span) => {
                if !self.loops.contains_key(label) || self.blocks.contains(label) {
                    return Err(jump(*label, *span));
                }
                let again = self.again(*label);
                vals.push(again);
            }
            Core::If(test, consequent, other) => then.extend([Task::Expr(test), Task::Tail(consequent, exit), Task::Tail(other, exit), Task::Make(core)]),
            Core::Switch(index, arms, other) => {
                then.push(Task::Expr(index));
                then.extend(arms.iter().map(|arm| Task::Tail(arm, exit)));
                then.extend([Task::Tail(other, exit), Task::Make(core)]);
            }
            Core::Let(binds, body) => {
                for &(var, _) in binds {
                    self.reserve_var(var)?;
                }
                if binds.iter().any(|(_, init)| self.jumps(init)) {
                    then.push(Task::Bindings(binds, body, exit));
                } else {
                    then.extend(binds.iter().map(|(_, init)| Task::Expr(init)));
                    then.extend([Task::Scope(binds), Task::Tail(body, exit), Task::Make(core)]);
                }
            }
            Core::Letrec(binds, body) => {
                if binds.iter().any(|(_, init)| matches!(init, Core::OptionalLambda(_))) {
                    self.scan();
                }
                for &(var, _) in binds {
                    self.reserve_var(var)?;
                    self.scope.insert(var);
                }
                then.extend(binds.iter().map(|(_, init)| Task::Expr(init)));
                then.extend([Task::Tail(body, exit), Task::Make(core)]);
            }
            Core::Loop(label, body) => {
                self.reserve_var(*label)?;
                // A `Break` of the loop goes where the loop itself goes when it ends.
                self.loops.insert(*label, exit);
                self.depths.insert(*label, self.guards);
                then.extend([Task::Tail(body, Exit::Again(*label)), Task::Looped(*label)]);
            }
            // The body goes on as the guard does. So a jump in it leaves the guard. The handler is outside the guard.
            Core::Guard(guard) => {
                self.reserve_var(guard.var)?;
                self.scope.insert(guard.var);
                then.extend([Task::Guarded(true), Task::Tail(&guard.body, exit), Task::Guarded(false), Task::Tail(&guard.handler, exit), Task::Make(core)]);
            }
            _ => then.extend([Task::Expr(core), Task::Leave(exit)]),
        }
        Ok(())
    }

    /// Continues a `let` in a loop body with its next binding. See [`Task::Bindings`].
    ///
    /// The bindings are nested, one `let` each. That keeps their order, and it is the same program: every variable of the expression is bound once, so an initial value cannot refer to a variable of an earlier binding by accident.
    fn bindings<'c>(&mut self, binds: &'c [(Var, Core<'gc>)], body: &'c Core<'gc>, exit: Exit, then: &mut Vec<Task<'c, 'gc>>) {
        let Some(((var, init), rest)) = binds.split_first() else {
            then.push(Task::Tail(body, exit));
            return;
        };
        if self.jumps(init) {
            // The initial value can hold a jump. The rest of the `let` becomes a join that the initial value calls where it ends with a value.
            let join = self.fresh_var();
            self.depths.insert(join, self.guards);
            then.extend([Task::Tail(init, Exit::Call(join)), Task::Bind(*var), Task::Bindings(rest, body, exit), Task::Joined { join, param: *var }]);
        } else {
            then.extend([Task::Expr(init), Task::Bind(*var), Task::Bindings(rest, body, exit), Task::Bound(*var, init)]);
        }
    }

    /// Starts lowering the block with label `label` and body `body`, in a place where it goes on as `exit` says. A `Break` of the block
    /// goes on the same way.
    fn block<'c>(&mut self, label: Var, body: &'c Core<'gc>, exit: Exit, then: &mut Vec<Task<'c, 'gc>>) -> Result<(), CompileError> {
        self.reserve_var(label)?;
        self.loops.insert(label, exit);
        self.blocks.insert(label);
        then.extend([Task::Tail(body, exit), Task::Blocked(label)]);
        Ok(())
    }

    /// Returns whether `core` is a form that can hold a `Break` or a `Continue` as a statement. See [`Core::Loop`]. A call of the
    /// continuation of a `call/cc` that became a block is such a form, since it is a `Break`.
    fn jumps(&self, core: &Core<'_>) -> bool {
        match core {
            Core::Unfolded(unfolded) => self.jumps(&unfolded.body),
            Core::If(..) | Core::Switch(..) | Core::Let(..) | Core::Letrec(..) | Core::Loop(..) | Core::Block(..) | Core::Break(..) | Core::Continue(..) | Core::Guard(_) => true,
            Core::App(function, ..) => match &**function {
                Core::Ref(Place::Local(var)) => self.escapes.contains(var),
                Core::Letrec(binds, _) => self.is_carried(binds),
                _ => false,
            },
            _ => false,
        }
    }

    /// Lowers `core`, a loop or a block whose value is used. The loops and blocks around it are hidden while it is lowered.
    fn statement<'c>(&mut self, core: &'c Core<'gc>, then: &mut Vec<Task<'c, 'gc>>) {
        if self.loops.is_empty() {
            then.push(Task::Tail(core, Exit::Return));
        } else {
            then.extend([Task::Frame(true), Task::Tail(core, Exit::Return), Task::Frame(false)]);
        }
    }

    /// Returns whether the lambdas of `binds` are carried by a block. See [`Escapes`].
    fn is_carried(&self, binds: &[(Var, Core<'_>)]) -> bool {
        matches!(binds.first(), Some((_, Core::Lambda(lambda))) if self.carriers.contains(&lambda.id))
    }

    /// Brings the variables of a carried group into scope.
    fn carry_group(&mut self, binds: &[(Var, Core<'gc>)]) -> Result<(), CompileError> {
        for &(var, _) in binds {
            self.reserve_var(var)?;
            self.scope.insert(var);
            self.carried.insert(var);
        }
        Ok(())
    }

    /// Starts lowering `init`, a carried lambda. Its body is lowered as a statement that goes on as `exit` says.
    fn carry<'c>(&mut self, init: &'c Core<'gc>, exit: Exit, then: &mut Vec<Task<'c, 'gc>>) -> Result<(), CompileError> {
        let Core::Lambda(lambda) = init else { unreachable!("a carried group binds lambdas") };
        if !self.lambdas.insert(lambda.id) {
            return Err(CompileError::SameLambda(lambda.id));
        }
        self.max_lambda = self.max_lambda.max(lambda.id.saturating_add(1));
        for &var in &lambda.params {
            self.reserve_var(var)?;
            self.scope.insert(var);
        }
        then.extend([Task::Tail(&lambda.body, exit), Task::Make(init)]);
        Ok(())
    }

    /// Returns the lambda of `core` if `core` is a call of `call/cc` that becomes a block. The call passes a lambda of one parameter, the
    /// continuation. The lambda's body only calls the continuation with one argument, where a `Break` of a block around the body could
    /// be. See [`Escapes`]. A call of `call/ec` or `call/1cc` becomes a block in the same way.
    ///
    /// The block is the same program. The continuation is used only while the body runs, and only to leave it with a value. Nothing
    /// between the call and its body adds marks, handlers or winders: they would need a lambda. So the continuation is used at most
    /// once, and never after the call returned, as `call/ec` and `call/1cc` require.
    fn escape_block<'c>(&mut self, core: &'c Core<'gc>) -> Option<&'c Lambda<'gc>> {
        let arg = match core {
            Core::Intrinsic(Prim::Request(request), args, _) if captures(*request) => args.as_slice(),
            Core::App(function, args, _) if self.is_call_cc(function) => args.as_slice(),
            _ => return None,
        };
        let [Core::Lambda(lambda)] = arg else { return None };
        if lambda.params.len() != 1 || lambda.optional != 0 || lambda.rest.is_some() {
            return None;
        }
        let escape = lambda.params[0];
        let checked = self.escape_blocks.entry(lambda.id).or_insert_with(|| Escapes::check(escape, &lambda.body));
        if checked.is_some() {
            Some(lambda)
        } else {
            None
        }
    }

    /// Returns whether `function` is an import whose procedure only passes its argument to the `call/cc`, `call/ec` or `call/1cc`
    /// request.
    fn is_call_cc(&self, function: &Core<'gc>) -> bool {
        let Ok(Callee::Import(import)) = self.callee(function) else { return false };
        import.inlined(self.mc, 1).and_then(|inline| inline.request()).is_some_and(captures)
    }

    /// Returns the node that makes the lowered `value` go on as `exit` says.
    fn leave(&mut self, exit: Exit, value: Id<'id>) -> Id<'id> {
        match exit {
            Exit::Return => value,
            Exit::Call(join) => {
                let callee = self.tree.add(Node::Ref(join));
                let args = self.tree.list([value]);
                let call = self.tree.add(Node::App(callee, args));
                self.outside(join, call)
            }
            Exit::Again(label) => {
                let unused = self.fresh_var();
                let again = self.again(label);
                let binds = self.tree.list([(unused, value)]);
                self.tree.add(Node::Let(binds, again))
            }
        }
    }

    /// Returns a call of the loop procedure with label `label`, which starts the next round of the loop.
    fn again(&mut self, label: Var) -> Id<'id> {
        let callee = self.tree.add(Node::Ref(label));
        let args = self.tree.list([]);
        let call = self.tree.add(Node::App(callee, args));
        self.outside(label, call)
    }

    /// Returns `call`, a call of the join or loop `var`. If guards are around the call that are not around `var`, the
    /// call leaves them: it is put in an [`Node::Outside`].
    fn outside(&mut self, var: Var, call: Id<'id>) -> Id<'id> {
        let left = self.guards - self.depths.get(&var).copied().unwrap_or(self.guards);
        if left == 0 {
            call
        } else {
            self.tree.add(Node::Outside(left, call))
        }
    }

    /// Returns a lambda with the parameters `params` and the lowered `body`. It is the code of a loop or of a join.
    fn procedure_of(&mut self, params: crate::ir::l1::Span<'id, Var>, body: Id<'id>) -> Id<'id> {
        let id = self.fresh_lambda();
        let fun = self.tree.function(Function { id, params, optional: 0, refused: 0, rest: None, body });
        self.tree.add(Node::Lambda(fun))
    }

    /// Builds the node for a reference to `import`. The node is a constant if the exporting module never assigns the variable, and a read of the variable otherwise.
    fn import_node(&mut self, import: Import<'gc>) -> Result<Node<'id, 'gc>, CompileError> {
        let reference = import.reference(self.mc).map_err(CompileError::Import)?;
        Ok(match &reference {
            Core::Quote(value) => Node::Quote(*value),
            Core::Intrinsic(prim, args, _) => {
                let mut ids = Vec::with_capacity(args.len());
                for arg in args {
                    let Core::Quote(value) = arg else { unreachable!("a module variable is read with constant operands") };
                    ids.push(self.tree.add(Node::Quote(*value)));
                }
                Node::Intrinsic(*prim, self.tree.list(ids))
            }
            _ => unreachable!("an import is a constant or a read of its module's variable"),
        })
    }

    /// Builds a call of `import` with the lowered arguments `args`. The call is inlined if the import has a template that accepts the arguments.
    fn call_import(&mut self, import: Import<'gc>, args: Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        if let Some(inline) = import.inlined(self.mc, args.len()) {
            return self.expand(import, inline, args);
        }
        let callee = self.import_node(import)?;
        let (callee, args) = (self.tree.add(callee), self.tree.list(args));
        Ok(self.tree.add(Node::App(callee, args)))
    }

    /// Returns the module-level binding of `name`. Returns an unbound-name error located at `span` if the module has no such binding.
    fn global(&self, name: Value<'gc>, span: SyntaxSpan<'gc>) -> Result<Binding<'gc>, CompileError> {
        self.unit.and_then(|unit| unit.binding(name)).ok_or_else(|| global_error(GlobalError::Unbound, span))
    }

    /// Classifies `function`, the callee expression of a call: a variable of this module, an import, or anything else.
    fn callee(&self, function: &Core<'gc>) -> Result<Callee<'gc>, CompileError> {
        Ok(match function {
            Core::Ref(Place::Slot { slot, .. }) => Callee::Slot(*slot),
            Core::Import(import) => Callee::Import(*import),
            Core::Global(name, span) => match self.global(*name, *span)? {
                Binding::Slot(slot) => Callee::Slot(slot),
                Binding::Import(import) => Callee::Import(import),
            },
            _ => Callee::Other,
        })
    }

    /// Returns the keyword procedure that `function` is known to be, if any. `callee` is the module-level classification of `function`.
    fn known(&self, function: &Core<'gc>, callee: Callee<'gc>) -> Option<Direct<'gc>> {
        match (function, callee) {
            (Core::Ref(Place::Local(var)), _) if !self.keyword_procedures.is_empty() => {
                let (core, shape) = self.keyword_procedures.get(var)?;
                Some(Direct::Own(Place::Local(*core), shape.clone()))
            }
            (_, Callee::Slot(slot)) => {
                let (core, shape) = self.unit?.keyword_core(slot)?;
                Some(Direct::Own(core, shape.clone()))
            }
            (_, Callee::Import(import)) => {
                let (core, shape) = CallShape::of_import(self.mc, import)?;
                Some(Direct::Import(core, shape))
            }
            _ => None,
        }
    }

    /// Builds a direct call of the core procedure of `direct`.
    ///
    /// The core takes one argument per keyword of the procedure, in sorted order, followed by the positional arguments. `keyword_vars` maps each keyword that the call supplies to the variable holding its value. A keyword that the call does not supply is passed as the unsupplied value.
    fn direct(&mut self, direct: Direct<'gc>, keyword_vars: &[(Keyword<'gc>, Var)], positional: Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let mut args = Vec::with_capacity(direct.shape().keywords.len() + positional.len());
        for &(keyword, _) in &direct.shape().keywords {
            let value = match keyword_vars.iter().find(|&&(given, _)| given == keyword) {
                Some(&(_, var)) => Node::Ref(var),
                None => Node::Quote(Value::UNSUPPLIED),
            };
            args.push(self.tree.add(value));
        }
        args.extend(positional);
        match direct {
            Direct::Own(core, _) => {
                let (callee, args) = (self.read(core), self.tree.list(args));
                Ok(self.tree.add(Node::App(callee, args)))
            }
            Direct::Import(core, _) => self.call_import(core, args),
        }
    }

    /// Builds a read of `place`.
    fn read(&mut self, place: Place) -> Id<'id> {
        let node = self.read_node(place);
        self.tree.add(node)
    }

    fn read_node(&mut self, place: Place) -> Node<'id, 'gc> {
        match place {
            Place::Local(var) => Node::Ref(var),
            Place::Slot { slot, checked } => {
                let op = if checked {
                    SlotOp::LoadChecked
                } else {
                    SlotOp::Load
                };
                Node::Intrinsic(Prim::Slot(op, slot), self.tree.list([]))
            }
        }
    }

    /// Expands a call of a struct procedure of this module with the lowered arguments `args`.
    ///
    /// If the procedure's variable may be undefined when the call runs, the expansion reads the variable first. The call then fails the same way an ordinary call would.
    fn struct_call(&mut self, call: Call<'gc>, args: Vec<Id<'id>>) -> Id<'id> {
        let (inline, kind, check) = call.parts();
        if inline.needs_vars() || check.is_some() {
            self.scan();
        }
        // The template of a struct procedure holds no string. So its expansion cannot fail.
        let mut build = Build { mc: self.mc, slots: Slots::Kind(kind), tree: self.tree, bound: &mut self.bound, max_var: &mut self.max_var, lines: None, failed: false };
        let expanded = inline.expand(&mut build, args);
        let Some(place) = check else { return expanded };
        let binds = [(self.fresh_var(), self.read(place))];
        let binds = self.tree.list(binds);
        self.tree.add(Node::Let(binds, expanded))
    }

    /// Builds the definition of the keyword procedure in slot `procedure`. `value` is the lowered core procedure made from `lambda`.
    ///
    /// The result stores the core in its own slot first. It then builds the keyword procedure around the core and stores it in `procedure`.
    fn define_keyword(&mut self, procedure: u32, lambda: &OptionalLambda<'gc>, value: Id<'id>) -> Result<Id<'id>, CompileError> {
        let unit = self.unit.expect("a keyword definition belongs to a module");
        let (core, place, shape) = unit.keyword_definition(procedure).expect("the variable was declared as a keyword procedure");
        if lambda.name.is_none()
            && let Some(name) = self.slot_name(core)
        {
            self.names.name(lambda.id, name);
        }
        let value = self.tree.list([value]);
        let set_core = self.tree.add(Node::Intrinsic(Prim::Slot(SlotOp::Store, core), value));
        let made = self.procedure(shape, place)?;
        let made = self.tree.list([made]);
        let set_procedure = self.tree.add(Node::Intrinsic(Prim::Slot(SlotOp::Store, procedure), made));
        let binds = [(self.fresh_var(), set_core)];
        let binds = self.tree.list(binds);
        Ok(self.tree.add(Node::Let(binds, set_procedure)))
    }

    /// Builds a keyword procedure. Its core procedure is read from `core`, and `shape` describes the arguments it accepts.
    ///
    /// A keyword procedure holds two procedures:
    /// - The core, which takes every keyword value and then the positional arguments.
    /// - A plain procedure for calls without keywords. It calls the core with the unsupplied value for each keyword. A procedure with a required keyword has no plain procedure.
    fn procedure(&mut self, shape: &CallShape<'gc>, core: Place) -> Result<Id<'id>, CompileError> {
        let mc = self.mc;
        let plain = if shape.keywords.iter().any(|&(_, required)| required) {
            self.tree.add(Node::Quote(Value::FALSE))
        } else {
            let params: Vec<Var> = (0..shape.required + shape.optional).map(|_| self.fresh_var()).collect();
            let rest = if shape.rest {
                Some(self.fresh_var())
            } else {
                None
            };
            let callee = self.read(core);
            let mut passed = Vec::with_capacity(shape.keywords.len() + params.len() + 2);
            for _ in &shape.keywords {
                passed.push(self.tree.add(Node::Quote(Value::UNSUPPLIED)));
            }
            for &param in &params {
                passed.push(self.tree.add(Node::Ref(param)));
            }
            let body = match rest {
                None => {
                    let passed = self.tree.list(passed);
                    self.tree.add(Node::App(callee, passed))
                }
                Some(rest) => {
                    passed.insert(0, callee);
                    passed.push(self.tree.add(Node::Ref(rest)));
                    let passed = self.tree.list(passed);
                    self.tree.add(Node::Intrinsic(Prim::Request(Request::Apply), passed))
                }
            };
            let optional = u32::try_from(shape.optional).map_err(|_| CompileError::OutOfMemory)?;
            let (id, params) = (self.fresh_lambda(), self.tree.list(params));
            let fun = self.tree.function(Function { id, params, optional, refused: 0, rest, body });
            self.tree.add(Node::Lambda(fun))
        };
        let pairs = Pairs::new(mc);
        let all: Vec<Value<'gc>> = shape.keywords.iter().map(|&(keyword, _)| keyword.value(mc)).collect();
        let required: Vec<Value<'gc>> = shape.keywords.iter().filter(|&&(_, required)| required).map(|&(keyword, _)| keyword.value(mc)).collect();
        let (all, required) = (Node::Quote(pairs.list(&all)?), Node::Quote(pairs.list(&required)?));
        let parts = [plain, self.read(core), self.tree.add(all), self.tree.add(required)];
        let parts = self.tree.list(parts);
        Ok(self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::MakeKeywordProcedure), parts)))
    }

    /// Builds the lambda of `clause`, a clause of a `case-lambda`, from its lowered body.
    ///
    /// Usually the lambda takes the clause's rest parameter as an ordinary last parameter: the procedure of the `case-lambda` builds the list and passes
    /// it. See [`Lower::case`]. For a wide `case-lambda`, the lambda is the clause as written, and the procedure applies it to the list of all arguments. See [`Lower::wide`].
    fn clause(&mut self, clause: &Lambda<'gc>, wide: bool, vals: &mut Vec<Id<'id>>) -> Id<'id> {
        let body = vals.pop().expect("a clause's body is lowered");
        for var in clause.params.iter().chain(&clause.rest) {
            self.scope.remove(var);
        }
        self.names.describe(clause.id, clause.name, clause.at);
        let fun = if wide {
            let params = self.tree.list(clause.params.iter().copied());
            self.tree.function(Function { id: clause.id, params, optional: 0, refused: 0, rest: clause.rest, body })
        } else {
            let params = self.tree.list(clause.params.iter().chain(&clause.rest).copied());
            self.tree.function(Function { id: clause.id, params, optional: 0, refused: 0, rest: None, body })
        };
        self.tree.add(Node::Lambda(fun))
    }

    /// Builds the procedure of the wide `case-lambda` `case` from the lambdas of its clauses. A `case-lambda` is wide if its widest clause does not fit the
    /// parameter registers of a frame, so [`Lower::case`] cannot give the procedure a parameter for each of them.
    ///
    /// The procedure takes all its arguments as one list. It counts them, and applies the first clause that takes that number to the list. If no clause
    /// does, it raises the arity error itself, since the VM accepts any number for it.
    ///
    /// For `(case-lambda [(a) x] [(a b ... q) y] [(a b . more) z])`, where the second clause has 17 parameters, the result is:
    ///
    /// ```text
    /// (lambda args
    ///   (let ([c1 (lambda (a) x)] [c2 (lambda (a b ... q) y)] [c3 (lambda (a b . more) z)])
    ///     (let ([count (length args)])
    ///       (if (eq? count 1)
    ///           (apply c1 args)
    ///           (if (eq? count 17)
    ///               (apply c2 args)
    ///               (if (< count 2) (refuse-arity count) (apply c3 args)))))))
    /// ```
    fn wide(&mut self, case: &CaseLambda<'gc>, lambdas: Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let (args, count) = (self.fresh_var(), self.fresh_var());
        let clauses: Vec<Var> = case.clauses.iter().map(|_| self.fresh_var()).collect();
        let operands = [self.tree.add(Node::Ref(count))];
        let operands = self.tree.list(operands);
        let mut dispatch = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::RefuseArity), operands));
        for (clause, &var) in case.clauses.iter().zip(&clauses).rev() {
            let fixed = Value::fixnum(i64::try_from(clause.params.len()).map_err(|_| CompileError::OutOfMemory)?).ok_or(CompileError::OutOfMemory)?;
            let operands = [self.tree.add(Node::Ref(count)), self.tree.add(Node::Quote(fixed))];
            let operands = self.tree.list(operands);
            let passed = [self.tree.add(Node::Ref(var)), self.tree.add(Node::Ref(args))];
            let passed = self.tree.list(passed);
            let call = self.tree.add(Node::Intrinsic(Prim::Request(Request::Apply), passed));
            dispatch = if clause.rest.is_some() {
                // A clause with a rest parameter takes its own number of parameters or more.
                let fewer = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Lt), operands));
                self.tree.add(Node::If(fewer, dispatch, call))
            } else {
                let same = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
                self.tree.add(Node::If(same, call, dispatch))
            };
        }
        let operands = [self.tree.add(Node::Ref(args))];
        let operands = self.tree.list(operands);
        let length = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Length), operands));
        let binds = self.tree.list([(count, length)]);
        let counted = self.tree.add(Node::Let(binds, dispatch));
        let binds = self.tree.list(clauses.iter().copied().zip(lambdas));
        let body = self.tree.add(Node::Let(binds, counted));
        let params = self.tree.list(std::iter::empty());
        self.names.describe(case.id, case.name, case.at);
        let fun = self.tree.function(Function { id: case.id, params, optional: 0, refused: 0, rest: Some(args), body });
        Ok(self.tree.add(Node::Lambda(fun)))
    }

    /// Builds the procedure of the `case-lambda` `case` from the lambdas of its clauses.
    ///
    /// The procedure is one lambda. It has a parameter for each parameter of the widest clause. The ones past the narrowest clause are optional, and
    /// it has a rest parameter if any clause has one. So the VM binds the arguments as for any procedure, and it refuses the numbers of arguments
    /// that no clause takes. See `Shape::refused` in the VM.
    ///
    /// The body binds each clause's lambda to a variable. It then finds the number of arguments from the parameters that are unsupplied, and calls the
    /// first clause that takes that number. Each call is a tail call of a local lambda, which a later pass turns into a jump in the same frame.
    ///
    /// For `(case-lambda [(a) x] [(a b c) y] [(a . more) z])` the result is:
    ///
    /// ```text
    /// (lambda (p1 [p2] [p3] . rest)
    ///   (let ([c1 (lambda (a) x)] [c2 (lambda (a b c) y)] [c3 (lambda (a more) z)])
    ///     (if (eq? p2 #<unsupplied>)
    ///         (c1 p1)
    ///         (if (eq? p3 #<unsupplied>)
    ///             (c3 p1 (cons p2 '()))
    ///             (if (null? rest) (c2 p1 p2 p3) (c3 p1 (cons p2 (cons p3 rest))))))))
    /// ```
    fn case(&mut self, case: &CaseLambda<'gc>, vals: &mut Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let lambdas = vals.split_off(vals.len() - case.clauses.len());
        if is_wide(case) {
            return self.wide(case, lambdas);
        }
        let fixed: Vec<usize> = case.clauses.iter().map(|clause| clause.params.len()).collect();
        let (least, most) = (fixed.iter().copied().min().unwrap_or(0), fixed.iter().copied().max().unwrap_or(0));
        let any_rest = case.clauses.iter().any(|clause| clause.rest.is_some());
        let params: Vec<Var> = (0..most).map(|_| self.fresh_var()).collect();
        let rest = if any_rest {
            Some(self.fresh_var())
        } else {
            None
        };
        let clauses: Vec<Var> = case.clauses.iter().map(|_| self.fresh_var()).collect();
        let mut refused = 0u16;
        // The call for exactly `most` arguments, then the tests for the smaller numbers around it, from the largest down.
        let mut dispatch = self.arm(case, &clauses, &params, most, None);
        if let Some(rest) = rest {
            let more = self.arm(case, &clauses, &params, most + 1, Some(rest));
            let operands = [self.tree.add(Node::Ref(rest))];
            let operands = self.tree.list(operands);
            let none = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::IsNull), operands));
            dispatch = self.tree.add(Node::If(none, dispatch, more));
        }
        for count in (least..most).rev() {
            if count > least && chosen(case, count).is_none() {
                refused |= 1 << (count - least - 1);
            }
            let operands = [self.tree.add(Node::Ref(params[count])), self.tree.add(Node::Quote(Value::UNSUPPLIED))];
            let operands = self.tree.list(operands);
            let missing = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
            let arm = self.arm(case, &clauses, &params, count, None);
            dispatch = self.tree.add(Node::If(missing, arm, dispatch));
        }
        let binds = self.tree.list(clauses.iter().copied().zip(lambdas));
        let body = self.tree.add(Node::Let(binds, dispatch));
        let optional = u32::try_from(most - least).map_err(|_| CompileError::TooManyOptional(case.id))?;
        let params = self.tree.list(params);
        self.names.describe(case.id, case.name, case.at);
        let fun = self.tree.function(Function { id: case.id, params, optional, refused, rest, body });
        Ok(self.tree.add(Node::Lambda(fun)))
    }

    /// Builds the call of the clause of `case` that takes `count` arguments. `clauses` are the variables that hold the clauses' lambdas, and `params` are the
    /// parameters of the procedure. With `more`, the call is for any number above the widest clause, and `more` holds the arguments past `params`.
    ///
    /// A clause with a rest parameter gets the arguments past its own parameters as a list. If no clause takes `count` arguments, the VM refuses the
    /// call before this code runs, and the result is a constant.
    fn arm(&mut self, case: &CaseLambda<'gc>, clauses: &[Var], params: &[Var], count: usize, more: Option<Var>) -> Id<'id> {
        let Some(index) = chosen(case, count) else { return self.tree.add(Node::Quote(Value::VOID)) };
        let clause = &case.clauses[index];
        let given = count.min(params.len());
        let mut args: Vec<Id<'id>> = params[..clause.params.len()].iter().map(|&param| self.tree.add(Node::Ref(param))).collect();
        if clause.rest.is_some() {
            let mut list = match more {
                Some(more) => self.tree.add(Node::Ref(more)),
                None => self.tree.add(Node::Quote(Value::NULL)),
            };
            for &param in params[clause.params.len()..given].iter().rev() {
                let operands = [self.tree.add(Node::Ref(param)), list];
                let operands = self.tree.list(operands);
                list = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Cons), operands));
            }
            args.push(list);
        }
        let callee = self.tree.add(Node::Ref(clauses[index]));
        let args = self.tree.list(args);
        self.tree.add(Node::App(callee, args))
    }

    /// Builds the plain lambda for the optional lambda `lambda` from its lowered defaults and body.
    ///
    /// The plain lambda takes the keyword parameters first, in sorted order, and then the positional parameters.
    ///
    /// A parameter with a default is received in a fresh variable. The body is wrapped in a `let` that binds the parameter: to its default if the received value is unsupplied, and to the received value otherwise. These `let`s nest in written order, so a default can refer to earlier parameters.
    ///
    /// For `(lambda (a [b (+ a 1)]) body)` the result is `(lambda (a b0) (let ([b (if (eq? b0 #<unsupplied>) (+ a 1) b0)]) body))`.
    fn optional(&mut self, lambda: &OptionalLambda<'gc>, vals: &mut Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let defaults = lambda.params.iter().filter(|formal| formal.default.is_some()).count();
        let mut ids = vals.split_off(vals.len() - defaults - 1);
        let mut body = ids.pop().expect("a body");
        for var in lambda.params.iter().map(|formal| formal.var).chain(lambda.rest) {
            self.scope.remove(&var);
        }
        // A parameter with a default is received in a fresh variable. Any other parameter is received in its own variable.
        let mut raws = Vec::with_capacity(lambda.params.len());
        for formal in &lambda.params {
            let raw = if formal.default.is_some() {
                self.fresh_var()
            } else {
                formal.var
            };
            raws.push(raw);
        }
        let mut next = defaults;
        for (formal, &raw) in lambda.params.iter().zip(&raws).rev() {
            if formal.default.is_none() {
                continue;
            }
            next -= 1;
            let operands = [self.tree.add(Node::Ref(raw)), self.tree.add(Node::Quote(Value::UNSUPPLIED))];
            let operands = self.tree.list(operands);
            let missing = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
            let given = self.tree.add(Node::Ref(raw));
            let value = self.tree.add(Node::If(missing, ids[next], given));
            let binds = self.tree.list([(formal.var, value)]);
            body = self.tree.add(Node::Let(binds, body));
        }
        let described = described(lambda);
        let shape = CallShape::of(self.mc, &described, lambda.rest.is_some());
        let params: Vec<Var> = keyword::order(self.mc, &described).into_iter().map(|index| raws[index]).collect();
        let optional = u32::try_from(shape.optional).map_err(|_| CompileError::TooManyOptional(lambda.id))?;
        let params = self.tree.list(params);
        self.names.describe(lambda.id, lambda.name, lambda.at);
        let fun = self.tree.function(Function { id: lambda.id, params, optional, refused: 0, rest: lambda.rest, body });
        let plain = self.tree.add(Node::Lambda(fun));
        // Without keywords, the lambda is the whole procedure. With keywords, the lambda is the core. If the lambda is in `keyword_cores`, only the core is returned: the `letrec` or the module definition that binds the procedure builds the keyword procedure around it.
        if shape.keywords.is_empty() || self.keyword_cores.contains(&lambda.id) {
            return Ok(plain);
        }
        let core = self.fresh_var();
        let procedure = self.procedure(&shape, Place::Local(core))?;
        let binds = self.tree.list([(core, plain)]);
        Ok(self.tree.add(Node::Let(binds, procedure)))
    }

    /// Builds a call with keyword arguments from the lowered callee and arguments. `labels` holds the keyword of each argument, or `None` for a positional one. The callee is present only if the call is not `direct`.
    ///
    /// Each value is first bound to a fresh variable, callee first and then the arguments in written order. This fixes the evaluation order, because the call itself may pass the arguments in a different order.
    fn keyword_call(&mut self, labels: Vec<Option<Keyword<'gc>>>, direct: Option<Direct<'gc>>, vals: &mut Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let mc = self.mc;
        let count = labels.len() + usize::from(direct.is_none());
        let mut ids = vals.split_off(vals.len() - count).into_iter();
        let mut binds = Vec::with_capacity(count);
        let mut procedure = None;
        if direct.is_none() {
            let var = self.fresh_var();
            binds.push((var, ids.next().expect("the procedure of an indirect call")));
            procedure = Some(var);
        }
        let (mut keyword_vars, mut positional) = (Vec::new(), Vec::new());
        for (label, id) in labels.into_iter().zip(ids) {
            let var = self.fresh_var();
            binds.push((var, id));
            match label {
                Some(keyword) => keyword_vars.push((keyword, var)),
                None => positional.push(self.tree.add(Node::Ref(var))),
            }
        }
        let call = match (direct, procedure) {
            (Some(direct), _) => self.direct(direct, &keyword_vars, positional)?,
            (None, Some(procedure)) => {
                let mut given: Vec<Keyword<'gc>> = keyword_vars.iter().map(|&(keyword, _)| keyword).collect();
                keyword::sort(mc, &mut given);
                let keywords: Vec<Value<'gc>> = given.iter().map(|keyword| keyword.value(mc)).collect();
                let mut values = self.tree.add(Node::Quote(Value::NULL));
                for keyword in given.iter().rev() {
                    let &(_, var) = keyword_vars.iter().find(|&&(given, _)| given == *keyword).expect("a keyword the call gives");
                    let pair = [self.tree.add(Node::Ref(var)), values];
                    let pair = self.tree.list(pair);
                    values = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Cons), pair));
                }
                let keywords = Node::Quote(Pairs::new(mc).list(&keywords)?);
                let mut all = vec![self.tree.add(Node::Ref(procedure)), self.tree.add(keywords), values];
                all.extend(positional);
                all.push(self.tree.add(Node::Quote(Value::NULL)));
                let all = self.tree.list(all);
                self.tree.add(Node::Intrinsic(Prim::Request(Request::KeywordApply), all))
            }
            (None, None) => unreachable!("an indirect call has its procedure"),
        };
        if binds.is_empty() {
            return Ok(call);
        }
        let binds = self.tree.list(binds);
        Ok(self.tree.add(Node::Let(binds, call)))
    }

    /// Scans the whole expression once. The scan finds the highest variable number and lambda ID in use, so that fresh ones do not collide. It also records the keyword procedures that `letrec` forms bind.
    fn scan(&mut self) {
        if self.scanned {
            return;
        }
        self.scanned = true;
        let (mut vars, mut lambdas) = (0, 0);
        let (mut keyworded, mut assigned) = (Vec::new(), HashSet::default());
        let mut todo = vec![self.root];
        while let Some(core) = todo.pop() {
            match core {
                Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) | Core::Continue(..) => {}
                Core::Loop(label, body) | Core::Block(label, body) => {
                    vars = vars.max(label.0.saturating_add(1));
                    todo.push(body);
                }
                Core::Break(_, value, _) => todo.push(value),
                Core::Unfolded(unfolded) => todo.push(&unfolded.body),
                Core::Guard(guard) => {
                    vars = vars.max(guard.var.0.saturating_add(1));
                    todo.extend([&guard.body, &guard.handler]);
                }
                Core::SetGlobal(_, value, _) => todo.push(value),
                Core::If(test, then, other) => todo.extend([&**test, &**then, &**other]),
                Core::Switch(index, arms, other) => {
                    todo.push(index);
                    todo.extend(arms.iter());
                    todo.push(other);
                }
                Core::Let(binds, body) | Core::Letrec(binds, body) => {
                    for (var, init) in binds {
                        vars = vars.max(var.0.saturating_add(1));
                        todo.push(init);
                        if let (Core::Letrec(..), Core::OptionalLambda(lambda)) = (core, init)
                            && lambda.params.iter().any(|formal| formal.keyword.is_some())
                        {
                            keyworded.push((*var, lambda));
                        }
                    }
                    todo.push(body);
                }
                Core::Set(place, value) => {
                    if let Place::Local(var) = place {
                        assigned.insert(*var);
                    }
                    todo.push(value);
                }
                Core::App(function, args, _) => {
                    todo.push(function);
                    todo.extend(args);
                }
                Core::Lambda(lambda) => {
                    lambdas = lambdas.max(lambda.id.saturating_add(1));
                    for var in lambda.params.iter().chain(&lambda.rest) {
                        vars = vars.max(var.0.saturating_add(1));
                    }
                    todo.push(&lambda.body);
                }
                Core::CaseLambda(case) => {
                    lambdas = lambdas.max(case.id.saturating_add(1));
                    for clause in &case.clauses {
                        lambdas = lambdas.max(clause.id.saturating_add(1));
                        for var in clause.params.iter().chain(&clause.rest) {
                            vars = vars.max(var.0.saturating_add(1));
                        }
                        todo.push(&clause.body);
                    }
                }
                Core::OptionalLambda(lambda) => {
                    lambdas = lambdas.max(lambda.id.saturating_add(1));
                    for formal in &lambda.params {
                        vars = vars.max(formal.var.0.saturating_add(1));
                        todo.extend(&formal.default);
                    }
                    if let Some(rest) = lambda.rest {
                        vars = vars.max(rest.0.saturating_add(1));
                    }
                    todo.push(&lambda.body);
                }
                Core::Intrinsic(_, args, _) | Core::ApplyIntrinsic(_, args, _) => todo.extend(args),
                Core::KeywordApp(function, args, _) => {
                    todo.push(function);
                    todo.extend(args.iter().map(|arg| &arg.value));
                }
            }
        }
        self.max_var = self.max_var.max(vars);
        self.max_lambda = self.max_lambda.max(lambdas);
        for (var, lambda) in keyworded {
            if assigned.contains(&var) {
                continue;
            }
            let core = self.fresh_var();
            let shape = CallShape::of(self.mc, &described(lambda), lambda.rest.is_some());
            self.keyword_procedures.insert(var, (core, shape));
            self.keyword_cores.insert(lambda.id);
        }
    }

    /// Allocates a variable that the expression does not use.
    fn fresh_var(&mut self) -> Var {
        self.scan();
        let var = Var(self.max_var);
        self.max_var = self.max_var.checked_add(1).expect("fewer than 2^32 variables");
        self.bound.insert(var);
        var
    }

    /// Allocates a lambda ID that the expression does not use.
    fn fresh_lambda(&mut self) -> u32 {
        self.scan();
        let id = self.max_lambda;
        self.max_lambda = self.max_lambda.checked_add(1).expect("fewer than 2^32 lambdas");
        self.lambdas.insert(id);
        id
    }

    /// Returns the site of code at `at`, inside code at `site`. A position whose source is a string is a line of the file of an
    /// unfolded call. Its site is part of the inlined call that `site` is part of. See [`Core::Unfolded`].
    fn site(&mut self, at: Position<'gc>, site: u32) -> u32 {
        if SyntaxSource::of(at.source).is_some() {
            return self.names.sites.add(at);
        }
        let inlined = self.names.sites.get(site).map_or(0, |site| site.inlined);
        self.names.sites.add_in(at, inlined)
    }

    /// Records `unfolded`, the body of the call at `site`, as an inlined call. Returns the site of its body, as
    /// [`Lower::expand_from`] does for a template that it expands.
    fn unfolded(&mut self, unfolded: &Unfolded<'gc>, site: u32) -> Result<u32, CompileError> {
        let inlined = self.names.sites.inline(unfolded.name, site);
        Ok(match unfolded.origin {
            // A position whose source is a string holds a line number in `offset`, not a byte offset.
            Some((file, line)) => self.names.sites.add_in(Position { source: file, offset: line }, inlined),
            None => match self.names.sites.get(site) {
                Some(call) => self.names.sites.add_in(call.at, inlined),
                None => 0,
            },
        })
    }

    /// Inlines a call of `import` with the lowered arguments `args`, using the template `inline`.
    ///
    /// Unless the template is a thin wrapper, the call is recorded as an inlined call. An error in the expansion then has a traceback entry with the imported procedure's name. The entry shows the line of the failing operation if the template knows it, and the position of the call otherwise.
    fn expand(&mut self, import: Import<'gc>, inline: &'gc Inline, args: Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let strings = Strings::new(self.mc);
        let name = Symbols::of_arena(self.mc)?.intern_str(&strings, import.name).map_err(|_| CompileError::OutOfMemory)?.value(self.mc);
        self.expand_from(Some(name), Slots::Of(import), inline, args)
    }

    /// Inlines a call of the module's own procedure in variable `slot`, which has `count` lowered arguments on top of `vals`.
    ///
    /// Without `closure`, the call is the template's expansion. With it, the callee is lowered below the arguments, and the expansion runs
    /// only if the callee is that closure. Otherwise the variable was assigned, and the call goes ahead:
    ///
    /// ```text
    /// (f a)   =>   (let ((g f) (x a)) (if (eq? g 'closure) body[x] (g x)))
    /// ```
    ///
    /// The expansion is recorded with the plain call in `plain`.
    fn own_call(&mut self, slot: u32, closure: Option<Value<'gc>>, count: usize, vals: &mut Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let unit = self.unit.expect("a call of an own procedure is in a module");
        let (inline, _) = unit.own_inline(slot, count).expect("the call could be inlined when its tasks were made");
        let reads = inline.slots().map(|read| (read, unit.place(read), unit.constant(read))).collect();
        let args = vals.split_off(vals.len() - count);
        let name = self.slot_name(slot);
        let Some(closure) = closure else {
            // The plain call shares the argument nodes with the expansion. Only a template reads it.
            let callee = self.read_node(unit.place(slot));
            let callee = self.tree.add(callee);
            let call_args = self.tree.list(args.iter().copied());
            let call = self.tree.add(Node::App(callee, call_args));
            let expansion = self.expand_from(name, Slots::Own(reads), inline, args)?;
            self.plain.insert(expansion, call);
            return Ok(expansion);
        };
        let callee = vals.pop().expect("the callee of a guarded call is lowered");
        let callee_var = self.fresh_var();
        let mut binds = vec![(callee_var, callee)];
        let mut held = Vec::with_capacity(args.len());
        for arg in args {
            let var = self.fresh_var();
            binds.push((var, arg));
            held.push(var);
        }
        let expansion_args = held.iter().map(|&var| self.tree.add(Node::Ref(var))).collect();
        let expansion = self.expand_from(name, Slots::Own(reads), inline, expansion_args)?;
        let function = self.tree.add(Node::Ref(callee_var));
        let expected = self.tree.add(Node::Quote(closure));
        let operands = self.tree.list([function, expected]);
        let test = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
        let function = self.tree.add(Node::Ref(callee_var));
        let call_args: Vec<Id<'id>> = held.iter().map(|&var| self.tree.add(Node::Ref(var))).collect();
        let call_args = self.tree.list(call_args);
        let call = self.tree.add(Node::App(function, call_args));
        let guard = self.tree.add(Node::If(test, expansion, call));
        self.plain.insert(guard, call);
        let binds = self.tree.list(binds);
        Ok(self.tree.add(Node::Let(binds, guard)))
    }

    /// Expands `inline` for a call with the lowered arguments `args`. `slots` says how the template's reads of module variables are built.
    /// The call is recorded as an inlined call of the procedure `name`, so that a traceback shows it. A call of an import's thin wrapper is
    /// not recorded, and neither is a call without a name. A procedure of the module itself is always recorded, so that none of the
    /// program's own procedures goes missing from a traceback.
    fn expand_from(&mut self, name: Option<Value<'gc>>, slots: Slots<'gc>, inline: &Inline, args: Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let mc = self.mc;
        if inline.needs_vars() {
            self.scan();
        }
        let call = self.tree.current();
        let mut lines = None;
        let recorded = matches!(slots, Slots::Own(_)) || !inline.is_wrapper();
        if recorded
            && let Some(name) = name
        {
            let strings = Strings::new(mc);
            let inlined = self.names.sites.inline(name, call);
            let (site, file) = match inline.origin() {
                // A position whose source is a string holds a line number in `offset`, not a byte offset.
                Some((file, line)) => {
                    let file = string::from_str(&strings, file).map_err(|_| CompileError::OutOfMemory)?.value();
                    (self.names.sites.add_in(Position { source: file, offset: line }, inlined), Some(file))
                }
                None => match self.names.sites.get(call) {
                    Some(site) => (self.names.sites.add_in(site.at, inlined), None),
                    None => (0, None),
                },
            };
            self.tree.at(site);
            lines = file.map(|file| Lines { sites: &mut self.names.sites, file, inlined, definition: site, last: (0, site) });
        }
        let mut build = Build { mc, slots, tree: self.tree, bound: &mut self.bound, max_var: &mut self.max_var, lines, failed: false };
        let id = inline.expand(&mut build, args);
        if build.failed {
            return Err(CompileError::OutOfMemory);
        }
        self.tree.at(call);
        Ok(id)
    }

    /// Returns the name of module variable `slot`, if the module records one.
    fn slot_name(&self, slot: u32) -> Option<Value<'gc>> {
        self.slot_names?.get(self.mc, slot as usize)
    }

    fn reserve_var(&mut self, var: Var) -> Result<(), CompileError> {
        if !self.bound.insert(var) {
            return Err(CompileError::Rebound(var));
        }
        self.max_var = self.max_var.max(var.0.saturating_add(1));
        Ok(())
    }

    fn check_bound(&self, var: Var) -> Result<(), CompileError> {
        if !self.scope.contains(&var) {
            return Err(CompileError::Unbound(var));
        }
        Ok(())
    }
}

/// Returns whether `case` is wide: its widest clause, with a rest parameter if any clause has one, needs more parameter registers than a frame has.
/// The compiler then builds its procedure in another way. See `Lower::wide`.
fn is_wide(case: &CaseLambda<'_>) -> bool {
    let most = case.clauses.iter().map(|clause| clause.params.len()).max().unwrap_or(0);
    let any_rest = case.clauses.iter().any(|clause| clause.rest.is_some());
    most + usize::from(any_rest) > usize::from(MAX_PARAMS)
}

/// Returns the index of the first clause of `case` that takes `count` arguments.
fn chosen(case: &CaseLambda<'_>, count: usize) -> Option<usize> {
    case.clauses.iter().position(|clause| clause.params.len() == count || (clause.rest.is_some() && clause.params.len() <= count))
}

/// Returns the keyword and optionality of each parameter of `lambda`, in the order written.
fn described<'gc>(lambda: &OptionalLambda<'gc>) -> Vec<keyword::Param<'gc>> {
    lambda.params.iter().map(|formal| keyword::Param { keyword: formal.keyword, optional: formal.default.is_some() }).collect()
}

/// The expansion of a module-variable read in an inline template.
enum Slots<'gc> {
    /// The current value of the variable in the module that exports the import.
    Of(Import<'gc>),
    /// The struct's type object. It is the only module variable that the template of a struct procedure reads.
    Kind(Value<'gc>),
    /// A read of the variable of the module being compiled, through the place given for each slot that the template reads. A variable
    /// whose value is a known constant, such as a struct type, comes with that value.
    Own(Vec<(u32, Place, Option<Value<'gc>>)>),
}

/// Builds the expansion of an inline template as `L1` nodes.
struct Build<'x, 'id, 'gc> {
    mc: &'x Mutation<'gc>,
    slots: Slots<'gc>,
    tree: &'x mut L1<'id, 'gc>,
    bound: &'x mut HashSet<Var>,
    max_var: &'x mut u32,
    /// Assigns source lines to the operations of a recorded inlined call. It is `None` for a call that is not recorded, and the whole expansion then keeps the position of the call.
    lines: Option<Lines<'x, 'gc>>,
    /// Whether a string constant of the template could not be made, for lack of memory.
    failed: bool,
}

/// Creates the source sites for the operations of one inlined call. Each site holds a line in the file that defines the procedure.
struct Lines<'x, 'gc> {
    sites: &'x mut Sites<'gc>,
    /// The name of the file that defines the procedure, as a string value.
    file: Value<'gc>,
    /// The number of the inlined call that these sites belong to.
    inlined: u32,
    /// The site for the line where the procedure's definition starts. An operation whose own line is unknown uses this site.
    definition: u32,
    /// The line and the site of the most recently created site. The next operation on the same line reuses it.
    last: (u32, u32),
}

impl<'id, 'gc> Target<'gc> for Build<'_, 'id, 'gc> {
    type Expr = Id<'id>;

    fn line(&mut self, line: u32) {
        let Some(lines) = &mut self.lines else { return };
        let site = if line == 0 {
            lines.definition
        } else if line == lines.last.0 {
            lines.last.1
        } else {
            let site = lines.sites.add_in(Position { source: lines.file, offset: line }, lines.inlined);
            lines.last = (line, site);
            site
        };
        self.tree.at(site);
    }

    fn fresh(&mut self) -> Var {
        let var = Var(*self.max_var);
        *self.max_var = self.max_var.checked_add(1).expect("fewer than 2^32 variables");
        self.bound.insert(var);
        var
    }

    fn quote(&mut self, value: Value<'gc>) -> Id<'id> {
        self.tree.add(Node::Quote(value))
    }

    fn text(&mut self, text: &str) -> Id<'id> {
        let made = string::from_str(&Strings::new(self.mc), text);
        if made.is_err() {
            self.failed = true;
        }
        let value = made.map_or(Value::FALSE, |made| made.value());
        self.tree.add(Node::Quote(value))
    }

    fn symbol(&mut self, name: &str, keyword: bool) -> Id<'id> {
        let value = interned(self.mc, name, keyword);
        if value.is_none() {
            self.failed = true;
        }
        self.tree.add(Node::Quote(value.unwrap_or(Value::FALSE)))
    }

    fn local(&mut self, var: Var) -> Id<'id> {
        self.tree.add(Node::Ref(var))
    }

    fn slot(&mut self, slot: u32) -> Id<'id> {
        let value = match self.slots {
            Slots::Of(import) => import.variable(self.mc, slot).expect("a template expands only when its module's variables are defined"),
            Slots::Kind(kind) => kind,
            Slots::Own(ref reads) => {
                // A struct type or a variant without fields is a constant.
                if let Some(&(_, _, Some(value))) = reads.iter().find(|&&(read, _, _)| read == slot) {
                    return self.tree.add(Node::Quote(value));
                }
                let checked = reads.iter().any(|&(read, place, _)| read == slot && matches!(place, Place::Slot { checked: true, .. }));
                let op = if checked {
                    SlotOp::LoadChecked
                } else {
                    SlotOp::Load
                };
                let none = self.tree.list([]);
                return self.tree.add(Node::Intrinsic(Prim::Slot(op, slot), none));
            }
        };
        self.tree.add(Node::Quote(value))
    }

    fn bind(&mut self, binds: Vec<(Var, Id<'id>)>, body: Id<'id>) -> Id<'id> {
        let binds = self.tree.list(binds);
        self.tree.add(Node::Let(binds, body))
    }

    fn branch(&mut self, test: Id<'id>, then: Id<'id>, other: Id<'id>) -> Id<'id> {
        self.tree.add(Node::If(test, then, other))
    }

    fn switch(&mut self, index: Id<'id>, arms: Vec<Id<'id>>, other: Id<'id>) -> Id<'id> {
        let arms = self.tree.list(arms);
        self.tree.add(Node::Switch(index, arms, other))
    }

    fn guard(&mut self, var: Var, traced: bool, body: Id<'id>, handler: Id<'id>) -> Id<'id> {
        self.tree.add(Node::Guard(var, traced, body, handler))
    }

    fn prim(&mut self, prim: Prim, args: Vec<Id<'id>>) -> Id<'id> {
        let args = self.tree.list(args);
        self.tree.add(Node::Intrinsic(prim, args))
    }

    fn apply(&mut self, prim: Prim, args: Vec<Id<'id>>) -> Id<'id> {
        let args = self.tree.list(args);
        self.tree.add(Node::ApplyIntrinsic(prim, args))
    }

    fn call(&mut self, function: Id<'id>, args: Vec<Id<'id>>) -> Id<'id> {
        let args = self.tree.list(args);
        self.tree.add(Node::App(function, args))
    }

    fn procedures(&mut self, _: Vec<(Var, Vec<Var>, Id<'id>)>, _: Id<'id>) -> Id<'id> {
        unreachable!("a template that holds procedures is unfolded before lowering, not inlined")
    }

    fn is_constant(&self, expr: &Id<'id>) -> bool {
        matches!(self.tree[*expr], Node::Quote(_))
    }

    fn copy(&mut self, expr: &Id<'id>) -> Id<'id> {
        let node = self.tree[*expr];
        self.tree.add(node)
    }
}
