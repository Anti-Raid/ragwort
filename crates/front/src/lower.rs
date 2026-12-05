//! Pass 1 (`Core -> L0`): Validates the input AST structure, resolves top-level bindings and imports,
//! and lowers module-level variable references (`Place::Slot`) into explicit slot access primitives.
//! Optional and keyword lambdas, keyword calls and `case-lambda` stay as written. The `params` pass expands them.
//!
//! # Loops
//!
//! A [`Core::Loop`] is lowered to forms that `L0` already has. The loop becomes a local procedure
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
//! A call of `call/cc` with a lambda stays a call. The [`escapes`](crate::auxopts::escapes) pass can make a block of it later.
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
//! The code of `rest` is then not guarded, so a raise there does not reach the handler.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::symbol::Keyword;
use ragwort_types::syntax::{SyntaxSource, SyntaxSpan};
use ragwort_types::vector::AnyVector;

use crate::hash::{HashMap, HashSet};
use crate::ir::l0::{self, Call, Clause, Fun, Id, L0, Node};
use crate::ir::{Origins, Supply};
use crate::module::{Binding, Import, Unit};
use crate::{CaseLambda, CompileError, Core, GlobalError, Lambda, OptionalLambda, Place, Position, Prim, SlotOp, Var};

/// Lowers the input `core` AST into the IR `tree`, returning the lowered root node ID and a
/// fresh `Supply` configured for subsequent variable and lambda identifier allocations.
///
/// Implemented iteratively using explicit work and value stacks, preventing machine stack
/// overflow regardless of expression nesting depth.
pub(crate) fn lower<'id, 'gc>(
    mc: &Mutation<'gc>,
    tree: &mut L0<'id, 'gc>,
    core: &Core<'gc>,
    names: &mut Origins<'gc>,
    slot_names: Option<AnyVector<'gc>>,
    unit: Option<&Unit<'_, 'gc>>,
) -> Result<(Id<'id>, Supply, Vec<Call<'id, 'gc>>), CompileError> {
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
        loops: HashMap::default(),
        hidden: Vec::new(),
        calls: Vec::new(),
        blocks: HashSet::default(),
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
                if let Some(leaf) = pass.enter(core, &mut then)? {
                    vals.push(pass.tree.add(leaf));
                }
                todo.extend(then.drain(..).rev().map(|task| (task, site)));
            }
            Task::Scope(binds) => pass.scope.extend(binds.iter().map(|&(var, _)| var)),
            Task::Bind(var) => {
                pass.scope.insert(var);
            }
            Task::Called(callee) => {
                let at = *vals.last().expect("the call is lowered");
                pass.calls.push(Call { at, callee });
            }
            Task::Optional(lambda) => {
                let id = pass.optional(lambda, &mut vals);
                vals.push(id);
            }
            Task::Clause(clause) => pass.clause(clause),
            Task::Case(case) => {
                let id = pass.case(case, &mut vals);
                vals.push(id);
            }
            Task::Keyword(labels) => {
                let id = pass.keyword_call(labels, &mut vals);
                vals.push(id);
            }
            Task::Make(core) => {
                let node = pass.make(core, &mut vals)?;
                vals.push(pass.tree.add(node));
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
            Task::Blocked(label) => {
                pass.loops.remove(&label);
                pass.blocks.remove(&label);
            }
            Task::Frame(true) => pass.hidden.push(std::mem::take(&mut pass.loops)),
            Task::Frame(false) => pass.loops = pass.hidden.pop().expect("a lambda in a loop hid the loops"),
            Task::Guarded(true) => pass.guards += 1,
            Task::Guarded(false) => pass.guards -= 1,
        }
    }
    let supply = Supply { next_var: pass.max_var, next_lambda: pass.max_lambda };
    Ok((vals.pop().expect("the root's lowered"), supply, pass.calls))
}

/// Returns the lambda that the lowered form `root` stores in module variable `slot`, or `None` if `root` does not define `slot` as a lambda.
///
/// A plain definition is a store of the lambda. The definition of a keyword procedure is a `let` whose first binding stores the core lambda, so that binding is checked too.
pub(crate) fn defined<'id>(tree: &L0<'id, '_>, root: Id<'id>, slot: u32) -> Option<Fun<'id>> {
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
    /// Lists the call that was just lowered as a call of a module variable or an import. See [`Call`].
    Called(l0::Callee<'gc>),
    /// Introduces the bindings of a `let` expression into the active lexical scope for its body.
    Scope(&'c [(Var, Core<'gc>)]),
    /// Brings one parameter of an optional lambda into scope.
    Bind(Var),
    /// Builds the [`Node::OptionalLambda`] of an optional lambda. Runs after its defaults and body are lowered.
    Optional(&'c OptionalLambda<'gc>),
    /// Ends the scope of one clause of a `case-lambda`. Runs after the clause's body is lowered.
    Clause(&'c Lambda<'gc>),
    /// Builds the lambda of a `case-lambda`, with a clause for each clause. Runs after every clause's body is lowered.
    Case(&'c CaseLambda<'gc>),
    /// Builds the [`Node::KeywordApp`] of a call with keyword arguments. Runs after the callee and the arguments are lowered.
    ///
    /// The list has one entry per argument, in written order: the argument's keyword, or `None` for a positional argument.
    Keyword(Vec<Option<Keyword<'gc>>>),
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

/// Returns the error for a jump to `label` at `span` that is in a place where it cannot be.
fn jump<'gc>(label: Var, span: SyntaxSpan<'gc>) -> CompileError {
    CompileError::Jump { label, start: span.start(), end: span.end() }
}

/// Builds the error `kind` for the module-level name at `span`.
fn global_error(kind: GlobalError, span: SyntaxSpan<'_>) -> CompileError {
    CompileError::Global { kind, start: span.start(), end: span.end() }
}

struct Lower<'t, 'id, 'gc> {
    mc: &'t Mutation<'gc>,
    /// The whole expression being lowered. It is scanned once, the first time lowering needs a fresh variable.
    root: &'t Core<'gc>,
    scanned: bool,
    tree: &'t mut L0<'id, 'gc>,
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
    /// The loops whose bodies are being lowered, by label. The value is how the loop itself goes on when it ends, which is where a `Break` of it goes.
    loops: HashMap<Var, Exit>,
    /// The values of `loops` set aside while lambdas inside loops are lowered, innermost last. See [`Task::Frame`].
    hidden: Vec<HashMap<Var, Exit>>,
    /// The calls whose callees name a module variable or an import, in the order they were lowered.
    calls: Vec<Call<'id, 'gc>>,
    /// The labels in `loops` that are blocks. A `Continue` cannot name them.
    blocks: HashSet<Var>,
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
            // A loop or a block is a statement of its own body. Its value is used, so no jump inside it can leave an outer loop or block.
            Core::Loop(..) | Core::Block(..) => {
                self.statement(core, then);
                return Ok(None);
            }
            // A jump that is reached here is in a part that is evaluated for its value, or in no loop at all.
            Core::Break(label, _, span) | Core::Continue(label, span) => return Err(jump(*label, *span)),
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
                then.push(Task::Expr(value));
            }
            Core::App(function, args, _) => {
                let named = self.named(function)?;
                then.push(Task::Expr(function));
                all(args, then);
                if let Some(named) = named {
                    then.extend([Task::Make(core), Task::Called(named)]);
                    return Ok(None);
                }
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
                let named = self.named(function)?;
                then.push(Task::Expr(function));
                then.extend(args.iter().map(|arg| Task::Expr(&arg.value)));
                then.push(Task::Keyword(labels));
                then.extend(named.map(Task::Called));
                return Ok(None);
            }
            Core::CaseLambda(case) => {
                if !self.lambdas.insert(case.id) {
                    return Err(CompileError::SameLambda(case.id));
                }
                self.max_lambda = self.max_lambda.max(case.id.saturating_add(1));
                let framed = !self.loops.is_empty();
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
                    then.push(Task::Clause(clause));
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

    /// Constructs the lowered L0 node for `core` by popping its lowered child IDs from `vals`, and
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
                    made.push((*var, id));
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
                // An unnamed lambda takes the name of the module variable that it defines. The lambda of a keyword procedure becomes its
                // core, so it takes the name of the core's variable.
                let unnamed = match &**value {
                    Core::Lambda(lambda) if lambda.name.is_none() => Some(lambda.id),
                    Core::OptionalLambda(lambda) if lambda.name.is_none() => Some(lambda.id),
                    Core::CaseLambda(case) if case.name.is_none() => Some(case.id),
                    _ => None,
                };
                let mut named = *slot;
                if let Core::OptionalLambda(lambda) = &**value
                    && lambda.params.iter().any(|formal| formal.keyword.is_some())
                    && let Some((core, _, _)) = self.unit.and_then(|unit| unit.keyword_definition(*slot))
                {
                    named = core;
                }
                if let Some(id) = unnamed
                    && let Some(name) = self.slot_name(named)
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
                Node::Lambda(self.tree.lambda(lambda.id, Clause { params, optional: lambda.optional, rest: lambda.rest, body }))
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

    /// Returns whether `core` is a form that can hold a `Break` or a `Continue` as a statement. See [`Core::Loop`].
    fn jumps(&self, core: &Core<'_>) -> bool {
        matches!(core, Core::If(..) | Core::Switch(..) | Core::Let(..) | Core::Letrec(..) | Core::Loop(..) | Core::Block(..) | Core::Break(..) | Core::Continue(..) | Core::Guard(_))
    }

    /// Lowers `core`, a loop or a block whose value is used. The loops and blocks around it are hidden while it is lowered.
    fn statement<'c>(&mut self, core: &'c Core<'gc>, then: &mut Vec<Task<'c, 'gc>>) {
        if self.loops.is_empty() {
            then.push(Task::Tail(core, Exit::Return));
        } else {
            then.extend([Task::Frame(true), Task::Tail(core, Exit::Return), Task::Frame(false)]);
        }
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
    fn procedure_of(&mut self, params: crate::ir::l0::Span<'id, Var>, body: Id<'id>) -> Id<'id> {
        let id = self.fresh_lambda();
        let fun = self.tree.lambda(id, Clause { params, optional: 0, rest: None, body });
        self.tree.add(Node::Lambda(fun))
    }

    fn import_node(&mut self, import: Import<'gc>) -> Result<Node<'id, 'gc>, CompileError> {
        import_node(self.mc, self.tree, import)
    }


    /// Returns the module-level binding of `name`. Returns an unbound-name error located at `span` if the module has no such binding.
    fn global(&self, name: Value<'gc>, span: SyntaxSpan<'gc>) -> Result<Binding<'gc>, CompileError> {
        self.unit.and_then(|unit| unit.binding(name)).ok_or_else(|| global_error(GlobalError::Unbound, span))
    }

    /// Returns what `function`, the callee expression of a call, names, if it names a variable of this module or an import.
    fn named(&self, function: &Core<'gc>) -> Result<Option<l0::Callee<'gc>>, CompileError> {
        Ok(match function {
            Core::Ref(Place::Slot { slot, .. }) => Some(l0::Callee::Variable(*slot)),
            Core::Import(import) => Some(l0::Callee::Import(*import)),
            Core::Global(name, span) => match self.global(*name, *span)? {
                Binding::Slot(slot) => Some(l0::Callee::Variable(slot)),
                Binding::Import(import) => Some(l0::Callee::Import(import)),
            },
            _ => None,
        })
    }

    /// Builds the [`Node::OptionalLambda`] of `lambda` from its lowered defaults and body.
    fn optional(&mut self, lambda: &OptionalLambda<'gc>, vals: &mut Vec<Id<'id>>) -> Id<'id> {
        let defaults = lambda.params.iter().filter(|formal| formal.default.is_some()).count();
        let mut ids = vals.split_off(vals.len() - defaults - 1).into_iter();
        let body = ids.next_back().expect("a body");
        for var in lambda.params.iter().map(|formal| formal.var).chain(lambda.rest) {
            self.scope.remove(&var);
        }
        let mut formals = Vec::with_capacity(lambda.params.len());
        for formal in &lambda.params {
            let default = if formal.default.is_some() {
                ids.next()
            } else {
                None
            };
            formals.push(l0::Formal { keyword: formal.keyword, default });
        }
        let (params, formals) = (self.tree.list(lambda.params.iter().map(|formal| formal.var)), self.tree.list(formals));
        self.names.describe(lambda.id, lambda.name, lambda.at);
        let fun = self.tree.lambda(lambda.id, Clause { params, optional: 0, rest: lambda.rest, body });
        self.tree.add(Node::OptionalLambda(fun, formals))
    }

    /// Ends the scope of `clause`, a clause of a `case-lambda`. Its lowered body stays on the stack for [`Lower::case`].
    fn clause(&mut self, clause: &Lambda<'gc>) {
        for var in clause.params.iter().chain(&clause.rest) {
            self.scope.remove(var);
        }
    }

    /// Builds the lambda of `case` from the lowered bodies of its clauses. It is one function with a clause for each clause.
    fn case(&mut self, case: &CaseLambda<'gc>, vals: &mut Vec<Id<'id>>) -> Id<'id> {
        let bodies = vals.split_off(vals.len() - case.clauses.len());
        let mut clauses = Vec::with_capacity(bodies.len());
        for (clause, body) in case.clauses.iter().zip(bodies) {
            let params = self.tree.list(clause.params.iter().copied());
            clauses.push(Clause { params, optional: 0, rest: clause.rest, body });
        }
        self.names.describe(case.id, case.name, case.at);
        let clauses = self.tree.list(clauses);
        let fun = self.tree.function(l0::Function { id: case.id, clauses });
        self.tree.add(Node::Lambda(fun))
    }

    /// Builds the [`Node::KeywordApp`] of a call from its lowered callee and arguments. `labels` holds the keyword of each argument,
    /// or `None` for a positional one.
    fn keyword_call(&mut self, labels: Vec<Option<Keyword<'gc>>>, vals: &mut Vec<Id<'id>>) -> Id<'id> {
        let mut ids = vals.split_off(vals.len() - labels.len() - 1).into_iter();
        let callee = ids.next().expect("the callee of a keyword call");
        let mut args = Vec::with_capacity(labels.len());
        for (keyword, value) in labels.into_iter().zip(ids) {
            args.push(l0::Labeled { keyword, value });
        }
        let args = self.tree.list(args);
        self.tree.add(Node::KeywordApp(callee, args))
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

    /// Scans the whole expression once. The scan finds the highest variable number and lambda ID in use, so that fresh ones do not collide.
    fn scan(&mut self) {
        if self.scanned {
            return;
        }
        self.scanned = true;
        let (mut vars, mut lambdas) = (0, 0);
        let mut todo = vec![self.root];
        while let Some(core) = todo.pop() {
            match core {
                Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) | Core::Continue(..) => {}
                Core::Loop(label, body) | Core::Block(label, body) => {
                    vars = vars.max(label.0.saturating_add(1));
                    todo.push(body);
                }
                Core::Break(_, value, _) => todo.push(value),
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
                    }
                    todo.push(body);
                }
                Core::Set(_, value) => todo.push(value),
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
    /// inlined call. Its site is part of the inlined call that `site` is part of.
    fn site(&mut self, at: Position<'gc>, site: u32) -> u32 {
        if SyntaxSource::of(at.source).is_some() {
            return self.names.sites.add(at);
        }
        let inlined = self.names.sites.get(site).map_or(0, |site| site.inlined);
        self.names.sites.add_in(at, inlined)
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

/// Builds the node for a reference to `import`. The node is a constant if the exporting module never assigns the variable, and a read of the variable otherwise.
pub(crate) fn import_node<'id, 'gc>(mc: &Mutation<'gc>, tree: &mut L0<'id, 'gc>, import: Import<'gc>) -> Result<Node<'id, 'gc>, CompileError> {
    let reference = import.reference(mc).map_err(CompileError::Import)?;
    Ok(match &reference {
        Core::Quote(value) => Node::Quote(*value),
        Core::Intrinsic(prim, args, _) => {
            let mut ids = Vec::with_capacity(args.len());
            for arg in args {
                let Core::Quote(value) = arg else { unreachable!("a module variable is read with constant operands") };
                ids.push(tree.add(Node::Quote(*value)));
            }
            Node::Intrinsic(*prim, tree.list(ids))
        }
        _ => unreachable!("an import is a constant or a read of its module's variable"),
    })
}
