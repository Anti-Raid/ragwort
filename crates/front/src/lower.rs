//! Pass 1 (`Core -> L0`): Validates the input AST, resolves top-level bindings and imports,
//! and lowers module variable references (`Place::Slot`) into explicit slot-access primitives.
//! Optional/keyword lambdas, keyword calls, and `case-lambda` are preserved for the `params` pass.
//!
//! # Loops
//!
//! A [`Core::Loop`] lowers to a tail-recursive `letrec` procedure of its loop variables:
//!
//! ```text
//! (loop L ((x init)) body)   =>   (letrec ((L (lambda (x) body' (L x)))) (L init))
//! (continue L)               =>   (L x)
//! (continue L v)             =>   (let ((t v)) (L t))
//! (break L)                  =>   #<void>, returning from the loop procedure
//! ```
//!
//! When a `let` initializer may contain a `Break` or `Continue`, the rest of the `let` is lifted
//! into a local *join* procedure called on normal completion:
//!
//! ```text
//! (let ((x (if c (break L) 1))) rest)   =>   (let ((j (lambda (x) rest'))) (if c #<void> (j 1)))
//! ```
//!
//! Because all generated calls are tail calls to local procedures, contification lowers them into
//! direct jumps in the enclosing frame with no closure allocation or frame push.
//!
//! # Receives
//!
//! A [`Core::Receive`] binds its variables without a lambda, so jumps in its body stay in the frame. The producer goes in a thunk
//! that the compiler can open later, as it opens the producer of `call-with-values`:
//!
//! ```text
//! (receive (a b) producer body)   =>   (let ((t (take-values 2 (lambda () producer)))) (let ((a (taken t 0)) (b (taken t 1))) body))
//! ```
//!
//! # Blocks
//!
//! A [`Core::Block`] needs no wrapper procedure; its body is lowered in place and `Break` targets
//! the block's result continuation directly:
//!
//! ```text
//! (+ 1 (block B (let ((x (if c (break B 5) 1))) rest)))
//!     =>   (+ 1 (let ((j (lambda (x) rest'))) (if c 5 (j 1))))
//! ```
//!
//! Calls to `call/cc` remain calls here; [`escapes`](crate::auxopts::escapes) converts non-escaping
//! ones into blocks later.
//!
//! # Guards
//!
//! A [`Core::Guard`] in statement position lowers both its body and handler with the enclosing exit
//! continuation. Calls to a join or loop procedure from inside deeper guards are wrapped in
//! [`Node::Outside`] with the count of exited guards so code after the jump is not guarded:
//!
//! ```text
//! (let ((x (guard e (if c (break L) 1) h))) rest)
//!     =>   (let ((j (lambda (x) rest'))) (guard e (if c #<void> (outside 1 (j 1))) (j h)))
//! ```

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
/// Also returns the calls of module variables and imports, and the reads of imports that are constants. A read is listed as a
/// [`Call`] whose node is the [`Node::Quote`] of the import's value.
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
) -> Result<(Id<'id>, Supply, Vec<Call<'id, 'gc>>, Vec<Call<'id, 'gc>>), CompileError> {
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
        imported: Vec::new(),
        blocks: HashSet::default(),
        guards: 0,
        depths: HashMap::default(),
        variables: HashMap::default(),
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
                    let id = pass.tree.add(leaf);
                    if let Some(import) = pass.imported(core)
                        && matches!(pass.tree[id], Node::Quote(_))
                    {
                        pass.imported.push(Call { at: id, callee: l0::Callee::Import(import) });
                    }
                    vals.push(id);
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
                let variables = pass.variables.remove(&label).unwrap_or_default();
                let inits = vals.split_off(vals.len() - variables.len());
                for var in &variables {
                    pass.scope.remove(var);
                }
                let params = pass.tree.list(variables);
                let code = pass.procedure_of(params, body);
                let start = pass.again_with(label, &inits);
                let binds = pass.tree.list([(label, code)]);
                vals.push(pass.tree.add(Node::Letrec(binds, start)));
            }
            Task::Received(vars) => {
                let body = vals.pop().expect("a receive body is lowered");
                let producer = vals.pop().expect("a receive producer is lowered");
                for var in vars {
                    pass.scope.remove(var);
                }
                let received = pass.received(vars, producer, body);
                vals.push(received);
            }
            Task::Continued(label, count) => {
                let values = vals.split_off(vals.len() - count);
                let continued = pass.continued(label, values);
                vals.push(continued);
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
    Ok((vals.pop().expect("the root's lowered"), supply, pass.calls, pass.imported))
}

/// Returns the lambda that `root` stores into module variable `slot`, if it stores one. The store is `root` or in the `let`s that
/// `root` starts with, as a keyword procedure stores its core lambda and a struct form stores its procedures.
pub(crate) fn defined<'id>(tree: &L0<'id, '_>, root: Id<'id>, slot: u32) -> Option<Fun<'id>> {
    let mut todo = vec![root];
    while let Some(id) = todo.pop() {
        match tree[id] {
            Node::Let(binds, body) => {
                todo.push(body);
                todo.extend(tree[binds].iter().map(|&(_, value)| value));
            }
            Node::Intrinsic(Prim::Slot(SlotOp::Store, stored), value) if stored == slot => {
                let Node::Lambda(fun) = tree[*tree[value].first()?] else { return None };
                return Some(fun);
            }
            _ => {}
        }
    }
    None
}

/// A deferred lowering task: an unlowered AST expression, a lexical scope boundary, or an
/// instruction to assemble a node from lowered subexpressions.
enum Task<'c, 'gc> {
    Expr(&'c Core<'gc>),
    /// Records the most recently lowered call as targeting a module variable or import (see [`Call`]).
    Called(l0::Callee<'gc>),
    /// Introduces the bindings of a `let` expression into the active lexical scope for its body.
    Scope(&'c [(Var, Core<'gc>)]),
    /// Brings one optional-lambda parameter into scope.
    Bind(Var),
    /// Assembles a [`Node::OptionalLambda`] after its defaults and body are lowered.
    Optional(&'c OptionalLambda<'gc>),
    /// Pops a `case-lambda` clause's parameters from scope after lowering its body.
    Clause(&'c Lambda<'gc>),
    /// Assembles a multi-clause [`Node::Lambda`] after all `case-lambda` clause bodies are lowered.
    Case(&'c CaseLambda<'gc>),
    /// Assembles a [`Node::KeywordApp`] from the lowered callee and arguments; entries give each argument's keyword or `None` for positional.
    Keyword(Vec<Option<Keyword<'gc>>>),
    Make(&'c Core<'gc>),
    /// Lowers a statement-position expression where `Break`/`Continue` are valid, routing normal completion via [`Exit`].
    Tail(&'c Core<'gc>, Exit),
    /// Lowers a `let` in statement position one binding at a time: `(remaining_binds, body, exit)`.
    Bindings(&'c [(Var, Core<'gc>)], &'c Core<'gc>, Exit),
    /// Assembles a single-binding `let` after lowering its initializer and continuation.
    Bound(Var, &'c Core<'gc>),
    /// Wraps a `let` continuation into a join procedure `join(param)` called by the initializer on normal exit.
    Joined { join: Var, param: Var },
    /// Routes the lowered value on top of `vals` through [`Exit`].
    Leave(Exit),
    /// Wraps the lowered loop inits and body into its `letrec` loop procedure and initial call.
    Looped(Var),
    /// Assembles a [`Core::Receive`] of these variables from its lowered producer and body.
    Received(&'c [Var]),
    /// Starts the next round of loop `Var` with the lowered values on top of `vals`, as many as the number says.
    Continued(Var, usize),
    /// Removes block `label` from active jump targets after lowering its body.
    Blocked(Var),
    /// Pushes (`true`) or restores (`false`) `loops` across a lambda boundary, since jumps cannot cross frames.
    Frame(bool),
    /// Increments (`true`) or decrements (`false`) the active guard nesting depth.
    Guarded(bool),
}

/// Continuation for normal completion of a statement-position expression inside a loop or block.
#[derive(Clone, Copy)]
enum Exit {
    /// Return the value to the enclosing expression.
    Return,
    /// Pass the value to join procedure `Var`.
    Call(Var),
    /// Discard the value and start the next iteration of loop `Var`.
    Again(Var),
}

fn jump<'gc>(label: Var, span: SyntaxSpan<'gc>) -> CompileError {
    CompileError::Jump { label, start: span.start(), end: span.end() }
}

fn global_error(kind: GlobalError, span: SyntaxSpan<'_>) -> CompileError {
    CompileError::Global { kind, start: span.start(), end: span.end() }
}

struct Lower<'t, 'id, 'gc> {
    mc: &'t Mutation<'gc>,
    /// Root expression, scanned lazily once if lowering needs to allocate fresh IDs.
    root: &'t Core<'gc>,
    scanned: bool,
    tree: &'t mut L0<'id, 'gc>,
    names: &'t mut Origins<'gc>,
    /// Module variable names by slot, used to name unnamed lambdas stored in a slot.
    slot_names: Option<AnyVector<'gc>>,
    /// Module context when lowering a module's top-level form.
    unit: Option<&'t Unit<'t, 'gc>>,
    bound: HashSet<Var>,
    scope: HashSet<Var>,
    lambdas: HashSet<u32>,
    max_var: u32,
    max_lambda: u32,
    /// Active loop and block labels mapped to their `Break` exit continuations.
    loops: HashMap<Var, Exit>,
    /// Saved `loops` maps across enclosing lambda boundaries (see [`Task::Frame`]).
    hidden: Vec<HashMap<Var, Exit>>,
    /// Calls targeting a module variable or import, in lowering order.
    calls: Vec<Call<'id, 'gc>>,
    /// The reads of imports that are constants. See [`lower`].
    imported: Vec<Call<'id, 'gc>>,
    /// Labels in `loops` that are blocks (rejecting `Continue`).
    blocks: HashSet<Var>,
    /// Current dynamic guard nesting depth.
    guards: u32,
    /// Guard depth at each join/loop binding; calls from deeper guards emit [`Node::Outside`] (see [`Lower::outside`]).
    depths: HashMap<Var, u32>,
    /// The variables of each active loop.
    variables: HashMap<Var, Vec<Var>>,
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
            // Value-position loop/block: hide outer jump targets so jumps inside cannot escape into them.
            Core::Loop(..) | Core::Block(..) => {
                self.statement(core, then);
                return Ok(None);
            }
            // Any jump reached in value position is invalid.
            Core::Break(label, _, span) | Core::Continue(label, _, span) => return Err(jump(*label, *span)),
            // Value-position guard: jumps cannot exit. `guard.var` is only referenced in `handler` by the expander.
            Core::Guard(guard) => {
                self.reserve_var(guard.var)?;
                self.scope.insert(guard.var);
                then.extend([Task::Expr(&guard.body), Task::Expr(&guard.handler)]);
            }
            Core::Receive(vars, producer, body) => {
                for &var in vars {
                    self.reserve_var(var)?;
                }
                then.push(Task::Expr(producer));
                then.extend(vars.iter().map(|&var| Task::Bind(var)));
                then.extend([Task::Expr(body), Task::Received(vars)]);
                return Ok(None);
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
                if let Some(expected) = prim.expected_arity()
                    && !expected.takes(args.len())
                {
                    return Err(CompileError::Arity { prim: *prim, expected, got: args.len() });
                }
                all(args, then);
            }
            Core::ApplyIntrinsic(prim, args, _) => {
                // Reply intrinsics and slot primitives cannot be applied: their arguments are laid out like a call's.
                let fixed = match *prim {
                    Prim::Intrinsic(intrinsic) => intrinsic.def().calls(),
                    Prim::Slot(..) => true,
                    Prim::Core(_) | Prim::Request(_) => false,
                };
                if args.is_empty() || fixed {
                    let expected = if fixed {
                        prim.expected_arity().unwrap_or(ragwort_vm_core::ExpectedArity::AtLeast(0))
                    } else {
                        ragwort_vm_core::ExpectedArity::AtLeast(1)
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
            // Catch into a fresh immutable `raised` variable and rebind `guard.var` in the handler so `Node::Guard`'s variable is never mutated or boxed.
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
            Core::Loop(..) | Core::Block(..) | Core::Break(..) | Core::Continue(..) | Core::Receive(..) => unreachable!("loops, blocks, jumps and receives have tasks of their own"),
        })
    }

    /// Assigns `var`'s name to `init` if `init` is an unnamed lambda.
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

    /// Lowers a statement-position expression where `Break`/`Continue` are valid, routing normal completion via `exit`.
    fn tail<'c>(&mut self, core: &'c Core<'gc>, exit: Exit, vals: &mut Vec<Id<'id>>, then: &mut Vec<Task<'c, 'gc>>) -> Result<(), CompileError> {
        match core {
            Core::Break(label, value, span) => {
                let out = *self.loops.get(label).ok_or(jump(*label, *span))?;
                then.push(Task::Tail(value, out));
            }
            Core::Block(label, body) => self.block(*label, body, exit, then)?,
            Core::Continue(label, values, span) => {
                if !self.loops.contains_key(label) || self.blocks.contains(label) {
                    return Err(jump(*label, *span));
                }
                let expected = self.variables.get(label).map_or(0, Vec::len);
                if values.is_empty() {
                    let again = self.again(*label);
                    vals.push(again);
                } else if values.len() == expected {
                    then.extend(values.iter().map(Task::Expr));
                    then.push(Task::Continued(*label, values.len()));
                } else {
                    return Err(CompileError::ContinueCount { expected, got: values.len(), start: span.start(), end: span.end() });
                }
            }
            Core::If(test, consequent, other) => then.extend([Task::Expr(test), Task::Tail(consequent, exit), Task::Tail(other, exit), Task::Make(core)]),
            Core::Receive(vars, producer, body) => {
                for &var in vars {
                    self.reserve_var(var)?;
                }
                then.push(Task::Expr(producer));
                then.extend(vars.iter().map(|&var| Task::Bind(var)));
                then.extend([Task::Tail(body, exit), Task::Received(vars)]);
            }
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
            // The inits are lowered before the loop's label and variables are in scope.
            Core::Loop(label, binds, body) => {
                self.reserve_var(*label)?;
                for &(var, _) in binds {
                    self.reserve_var(var)?;
                }
                self.loops.insert(*label, exit);
                self.depths.insert(*label, self.guards);
                self.variables.insert(*label, binds.iter().map(|&(var, _)| var).collect());
                then.extend(binds.iter().map(|(_, init)| Task::Expr(init)));
                then.extend([Task::Scope(binds), Task::Tail(body, Exit::Again(*label)), Task::Looped(*label)]);
            }
            // Body runs inside the guard; jumps exit the guard, while the handler runs outside it.
            Core::Guard(guard) => {
                self.reserve_var(guard.var)?;
                self.scope.insert(guard.var);
                then.extend([Task::Guarded(true), Task::Tail(&guard.body, exit), Task::Guarded(false), Task::Tail(&guard.handler, exit), Task::Make(core)]);
            }
            _ => then.extend([Task::Expr(core), Task::Leave(exit)]),
        }
        Ok(())
    }

    /// Lowers a statement-position `let` sequentially as nested single bindings (safe because all `Var`s are unique).
    fn bindings<'c>(&mut self, binds: &'c [(Var, Core<'gc>)], body: &'c Core<'gc>, exit: Exit, then: &mut Vec<Task<'c, 'gc>>) {
        let Some(((var, init), rest)) = binds.split_first() else {
            then.push(Task::Tail(body, exit));
            return;
        };
        if self.jumps(init) {
            // Lift the remainder into a join procedure called on normal completion of `init`.
            let join = self.fresh_var();
            self.depths.insert(join, self.guards);
            then.extend([Task::Tail(init, Exit::Call(join)), Task::Bind(*var), Task::Bindings(rest, body, exit), Task::Joined { join, param: *var }]);
        } else {
            then.extend([Task::Expr(init), Task::Bind(*var), Task::Bindings(rest, body, exit), Task::Bound(*var, init)]);
        }
    }

    /// Lowers a labeled [`Core::Block`] with exit continuation `exit`.
    fn block<'c>(&mut self, label: Var, body: &'c Core<'gc>, exit: Exit, then: &mut Vec<Task<'c, 'gc>>) -> Result<(), CompileError> {
        self.reserve_var(label)?;
        self.loops.insert(label, exit);
        self.blocks.insert(label);
        then.extend([Task::Tail(body, exit), Task::Blocked(label)]);
        Ok(())
    }

    /// Returns whether `core` may contain a statement-position `Break` or `Continue`.
    fn jumps(&self, core: &Core<'_>) -> bool {
        matches!(core, Core::If(..) | Core::Switch(..) | Core::Let(..) | Core::Letrec(..) | Core::Receive(..) | Core::Loop(..) | Core::Block(..) | Core::Break(..) | Core::Continue(..) | Core::Guard(_))
    }

    /// Lowers a value-position loop or block while hiding enclosing loop/block targets.
    fn statement<'c>(&mut self, core: &'c Core<'gc>, then: &mut Vec<Task<'c, 'gc>>) {
        if self.loops.is_empty() {
            then.push(Task::Tail(core, Exit::Return));
        } else {
            then.extend([Task::Frame(true), Task::Tail(core, Exit::Return), Task::Frame(false)]);
        }
    }

    /// Routes lowered `value` through `exit`.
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

    /// Emits a tail call to loop procedure `label` with the current values of its variables.
    fn again(&mut self, label: Var) -> Id<'id> {
        let variables = self.variables.get(&label).cloned().unwrap_or_default();
        let mut args = Vec::with_capacity(variables.len());
        for var in variables {
            args.push(self.tree.add(Node::Ref(var)));
        }
        self.again_with(label, &args)
    }

    /// Emits a tail call to loop procedure `label` with `args`.
    fn again_with(&mut self, label: Var, args: &[Id<'id>]) -> Id<'id> {
        let callee = self.tree.add(Node::Ref(label));
        let args = self.tree.list(args.iter().copied());
        let call = self.tree.add(Node::App(callee, args));
        self.outside(label, call)
    }

    /// Builds the node of a `receive` of `vars` from its lowered `producer` and `body`.
    fn received(&mut self, vars: &[Var], producer: Id<'id>, body: Id<'id>) -> Id<'id> {
        if let Node::Intrinsic(Prim::Core(ragwort_vm_core::CoreIntrinsic::Values), values) = self.tree[producer]
            && self.tree[values].len() == vars.len()
        {
            let values = self.tree[values].to_vec();
            let binds = self.tree.list(vars.iter().copied().zip(values));
            return self.tree.add(Node::Let(binds, body));
        }
        let none = self.tree.list([]);
        let thunk = self.procedure_of(none, producer);
        let count = self.tree.add(Node::Quote(Value::fixnum(vars.len() as i64).expect("a small count is a fixnum")));
        let take = self.tree.list([count, thunk]);
        let take = self.tree.add(Node::Intrinsic(Prim::Request(ragwort_vm_core::Request::Take), take));
        let held = self.fresh_var();
        let mut binds = Vec::with_capacity(vars.len());
        for (index, &var) in vars.iter().enumerate() {
            let read = self.tree.add(Node::Ref(held));
            let index = self.tree.add(Node::Quote(Value::fixnum(index as i64).expect("a small index is a fixnum")));
            let args = self.tree.list([read, index]);
            binds.push((var, self.tree.add(Node::Intrinsic(Prim::Core(ragwort_vm_core::CoreIntrinsic::Taken), args))));
        }
        let binds = self.tree.list(binds);
        let inner = self.tree.add(Node::Let(binds, body));
        let outer = self.tree.list([(held, take)]);
        self.tree.add(Node::Let(outer, inner))
    }

    /// Emits the jump of a `continue` to loop `label` with lowered `values`. Each value is bound first, in order, so that it is
    /// evaluated inside the guards that the jump leaves.
    fn continued(&mut self, label: Var, values: Vec<Id<'id>>) -> Id<'id> {
        let mut temporaries = Vec::with_capacity(values.len());
        let mut args = Vec::with_capacity(values.len());
        for _ in &values {
            let temporary = self.fresh_var();
            temporaries.push(temporary);
            args.push(self.tree.add(Node::Ref(temporary)));
        }
        let mut node = self.again_with(label, &args);
        for (temporary, value) in temporaries.into_iter().zip(values).rev() {
            let binds = self.tree.list([(temporary, value)]);
            node = self.tree.add(Node::Let(binds, node));
        }
        node
    }

    /// Wraps `call` to join/loop `var` in [`Node::Outside`] if the current guard depth exceeds `var`'s depth.
    fn outside(&mut self, var: Var, call: Id<'id>) -> Id<'id> {
        let left = self.guards - self.depths.get(&var).copied().unwrap_or(self.guards);
        if left == 0 {
            call
        } else {
            self.tree.add(Node::Outside(left, call))
        }
    }

    /// Creates a synthetic [`Node::Lambda`] for a loop or join procedure.
    fn procedure_of(&mut self, params: crate::ir::l0::Span<'id, Var>, body: Id<'id>) -> Id<'id> {
        let id = self.fresh_lambda();
        let fun = self.tree.lambda(id, Clause { params, optional: 0, rest: None, body });
        self.tree.add(Node::Lambda(fun))
    }

    fn import_node(&mut self, import: Import<'gc>) -> Result<Node<'id, 'gc>, CompileError> {
        import_node(self.mc, self.tree, import)
    }


    /// Resolves module-level binding `name`, returning an unbound error at `span` if missing.
    fn global(&self, name: Value<'gc>, span: SyntaxSpan<'gc>) -> Result<Binding<'gc>, CompileError> {
        self.unit.and_then(|unit| unit.binding(name)).ok_or_else(|| global_error(GlobalError::Unbound, span))
    }

    /// Returns the import that `core` reads, if it reads one.
    fn imported(&self, core: &Core<'gc>) -> Option<Import<'gc>> {
        match core {
            Core::Import(import) => Some(*import),
            Core::Global(name, span) => match self.global(*name, *span).ok()? {
                Binding::Import(import) => Some(import),
                Binding::Slot(_) => None,
            },
            _ => None,
        }
    }

    /// Identifies the module variable or import targeted by call callee `function`, if statically known.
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

    /// Assembles a multi-clause [`Node::Lambda`] from `case` and its lowered clause bodies.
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
                Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) => {}
                Core::Continue(_, values, _) => todo.extend(values),
                Core::Loop(label, binds, body) => {
                    vars = vars.max(label.0.saturating_add(1));
                    for (var, init) in binds {
                        vars = vars.max(var.0.saturating_add(1));
                        todo.push(init);
                    }
                    todo.push(body);
                }
                Core::Block(label, body) => {
                    vars = vars.max(label.0.saturating_add(1));
                    todo.push(body);
                }
                Core::Receive(bound, producer, body) => {
                    for var in bound {
                        vars = vars.max(var.0.saturating_add(1));
                    }
                    todo.extend([&**producer, &**body]);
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

    /// Records `at` as a source site. Positions backed by a string (inlined template lines) inherit
    /// the enclosing `site`'s inlined-call chain.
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

/// Builds an `L0` node for `import`: a constant quote for immutable exports, or a `module-ref` intrinsic for mutable ones.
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
