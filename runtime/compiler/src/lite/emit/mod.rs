//! Emits the operations of a form from its closure-converted tree.
//!
//! Each expression has a [`Dest`], which says where its value goes, and the number of the first free register. Registers are given out
//! as on a stack: an expression may use every register from its first free one on, and nothing in them outlives it. An explicit stack
//! of tasks takes the place of recursion, so nested source cannot overflow the native stack.
//!
//! A method emits operations at once, or it pushes tasks. It pushes them in the order in which they run: [`Code::body`] turns them
//! around. All of them run after the operations that the method emits.

mod bindings;
mod calls;
mod code;
mod control;
mod prims;

use std::cell::Cell;

use ragwort_common_alloc::Arena;
use ragwort_common_core::Fault;
use ragwort_common_core::packed::{I24, Packed};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_wasm_layout::lite::{LiteBody, LiteCell, LiteClause, LiteGuard, LiteSlots};

use crate::front::{CompileError, MachineOp, Request, SlotOp};
use crate::lite::op::{MAX_WANT, Op, WANT_ALL, WANT_BOUND, WANT_NONE, WANT_TAIL};
use crate::front::hash::{HashMap, HashSet};
use crate::passes::ir::l4::{Bind, Case, Fun, Id, JoinCode, L4, Match, Node, Span};
use crate::passes::ir::{UpvalSource, VarRef};
use crate::passes::{FromL4, Pipeline, Prim, Var};

/// Registers that an operation can name with 8 bits: those of the window.
const WINDOW: u32 = 256;
/// The registers above its first free one that a task can name.
const AHEAD: u32 = 16;
/// The fewest registers before the first free one that a new window has. The values that were made last are there.
const BEHIND: u32 = 64;

/// A constant of a function.
pub enum Constant<'gc> {
    Value(Value<'gc>),
    /// The keys of a search, which become a vector.
    Keys(Vec<Value<'gc>>),
    /// The code of the function of this number in [`Emitted::functions`].
    Code(usize),
}

/// The code of one function, before it is put into the arena.
pub struct Function<'gc> {
    /// Without its table of sites.
    pub body: LiteBody,
    pub constants: Vec<Constant<'gc>>,
    /// The number of its lambda, or `None` for the form's thunk.
    pub lambda: Option<u32>,
    /// The source sites of its operations: the first operation of each range, and the number of the site.
    pub sites: Vec<(u32, u32)>,
}

impl<'gc> Function<'gc> {
    /// Returns the function as [`Lift`](super::Lift) takes it.
    pub(crate) fn source(&self) -> super::lift::Source<'_, 'gc> {
        super::lift::Source { body: &self.body, constants: &self.constants, lambda: self.lambda, sites: &self.sites }
    }
}

/// The functions of a form. The first one is the form's thunk. A function comes before the ones inside it.
pub struct Emitted<'gc> {
    pub functions: Vec<Function<'gc>>,
    /// How many variables the module must have for the slots that the form uses.
    pub slots: usize,
}

/// The back end of the lite tier.
pub struct ToLite;

impl<'gc> FromL4<'gc> for ToLite {
    type Output = Emitted<'gc>;

    fn lower<'id>(self, mc: &Mutation<'gc>, l4: &L4<'id, 'gc>, root: Id<'id>) -> Result<Self::Output, CompileError> {
        Pipeline::admit(mc, l4.bytes(), l4.sizes())?;
        let (mut assigned, mut read) = (HashSet::default(), HashSet::default());
        for id in l4.deep(root) {
            match l4[id] {
                Node::Set(var, _) => {
                    assigned.insert(var);
                }
                Node::Ref(VarRef::Local(var)) => {
                    read.insert(var);
                }
                Node::Lambda(fun) => read.extend(l4.captured(fun)),
                Node::Let(binds, _) => {
                    for bind in &l4[binds] {
                        if let Bind::Fix(group) = *bind {
                            for &(_, fun) in &l4[group] {
                                read.extend(l4.captured(fun));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let mut emitter = Emitter { l4, assigned, read, funs: Vec::new(), registers: HashMap::default(), slots: 0 };
        let mut functions = vec![emitter.function(Body::Form(root))?];
        let mut next = 0;
        while let Some(&fun) = emitter.funs.get(next) {
            next += 1;
            functions.push(emitter.function(Body::Closure(fun))?);
        }
        Ok(Emitted { functions, slots: emitter.slots })
    }
}

/// What a function is made of.
#[derive(Clone, Copy)]
enum Body<'id> {
    Form(Id<'id>),
    Closure(Fun<'id>),
}

/// Where the value of an expression goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dest {
    /// Into a register that nothing reads yet. The expression may use it for other values before.
    Fresh(u32),
    /// Into the register of a variable that the expression may read. Its last operation writes it.
    Variable(u32),
    Drop,
    /// The values of the expression are the function's.
    Tail,
    /// Like `Tail`, but inside a guard. The frame holds the guard, so a call there is no tail call.
    Returned,
}

impl Dest {
    /// Returns whether the function returns after the expression.
    fn returns(self) -> bool {
        matches!(self, Dest::Tail | Dest::Returned)
    }
}

/// A target of jumps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Label(usize);

/// Where a label is.
struct Place {
    /// The operation after the label, or `None` as long as it has no place.
    at: Option<u32>,
    /// The first register of the window there. Every jump to the label moves the window first.
    window: u32,
}

enum Task<'id> {
    Expr { id: Id<'id>, dest: Dest, free: u32 },
    Op(Op),
    /// Emits a call that is made outside the innermost guards, as many as the number says.
    OutsideOp(Op, usize),
    /// Spreads the list in register `at`, which can be far above the first free one.
    Spread { at: u32 },
    /// Makes the values before register `end` open values.
    Open { end: u32 },
    /// Moves the value in a register to where it goes.
    Finish { from: u32, dest: Dest },
    Jump(Label),
    JumpIf { test: u32, wanted: bool, to: Label },
    /// Emits a test and the jump to `to` that it takes if it fails.
    Test { op: Op, to: Label },
    Bind(Label),
    /// Binds the binding at `at`, then the ones after it, and goes on with the body.
    Let { binds: Span<'id, Bind<'id>>, at: usize, body: Id<'id>, dest: Dest, free: u32 },
    /// Ends the body of the innermost guard. The winders of its start are in register `winders`, if it saved them.
    EndGuard { label: Label, caught: u32, winders: Option<u32> },
}

/// A guard whose body is being emitted.
struct Guard {
    start: u32,
    /// The ranges of its body that it does not cover.
    holes: Vec<(u32, u32)>,
    traced: bool,
    /// Where its value goes.
    dest: Dest,
}

struct Join<'id> {
    label: Label,
    params: Span<'id, Var>,
    body: Id<'id>,
}

/// The emitter of a form.
struct Emitter<'t, 'id, 'gc> {
    l4: &'t L4<'id, 'gc>,
    /// The variables that a `set!` assigns.
    assigned: HashSet<Var>,
    /// The variables that something reads. A binding of any other drops the values of its expression, so their number does not matter.
    read: HashSet<Var>,
    /// The functions found so far, in the order of their numbers. The form's own code, number 0, is not here.
    funs: Vec<Fun<'id>>,
    /// The register of each variable met so far. Every variable is bound once in a form.
    registers: HashMap<Var, u32>,
    /// One more than the highest module slot met so far, or 0.
    slots: usize,
}

/// The function being emitted.
struct Code<'e, 't, 'id, 'gc> {
    form: &'e mut Emitter<'t, 'id, 'gc>,
    /// The tasks that are left, the next one last.
    todo: Vec<Task<'id>>,
    /// The source site of each task in `todo`: that of the expression that pushed it.
    todo_sites: Vec<u32>,
    /// The first register of the window of each task in `todo`: that of the task that pushed it. The operations of a task name their
    /// registers when it is pushed.
    todo_windows: Vec<u32>,
    /// The first register of the window of the operations that are emitted now.
    window: u32,
    /// The first register of the window that the operations before this place leave.
    shown: u32,
    /// The source site of the operations that are emitted now, or 0 for none.
    site: u32,
    /// See [`Function::sites`].
    sites: Vec<(u32, u32)>,
    ops: Vec<u32>,
    constants: Vec<Constant<'gc>>,
    numbers: HashMap<u64, u16>,
    /// The first constant of each import, by the bits of its module and slot.
    imports: HashMap<(u64, u64), u16>,
    cells: Vec<LiteCell>,
    labels: Vec<Place>,
    fixups: Vec<(u32, Label)>,
    /// No jump may be removed at or before this operation, because something refers to the place after it.
    pinned: u32,
    joins: HashMap<Var, Join<'id>>,
    entered: Vec<Guard>,
    guards: Vec<LiteGuard>,
    /// The first of `guards` whose handler is the one that was started last.
    handled: usize,
    /// The most registers that a clause uses.
    used: u32,
    /// Whether conditional jumps are written as a skipped far jump, since the function is too long for theirs.
    far: bool,
}

/// Returns `number` as a field of an operation, or fails if it does not fit.
fn field<T: TryFrom<usize>>(number: usize) -> Result<T, CompileError> {
    T::try_from(number).map_err(|_| CompileError::TooLarge)
}

impl<'id, 'gc> Emitter<'_, 'id, 'gc> {
    /// Emits the function of `body`.
    fn function(&mut self, body: Body<'id>) -> Result<Function<'gc>, CompileError> {
        let known = self.funs.len();
        if let Some(function) = self.attempt(body, false)? {
            return Ok(function);
        }
        self.funs.truncate(known);
        self.attempt(body, true)?.ok_or(CompileError::TooLarge)
    }

    /// Emits the function of `body`. Returns `None` if a conditional jump does not reach its target, which cannot happen with `far`.
    fn attempt(&mut self, body: Body<'id>, far: bool) -> Result<Option<Function<'gc>>, CompileError> {
        let l4 = self.l4;
        let mut code = Code {
            form: self,
            todo: Vec::new(),
            todo_sites: Vec::new(),
            todo_windows: Vec::new(),
            window: 0,
            shown: 0,
            site: 0,
            sites: Vec::new(),
            ops: Vec::new(),
            constants: Vec::new(),
            numbers: HashMap::default(),
            imports: HashMap::default(),
            cells: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
            pinned: 0,
            joins: HashMap::default(),
            entered: Vec::new(),
            guards: Vec::new(),
            handled: 0,
            used: 0,
            far,
        };
        let mut clauses = Vec::new();
        let mut upvalues = 0;
        let mut lambda = None;
        match body {
            Body::Form(root) => {
                code.body(root, 0)?;
                clauses.push(LiteClause { required: 0, optional: 0, rest: false, entry: 0 });
            }
            Body::Closure(fun) => {
                upvalues = field(l4[l4[fun].captures].len())?;
                lambda = Some(l4[fun].id);
                for &clause in &l4[l4[fun].clauses] {
                    let entry = code.at()?;
                    code.pinned = entry;
                    let params = &l4[clause.params];
                    let mut free = 0;
                    for &param in params.iter().chain(&clause.rest) {
                        code.count(free)?;
                        code.form.registers.insert(param, free);
                        free += 1;
                    }
                    code.body(clause.body, free)?;
                    clauses.push(LiteClause {
                        required: field(params.len() - clause.optional as usize)?,
                        optional: field(clause.optional as usize)?,
                        rest: clause.rest.is_some(),
                        entry,
                    });
                }
            }
        }
        if !code.patch()? {
            return Ok(None);
        }
        let exact = LiteBody::exact_of(&clauses);
        let entry = clauses.first().map_or(0, |clause| clause.entry);
        let body = LiteBody {
            exact: Cell::new(exact),
            entry,
            replaced: Cell::new(false),
            heat: Cell::new(0),
            ops: code.ops.into(),
            clauses: clauses.into(),
            guards: code.guards.into(),
            registers: field(code.used as usize)?,
            upvalues,
            cells: code.cells.into(),
            sites: None,
            slots: LiteSlots::NONE,
        };
        Ok(Some(Function { body, constants: code.constants, lambda, sites: code.sites }))
    }
}

impl<'id, 'gc> Code<'_, '_, 'id, 'gc> {
    /// Emits a function's body, whose parameters are in the registers below `free`.
    fn body(&mut self, id: Id<'id>, free: u32) -> Result<(), CompileError> {
        self.todo.push(Task::Expr { id, dest: Dest::Tail, free });
        self.todo_sites.push(0);
        self.todo_windows.push(0);
        self.shown = 0;
        while let (Some(task), Some(site), Some(window)) = (self.todo.pop(), self.todo_sites.pop(), self.todo_windows.pop()) {
            let left = self.todo.len();
            self.site = site;
            self.window = window;
            match task {
                Task::Expr { id, dest, free } => {
                    self.site = self.form.l4.site(id);
                    self.look_at(free);
                    self.expr(id, dest, free)?;
                }
                Task::Op(op) => self.emit(op)?,
                Task::OutsideOp(op, guards) => self.emit_outside(op, guards)?,
                Task::Spread { at } => {
                    self.look_at(at);
                    let at = self.register(at)?;
                    self.emit(Op::Spread { at })?;
                }
                Task::Open { end } => {
                    let end = field(end as usize)?;
                    self.emit(Op::Open { end })?;
                }
                Task::Finish { from, dest } => self.finish(from, dest)?,
                Task::Jump(label) => self.jump_to(label)?,
                Task::JumpIf { test, wanted, to } => self.jump_if(test, wanted, to)?,
                Task::Test { op, to } => self.test(op, to)?,
                Task::Bind(label) => self.bind(label)?,
                Task::Let { binds, at, body, dest, free } => {
                    self.look_at(free);
                    self.bindings(binds, at, body, dest, free)?;
                }
                Task::EndGuard { label, caught, winders } => self.end_guard(label, caught, winders)?,
            }
            self.todo[left..].reverse();
            self.todo_sites.resize(self.todo.len(), self.site);
            self.todo_windows.resize(self.todo.len(), self.window);
        }
        Ok(())
    }

    fn expr(&mut self, id: Id<'id>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        match l4[id] {
            Node::Quote(value) => self.quote(value, dest, free)?,
            Node::Ref(VarRef::Local(var)) => {
                let from = self.variable(var)?;
                self.finish(from, dest)?;
            }
            Node::Ref(_) if dest == Dest::Drop => {}
            Node::Ref(VarRef::Upvalue(index)) => {
                let (to, number) = self.target(dest, free)?;
                self.emit(Op::Upvalue { to, index: field(index as usize)? })?;
                self.finish(number, dest)?;
            }
            Node::Ref(VarRef::SelfClosure) => {
                let (to, number) = self.target(dest, free)?;
                self.emit(Op::SelfClosure { to })?;
                self.finish(number, dest)?;
            }
            Node::If(test, then, other) => self.branch(test, then, other, dest, free)?,
            Node::Switch(index, arms, other) => {
                let register = self.register(free)?;
                let labels = self.labels_of(arms);
                let otherwise = self.label();
                self.todo.push(Task::Expr { id: index, dest: Dest::Fresh(free), free: free + 1 });
                self.todo.push(Task::Op(Op::Switch { index: register, count: field(labels.len())? }));
                self.push_arms(&labels, otherwise, &labels, arms, other, dest, free);
            }
            Node::Cases(value, cases, test, arms, other) => self.cases(value, cases, test, arms, other, dest, free)?,
            Node::Seq(first, second) => {
                self.todo.push(Task::Expr { id: first, dest: Dest::Drop, free });
                self.todo.push(Task::Expr { id: second, dest, free });
            }
            Node::Guard(var, traced, body, handler) => self.guard(var, traced, body, handler, dest, free)?,
            Node::Outside(guards, call) => match l4[call] {
                Node::App(callee, args) => {
                    let index = self.entered.len().checked_sub(guards as usize).ok_or(CompileError::InvalidIrFound("a call outside more guards than there are"))?;
                    let outer = self.entered[index].dest;
                    self.call(callee, args, outer, free, guards as usize)?;
                }
                _ => self.todo.push(Task::Expr { id: call, dest, free }),
            },
            Node::Let(binds, body) => self.bindings(binds, 0, body, dest, free)?,
            Node::Join(scope, codes) => self.join(scope, codes, dest, free)?,
            Node::Jump(join, args) => self.jump(join, args, free)?,
            Node::Set(var, value) => {
                let register = self.variable(var)?;
                self.todo.push(Task::Expr { id: value, dest: Dest::Variable(register), free });
                self.push_quote(Value::VOID, dest, free)?;
            }
            Node::App(callee, args) => self.call(callee, args, dest, free, 0)?,
            Node::Lambda(fun) => {
                // A closure that captures the variable it goes to must not overwrite it first.
                let place = if let Dest::Variable(_) = dest {
                    Dest::Drop
                } else {
                    dest
                };
                let (to, number) = self.target(place, free)?;
                self.closure(to, fun)?;
                self.captures(to, fun)?;
                self.finish(number, dest)?;
            }
            Node::Intrinsic(prim, args) => self.primitive(prim, args, dest, free)?,
            Node::ApplyIntrinsic(prim, args) => self.spread(prim, args, dest, free)?,
        }
        Ok(())
    }
}
