//! Single-pass bytecode emitter over `L0`.
//!
//! Uses an explicit task stack to avoid host stack overflow on deeply nested forms. Each expression
//! compiles toward a [`Dest`] (discarded for effect, stored into a home, or returned).
//!
//! # Homes
//!
//! Locals and temporaries are stack-allocated *homes* numbered from 0. Home `h` maps to register
//! `first + h` while below [`LIMIT`], and to a spill-array slot above it. Functions compile without
//! a spill array first and retry with one if homes overflow. Because forms allocate homes at the
//! top, a form's destination home always lies below its temporaries.
//!
//! # Calls
//!
//! Callee and arguments evaluate directly into contiguous homes at the top, forming the callee's
//! register window. Overflowing argument rows copy through scratch registers, or pack into a list
//! via `apply` if they exceed [`STAGE`].
//!
//! # Joins and guards
//!
//! Join parameters receive fixed homes at their binding site; jumps copy arguments there and branch
//! to the join body emitted after the binding form. Each instruction records its innermost active
//! guard; `Outside` temporarily pops enclosing guards for its jump or call.

use ragwort_front::hash::HashMap;
use ragwort_front::ir::l0::{Clause, Fun, Id, L0, Node, Span};
use ragwort_front::ir::{Inlined, Origins, Site};
use ragwort_front::{CompileError, Prim, SlotOp, Var};
use ragwort_types::gc::{Gc, Mutation, Value, WINDOW};
use ragwort_types::vector::Vectors;
use ragwort_vm_core::frame::{self, ARGS, MAX_PARAMS, Shape};
use ragwort_vm_core::objects::{self, Bytecode, BytecodeFields, ClauseTable, Closure, GuardTable, ModuleFields, Sites, SitesFields};
use ragwort_vm_core::positions::{Line, Scope, Table};
use ragwort_vm_core::{Capture, Clause as Entry, Clauses, ExpectedArity, GuardRange, CoreIntrinsic, IntrinsicRef, Op, Request};

use crate::analyze::{Analysis, is_group};

/// The number of scratch registers at the top of a frame.
const STAGE: usize = WINDOW / 4;
/// The first scratch register. Homes are below it.
const LIMIT: u8 = (WINDOW - STAGE) as u8;
const SCRATCH: u8 = LIMIT;
/// The scratch registers that operands are loaded into from the spill array or an upvalue, one per operand.
const READ: u8 = SCRATCH + 12;
/// The scratch register that a result for a spilled home is written to.
const TARGET: u8 = SCRATCH + 15;
/// The home of a result that nothing reads. It is written to [`TARGET`] and never stored.
const NOWHERE: u32 = u32::MAX;

/// The code that [`emit`] makes for a form.
pub(crate) struct Emitted<'gc> {
    pub(crate) thunk: Value<'gc>,
    pub(crate) stored: Vec<(u32, Value<'gc>)>,
    /// The code of every function, for the bytecode check.
    #[cfg(any(test, feature = "verify"))]
    pub(crate) codes: Vec<Gc<'gc, Bytecode>>,
}

/// Writes the bytecode of the form at `root`, owned by `owner`.
pub(crate) fn emit<'id, 'gc>(
    mc: &Mutation<'gc>,
    owner: Option<Gc<'gc, objects::Module>>,
    tree: &L0<'id, 'gc>,
    root: Id<'id>,
    analysis: &Analysis<'id>,
    names: &Origins<'gc>,
) -> Result<Emitted<'gc>, CompileError> {
    let mut unit = Unit {
        mc,
        owner,
        tree,
        analysis,
        names,
        constants: Vec::new(),
        index: HashMap::default(),
        codes: Vec::new(),
        pending: Vec::new(),
        stored: Vec::new(),
        lines: Vec::new(),
        items: Vec::new(),
        item_index: HashMap::default(),
    };
    let code = unit.function(Source::Top(root), &[])?;
    while let Some(Pending { slot, fun, captures, closure }) = unit.pending.pop() {
        let bytecode = unit.function(Source::Fun(fun), &captures)?;
        let value = if closure {
            Value::object(mc, Closure::new(mc, Some(bytecode), 0, Value::VOID)?)
        } else {
            Value::object(mc, bytecode)
        };
        unit.constants[slot as usize] = value;
        unit.index.insert(value.to_bits(), slot);
    }
    let table = Vectors::new(mc).immutable_from_slice(&unit.constants)?.value(mc);
    for &bytecode in &unit.codes {
        bytecode.set_constants(mc, table);
    }
    if !unit.lines.is_empty() {
        let sites = unit.sites()?;
        for &bytecode in &unit.codes {
            bytecode.set_sites(mc, sites);
        }
    }
    let thunk = Value::object(mc, Closure::new(mc, Some(code), 0, Value::VOID)?);
    let stored = unit.stored.iter().map(|&(slot, index)| (slot, unit.constants[index as usize])).collect();
    Ok(Emitted {
        thunk,
        stored,
        #[cfg(any(test, feature = "verify"))]
        codes: unit.codes,
    })
}

/// The function that a bytecode object is made from.
#[derive(Clone, Copy)]
enum Source<'id> {
    /// The top-level form: no parameters and no captures.
    Top(Id<'id>),
    Fun(Fun<'id>),
}

/// Deferred nested function whose compiled bytecode (or zero-capture closure when `closure` is
/// `true`) will be written into constant pool `slot`.
struct Pending<'id> {
    slot: u32,
    fun: Fun<'id>,
    captures: Vec<Capture>,
    closure: bool,
}

/// Shared constant pool and source-position table for all functions in one top-level form.
struct Unit<'u, 'id, 'gc> {
    mc: &'u Mutation<'gc>,
    owner: Option<Gc<'gc, objects::Module>>,
    tree: &'u L0<'id, 'gc>,
    analysis: &'u Analysis<'id>,
    names: &'u Origins<'gc>,
    constants: Vec<Value<'gc>>,
    index: HashMap<u64, u32>,
    codes: Vec<Gc<'gc, Bytecode>>,
    pending: Vec<Pending<'id>>,
    /// The constant closures that the top level stores in module variables, as pairs of a slot and a constant.
    stored: Vec<(u32, u32)>,
    lines: Vec<Line>,
    items: Vec<Value<'gc>>,
    item_index: HashMap<u64, u32>,
}

impl<'u, 'id, 'gc> Unit<'u, 'id, 'gc> {
    fn constant(&mut self, value: Value<'gc>) -> Result<u32, CompileError> {
        if let Some(&index) = self.index.get(&value.to_bits()) {
            return Ok(index);
        }
        let index = u32::try_from(self.constants.len()).map_err(|_| CompileError::TooManyConstants)?;
        self.constants.push(value);
        self.index.insert(value.to_bits(), index);
        Ok(index)
    }

    /// Reserves a constant for the code of `fun`, which is written later.
    fn defer(&mut self, fun: Fun<'id>, captures: Vec<Capture>, closure: bool) -> Result<u32, CompileError> {
        let slot = u32::try_from(self.constants.len()).map_err(|_| CompileError::TooManyConstants)?;
        self.constants.push(Value::VOID);
        self.pending.push(Pending { slot, fun, captures, closure });
        Ok(slot)
    }

    /// Returns the index of `value` among the items of the position table, adding it if it is new.
    fn item(&mut self, value: Value<'gc>) -> u32 {
        let next = self.items.len() as u32;
        let index = *self.item_index.entry(value.to_bits()).or_insert(next);
        if index == next {
            self.items.push(value);
        }
        index
    }

    /// Returns the source index, byte offset and inlined-call number of `site`, or `None` for a site without a position.
    fn located(&mut self, site: u32) -> Option<(u32, u32, u32)> {
        let Site { at, inlined } = self.names.sites.get(site)?;
        Some((self.item(at.source), at.offset, inlined))
    }

    /// Builds the object that holds the position table of the functions written.
    fn sites(&mut self) -> Result<Value<'gc>, CompileError> {
        let mc = self.mc;
        let mut scopes = Vec::with_capacity(self.names.sites.inlined.len());
        for index in 0..self.names.sites.inlined.len() {
            let Inlined { name, call } = self.names.sites.inlined[index];
            let name = self.item(name);
            let (source, offset, inlined) = self.located(call).unwrap_or((u32::MAX, 0, 0));
            scopes.push(Scope { name, source, offset, inlined });
        }
        let table = Table { lines: std::mem::take(&mut self.lines).into(), scopes: scopes.into() };
        let sites = Sites::new(mc, mc.frozen(table)?, self.items.len(), Value::FALSE)?;
        let items = sites.items(mc);
        for (index, &item) in self.items.iter().enumerate() {
            items.set(mc, index, item);
        }
        Ok(Value::object(mc, sites))
    }

    /// Emits bytecode for `source` with `captures`, concatenating clauses and attaching a clause
    /// table for multi-clause functions.
    fn function(&mut self, source: Source<'id>, captures: &[Capture]) -> Result<Gc<'gc, Bytecode>, CompileError> {
        let (tree, analysis) = (self.tree, self.analysis);
        let (id, clauses, free): (Option<u32>, &[Clause<'id>], &[Var]) = match source {
            Source::Top(_) => (None, &[], &[]),
            Source::Fun(fun) => (Some(tree[fun].id), &tree[tree[fun].clauses], analysis.free.get(&fun.index()).map_or(&[][..], Vec::as_slice)),
        };
        let mut parts = Vec::with_capacity(clauses.len().max(1));
        match source {
            Source::Top(root) => parts.push(Part { params: &[], rest: None, shape: Shape { required: 0, optional: 0, rest: false }, body: root }),
            Source::Fun(_) => {
                for clause in clauses {
                    let (count, optional) = (tree[clause.params].len() as u64, u64::from(clause.optional));
                    let shape = Shape { required: count - optional, optional, rest: clause.rest.is_some() };
                    parts.push(Part { params: &tree[clause.params], rest: clause.rest, shape, body: clause.body });
                }
            }
        }
        let mut arities = Vec::with_capacity(parts.len());
        for part in &parts {
            if part.shape.optional > 0 && part.shape.slots() > u64::from(MAX_PARAMS) {
                return Err(CompileError::TooManyRegisters);
            }
            arities.push(part.shape.encode().ok_or(CompileError::TooManyRegisters)?);
        }
        // Every clause finds the link where the widest clause has it.
        let shared = Shared { id, free, link: frame::link_slot_of_clauses(arities.iter().copied()) };
        let lines_start = self.lines.len();
        let mut code = Emitting::default();
        for (part, &arity) in parts.iter().zip(&arities) {
            let pc = u32::try_from(code.ops.len()).map_err(|_| CompileError::TooManyConstants)?;
            self.clause(&shared, part, &mut code)?;
            code.table.push(Entry { arity, pc });
        }
        // A function without clauses refuses every call. Its code is never run.
        let arity = match arities.first() {
            Some(&arity) => arity,
            None => {
                code.ops.push(Op::Return { src: frame::CLOSURE });
                Shape::NONE
            }
        };
        let mc = self.mc;
        // The code of a top-level form has no lambda ID. Its name is void, so that a traceback can tell it apart from a procedure.
        let described = id.map(|id| self.names.get(id)).unwrap_or_default();
        let name = match id {
            Some(_) => described.name.unwrap_or(Value::FALSE),
            None => Value::VOID,
        };
        let (source, start) = described.at.map_or((Value::FALSE, 0), |at| (at.source, at.offset));
        let (lines_start, lines_len) = (lines_start as u32, (self.lines.len() - lines_start) as u32);
        let guards = if code.ranges.is_empty() {
            None
        } else {
            Some(GuardTable::new(mc, mc.frozen(code.ranges.into_boxed_slice())?)?)
        };
        let table = if code.table.len() > 1 {
            Some(ClauseTable::new(mc, mc.frozen(Clauses::new(code.table.into_boxed_slice()))?)?)
        } else {
            None
        };
        let bytecode = Bytecode::new(mc, mc.frozen(Box::from(code.ops))?, Value::VOID, mc.frozen(Box::from(captures))?, arity, self.owner, name, source, start, Value::FALSE, lines_start, lines_len, None, guards, table)?;
        self.codes.push(bytecode);
        Ok(bytecode)
    }

    /// Emits clause `part` into `code`, retrying with a spill array if register homes overflow.
    fn clause(&mut self, shared: &Shared<'_>, part: &Part<'_, 'id>, code: &mut Emitting) -> Result<(), CompileError> {
        let (constants, codes, pending, stored) = (self.constants.len(), self.codes.len(), self.pending.len(), self.stored.len());
        if self.attempt(shared, part, false, code)? {
            return Ok(());
        }
        for constant in self.constants.drain(constants..) {
            let bits = constant.to_bits();
            if self.index.get(&bits).is_some_and(|&index| index as usize >= constants) {
                self.index.remove(&bits);
            }
        }
        self.codes.truncate(codes);
        self.pending.truncate(pending);
        self.stored.truncate(stored);
        if self.attempt(shared, part, true, code)? {
            return Ok(());
        }
        Err(CompileError::TooManyRegisters)
    }

    /// Single emission attempt for clause `part` (with or without a spill array). Returns `false`
    /// without modifying `code` if homes overflow without a spill array.
    fn attempt(&mut self, shared: &Shared<'_>, part: &Part<'_, 'id>, spill: bool, code: &mut Emitting) -> Result<bool, CompileError> {
        let (id, free, link) = (shared.id, shared.free, shared.link);
        let (params, rest, shape, body) = (part.params, part.rest, part.shape, part.body);
        let spill = if spill {
            Some(link + 1)
        } else {
            None
        };
        let first = link + 1 + u8::from(spill.is_some());
        let mut emitter = Emitter {
            unit: self,
            top_level: id.is_none(),
            ops: Vec::new(),
            guard_of: Vec::new(),
            sited: Vec::new(),
            site: 0,
            labels: Vec::new(),
            fixups: Vec::new(),
            env: HashMap::default(),
            joins: Vec::new(),
            first,
            spill,
            top: 0,
            slots: 0,
            overflow: false,
            guards: Vec::new(),
            popped: Vec::new(),
            guard_info: Vec::new(),
            constant_closures: HashMap::default(),
        };
        if let Some(dst) = spill {
            emitter.op(Op::NewSpill { dst, count: 0 });
        }
        emitter.parameters(params, rest, shape)?;
        for (index, &var) in free.iter().enumerate() {
            emitter.env.insert(var, Loc::Upvalue(index as u32));
        }
        emitter.run(body)?;
        emitter.finish(code)
    }
}

/// Single clause (or top-level form) compiled by [`Unit::function`].
struct Part<'t, 'id> {
    params: &'t [Var],
    rest: Option<Var>,
    shape: Shape,
    body: Id<'id>,
}

/// Function-wide metadata shared across all clauses in [`Unit::function`].
struct Shared<'t> {
    id: Option<u32>,
    free: &'t [Var],
    link: u8,
}

/// Accumulated ops, guard ranges, and clause entry points for the function being emitted.
#[derive(Default)]
struct Emitting {
    ops: Vec<Op>,
    ranges: Vec<GuardRange>,
    /// The arity of each clause, and where its code starts.
    table: Vec<Entry>,
}

/// Where a value goes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Dest {
    /// Nowhere: the expression runs for its effect.
    Effect,
    /// Into a home.
    Into(u32),
    /// Back to the caller.
    Return,
}

/// Where a home is.
#[derive(Clone, Copy)]
enum Place {
    Reg(u8),
    Slot(u32),
}

/// Where a variable is.
#[derive(Clone, Copy)]
enum Loc {
    /// A parameter register.
    Reg(u8),
    Home(u32),
    Upvalue(u32),
    /// A join, by its index in [`Emitter::joins`].
    Join(usize),
}

/// A join: the label of its body, the homes of its parameters, and the one clause of its lambda.
struct Join<'id> {
    label: usize,
    first: u32,
    clause: Clause<'id>,
}

/// A guard: the label of its handler, the home of the `dynamic-wind` state at its start, and whether it is traced.
struct Guard {
    handler: usize,
    winders: u32,
    traced: bool,
}

/// A step of the walk. Each one is popped with the source site its instructions get.
enum Task<'id> {
    /// Compiles an expression. A call in it leaves the number of innermost guards given. See `Node::Outside`.
    Expr(Id<'id>, Dest, u32),
    Label(usize),
    Jump(usize),
    /// Gives back the homes from this one up.
    Release(u32),
    /// Binds a variable to the value in a home, boxing it if it is boxed.
    Bind(Var, u32),
    /// Branches on the value in home `test`.
    Branch { test: u32, then: Id<'id>, other: Id<'id>, dest: Dest },
    Switch { index: u32, arms: Span<'id, Id<'id>>, other: Id<'id>, dest: Dest },
    /// Calls the procedure in home `base` with the `count` arguments after it.
    Call { base: u32, count: u32, dest: Dest, leave: u32 },
    /// Runs a core intrinsic, a request or an intrinsic on the `count` arguments from home `base`.
    Prim { prim: Prim, base: u32, count: u32, spread: bool, dest: Dest, leave: u32 },
    /// Runs a 1–3 argument core intrinsic using its dedicated register op.
    Core { intrinsic: CoreIntrinsic, first: u32, count: u32, dest: Dest },
    /// Runs a 1–3 argument value intrinsic using its dedicated register op.
    Intrinsic { intrinsic: IntrinsicRef, first: u32, count: u32, dest: Dest },
    /// Copies arguments from `first` into `join`'s parameter homes and jumps outside `leave` guards.
    Jumps { join: usize, first: u32, leave: u32 },
    /// Boxes the boxed parameters of a join at the start of its body.
    BoxParams(usize),
    /// Stores the value in home `value` into the box of a variable.
    Assign { var: Var, value: u32, dest: Dest },
    /// Stores the value in home `value` into a module variable. `value_of` is the expression that made the value.
    Store { op: SlotOp, slot: u32, value: u32, value_of: Id<'id>, dest: Dest },
    PushGuard(usize),
    PopGuard,
    /// Takes the value a guard caught and binds the guard's variable to it.
    Caught(Var),
    /// Leaves the innermost guards, as many as given, until `Restore`.
    Leave(u32),
    Restore,
    /// Calls the procedure in home `base` with the `args` arguments after it, and takes `count` values into the homes from `homes`.
    Take { base: u32, args: u32, count: u32, homes: u32 },
}

/// Writes the bytecode of one function.
struct Emitter<'e, 'u, 'id, 'gc> {
    unit: &'e mut Unit<'u, 'id, 'gc>,
    top_level: bool,
    ops: Vec<Op>,
    /// The innermost guard of each instruction.
    guard_of: Vec<Option<usize>>,
    /// Pairs of an instruction index and a source site. Each pair marks the start of a run of instructions from that site.
    sited: Vec<(usize, u32)>,
    site: u32,
    /// The instruction each label is at, once it is known.
    labels: Vec<Option<usize>>,
    /// The jumps and the labels they go to.
    fixups: Vec<(usize, usize)>,
    env: HashMap<Var, Loc>,
    joins: Vec<Join<'id>>,
    /// The register of home 0.
    first: u8,
    spill: Option<u8>,
    /// The first free home.
    top: u32,
    /// The number of spill slots used.
    slots: u32,
    /// Whether a home fell past the registers without a spill array.
    overflow: bool,
    /// The guards around the code being written, innermost last.
    guards: Vec<usize>,
    /// The guards that each `Leave` took off, until its `Restore`.
    popped: Vec<Vec<usize>>,
    guard_info: Vec<Guard>,
    /// The constant closures made by lambda nodes, by node.
    constant_closures: HashMap<Id<'id>, u32>,
}

impl<'e, 'u, 'id, 'gc> Emitter<'e, 'u, 'id, 'gc> {
    fn op(&mut self, op: Op) {
        if self.sited.last().map_or(0, |&(_, site)| site) != self.site {
            self.sited.push((self.ops.len(), self.site));
        }
        self.ops.push(op);
        self.guard_of.push(self.guards.last().copied());
    }

    fn jump(&mut self, op: Op, label: usize) {
        self.fixups.push((self.ops.len(), label));
        self.op(op);
    }

    fn label(&mut self) -> usize {
        self.labels.push(None);
        self.labels.len() - 1
    }

    fn place(&mut self, home: u32) -> Place {
        let register = u32::from(self.first) + home;
        if register < u32::from(LIMIT) {
            return Place::Reg(register as u8);
        }
        let slot = register - u32::from(LIMIT);
        if self.spill.is_none() {
            self.overflow = true;
        }
        self.slots = self.slots.max(slot + 1);
        Place::Slot(slot)
    }

    fn alloc(&mut self) -> u32 {
        let home = self.top;
        self.top += 1;
        self.place(home);
        home
    }

    /// The register of the spill array. Without one, the function is compiled again, so any register will do.
    fn spill_reg(&self) -> u8 {
        self.spill.unwrap_or(SCRATCH)
    }

    /// Returns a register that holds the value of `home`, loading it into the `k`th read register if it is spilled.
    fn read(&mut self, home: u32, k: u8) -> u8 {
        match self.place(home) {
            Place::Reg(register) => register,
            Place::Slot(slot) => {
                let dst = READ + k;
                let spill = self.spill_reg();
                self.op(Op::LoadSpill { dst, spill, slot });
                dst
            }
        }
    }

    /// Returns the register that a value for `home` is written to. [`Emitter::store`] finishes the write.
    fn target(&mut self, home: u32) -> u8 {
        if home == NOWHERE {
            return TARGET;
        }
        match self.place(home) {
            Place::Reg(register) => register,
            Place::Slot(_) => TARGET,
        }
    }

    fn store(&mut self, home: u32) {
        if home != NOWHERE
            && let Place::Slot(slot) = self.place(home)
        {
            let spill = self.spill_reg();
            self.op(Op::StoreSpill { src: TARGET, spill, slot });
        }
    }

    /// Copies register `from` into `home`.
    fn copy_into(&mut self, home: u32, from: u8) {
        match self.place(home) {
            Place::Reg(register) => {
                if register != from {
                    self.op(Op::Move { dst: register, src: from });
                }
            }
            Place::Slot(slot) => {
                let spill = self.spill_reg();
                self.op(Op::StoreSpill { src: from, spill, slot });
            }
        }
    }

    /// Copies `home` into register `to`.
    fn load_into(&mut self, to: u8, home: u32) {
        match self.place(home) {
            Place::Reg(register) => {
                if register != to {
                    self.op(Op::Move { dst: to, src: register });
                }
            }
            Place::Slot(slot) => {
                let spill = self.spill_reg();
                self.op(Op::LoadSpill { dst: to, spill, slot });
            }
        }
    }

    /// Copies home `from` into home `to`.
    fn mov(&mut self, to: u32, from: u32) {
        let register = self.read(from, 0);
        self.copy_into(to, register);
    }

    /// Returns a register that holds the value of `var`, or its box if it is boxed.
    fn raw(&mut self, var: Var, k: u8) -> Result<u8, CompileError> {
        match self.env.get(&var).copied() {
            Some(Loc::Reg(register)) => Ok(register),
            Some(Loc::Home(home)) => Ok(self.read(home, k)),
            Some(Loc::Upvalue(index)) => {
                let dst = READ + k;
                self.op(Op::LoadUpvalue { dst, index });
                Ok(dst)
            }
            Some(Loc::Join(_)) | None => Err(CompileError::Unbound(var)),
        }
    }

    fn boxed(&self, var: Var) -> bool {
        self.unit.analysis.boxed.contains(&var)
    }

    /// Boxes the value in `home` in place.
    fn box_in_place(&mut self, home: u32) {
        let value = self.read(home, 0);
        let dst = self.target(home);
        self.op(Op::intrinsic1(dst, value, CoreIntrinsic::MakeBox));
        self.store(home);
    }

    /// The home that a value for `dest` is written to. A returned value is written to the top home, which nothing holds.
    fn result_home(&self, dest: Dest) -> u32 {
        match dest {
            Dest::Into(home) => home,
            Dest::Effect => NOWHERE,
            Dest::Return => self.top,
        }
    }

    /// Returns the value just written to `home`, if it is for the caller.
    fn deliver(&mut self, dest: Dest, home: u32) {
        if dest == Dest::Return {
            let src = self.read(home, 0);
            self.op(Op::Return { src });
        }
    }

    /// Writes the constant `value` for `dest`.
    fn constant(&mut self, dest: Dest, value: Value<'gc>) -> Result<(), CompileError> {
        if dest != Dest::Effect {
            let index = self.unit.constant(value)?;
            let home = self.result_home(dest);
            let dst = self.target(home);
            self.op(Op::LoadConst { dst, index });
            self.store(home);
            self.deliver(dest, home);
        }
        Ok(())
    }

    /// Takes the value of the call that just returned, for `dest`.
    fn take(&mut self, dest: Dest) {
        match dest {
            Dest::Effect => {}
            Dest::Into(home) => {
                let dst = self.target(home);
                self.op(Op::LoadAcc { dst });
                self.store(home);
            }
            Dest::Return => self.op(Op::ReturnReceived),
        }
    }

    /// Binds the parameters of the function, unpacking the ones past the parameter registers.
    fn parameters(&mut self, params: &[Var], rest: Option<Var>, shape: Shape) -> Result<(), CompileError> {
        let wide = shape.slots() > u64::from(MAX_PARAMS);
        // Overflow parameters arrive packed as a list in the final parameter register.
        let list = ARGS + MAX_PARAMS - 1;
        for (index, &var) in params.iter().enumerate() {
            if !wide || index < usize::from(MAX_PARAMS - 1) {
                self.env.insert(var, Loc::Reg(ARGS + index as u8));
                continue;
            }
            let home = self.alloc();
            let dst = self.target(home);
            self.op(Op::Car { dst, a: list });
            self.store(home);
            self.op(Op::Cdr { dst: list, a: list });
            self.env.insert(var, Loc::Home(home));
        }
        if let Some(var) = rest {
            let register = if wide {
                list
            } else {
                ARGS + params.len() as u8
            };
            self.env.insert(var, Loc::Reg(register));
        }
        for &var in params.iter().chain(rest.iter()) {
            if !self.boxed(var) {
                continue;
            }
            match self.env.get(&var).copied() {
                Some(Loc::Reg(register)) => self.op(Op::intrinsic1(register, register, CoreIntrinsic::MakeBox)),
                Some(Loc::Home(home)) => self.box_in_place(home),
                _ => return Err(CompileError::Unbound(var)),
            }
        }
        Ok(())
    }

    /// Returns the captures of a closure of `fun`. A free variable among `peers` is the closure in register `base` plus its position.
    fn captures(&mut self, fun: Fun<'id>, peers: &[Var], base: u8) -> Result<Vec<Capture>, CompileError> {
        let free = self.unit.analysis.free.get(&fun.index()).cloned().unwrap_or_default();
        let mut captures = Vec::with_capacity(free.len());
        for var in free {
            if let Some(position) = peers.iter().position(|&peer| peer == var) {
                captures.push(Capture::Register(base + position as u8));
                continue;
            }
            let capture = match self.env.get(&var).copied() {
                Some(Loc::Reg(register)) => Capture::Register(register),
                Some(Loc::Home(home)) => match self.place(home) {
                    Place::Reg(register) => Capture::Register(register),
                    Place::Slot(slot) => Capture::Spill { spill: self.spill_reg(), slot },
                },
                Some(Loc::Upvalue(index)) => Capture::Upvalue(index),
                Some(Loc::Join(_)) | None => return Err(CompileError::Unbound(var)),
            };
            captures.push(capture);
        }
        Ok(captures)
    }

    /// Makes the closure of the lambda node `id` for `dest`.
    fn closure(&mut self, id: Id<'id>, fun: Fun<'id>, dest: Dest) -> Result<(), CompileError> {
        if dest == Dest::Effect {
            return Ok(());
        }
        let captures = self.captures(fun, &[], 0)?;
        let home = self.result_home(dest);
        let dst = self.target(home);
        if captures.is_empty() {
            let index = self.unit.defer(fun, Vec::new(), true)?;
            self.constant_closures.insert(id, index);
            self.op(Op::LoadConst { dst, index });
        } else {
            let code = self.unit.defer(fun, captures, false)?;
            self.op(Op::NewClosure { dst, count: 1, code });
        }
        self.store(home);
        self.deliver(dest, home);
        Ok(())
    }

    /// Makes the closures of a `letrec` group into the homes from `first`. They can capture one another.
    fn group(&mut self, group: &[(Var, Fun<'id>)], first: u32) -> Result<(), CompileError> {
        let count = group.len() as u32;
        let in_registers = matches!(self.place(first + count - 1), Place::Reg(_));
        let base = match self.place(first) {
            Place::Reg(register) if in_registers => register,
            _ => SCRATCH,
        };
        if base == SCRATCH && group.len() > STAGE {
            return Err(CompileError::TooManyRegisters);
        }
        let peers: Vec<Var> = group.iter().map(|&(var, _)| var).collect();
        let mut all = Vec::with_capacity(group.len());
        for &(_, fun) in group {
            all.push(self.captures(fun, &peers, base)?);
        }
        if all.iter().all(Vec::is_empty) {
            for (position, &(_, fun)) in group.iter().enumerate() {
                let index = self.unit.defer(fun, Vec::new(), true)?;
                let home = first + position as u32;
                let dst = self.target(home);
                self.op(Op::LoadConst { dst, index });
                self.store(home);
            }
            return Ok(());
        }
        let mut code = None;
        for (&(_, fun), captures) in group.iter().zip(all) {
            let slot = self.unit.defer(fun, captures, false)?;
            code.get_or_insert(slot);
        }
        let code = code.ok_or(CompileError::TooManyRegisters)?;
        self.op(Op::NewClosure { dst: base, count: count as u8, code });
        if base == SCRATCH {
            for position in 0..count {
                self.copy_into(first + position, SCRATCH + position as u8);
            }
        }
        Ok(())
    }

    /// Builds a list of the values in the `count` homes from `first`, ending in the list in home `tail` or in `'()`. Returns the
    /// register that holds it.
    fn list(&mut self, first: u32, count: u32, tail: Option<u32>) -> Result<u8, CompileError> {
        let list = SCRATCH + 1;
        match tail {
            Some(home) => self.load_into(list, home),
            None => {
                let index = self.unit.constant(Value::NULL)?;
                self.op(Op::LoadConst { dst: list, index });
            }
        }
        for home in (first..first + count).rev() {
            self.load_into(SCRATCH, home);
            self.op(Op::CallCore2 { dst: list, a: SCRATCH, b: list, intrinsic: CoreIntrinsic::Cons });
        }
        Ok(list)
    }

    /// Takes the innermost `count` guards off until [`Emitter::restore`].
    fn leave(&mut self, count: u32) {
        let cut = self.guards.len().saturating_sub(count as usize);
        let popped = self.guards.split_off(cut);
        self.popped.push(popped);
    }

    fn restore(&mut self) {
        if let Some(popped) = self.popped.pop() {
            self.guards.extend(popped);
        }
    }

    /// Whether a call for `dest` can leave the frame: it returns its value, and no guard of this frame is around it.
    fn tail(&self, dest: Dest) -> bool {
        dest == Dest::Return && self.guards.is_empty()
    }

    /// Where the `count` values from home `base` are passed from: a row of registers, or a list.
    fn row(&mut self, base: u32, count: u32) -> Row {
        if count == 0 {
            return match self.place(base) {
                Place::Reg(register) => Row::At(register),
                Place::Slot(_) => Row::At(SCRATCH),
            };
        }
        if let (Place::Reg(register), Place::Reg(_)) = (self.place(base), self.place(base + count - 1)) {
            return Row::At(register);
        }
        if count as usize <= STAGE {
            for position in 0..count {
                self.load_into(SCRATCH + position as u8, base + position);
            }
            return Row::At(SCRATCH);
        }
        Row::List
    }

    /// Compiles the expression at `root` for the caller, then writes everything it holds.
    fn run(&mut self, root: Id<'id>) -> Result<(), CompileError> {
        let tree = self.unit.tree;
        let mut todo = vec![(Task::Expr(root, Dest::Return, 0), tree.site(root))];
        let mut then = Vec::new();
        while let Some((task, site)) = todo.pop() {
            self.site = site;
            if let Task::Expr(id, ..) = task {
                let own = tree.site(id);
                if own != 0 {
                    self.site = own;
                }
            }
            self.task(task, &mut then)?;
            let site = self.site;
            todo.extend(then.drain(..).rev().map(|task| (task, site)));
        }
        Ok(())
    }

    fn task(&mut self, task: Task<'id>, then: &mut Vec<Task<'id>>) -> Result<(), CompileError> {
        match task {
            Task::Expr(id, dest, leave) => self.expr(id, dest, leave, then)?,
            Task::Label(label) => self.labels[label] = Some(self.ops.len()),
            Task::Jump(label) => self.jump(Op::Jump { offset: 0 }, label),
            Task::Release(home) => self.top = home,
            Task::Take { base, args, count, homes } => {
                let Row::At(at) = self.row(base, args + 1) else { return Err(CompileError::TooManyArguments) };
                if usize::from(at) + count as usize > usize::from(SCRATCH) + STAGE {
                    return Err(CompileError::TooManyArguments);
                }
                self.op(Op::Call { base: at, args: args as u8 });
                self.op(Op::TakeValues { base: at, count: count as u8 });
                // The homes are above the call, so copying the last value first never overwrites one not yet copied.
                for position in (0..count).rev() {
                    self.copy_into(homes + position, at + position as u8);
                }
            }
            Task::Bind(var, home) => {
                self.env.insert(var, Loc::Home(home));
                if self.boxed(var) {
                    self.box_in_place(home);
                }
            }
            Task::Branch { test, then: yes, other, dest } => {
                self.top = test;
                let register = self.read(test, 0);
                let (no, end) = (self.label(), self.label());
                self.jump(Op::JumpIfFalse { test: register, offset: 0 }, no);
                then.push(Task::Expr(yes, dest, 0));
                if dest != Dest::Return {
                    then.push(Task::Jump(end));
                }
                then.extend([Task::Label(no), Task::Expr(other, dest, 0), Task::Label(end)]);
            }
            Task::Switch { index, arms, other, dest } => {
                self.top = index;
                let register = self.read(index, 0);
                let tree = self.unit.tree;
                let count = u32::try_from(tree[arms].len()).map_err(|_| CompileError::TooManyConstants)?;
                self.op(Op::Switch { index: register, low: 0, count });
                let mut labels = Vec::with_capacity(tree[arms].len() + 1);
                for _ in 0..=tree[arms].len() {
                    let label = self.label();
                    self.jump(Op::Jump { offset: 0 }, label);
                    labels.push(label);
                }
                let end = self.label();
                for (arm, &label) in tree[arms].iter().copied().chain(std::iter::once(other)).zip(&labels) {
                    then.extend([Task::Label(label), Task::Expr(arm, dest, 0)]);
                    if dest != Dest::Return {
                        then.push(Task::Jump(end));
                    }
                }
                then.push(Task::Label(end));
            }
            Task::Call { base, count, dest, leave } => {
                self.top = base;
                self.leave(leave);
                let tail = self.tail(dest);
                match self.row(base, count) {
                    Row::At(register) => {
                        let args = (count - 1) as u8;
                        if tail {
                            self.op(Op::TailCall { base: register, args });
                        } else {
                            self.op(Op::Call { base: register, args });
                        }
                    }
                    Row::List => {
                        let list = self.list(base + 1, count - 1, None)?;
                        self.load_into(SCRATCH, base);
                        debug_assert_eq!(list, SCRATCH + 1);
                        if tail {
                            self.op(Op::TailCallRequest { base: SCRATCH, args: 2, request: Request::Apply });
                        } else {
                            self.op(Op::CallRequest { base: SCRATCH, args: 2, request: Request::Apply });
                        }
                    }
                }
                if !tail {
                    self.take(dest);
                }
                self.restore();
            }
            Task::Prim { prim, base, count, spread, dest, leave } => {
                self.top = base;
                self.leave(leave);
                self.prim(prim, base, count, spread, dest)?;
                self.restore();
            }
            Task::Core { intrinsic, first, count, dest } => {
                let [a, b, c] = self.direct_args(first, count);
                let home = self.result_home(dest);
                let dst = self.target(home);
                self.op(match count {
                    1 => Op::intrinsic1(dst, a, intrinsic),
                    2 => Op::intrinsic2(dst, a, b, intrinsic),
                    _ => Op::CallCore3 { dst, a, b, c, intrinsic },
                });
                self.store(home);
                self.deliver(dest, home);
            }
            Task::Intrinsic { intrinsic, first, count, dest } => {
                let [a, b, c] = self.direct_args(first, count);
                let home = self.result_home(dest);
                let dst = self.target(home);
                let index = intrinsic.index();
                self.op(match count {
                    1 => Op::Intrinsic1 { dst, a, index },
                    2 => Op::Intrinsic2 { dst, a, b, index },
                    _ => Op::Intrinsic3 { dst, a, b, c, index },
                });
                self.store(home);
                self.deliver(dest, home);
            }
            Task::Jumps { join, first, leave } => {
                self.leave(leave);
                let tree = self.unit.tree;
                let (label, params) = (self.joins[join].label, self.joins[join].first);
                let count = tree[self.joins[join].clause.params].len() as u32;
                for position in 0..count {
                    self.mov(params + position, first + position);
                }
                self.jump(Op::Jump { offset: 0 }, label);
                self.restore();
            }
            Task::BoxParams(join) => {
                let tree = self.unit.tree;
                let first = self.joins[join].first;
                for (position, &var) in tree[self.joins[join].clause.params].iter().enumerate() {
                    if self.boxed(var) {
                        self.box_in_place(first + position as u32);
                    }
                }
            }
            Task::Assign { var, value, dest } => {
                if !self.boxed(var) {
                    return Err(CompileError::Unbound(var));
                }
                let cell = self.raw(var, 0)?;
                let register = self.read(value, 1);
                let home = self.result_home(dest);
                let dst = self.target(home);
                self.op(Op::intrinsic2(dst, cell, register, CoreIntrinsic::SetBox));
                self.store(home);
                self.deliver(dest, home);
            }
            Task::Store { op, slot, value, value_of, dest } => {
                let src = self.read(value, 0);
                if op == SlotOp::Store {
                    self.op(Op::StoreSlot { src, slot });
                } else {
                    self.op(Op::StoreSlotChecked { src, slot });
                }
                if self.top_level
                    && let Some(&index) = self.constant_closures.get(&value_of)
                {
                    self.unit.stored.push((slot, index));
                }
                self.constant(dest, Value::VOID)?;
            }
            Task::PushGuard(guard) => self.guards.push(guard),
            Task::PopGuard => {
                self.guards.pop();
            }
            Task::Caught(var) => {
                let home = self.alloc();
                let dst = self.target(home);
                self.op(Op::LoadAcc { dst });
                self.store(home);
                self.env.insert(var, Loc::Home(home));
                if self.boxed(var) {
                    self.box_in_place(home);
                }
            }
            Task::Leave(count) => self.leave(count),
            Task::Restore => self.restore(),
        }
        Ok(())
    }

    fn expr(&mut self, id: Id<'id>, dest: Dest, leave: u32, then: &mut Vec<Task<'id>>) -> Result<(), CompileError> {
        let tree = self.unit.tree;
        let node = tree[id];
        // A call leaves the guards itself, after its arguments are computed inside them.
        let leaves = match node {
            Node::App(..) => true,
            Node::Intrinsic(prim, _) | Node::ApplyIntrinsic(prim, _) => !matches!(prim, Prim::Slot(..) | Prim::Core(CoreIntrinsic::Winders)),
            _ => false,
        };
        if leave > 0 && !leaves {
            then.extend([Task::Leave(leave), Task::Expr(id, dest, 0), Task::Restore]);
            return Ok(());
        }
        match node {
            Node::Quote(value) => self.constant(dest, value)?,
            Node::Ref(var) => {
                if dest == Dest::Effect {
                    return Ok(());
                }
                let raw = self.raw(var, 0)?;
                if self.boxed(var) {
                    let home = self.result_home(dest);
                    let dst = self.target(home);
                    self.op(Op::intrinsic1(dst, raw, CoreIntrinsic::Unbox));
                    self.store(home);
                    self.deliver(dest, home);
                } else {
                    match dest {
                        Dest::Return => self.op(Op::Return { src: raw }),
                        Dest::Into(home) => self.copy_into(home, raw),
                        Dest::Effect => {}
                    }
                }
            }
            Node::If(test, yes, other) => {
                let home = self.alloc();
                then.extend([Task::Expr(test, Dest::Into(home), 0), Task::Branch { test: home, then: yes, other, dest }]);
            }
            Node::Switch(index, arms, other) => {
                let home = self.alloc();
                then.extend([Task::Expr(index, Dest::Into(home), 0), Task::Switch { index: home, arms, other, dest }]);
            }
            Node::Guard(var, traced, body, handler) => {
                let mark = self.top;
                let winders = self.alloc();
                let dst = self.target(winders);
                self.op(Op::LoadWinders { dst });
                self.store(winders);
                let (catch, end) = (self.label(), self.label());
                self.guard_info.push(Guard { handler: catch, winders, traced });
                let guard = self.guard_info.len() - 1;
                then.extend([Task::PushGuard(guard), Task::Expr(body, dest, 0), Task::PopGuard]);
                if dest != Dest::Return {
                    then.push(Task::Jump(end));
                }
                then.extend([Task::Label(catch), Task::Caught(var), Task::Expr(handler, dest, 0), Task::Label(end), Task::Release(mark)]);
            }
            Node::Outside(guards, call) => then.push(Task::Expr(call, dest, guards)),
            Node::Let(binds, body) if let Some(Received { take, inner, rest }) = receive_of(tree, binds, body) => {
                // A `receive`: the values of the call go straight into the homes of its variables.
                let Node::Intrinsic(_, args) = tree[take] else { unreachable!("a receive takes the values of a call") };
                let args = &tree[args][1..];
                let mark = self.top;
                let base = self.top;
                for &arg in args {
                    let home = self.alloc();
                    then.push(Task::Expr(arg, Dest::Into(home), 0));
                }
                let homes = self.top;
                for _ in &tree[inner] {
                    self.alloc();
                }
                let count = tree[inner].len() as u32;
                then.push(Task::Take { base, args: args.len() as u32 - 1, count, homes });
                for (position, &(var, _)) in tree[inner].iter().enumerate() {
                    then.push(Task::Bind(var, homes + position as u32));
                }
                then.extend([Task::Expr(rest, dest, 0), Task::Release(mark)]);
            }
            Node::Let(binds, body) => {
                let mark = self.top;
                let mut joins = Vec::new();
                for &(var, init) in &tree[binds] {
                    if let Some(join) = self.join(var)? {
                        joins.push(join);
                    } else if !self.unit.analysis.used.contains(&var) {
                        then.push(Task::Expr(init, Dest::Effect, 0));
                    } else {
                        let home = self.alloc();
                        then.extend([Task::Expr(init, Dest::Into(home), 0), Task::Bind(var, home)]);
                    }
                }
                then.push(Task::Expr(body, dest, 0));
                self.join_bodies(&joins, dest, then);
                then.push(Task::Release(mark));
            }
            Node::Letrec(binds, body) => {
                let mark = self.top;
                if is_group(tree, binds, &self.unit.analysis.boxed) {
                    let mut joins = Vec::new();
                    let mut group = Vec::new();
                    for &(var, init) in &tree[binds] {
                        if let Some(join) = self.join(var)? {
                            joins.push(join);
                        } else if let Node::Lambda(fun) = tree[init] {
                            group.push((var, fun));
                        }
                    }
                    if !group.is_empty() {
                        let first = self.top;
                        for &(var, _) in &group {
                            let home = self.alloc();
                            self.env.insert(var, Loc::Home(home));
                        }
                        self.group(&group, first)?;
                    }
                    then.push(Task::Expr(body, dest, 0));
                    self.join_bodies(&joins, dest, then);
                } else {
                    // Each variable starts as a box of `#<void>`, and the values are assigned in order.
                    let void = self.unit.constant(Value::VOID)?;
                    for &(var, _) in &tree[binds] {
                        let home = self.alloc();
                        let dst = self.target(home);
                        self.op(Op::LoadConst { dst, index: void });
                        self.store(home);
                        self.box_in_place(home);
                        self.env.insert(var, Loc::Home(home));
                    }
                    let value = self.alloc();
                    for &(var, init) in &tree[binds] {
                        then.extend([Task::Expr(init, Dest::Into(value), 0), Task::Assign { var, value, dest: Dest::Effect }]);
                    }
                    then.push(Task::Expr(body, dest, 0));
                }
                then.push(Task::Release(mark));
            }
            Node::Set(var, value) => {
                let home = self.alloc();
                then.extend([Task::Expr(value, Dest::Into(home), 0), Task::Assign { var, value: home, dest }, Task::Release(home)]);
            }
            Node::App(callee, args) => {
                if let Node::Ref(var) = tree[callee]
                    && let Some(Loc::Join(join)) = self.env.get(&var).copied()
                {
                    let first = self.top;
                    for &arg in &tree[args] {
                        let home = self.alloc();
                        then.push(Task::Expr(arg, Dest::Into(home), 0));
                    }
                    then.extend([Task::Jumps { join, first, leave }, Task::Release(first)]);
                    return Ok(());
                }
                let base = self.top;
                let count = tree[args].len() as u32 + 1;
                for _ in 0..count {
                    self.alloc();
                }
                then.push(Task::Expr(callee, Dest::Into(base), 0));
                for (position, &arg) in tree[args].iter().enumerate() {
                    then.push(Task::Expr(arg, Dest::Into(base + 1 + position as u32), 0));
                }
                then.push(Task::Call { base, count, dest, leave });
            }
            Node::Lambda(fun) => self.closure(id, fun, dest)?,
            Node::Intrinsic(prim, args) => self.intrinsic(prim, args, false, dest, leave, then)?,
            Node::ApplyIntrinsic(prim, args) => self.intrinsic(prim, args, true, dest, leave, then)?,
            Node::OptionalLambda(..) | Node::KeywordApp(..) => return Err(CompileError::Unexpanded),
        }
        Ok(())
    }

    /// If `var` is a join, gives its parameters homes, binds it, and returns its index.
    fn join(&mut self, var: Var) -> Result<Option<usize>, CompileError> {
        let Some(&fun) = self.unit.analysis.joins.get(&var) else { return Ok(None) };
        let tree = self.unit.tree;
        // The analysis makes joins of lambdas with one clause only.
        let Some(clause) = tree.single(fun) else { return Ok(None) };
        let first = self.top;
        for &param in &tree[clause.params] {
            let home = self.alloc();
            self.env.insert(param, Loc::Home(home));
        }
        let label = self.label();
        self.joins.push(Join { label, first, clause });
        let join = self.joins.len() - 1;
        self.env.insert(var, Loc::Join(join));
        Ok(Some(join))
    }

    /// Writes the bodies of `joins` after the body of the form that binds them. Each body's value goes to `dest`.
    fn join_bodies(&mut self, joins: &[usize], dest: Dest, then: &mut Vec<Task<'id>>) {
        if joins.is_empty() {
            return;
        }
        let end = self.label();
        for &join in joins {
            if dest != Dest::Return {
                then.push(Task::Jump(end));
            }
            let body = self.joins[join].clause.body;
            then.extend([Task::Label(self.joins[join].label), Task::BoxParams(join), Task::Expr(body, dest, 0)]);
        }
        then.push(Task::Label(end));
    }

    /// Compiles an intrinsic node. `spread` is set for an `ApplyIntrinsic`, whose last argument is a list of more arguments.
    fn intrinsic(&mut self, prim: Prim, args: Span<'id, Id<'id>>, spread: bool, dest: Dest, leave: u32, then: &mut Vec<Task<'id>>) -> Result<(), CompileError> {
        let tree = self.unit.tree;
        let count = tree[args].len();
        if let Prim::Slot(op, slot) = prim {
            if spread || count != op.arity() {
                return Err(CompileError::Arity { prim, expected: ExpectedArity::Exactly(op.arity() as u32), got: count });
            }
            let len = self.unit.owner.map_or(0, |module| module.items(self.unit.mc).len());
            if slot as usize >= len {
                return Err(CompileError::UnknownSlot(slot));
            }
            match op {
                SlotOp::Load | SlotOp::LoadChecked => {
                    if op == SlotOp::Load && dest == Dest::Effect {
                        return Ok(());
                    }
                    let home = self.result_home(dest);
                    let dst = self.target(home);
                    if op == SlotOp::Load {
                        self.op(Op::LoadSlot { dst, slot });
                    } else {
                        self.op(Op::LoadSlotChecked { dst, slot });
                    }
                    self.store(home);
                    self.deliver(dest, home);
                }
                SlotOp::Store | SlotOp::StoreChecked => {
                    let value_of = tree[args][0];
                    let value = self.alloc();
                    then.extend([Task::Expr(value_of, Dest::Into(value), 0), Task::Store { op, slot, value, value_of, dest }, Task::Release(value)]);
                }
            }
            return Ok(());
        }
        // `values` has no side effects; in effect position, just evaluate its arguments.
        if !spread && dest == Dest::Effect && prim == Prim::Core(CoreIntrinsic::Values) {
            for &arg in &tree[args] {
                then.push(Task::Expr(arg, Dest::Effect, 0));
            }
            return Ok(());
        }
        if !spread && count == 0 && prim == Prim::Core(CoreIntrinsic::Winders) {
            if dest != Dest::Effect {
                let home = self.result_home(dest);
                let dst = self.target(home);
                self.op(Op::LoadWinders { dst });
                self.store(home);
                self.deliver(dest, home);
            }
            return Ok(());
        }
        let first = self.top;
        for &arg in &tree[args] {
            let home = self.alloc();
            then.push(Task::Expr(arg, Dest::Into(home), 0));
        }
        let count = count as u32;
        match prim {
            Prim::Core(intrinsic) if leave == 0 && !spread && (1..=3).contains(&count) && !(intrinsic == CoreIntrinsic::Values && dest == Dest::Return) => {
                then.push(Task::Core { intrinsic, first, count, dest });
            }
            Prim::Intrinsic(intrinsic) if leave == 0 && !spread && (1..=3).contains(&count) && !intrinsic.def().calls() => {
                then.push(Task::Intrinsic { intrinsic, first, count, dest });
            }
            _ => then.push(Task::Prim { prim, base: first, count, spread, dest, leave }),
        }
        Ok(())
    }

    /// Reads the `count` arguments of an instruction with up to three arguments from home `first` on. An argument that is not there
    /// is register 0.
    fn direct_args(&mut self, first: u32, count: u32) -> [u8; 3] {
        self.top = first;
        let mut registers = [0; 3];
        for position in 0..count.min(3) {
            registers[position as usize] = self.read(first + position, position as u8);
        }
        registers
    }

    /// Runs `prim` on the `count` arguments from home `base`, in its general form.
    fn prim(&mut self, prim: Prim, base: u32, count: u32, spread: bool, dest: Dest) -> Result<(), CompileError> {
        let tail = self.tail(dest);
        let row = self.row(base, count);
        let list = match row {
            Row::At(_) => None,
            Row::List if spread => Some(self.list(base, count - 1, Some(base + count - 1))?),
            Row::List => Some(self.list(base, count, None)?),
        };
        let args = count as u8;
        match (prim, row) {
            // `values` for the caller returns its arguments as values.
            (Prim::Core(CoreIntrinsic::Values), _) if dest == Dest::Return => {
                let op = match (row, list) {
                    (Row::At(at), _) if spread => Op::ReturnSpread { base: at, args },
                    (Row::At(at), _) => Op::ReturnValues { src: at, count: args },
                    (Row::List, Some(list)) => Op::ReturnSpread { base: list, args: 1 },
                    (Row::List, None) => return Err(CompileError::TooManyArguments),
                };
                self.op(op);
                return Ok(());
            }
            (Prim::Core(intrinsic), Row::At(at)) => {
                if spread {
                    self.op(Op::ApplyCore { base: at, args, intrinsic });
                } else {
                    self.op(Op::CallCore { base: at, args, intrinsic });
                }
                self.take(dest);
            }
            (Prim::Core(intrinsic), Row::List) => {
                let list = list.ok_or(CompileError::TooManyArguments)?;
                self.op(Op::ApplyCore { base: list, args: 1, intrinsic });
                self.take(dest);
            }
            // A `collect` is a call whose values are taken as a list.
            (Prim::Request(Request::Collect), Row::At(at)) if !spread => {
                self.op(Op::Call { base: at, args: args.saturating_sub(1) });
                match dest {
                    Dest::Effect => {}
                    Dest::Into(home) => {
                        let dst = self.target(home);
                        self.op(Op::LoadValues { dst });
                        self.store(home);
                    }
                    Dest::Return => {
                        self.op(Op::LoadValues { dst: READ });
                        self.op(Op::Return { src: READ });
                    }
                }
            }
            // The consumer is below the producer, so it is still in place when the producer returns.
            (Prim::Request(Request::Receive), Row::At(at)) if !spread => {
                self.op(Op::Call { base: at + 1, args: args.saturating_sub(2) });
                if tail {
                    self.op(Op::TailCallReceived { base: at });
                } else {
                    self.op(Op::CallReceived { base: at });
                    self.take(dest);
                }
            }
            (Prim::Request(request), Row::At(at)) => {
                let op = match (tail, spread) {
                    (true, false) => Op::TailCallRequest { base: at, args, request },
                    (true, true) => Op::TailApplyRequest { base: at, args, request },
                    (false, false) => Op::CallRequest { base: at, args, request },
                    (false, true) => Op::ApplyRequest { base: at, args, request },
                };
                self.op(op);
                if !tail {
                    self.take(dest);
                }
            }
            (Prim::Request(request), Row::List) => {
                let list = list.ok_or(CompileError::TooManyArguments)?;
                if tail {
                    self.op(Op::TailApplyRequest { base: list, args: 1, request });
                } else {
                    self.op(Op::ApplyRequest { base: list, args: 1, request });
                    self.take(dest);
                }
            }
            (Prim::Intrinsic(intrinsic), Row::At(at)) if !spread => {
                let index = intrinsic.index();
                let op = match (intrinsic.def().calls(), tail) {
                    (true, true) => Op::TailCallIntrinsic { base: at, args, index },
                    (true, false) => Op::CallIntrinsic { base: at, args, index },
                    (false, _) => Op::Intrinsic { base: at, args, index },
                };
                self.op(op);
                if !(tail && intrinsic.def().calls()) {
                    self.take(dest);
                }
            }
            (Prim::Intrinsic(intrinsic), Row::At(at)) if !intrinsic.def().calls() => {
                self.op(Op::ApplyIntrinsic { base: at, args, index: intrinsic.index() });
                self.take(dest);
            }
            (Prim::Intrinsic(intrinsic), Row::List) if !intrinsic.def().calls() => {
                let list = list.ok_or(CompileError::TooManyArguments)?;
                self.op(Op::ApplyIntrinsic { base: list, args: 1, index: intrinsic.index() });
                self.take(dest);
            }
            (Prim::Intrinsic(intrinsic), _) => {
                return Err(CompileError::Arity { prim, expected: intrinsic.def().expected_arity(), got: count as usize });
            }
            (Prim::Slot(op, _), _) => {
                return Err(CompileError::Arity { prim, expected: ExpectedArity::Exactly(op.arity() as u32), got: count as usize });
            }
        }
        Ok(())
    }

    /// Resolves jump fixups and appends this clause's ops, guard ranges, and line info to `code`.
    /// Returns `false` without modifying `code` if homes overflowed without a spill array.
    fn finish(mut self, code: &mut Emitting) -> Result<bool, CompileError> {
        if self.overflow {
            return Ok(false);
        }
        for &(at, label) in &self.fixups {
            let target = self.labels[label].expect("every label is placed");
            let offset = i32::try_from(target as isize - (at as isize + 1)).map_err(|_| CompileError::TooManyConstants)?;
            if let Op::Jump { offset: jump } | Op::JumpIfFalse { offset: jump, .. } = &mut self.ops[at] {
                *jump = offset;
            }
        }
        if let Some(dst) = self.spill {
            self.ops[0] = Op::NewSpill { dst, count: self.slots };
        }
        let mut ranges: Vec<GuardRange> = Vec::new();
        let mut last = None;
        let guard_of = std::mem::take(&mut self.guard_of);
        for (pc, &guard) in guard_of.iter().enumerate() {
            let pc = pc as u32;
            match guard {
                Some(guard) if last == Some(guard) => {
                    if let Some(range) = ranges.last_mut() {
                        range.end = pc + 1;
                    }
                }
                Some(guard) => {
                    let info = &self.guard_info[guard];
                    let handler = self.labels[info.handler].expect("every handler is placed") as u32;
                    let (winders, traced) = (info.winders, info.traced);
                    let winders = match self.place(winders) {
                        Place::Reg(register) => Capture::Register(register),
                        Place::Slot(slot) => Capture::Spill { spill: self.spill_reg(), slot },
                    };
                    ranges.push(GuardRange { start: pc, end: pc + 1, handler, winders: Some(winders), traced });
                }
                None => {}
            }
            last = guard;
        }
        // The clause's code starts where the code of the clauses before it ends, so its positions move by that much.
        let offset = code.ops.len();
        let unit = self.unit;
        // A later clause may start with ops that have no position, such as its prologue. A row without a position at its start keeps them
        // out of the last range of the clause before it.
        if offset > 0 && self.sited.first().is_none_or(|&(pc, _)| pc != 0) {
            unit.lines.push(Line { pc: offset as u32, source: u32::MAX, offset: 0, inlined: 0 });
        }
        for &(pc, site) in &self.sited {
            // A row without a position ends the range of the row before it.
            let (source, at, inlined) = unit.located(site).unwrap_or((u32::MAX, 0, 0));
            unit.lines.push(Line { pc: (offset + pc) as u32, source, offset: at, inlined });
        }
        let moved = offset as u32;
        for range in ranges {
            code.ranges.push(GuardRange { start: range.start + moved, end: range.end + moved, handler: range.handler + moved, ..range });
        }
        code.ops.append(&mut self.ops);
        Ok(true)
    }
}

/// Where the values of a call are passed from.
#[derive(Clone, Copy)]
enum Row {
    /// A row of registers from this one.
    At(u8),
    /// A list, built by [`Emitter::list`].
    List,
}

/// The parts of a `receive` that the front end builds: the take, the bindings of the variables, and the body.
struct Received<'id> {
    take: Id<'id>,
    inner: Span<'id, (Var, Id<'id>)>,
    rest: Id<'id>,
}

/// Matches the `receive` that the front end builds: `(let ((t (take-values n f arg ...))) (let ((a (taken t 0)) ...) body))`.
fn receive_of<'id>(tree: &L0<'id, '_>, binds: Span<'id, (Var, Id<'id>)>, body: Id<'id>) -> Option<Received<'id>> {
    let &[(held, take)] = &tree[binds] else { return None };
    let Node::Intrinsic(Prim::Request(Request::Take), args) = tree[take] else { return None };
    let &[count, _, ..] = &tree[args] else { return None };
    let Node::Quote(count) = tree[count] else { return None };
    let Node::Let(inner, rest) = tree[body] else { return None };
    if count.as_fixnum() != i64::try_from(tree[inner].len()).ok() {
        return None;
    }
    for (index, &(_, read)) in tree[inner].iter().enumerate() {
        let Node::Intrinsic(Prim::Core(CoreIntrinsic::Taken), parts) = tree[read] else { return None };
        let &[from, at] = &tree[parts] else { return None };
        let from_held = matches!(tree[from], Node::Ref(var) if var == held);
        let at_index = matches!(tree[at], Node::Quote(value) if value.as_fixnum() == i64::try_from(index).ok());
        if !from_held || !at_index {
            return None;
        }
    }
    Some(Received { take, inner, rest })
}
