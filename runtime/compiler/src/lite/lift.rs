//! Rebuilds the [`L5`](l5) program of a form from its bytecode, so that the code generator can compile a form that already runs.
//!
//! [`Decoder`] turns the operations of a clause into blocks of `L5` instructions whose values are still the registers of the frame, and
//! [`Draft::finish`] gives each value a name of its own. Two or more operations can stand for one instruction: an operation that leaves
//! open values and the one that takes them, a mark and its call, a search and its jumps, and the closures of a group with their captures.

use std::ops::Range;

use ragwort_common_alloc::{Arena, CollectIn, Vec as ArenaVec};
use ragwort_common_core::host::{HostDef, HostFlags};
use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::packed::Packed;
use ragwort_common_core::{ExpectedArity, Fault};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_wasm_layout::lite::LiteBody;

use super::emit::Constant;
use super::op::{HEAD, Op, WANT_ALL, WANT_BOUND, WANT_NONE, WANT_TAIL};
use crate::front::{CompileError, MachineOp, Request, SlotOp};
use crate::passes::Prim;
use crate::passes::l5::{self, Block, BlockData, Captured, Code, Draft, DraftCall, DraftGuard, End, Head, Inst, Keys, Program, Val};

/// The units of compile work that an operation costs here.
const OP_WORK: u64 = 16;

/// The registers of a call before its arguments.
const ARGS: u32 = HEAD as u32;

/// A function to rebuild.
#[derive(Clone, Copy)]
pub struct Source<'f, 'gc> {
    pub body: &'f LiteBody,
    /// The code of a function inside it is given by the function's number in the form.
    pub constants: &'f [Constant<'gc>],
    /// The number of its lambda, or `None` for the form's thunk.
    pub lambda: Option<u32>,
    /// The first operation of each range that has a source site, and the number of the site.
    pub sites: &'f [(u32, u32)],
}

/// Rebuilds the functions of a form.
pub struct Lift<'a, 'f, 'gc> {
    arena: &'a Arena,
    mc: &'f Mutation<'gc>,
    /// The functions of the form. A function comes before the ones inside it.
    functions: &'f [Source<'f, 'gc>],
    /// The declarations of the host functions, one list for each library.
    hosts: &'f [&'f [HostDef]],
    /// The function of the program that is the first clause of each function so far, by its number in `functions`.
    lifted: Vec<Option<u32>>,
}

impl<'a, 'f, 'gc> Lift<'a, 'f, 'gc> {
    /// `hosts` has the declarations of the host functions that `functions` call.
    pub fn new(arena: &'a Arena, mc: &'f Mutation<'gc>, functions: &'f [Source<'f, 'gc>], hosts: &'f [&'f [HostDef]]) -> Self {
        Lift { arena, mc, functions, hosts, lifted: vec![None; functions.len()] }
    }

    /// Returns the program of the form, and which of its functions is the first clause of each of the given ones. The later clauses come before it, the
    /// last one first.
    pub fn program(mut self) -> Result<(Program<'a, 'gc>, Vec<u32>), CompileError> {
        let mut program = self.arena.vec();
        // A program has the functions in the opposite order: a function comes after those whose closures it makes.
        for number in (0..self.functions.len()).rev() {
            self.function(number, &mut program)?;
        }
        let first = self.lifted.into_iter().flatten().collect();
        Ok((Program { functions: program }, first))
    }

    /// Adds the clauses of function `number` to `program`, the first one last.
    fn function(&mut self, number: usize, program: &mut ArenaVec<'a, l5::Function<'a, 'gc>>) -> Result<(), CompileError> {
        let function = self.functions[number];
        let clauses = &function.body.clauses;
        self.mc.spend_work(function.body.ops.len() as u64 * OP_WORK)?;
        if clauses.is_empty() {
            self.lifted[number] = Some(Self::count(program)?);
            program.push(l5::Function::refusing(self.arena, function.lambda.unwrap_or_default()));
            return Ok(());
        }
        let mut later = Vec::new();
        for (index, clause) in clauses.iter().enumerate().rev() {
            let end = match clauses.get(index + 1) {
                Some(next) => next.entry,
                None => function.body.ops.len() as u32,
            };
            let head = Head {
                id: function.lambda,
                this: Val(u32::from(function.body.registers)),
                params: u32::from(clause.required) + u32::from(clause.optional),
                optional: u32::from(clause.optional),
                rest: clause.rest,
                upvalues: u32::from(function.body.upvalues),
            };
            let mut lifted = Decoder::draft(self, function, clause.entry..end)?.finish(self.mc, self.arena, &head)?;
            let at = Self::count(program)?;
            if index > 0 {
                later.push(at);
            } else {
                lifted.more = later.iter().rev().copied().collect_in(self.arena);
                self.lifted[number] = Some(at);
            }
            program.push(lifted);
        }
        Ok(())
    }

    fn count(program: &[l5::Function<'a, 'gc>]) -> Result<u32, CompileError> {
        u32::try_from(program.len()).map_err(|_| CompileError::TooLarge)
    }
}

/// A guard of the clause.
struct Covered {
    handler: u32,
    start: u32,
    /// The operation after its body.
    end: u32,
    caught: u16,
    winders: Option<u16>,
    traced: bool,
}

/// An instruction or an end whose results have no register yet.
enum Made<'a> {
    Call { callee: Val, args: ArenaVec<'a, Val> },
    Prim { prim: Prim, args: ArenaVec<'a, Val>, spread: bool },
}

/// The open values that the next operation takes. See [`op`](super::op).
enum Open<'a> {
    /// The registers before this one.
    Until(u32),
    /// The registers before this one, and then the items of the list that it holds.
    List(u32),
    /// What this returns. The values start at this register.
    Results(Made<'a>, u32),
}

/// A closure of the group that is being made.
struct Closure<'a> {
    to: Val,
    function: u32,
    captures: Option<ArenaVec<'a, Captured>>,
}

/// Turns the operations of a clause into a [`Draft`].
struct Decoder<'a, 'l, 'f, 'gc> {
    form: &'l Lift<'a, 'f, 'gc>,
    function: Source<'f, 'gc>,
    /// The operations of the clause. The tables below count from the first one.
    range: Range<u32>,
    /// Whether a block starts at each operation.
    starts: Vec<bool>,
    /// The first register of the window before each operation.
    windows: Vec<u32>,
    /// The guard that catches what each operation raises.
    covers: Vec<Option<u32>>,
    /// The guard whose body has each operation in it, which is another one for a call that leaves guards.
    insides: Vec<Option<u32>>,
    guards: Vec<Covered>,
    /// The start of each guard and its number in `guards`, sorted.
    guard_starts: Vec<(u32, u32)>,
    /// The block to go to for each operation, once something goes there.
    entries: Vec<Option<Block>>,
    draft: Draft<'a, 'gc>,
    /// The operations whose blocks are to be decoded.
    todo: Vec<(u32, Block)>,
    /// The handlers whose first block is to be connected.
    handlers: Vec<(Block, u32)>,
    block: Block,
    /// Whether the block has its end.
    ended: bool,
    /// The operation being decoded, and the one after it.
    at: u32,
    next: u32,
    open: Option<Open<'a>>,
    /// The key and the value of the mark for the next call.
    mark: Option<[Val; 2]>,
    /// The keys for the next switch, and whether `equal?` compares them.
    search: Option<(&'f [Value<'gc>], bool)>,
    closures: Vec<Closure<'a>>,
}

impl<'a, 'l, 'f, 'gc> Decoder<'a, 'l, 'f, 'gc> {
    fn draft(form: &'l Lift<'a, 'f, 'gc>, function: Source<'f, 'gc>, range: Range<u32>) -> Result<Draft<'a, 'gc>, CompileError> {
        let count = range.len();
        // The register after those of the frame holds the running closure.
        let registers = u32::from(function.body.registers) + 1;
        let mut decoder = Decoder {
            form,
            function,
            starts: vec![false; count],
            windows: vec![0; count],
            covers: vec![None; count],
            insides: vec![None; count],
            guards: Vec::new(),
            guard_starts: Vec::new(),
            entries: vec![None; count],
            draft: Draft { blocks: Vec::new(), inside: Vec::new(), calls: Vec::new(), guards: Vec::new(), registers, values: registers },
            todo: Vec::new(),
            handlers: Vec::new(),
            block: Block(0),
            ended: false,
            at: range.start,
            next: range.start,
            open: None,
            mark: None,
            search: None,
            closures: Vec::new(),
            range,
        };
        decoder.find_guards()?;
        decoder.scan()?;
        decoder.run()?;
        Ok(decoder.draft)
    }

    /// Collects the guards of the clause. Those of the bytecode that have the same handler are one guard with holes.
    fn find_guards(&mut self) -> Result<(), CompileError> {
        let mut ranges = Vec::new();
        let mc = self.form.mc;
        // Each clause looks at the guards of all clauses.
        mc.spend_work(self.function.body.guards.len() as u64)?;
        for guard in self.function.body.guards.iter().filter(|guard| self.range.contains(&guard.handler)) {
            match self.guards.last_mut().filter(|last| last.handler == guard.handler) {
                Some(last) => last.end = guard.end,
                None => {
                    let &ragwort_wasm_layout::lite::LiteGuard { start, end, handler, caught, winders, traced, .. } = guard;
                    self.guards.push(Covered { handler, start, end, caught, winders, traced });
                }
            }
            ranges.push((self.guards.len() - 1, guard.start..guard.end));
        }
        // An inner guard comes before those around it, so it is painted over them.
        for (number, range) in ranges.into_iter().rev() {
            mc.spend_work(range.len() as u64)?;
            for at in range {
                let at = self.index(at)?;
                self.covers[at] = Some(number as u32);
            }
        }
        for number in (0..self.guards.len()).rev() {
            let Covered { start, end, handler, traced, .. } = self.guards[number];
            let first = self.index(start)?;
            mc.spend_work(u64::from(end - start))?;
            self.guard_starts.push((start, number as u32));
            // So far, the guards around this one are painted.
            self.draft.guards.push(DraftGuard { handler: Block(0), traced, outer: self.insides[first] });
            self.insides[first..first + (end - start) as usize].fill(Some(number as u32));
            self.start(start);
            self.start(end);
            self.start(handler);
        }
        self.draft.guards.reverse();
        self.guard_starts.sort_unstable();
        Ok(())
    }

    /// Finds the operations where blocks start, and where the window is.
    fn scan(&mut self) -> Result<(), CompileError> {
        let mut window = 0;
        let mut handlers = vec![false; self.starts.len()];
        for guard in &self.guards {
            handlers[self.index(guard.handler)?] = true;
        }
        for at in self.range.clone() {
            let index = self.index(at)?;
            if handlers[index] {
                window = 0;
            }
            self.windows[index] = window;
            let op = self.op(at)?;
            match op {
                Op::Shift { first } => window = u32::from(first),
                Op::Jump { .. } | Op::Loop { .. } => self.start(Self::target(op, at)?),
                Op::JumpIfFalse { .. } | Op::JumpIfTrue { .. } => {
                    self.start(Self::target(op, at)?);
                    self.start(at + 1);
                }
                Op::Switch { count, .. } => self.start(at + 1 + u32::from(count)),
                _ if op.is_test() => self.start(at + 2),
                _ if op.resets_window() => window = 0,
                _ => {}
            }
        }
        Ok(())
    }

    /// Notes that a block starts at `at`. A jump that never runs can go to the end of the clause, where no operation is.
    fn start(&mut self, at: u32) {
        if let Ok(index) = self.index(at) {
            self.starts[index] = true;
        }
    }

    fn index(&self, at: u32) -> Result<usize, CompileError> {
        if !self.range.contains(&at) {
            return Err(CompileError::InvalidIrFound("a place outside its clause"));
        }
        Ok((at - self.range.start) as usize)
    }

    fn op(&self, at: u32) -> Result<Op, CompileError> {
        let word = self.function.body.ops.get(at as usize);
        word.and_then(|&word| Op::unpack(word)).ok_or(CompileError::InvalidIrFound("no operation"))
    }

    /// Returns the operation that the jump `op` at `at` goes to.
    fn target(op: Op, at: u32) -> Result<u32, CompileError> {
        let offset = match op {
            Op::Jump { offset } | Op::Loop { offset } => offset.get(),
            Op::JumpIfFalse { offset, .. } | Op::JumpIfTrue { offset, .. } => i32::from(offset),
            _ => return Err(CompileError::InvalidIrFound("a jump that is no jump")),
        };
        (at + 1).checked_add_signed(offset).ok_or(CompileError::InvalidIrFound("a jump out of its function"))
    }

    fn run(&mut self) -> Result<(), CompileError> {
        // Nothing jumps to the first block.
        let entry = self.new_block(None, None);
        let first = self.enter(self.range.start)?;
        self.draft.blocks[entry.0 as usize].end = End::Jump(first, self.form.arena.vec());
        loop {
            if let Some((handler, at)) = self.handlers.pop() {
                let to = self.enter(at)?;
                self.draft.blocks[handler.0 as usize].end = End::Jump(to, self.form.arena.vec());
            } else if let Some((at, block)) = self.todo.pop() {
                self.decode(at, block)?;
            } else {
                return Ok(());
            }
        }
    }

    fn new_block(&mut self, guard: Option<u32>, inside: Option<u32>) -> Block {
        let arena = self.form.arena;
        let block = Block(self.draft.blocks.len() as u32);
        // The end is replaced once the block is decoded.
        let end = End::Return(Val(self.draft.registers - 1));
        self.draft.blocks.push(BlockData { params: arena.vec(), insts: arena.vec(), sites: Vec::new(), end, end_site: 0, guard });
        self.draft.inside.push(inside);
        self.draft.calls.push(Vec::new());
        block
    }

    /// Returns the block to go to for operation `at`. If guards start there, it is the one that starts the outermost of them.
    fn enter(&mut self, at: u32) -> Result<Block, CompileError> {
        let index = self.index(at)?;
        if let Some(block) = self.entries[index] {
            return Ok(block);
        }
        let mut entry = self.new_block(self.covers[index], self.insides[index]);
        self.todo.push((at, entry));
        let mut next = self.guard_starts.partition_point(|&(start, _)| start < at);
        while let Some(&(_, number)) = self.guard_starts.get(next).filter(|&&(start, _)| start == at) {
            next += 1;
            let number = number as usize;
            let Covered { handler: handler_at, caught, winders, .. } = self.guards[number];
            let outer = self.draft.guards[number].outer;
            let handler = self.new_block(outer, outer);
            let winders = winders.map(|register| Val(u32::from(register)));
            let data = &mut self.draft.blocks[handler.0 as usize];
            data.insts.push(Inst::Caught { dst: Val(u32::from(caught)), winders });
            data.sites.push(0);
            self.draft.guards[number].handler = handler;
            self.handlers.push((handler, handler_at));
            let start = self.new_block(outer, outer);
            self.draft.blocks[start.0 as usize].end = End::Guard { body: entry, handler };
            entry = start;
        }
        self.entries[index] = Some(entry);
        Ok(entry)
    }

    /// Decodes the operations from `at` on into `block`, up to one that ends it.
    fn decode(&mut self, at: u32, block: Block) -> Result<(), CompileError> {
        self.block = block;
        self.ended = false;
        self.next = at;
        while !self.ended {
            self.at = self.next;
            self.next += 1;
            let index = self.index(self.at)?;
            let op = self.op(self.at)?;
            if !matches!(op, Op::Closure { .. } | Op::Fill { .. } | Op::Shift { .. }) {
                self.make_closures();
            }
            if !op.takes_open() {
                self.drop_open();
            }
            if self.at != at && self.starts[index] {
                let to = self.enter(self.at)?;
                self.end(End::Jump(to, self.form.arena.vec()));
                break;
            }
            if op.needs_site() && self.draft.blocks[self.block.0 as usize].guard != self.covers[index] {
                // A call that leaves a guard is in a block of its own. What cannot raise can stay in it.
                let to = self.new_block(self.covers[index], self.insides[index]);
                self.end(End::Jump(to, self.form.arena.vec()));
                self.block = to;
                self.ended = false;
            }
            self.operation(op)?;
        }
        if self.open.is_some() || self.mark.is_some() || self.search.is_some() || !self.closures.is_empty() {
            return Err(CompileError::InvalidIrFound("an operation that waits for another one"));
        }
        Ok(())
    }

    /// Returns the source site of the operation being decoded.
    fn site(&self) -> u32 {
        let sites = self.function.sites;
        match sites.partition_point(|&(start, _)| start <= self.at).checked_sub(1) {
            Some(index) => sites[index].1,
            None => 0,
        }
    }

    fn push(&mut self, inst: Inst<'a, 'gc>) {
        let site = self.site();
        let block = &mut self.draft.blocks[self.block.0 as usize];
        block.insts.push(inst);
        block.sites.push(site);
    }

    fn end(&mut self, end: End<'a, 'gc>) {
        let site = self.site();
        let block = &mut self.draft.blocks[self.block.0 as usize];
        block.end = end;
        block.end_site = site;
        self.ended = true;
    }

    /// Returns the register that an operation names with `name`.
    fn near(&self, name: u8) -> Val {
        Val(self.first(name))
    }

    /// Returns the number of the register that an operation names with `name`.
    fn first(&self, name: u8) -> u32 {
        self.windows[(self.at - self.range.start) as usize] + u32::from(name)
    }

    /// Returns the registers in `range`.
    fn row(&self, range: Range<u32>) -> ArenaVec<'a, Val> {
        range.map(Val).collect_in(self.form.arena)
    }

    /// Returns a value that is no register.
    fn fresh(&mut self) -> Val {
        self.draft.values += 1;
        Val(self.draft.values - 1)
    }

    fn quote(&mut self, value: Value<'gc>) -> Val {
        let to = self.fresh();
        self.push(Inst::Const(to, value));
        to
    }

    fn small(&mut self, number: i64) -> Result<Val, CompileError> {
        let value = Value::fixnum(number).ok_or(CompileError::InvalidIrFound("a small number that is no fixnum"))?;
        Ok(self.quote(value))
    }

    fn constant(&self, index: u16) -> Result<Value<'gc>, CompileError> {
        match self.function.constants.get(usize::from(index)) {
            Some(Constant::Value(value)) => Ok(*value),
            _ => Err(CompileError::InvalidIrFound("a constant that is no value")),
        }
    }

    /// Applies `intrinsic` to `args`. The result goes to `to`.
    fn apply(&mut self, to: Val, intrinsic: Intrinsic, args: &[Val]) {
        let args = args.iter().copied().collect_in(self.form.arena);
        self.push(Inst::Prim { dst: to, prim: Prim::Intrinsic(intrinsic), args, spread: false });
    }

    fn intrinsic(number: u16) -> Result<Intrinsic, CompileError> {
        Intrinsic::from_u16(number).ok_or(CompileError::InvalidIrFound("an unknown intrinsic"))
    }

    fn predicate(kind: u8) -> Result<Intrinsic, CompileError> {
        let kind = Kind::ALL.get(usize::from(kind)).copied();
        kind.and_then(|kind| Intrinsic::predicate_for(Kinds::of(kind))).ok_or(CompileError::InvalidIrFound("a kind without a predicate"))
    }

    /// Returns the operation after the current one, and passes it.
    fn data(&mut self) -> Result<Op, CompileError> {
        let op = self.op(self.next)?;
        self.next += 1;
        Ok(op)
    }

    fn number(&mut self) -> Result<u16, CompileError> {
        match self.data()? {
            Op::Number { number } => Ok(number),
            _ => Err(CompileError::InvalidIrFound("an operation without its number")),
        }
    }

    /// Returns the key of the table operation, whose cell comes after it.
    fn key(&mut self) -> Result<Val, CompileError> {
        let Op::Site { cell } = self.data()? else { return Err(CompileError::InvalidIrFound("a table operation without its cell")) };
        let cell = self.function.body.cells.get(usize::from(cell)).ok_or(CompileError::InvalidIrFound("a cell that is not there"))?;
        let key = self.constant(cell.key)?;
        Ok(self.quote(key))
    }

    /// Ends the block with a branch on `test`. The operation after the current one is the jump for a false value.
    fn branch(&mut self, test: Val) -> Result<(), CompileError> {
        let at = self.next;
        let jump = self.data()?;
        let other = self.enter(Self::target(jump, at)?)?;
        let then = self.enter(self.next)?;
        self.end(End::Branch { test, then, other });
        Ok(())
    }

    /// Ends the block with a branch on whether `intrinsic` holds for `args`.
    fn test(&mut self, intrinsic: Intrinsic, args: &[Val]) -> Result<(), CompileError> {
        let test = self.fresh();
        self.apply(test, intrinsic, args);
        self.branch(test)
    }

    fn test_small(&mut self, intrinsic: Intrinsic, left: Val, right: i16) -> Result<(), CompileError> {
        let right = self.small(right.into())?;
        self.test(intrinsic, &[left, right])
    }

    fn jump_if(&mut self, op: Op, test: Val, wanted: bool) -> Result<(), CompileError> {
        let taken = self.enter(Self::target(op, self.at)?)?;
        let passed = self.enter(self.next)?;
        if wanted {
            self.end(End::Branch { test, then: taken, other: passed });
        } else {
            self.end(End::Branch { test, then: passed, other: taken });
        }
        Ok(())
    }

    /// Ends the block with a switch on `index`, whose jumps follow.
    fn switch(&mut self, index: Val, count: u16) -> Result<(), CompileError> {
        let arena = self.form.arena;
        let mut jumps = arena.vec();
        for _ in 0..count {
            let at = self.next;
            let jump = self.data()?;
            jumps.push(self.enter(Self::target(jump, at)?)?);
        }
        let default = self.enter(self.next)?;
        let (keys, targets) = match self.search.take() {
            None => (Keys::From(0), jumps),
            Some((keys, equal)) => {
                let pairs: Vec<(Value<'gc>, usize)> = keys.iter().copied().zip(0..).collect();
                if pairs.len() != jumps.len() {
                    return Err(CompileError::InvalidIrFound("a search with other jumps"));
                }
                Keys::choose(arena, self.form.mc, &pairs, &jumps, default, equal)
            }
        };
        self.end(End::Switch { index, keys, targets, default });
        Ok(())
    }

    /// Drops the open values, which the program does not need. A list still has to be one.
    fn drop_open(&mut self) {
        if let Some(Open::List(at)) = self.open {
            self.open = None;
            let unused = self.fresh();
            let args = self.row(at..at + 1);
            self.push(Inst::Prim { dst: unused, prim: Prim::Values, args, spread: true });
        }
    }

    /// Returns the end of the open values, which must be registers.
    fn open_registers(open: Option<Open<'a>>) -> Result<u32, CompileError> {
        match open {
            Some(Open::Until(end)) => Ok(end),
            _ => Err(CompileError::InvalidIrFound("open values of another kind")),
        }
    }

    /// Returns what makes a list of the results of `made`.
    fn listed(&self, made: Made<'a>) -> Result<Made<'a>, CompileError> {
        match made {
            Made::Call { callee, args } => {
                let args = std::iter::once(callee).chain(args).collect_in(self.form.arena);
                Ok(self.request(Request::Collect, args))
            }
            Made::Prim { prim: Prim::Request(Request::Resume), args, spread } => Ok(Made::Prim { prim: Prim::Request(Request::ResumeList), args, spread }),
            Made::Prim { .. } => Err(CompileError::InvalidIrFound("a list of other open values")),
        }
    }

    /// Returns the open registers from `first` on, and whether the last one is a list whose items are open values too.
    fn open_row(&mut self, first: u32) -> Result<(ArenaVec<'a, Val>, bool), CompileError> {
        if let Some(Open::Results(..)) = self.open {
            let Some(Open::Results(made, at)) = self.open.take() else { return Err(CompileError::InvalidIrFound("no open values")) };
            let made = self.listed(made)?;
            let list = self.fresh();
            self.make(made, list);
            let args = self.row(first..at).into_iter().chain([list]).collect_in(self.form.arena);
            return Ok((args, true));
        }
        if let Some(Open::List(at)) = self.open {
            self.open = None;
            return Ok((self.row(first..at + 1), true));
        }
        let end = Self::open_registers(self.open.take())?;
        Ok((self.row(first..end), false))
    }

    /// Returns the call at register `base`, whose arguments end before register `end`.
    fn call(&mut self, base: u32, end: u32) -> Made<'a> {
        let callee = Val(base + ARGS - 1);
        let args = self.row(base + ARGS..end);
        let Some(mark) = self.mark.take() else { return Made::Call { callee, args } };
        let args = mark.into_iter().chain([callee]).chain(args).collect_in(self.form.arena);
        Made::Prim { prim: Prim::Request(Request::WithMark), args, spread: false }
    }

    /// Returns the call at register `base` whose last arguments are open values.
    fn call_open(&mut self, base: u32) -> Result<Made<'a>, CompileError> {
        let callee = Val(base + ARGS - 1);
        match self.open.take() {
            Some(Open::Until(end)) => Ok(self.call(base, end)),
            Some(Open::List(at)) => Ok(self.request(Request::Apply, self.row(base + ARGS - 1..at + 1))),
            Some(Open::Results(Made::Call { callee: producer, args }, first)) if first == base + ARGS => {
                let args = [callee, producer].into_iter().chain(args).collect_in(self.form.arena);
                Ok(self.request(Request::Receive, args))
            }
            Some(open @ Open::Results(..)) => {
                self.open = Some(open);
                let (args, _) = self.open_row(base + ARGS - 1)?;
                Ok(self.request(Request::Apply, args))
            }
            None => Err(CompileError::InvalidIrFound("a call without its open values")),
        }
    }

    fn request(&self, request: Request, args: ArenaVec<'a, Val>) -> Made<'a> {
        Made::Prim { prim: Prim::Request(request), args, spread: false }
    }

    /// Makes `made` give its one value to `to`.
    fn make(&mut self, made: Made<'a>, to: Val) {
        match made {
            Made::Call { callee, args } => self.push(Inst::Call { dst: to, f: callee, args }),
            Made::Prim { prim, args, spread } => self.push(Inst::Prim { dst: to, prim, args, spread }),
        }
    }

    /// Ends the block with `made` in tail position.
    fn end_with(&mut self, made: Made<'a>) {
        match made {
            Made::Call { callee, args } => self.end(End::TailCall { f: callee, args }),
            Made::Prim { prim, args, spread } => self.end(End::TailPrim { prim, args, spread }),
        }
    }

    /// Makes `made`, whose results go where `want` says, from register `base` on.
    fn results(&mut self, made: Made<'a>, base: u32, want: u8) -> Result<(), CompileError> {
        if !matches!(want, WANT_ALL | WANT_TAIL) {
            let block = self.block.0 as usize;
            let at = self.draft.blocks[block].insts.len() as u32;
            self.draft.calls[block].push(DraftCall { at, next: self.next, base });
        }
        match (want, made) {
            (WANT_ALL, made) => self.open = Some(Open::Results(made, base)),
            (WANT_TAIL, made) => self.end_with(made),
            (WANT_NONE, made) => {
                let unused = self.fresh();
                self.make(made, unused);
            }
            (1, made) => self.make(made, Val(base)),
            (want, Made::Call { callee, args }) => {
                let mut count = u32::from(want);
                if want == WANT_BOUND {
                    count = 1;
                }
                let dsts = self.row(base..base + count);
                self.push(Inst::Take { dsts, f: callee, args });
            }
            (_, Made::Prim { .. }) => return Err(CompileError::InvalidIrFound("a request with that many results")),
        }
        Ok(())
    }

    /// Ends the block with a return of the open values from register `base` on.
    fn return_open(&mut self, base: u32) -> Result<(), CompileError> {
        if let Some(Open::Results(_, first)) = self.open
            && first == base
        {
            let Some(Open::Results(made, _)) = self.open.take() else { return Ok(()) };
            let guarded = self.draft.blocks[self.block.0 as usize].guard.is_some();
            if !guarded && matches!(made, Made::Prim { .. }) {
                self.end_with(made);
                return Ok(());
            }
            let to = self.fresh();
            self.make(made, to);
            self.end(End::ReturnAll(to));
            return Ok(());
        }
        let (args, spread) = self.open_row(base)?;
        self.end(End::ReturnValues { args, spread });
        Ok(())
    }

    /// Raises with `prim`, which does not return.
    fn raise(&mut self, prim: Prim, args: ArenaVec<'a, Val>) {
        let to = self.fresh();
        self.push(Inst::Prim { dst: to, prim, args, spread: false });
        self.end(End::Return(to));
    }

    fn host(&mut self) -> Result<Prim, CompileError> {
        let index = self.number()?;
        // Without the declaration, the host checks the number of arguments.
        let (arity, flags) = match self.form.hosts.iter().copied().flatten().nth(usize::from(index)) {
            Some(declared) => (declared.arity, declared.flags),
            None => (ExpectedArity::AtLeast(0), HostFlags::empty()),
        };
        Ok(Prim::Host { index, arity, flags })
    }

    fn slot(&mut self, op: SlotOp, slot: u16, from: Option<Val>, to: Val) {
        let args = from.into_iter().collect_in(self.form.arena);
        self.push(Inst::Prim { dst: to, prim: Prim::Slot(op, u32::from(slot)), args, spread: false });
    }

    fn closure(&mut self, to: Val, index: u16) -> Result<(), CompileError> {
        if self.closures.iter().any(|closure| closure.captures.is_some()) {
            // The group before this closure is complete.
            self.make_closures();
        }
        let Some(&Constant::Code(number)) = self.function.constants.get(usize::from(index)) else {
            return Err(CompileError::InvalidIrFound("a closure of no code"));
        };
        let function = self.form.lifted.get(number).copied().flatten().ok_or(CompileError::InvalidIrFound("a function that comes after its closure"))?;
        self.closures.push(Closure { to, function, captures: None });
        Ok(())
    }

    fn fill(&mut self, to: Val, count: u16) -> Result<(), CompileError> {
        let mut captures = self.form.arena.vec();
        for _ in 0..count {
            captures.push(match self.data()? {
                Op::CaptureLocal { from } => Captured::Val(Val(u32::from(from))),
                Op::CaptureUpvalue { index } => Captured::Upvalue(u32::from(index)),
                Op::CaptureSelf => Captured::Val(self.this()),
                _ => return Err(CompileError::InvalidIrFound("a capture that is none")),
            });
        }
        let closure = self.closures.iter_mut().find(|closure| closure.to == to).ok_or(CompileError::InvalidIrFound("captures of no closure"))?;
        closure.captures = Some(captures);
        Ok(())
    }

    fn make_closures(&mut self) {
        if self.closures.is_empty() {
            return;
        }
        let arena = self.form.arena;
        let (mut dsts, mut codes) = (arena.vec(), arena.vec());
        for closure in std::mem::take(&mut self.closures) {
            dsts.push(closure.to);
            codes.push(Code { function: closure.function, captures: closure.captures.unwrap_or_else(|| arena.vec()) });
        }
        self.push(Inst::Closures { dsts, codes });
    }

    /// The value of the running closure.
    fn this(&self) -> Val {
        Val(self.draft.registers - 1)
    }

    fn copy(&mut self, to: Val, from: Val) {
        if to != from {
            self.push(Inst::Pin { dst: to, src: from });
        }
    }

    fn keys(&self, index: u16) -> Result<&'f [Value<'gc>], CompileError> {
        match self.function.constants.get(usize::from(index)) {
            Some(Constant::Keys(keys)) => Ok(keys),
            _ => Err(CompileError::InvalidIrFound("a search without keys")),
        }
    }

    /// Decodes a call of a runtime function on `count` registers from `base` on.
    fn intrinsic_row(&mut self, base: u8, number: u16, count: u32) -> Result<(), CompileError> {
        let first = self.first(base);
        let args = self.row(first..first + count);
        self.push(Inst::Prim { dst: Val(first), prim: Prim::Intrinsic(Self::intrinsic(number)?), args, spread: false });
        Ok(())
    }

    /// Decodes `op`, and those after it that belong to it.
    fn operation(&mut self, op: Op) -> Result<(), CompileError> {
        match op {
            Op::Shift { .. } => {}
            Op::Move { to, from } => self.copy(self.near(to), self.near(from)),
            Op::LoadFar { to, from } => self.copy(self.near(to), Val(u32::from(from))),
            Op::StoreFar { from, to } => self.copy(Val(u32::from(to)), self.near(from)),
            Op::Constant { to, index } => {
                let value = self.constant(index)?;
                self.push(Inst::Const(self.near(to), value));
            }
            Op::Small { to, value } => {
                let value = Value::fixnum(value.into()).ok_or(CompileError::InvalidIrFound("a small number that is no fixnum"))?;
                self.push(Inst::Const(self.near(to), value));
            }
            Op::Upvalue { to, index } => self.push(Inst::Upvalue(self.near(to), u32::from(index))),
            Op::SelfClosure { to } => self.copy(self.near(to), self.this()),

            Op::Load { to, slot } => self.slot(SlotOp::Load, slot, None, self.near(to)),
            Op::LoadChecked { to, slot } => self.slot(SlotOp::LoadChecked, slot, None, self.near(to)),
            Op::Store { from, slot } => {
                let unused = self.fresh();
                self.slot(SlotOp::Store, slot, Some(self.near(from)), unused);
            }
            Op::StoreChecked { from, slot } => {
                let unused = self.fresh();
                self.slot(SlotOp::StoreChecked, slot, Some(self.near(from)), unused);
            }
            Op::Import { to, index } => {
                let (module, slot) = (self.constant(index)?, self.constant(index + 1)?);
                let args = [self.quote(module), self.quote(slot)];
                self.apply(self.near(to), Intrinsic::ModuleRef, &args);
            }

            Op::Jump { .. } | Op::Loop { .. } => {
                let to = self.enter(Self::target(op, self.at)?)?;
                self.end(End::Jump(to, self.form.arena.vec()));
            }
            Op::JumpIfFalse { test, .. } => self.jump_if(op, self.near(test), false)?,
            Op::JumpIfTrue { test, .. } => self.jump_if(op, self.near(test), true)?,

            Op::TestNull { from } => self.test(Intrinsic::IsNull, &[self.near(from)])?,
            Op::TestPair { from } => self.test(Intrinsic::IsPair, &[self.near(from)])?,
            Op::TestFixnum { from } => self.test(Intrinsic::IsFixnum, &[self.near(from)])?,
            Op::TestKind { from, kind } => self.test(Self::predicate(kind)?, &[self.near(from)])?,
            Op::TestEq { left, right } => self.test(Intrinsic::Eq, &[self.near(left), self.near(right)])?,
            Op::TestNumEq { left, right } => self.test(Intrinsic::NumEq, &[self.near(left), self.near(right)])?,
            Op::TestLess { left, right } => self.test(Intrinsic::Lt, &[self.near(left), self.near(right)])?,
            Op::TestLessEq { left, right } => self.test(Intrinsic::Le, &[self.near(left), self.near(right)])?,
            Op::TestGreater { left, right } => self.test(Intrinsic::Gt, &[self.near(left), self.near(right)])?,
            Op::TestGreaterEq { left, right } => self.test(Intrinsic::Ge, &[self.near(left), self.near(right)])?,
            Op::TestEqSmall { left, right } => self.test_small(Intrinsic::Eq, self.near(left), right)?,
            Op::TestNumEqSmall { left, right } => self.test_small(Intrinsic::NumEq, self.near(left), right)?,
            Op::TestLessSmall { left, right } => self.test_small(Intrinsic::Lt, self.near(left), right)?,
            Op::TestLessEqSmall { left, right } => self.test_small(Intrinsic::Le, self.near(left), right)?,
            Op::TestGreaterSmall { left, right } => self.test_small(Intrinsic::Gt, self.near(left), right)?,
            Op::TestGreaterEqSmall { left, right } => self.test_small(Intrinsic::Ge, self.near(left), right)?,

            Op::Switch { index, count } => self.switch(self.near(index), count)?,
            // The switch that follows does the search. Nothing else reads the position.
            Op::FindEqv { keys, .. } => self.search = Some((self.keys(keys)?, false)),
            Op::FindEqual { keys, .. } => self.search = Some((self.keys(keys)?, true)),
            Op::KindIndex { to, from } => self.apply(self.near(to), Intrinsic::KindIndex, &[self.near(from)]),

            Op::Closure { to, index } => self.closure(self.near(to), index)?,
            Op::Fill { closure, count } => self.fill(self.near(closure), count)?,

            Op::Call { base, count, want } => {
                let first = self.first(base);
                let made = self.call(first, first + ARGS + u32::from(count));
                self.results(made, first, want)?;
            }
            Op::TailCall { base, count } => {
                let first = self.first(base);
                let made = self.call(first, first + ARGS + u32::from(count));
                self.end_with(made);
            }
            Op::CallTop { base, want } => {
                let first = self.first(base);
                let made = self.call_open(first)?;
                self.results(made, first, want)?;
            }
            Op::TailCallTop { base } => {
                let made = self.call_open(self.first(base))?;
                self.end_with(made);
            }
            Op::SetMark { base, .. } => {
                let first = self.first(base);
                self.mark = Some([Val(first), Val(first + 1)]);
            }
            Op::Capture { base, escape, want } => {
                let first = self.first(base);
                let request = if escape != 0 {
                    Request::CallEc
                } else {
                    Request::CallCc
                };
                let made = self.request(request, self.row(first + ARGS - 1..first + ARGS));
                self.results(made, first, want)?;
            }
            Op::Return { from } => self.end(End::Return(self.near(from))),
            Op::ReturnValues { base, count } => {
                let first = self.first(base);
                self.end(End::ReturnValues { args: self.row(first..first + u32::from(count)), spread: false });
            }
            Op::ReturnTop { base } => self.return_open(self.first(base))?,
            Op::Spread { at } => self.open = Some(Open::List(self.first(at))),
            Op::Open { end } => self.open = Some(Open::Until(u32::from(end))),
            Op::List { base } => {
                let Some(Open::Results(made, _)) = self.open.take() else {
                    return Err(CompileError::InvalidIrFound("a list of other open values"));
                };
                let made = self.listed(made)?;
                self.make(made, self.near(base));
            }
            Op::Expect { base } => {
                let (args, spread) = self.open_row(self.first(base))?;
                self.push(Inst::Prim { dst: self.near(base), prim: Prim::Values, args, spread });
            }

            Op::Resume { base, count, want } => {
                let first = self.first(base);
                let made = self.request(Request::Resume, self.row(first + ARGS - 1..first + ARGS + u32::from(count)));
                self.results(made, first, want)?;
            }
            Op::ResumeTop { base, want } => {
                let first = self.first(base);
                let (args, spread) = self.open_row(first + ARGS - 1)?;
                self.results(Made::Prim { prim: Prim::Request(Request::Resume), args, spread }, first, want)?;
            }
            Op::Yield { base, count, want } => {
                let first = self.first(base);
                let made = self.request(Request::Yield, self.row(first + ARGS..first + ARGS + u32::from(count)));
                self.results(made, first, want)?;
            }
            Op::YieldTop { base, want } => {
                let first = self.first(base);
                let (args, spread) = self.open_row(first + ARGS)?;
                self.results(Made::Prim { prim: Prim::Request(Request::Yield), args, spread }, first, want)?;
            }
            Op::YieldTo { base, want } => {
                let first = self.first(base);
                let made = self.request(Request::YieldTo, self.row(first + ARGS..first + ARGS + 2));
                self.results(made, first, want)?;
            }
            Op::ResumeError { base, want } => {
                let first = self.first(base);
                let made = self.request(Request::ResumeError, self.row(first + ARGS - 1..first + ARGS + 1));
                self.results(made, first, want)?;
            }
            Op::Close { base, want } => {
                let first = self.first(base);
                let argument = Val(first + ARGS);
                let last = self.draft.blocks[self.block.0 as usize].insts.last();
                let made = if matches!(last, Some(&Inst::Const(to, value)) if to == argument && value == Value::FALSE) {
                    self.request(Request::Close, self.row(first + ARGS - 1..first + ARGS))
                } else {
                    self.request(Request::Reset, self.row(first + ARGS - 1..first + ARGS + 1))
                };
                self.results(made, first, want)?;
            }
            Op::Finally { co, finalizer } => {
                let unused = self.fresh();
                let args = [self.near(co), self.near(finalizer)].into_iter().collect_in(self.form.arena);
                let made = self.request(Request::Finally, args);
                self.make(made, unused);
            }
            Op::DebugInfo { base, count, want } => {
                let first = self.first(base);
                let made = self.request(Request::DebugInfo, self.row(first + ARGS..first + ARGS + u32::from(count)));
                self.results(made, first, want)?;
            }
            Op::DebugTraceback { base, count, want } => {
                let first = self.first(base);
                let made = self.request(Request::DebugTraceback, self.row(first + ARGS..first + ARGS + u32::from(count)));
                self.results(made, first, want)?;
            }
            Op::HostCall { base, count, want } => {
                let first = self.first(base);
                let args = self.row(first + ARGS..first + ARGS + u32::from(count));
                let prim = self.host()?;
                self.results(Made::Prim { prim, args, spread: false }, first, want)?;
            }
            Op::HostCallTop { base, want } => {
                let first = self.first(base);
                let (args, spread) = self.open_row(first + ARGS)?;
                let prim = self.host()?;
                self.results(Made::Prim { prim, args, spread }, first, want)?;
            }

            Op::Raise { from } => self.raise(Prim::Request(Request::Raise), self.row(self.first(from)..self.first(from) + 1)),
            Op::RaiseAgain { from } => self.raise(Prim::Request(Request::RaiseAgain), self.row(self.first(from)..self.first(from) + 2)),
            Op::Fault { kind } => {
                if usize::from(kind) != Fault::ValueCount.kind() {
                    return Err(CompileError::InvalidIrFound("a fault that no instruction raises"));
                }
                self.raise(Prim::Values, self.form.arena.vec());
            }

            Op::Intrinsic0 { base, number } => self.intrinsic_row(base, number, 0)?,
            Op::Intrinsic1 { base, number } => self.intrinsic_row(base, number, 1)?,
            Op::Intrinsic2 { base, number } => self.intrinsic_row(base, number, 2)?,
            Op::Intrinsic3 { base, number } => self.intrinsic_row(base, number, 3)?,
            Op::IntrinsicMany { base, count } => {
                let number = self.number()?;
                self.intrinsic_row(base, number, count.into())?;
            }
            Op::IntrinsicTop { base, number } => {
                let first = self.first(base);
                let (args, spread) = self.open_row(first)?;
                self.push(Inst::Prim { dst: Val(first), prim: Prim::Intrinsic(Self::intrinsic(number)?), args, spread });
            }
            Op::Machine { at, number } => {
                let first = self.first(at);
                let op = MachineOp::ALL.get(usize::from(number)).copied().ok_or(CompileError::InvalidIrFound("an unknown machine operation"))?;
                let args = self.row(first..first + u32::from(op.arity()));
                self.push(Inst::Prim { dst: Val(first), prim: Prim::Machine(op), args, spread: false });
            }

            Op::Cons { to, head, tail } => self.apply(self.near(to), Intrinsic::Cons, &[self.near(head), self.near(tail)]),
            Op::Car { to, from } => self.apply(self.near(to), Intrinsic::Car, &[self.near(from)]),
            Op::Cdr { to, from } => self.apply(self.near(to), Intrinsic::Cdr, &[self.near(from)]),
            Op::IsNull { to, from } => self.apply(self.near(to), Intrinsic::IsNull, &[self.near(from)]),
            Op::IsPair { to, from } => self.apply(self.near(to), Intrinsic::IsPair, &[self.near(from)]),
            Op::IsFixnum { to, from } => self.apply(self.near(to), Intrinsic::IsFixnum, &[self.near(from)]),
            Op::IsKind { to, from, kind } => self.apply(self.near(to), Self::predicate(kind)?, &[self.near(from)]),
            Op::Not { to, from } => self.apply(self.near(to), Intrinsic::Not, &[self.near(from)]),
            Op::Eq { to, left, right } => self.apply(self.near(to), Intrinsic::Eq, &[self.near(left), self.near(right)]),
            Op::Add { to, left, right } => self.apply(self.near(to), Intrinsic::Add, &[self.near(left), self.near(right)]),
            Op::Sub { to, left, right } => self.apply(self.near(to), Intrinsic::Sub, &[self.near(left), self.near(right)]),
            Op::Mul { to, left, right } => self.apply(self.near(to), Intrinsic::Mul, &[self.near(left), self.near(right)]),
            Op::BitAnd { to, left, right } => self.apply(self.near(to), Intrinsic::BitwiseAnd, &[self.near(left), self.near(right)]),
            Op::NumEq { to, left, right } => self.apply(self.near(to), Intrinsic::NumEq, &[self.near(left), self.near(right)]),
            Op::Less { to, left, right } => self.apply(self.near(to), Intrinsic::Lt, &[self.near(left), self.near(right)]),
            Op::LessEq { to, left, right } => self.apply(self.near(to), Intrinsic::Le, &[self.near(left), self.near(right)]),
            Op::Greater { to, left, right } => self.apply(self.near(to), Intrinsic::Gt, &[self.near(left), self.near(right)]),
            Op::GreaterEq { to, left, right } => self.apply(self.near(to), Intrinsic::Ge, &[self.near(left), self.near(right)]),
            // The jump and the test are operations of their own here.
            Op::Step { at, by }
            | Op::StepNumEq { at, by, .. }
            | Op::StepLess { at, by, .. }
            | Op::StepLessEq { at, by, .. }
            | Op::StepGreater { at, by, .. }
            | Op::StepGreaterEq { at, by, .. }
            | Op::StepNumEqSmall { at, by, .. }
            | Op::StepLessSmall { at, by, .. }
            | Op::StepLessEqSmall { at, by, .. }
            | Op::StepGreaterSmall { at, by, .. }
            | Op::StepGreaterEqSmall { at, by, .. } => {
                let intrinsic = if by < 0 {
                    Intrinsic::Sub
                } else {
                    Intrinsic::Add
                };
                let by = self.small(i64::from(by).abs())?;
                self.apply(self.near(at), intrinsic, &[self.near(at), by]);
            }
            Op::AddSmall { to, left, right } => {
                let right = self.small(right.into())?;
                self.apply(self.near(to), Intrinsic::Add, &[self.near(left), right]);
            }
            Op::SubSmall { to, left, right } => {
                let right = self.small(right.into())?;
                self.apply(self.near(to), Intrinsic::Sub, &[self.near(left), right]);
            }
            Op::VectorRef { to, vector, index } => self.apply(self.near(to), Intrinsic::VectorRef, &[self.near(vector), self.near(index)]),
            Op::VectorSet { vector, index, from } => {
                let unused = self.fresh();
                self.apply(unused, Intrinsic::VectorSet, &[self.near(vector), self.near(index), self.near(from)]);
            }
            Op::VectorLength { to, from } => self.apply(self.near(to), Intrinsic::VectorLength, &[self.near(from)]),
            Op::TableMeta { to, from } => self.apply(self.near(to), Intrinsic::TableMeta, &[self.near(from)]),
            Op::IsOfType { to, from, kind } => self.apply(self.near(to), Intrinsic::IsTableOfType, &[self.near(from), self.near(kind)]),
            Op::VariantIndex { to, from, kind } => self.apply(self.near(to), Intrinsic::VariantIndex, &[self.near(from), self.near(kind)]),
            Op::Unbox { to, from } => self.apply(self.near(to), Intrinsic::Unbox, &[self.near(from)]),
            Op::Defined { to, from } => self.apply(self.near(to), Intrinsic::Defined, &[self.near(from)]),
            Op::SetBox { target, from } => {
                let unused = self.fresh();
                self.apply(unused, Intrinsic::SetBox, &[self.near(target), self.near(from)]);
            }

            Op::TableRef { to, table, default } => {
                let key = self.key()?;
                self.apply(self.near(to), Intrinsic::TableRef, &[self.near(table), key, self.near(default)]);
            }
            Op::TableGet { to, table } => {
                let key = self.key()?;
                self.apply(self.near(to), Intrinsic::TableRef, &[self.near(table), key]);
            }
            Op::TableSet { table, from } => {
                let key = self.key()?;
                let unused = self.fresh();
                self.apply(unused, Intrinsic::TableSet, &[self.near(table), key, self.near(from)]);
            }

            Op::KeyedGet { to, table, key } => self.apply(self.near(to), Intrinsic::TableRef, &[self.near(table), self.near(key)]),
            Op::KeyedSet { table, key, from } => {
                let unused = self.fresh();
                self.apply(unused, Intrinsic::TableSet, &[self.near(table), self.near(key), self.near(from)]);
            }

            Op::CaptureLocal { .. } | Op::CaptureUpvalue { .. } | Op::CaptureSelf | Op::Number { .. } | Op::Site { .. } => {
                return Err(CompileError::InvalidIrFound("data in place of an operation"));
            }
        }
        Ok(())
    }
}
