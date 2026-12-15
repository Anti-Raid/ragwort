//! Pass 10 (`L6 -> Bytecode`): bytecode emission from an [`L6`](crate::l6) function and its register allocation.
//!
//! For each function, [`select`] chooses the instructions and [`allocate`] places
//! the values. This pass then writes the bytecode:
//!
//! - It stages the arguments of each call in a row of registers, and falls back to passing them in a
//!   list when a call has more arguments than fit.
//! - It emits parallel moves for the arguments of jumps and for staged arguments, so that no move
//!   overwrites a value that a later move still reads.
//! - It loads spilled operands into scratch registers and stores spilled results.
//! - It ends a loop that tests at its start with a copy of the test, so each round takes one jump. A
//!   counted loop ends with [`Op::LoopNext`] instead, which select chose ([`l6::End::LoopNext`]).
//! - It resolves jump offsets, removes jumps to the next instruction, and builds the constant pool, the
//!   hint words and the position table of each function. A jump to a jump goes straight to the target of
//!   the second, and a jump that nothing reaches is removed.

#[cfg(test)]
#[path = "tests/emit.rs"]
mod tests;

use ragwort_common_alloc::{Arena, CollectIn, Vec as AVec};
use ragwort_common_types::gc::{Gc, Mutation, Value};
use crate::pool::{Emitted, Emitting, Pending, Pool};
use ragwort_bytecode_core::frame::{self, ARGS, MAX_PARAMS};
use ragwort_bytecode_core::objects::Bytecode;
use ragwort_bytecode_core::{Capture, Clause, GuardRange, Op};
use ragwort_common_core::arity::Shape;
use ragwort_common_core::objects::{self, ModuleFields};
use ragwort_common_core::Request;
use ragwort_bytecode_intrinsics::BytecodeOps;
use ragwort_common_core::MachineOp;
use ragwort_bytecode_intrinsics::Intrinsic;

use crate::allocate::{LIMIT, Loc, Places, SCRATCH, STAGE};
use crate::hash::HashMap;
use crate::ir::Origins;
use crate::l5::{self, Block, Captured, Code, Function, Program, Val};
use crate::l6::{self, End, Inst, Kind, Limit, On, Single};
use crate::select::Select;
use crate::template::Snapshot;
use crate::{CompileError, Prim, SlotOp};

/// Writes the bytecode of an `L5` program.
pub(crate) trait Emit<'gc> {
    fn emit(&self, mc: &Mutation<'gc>, owner: Option<Gc<'gc, objects::Module>>, names: &Origins<'gc>, snapshots: &mut [Snapshot<'gc>]) -> Result<Emitted<'gc>, CompileError>;
}

impl<'gc> Emit<'gc> for Program<'_, 'gc> {
    /// Writes the code of `program`. The constants of the templates in `snapshots` join the constant pool, and their indices fill in the
    /// templates' pools.
    fn emit(&self, mc: &Mutation<'gc>, owner: Option<Gc<'gc, objects::Module>>, names: &Origins<'gc>, snapshots: &mut [Snapshot<'gc>]) -> Result<Emitted<'gc>, CompileError> {
        let mut module = Module { pool: Pool::new(mc, owner, names) };
        for snapshot in snapshots {
            let mut pool = Vec::with_capacity(snapshot.constants.len());
            for &constant in &snapshot.constants {
                pool.push(module.pool.constant(constant)?);
            }
            snapshot.inline.pool = pool.into();
        }
        let root = u32::try_from(self.functions.len() - 1).map_err(|_| CompileError::TooLarge)?;
        let code = module.function(self, root, &[])?;
        // Only the top level's stores are kept. The stores of the functions inside it are recorded as they are emitted below.
        let stored = std::mem::take(&mut module.pool.stored);
        while let Some(Pending { slot, function, captures, closure }) = module.pool.pending.pop() {
            let bytecode = module.function(self, function, &captures)?;
            module.pool.fill(slot, bytecode, closure)?;
        }
        module.pool.finish(code, &stored)
    }
}

/// The functions of a program as they are written. A function waiting to be written is named by its index in the program.
struct Module<'a, 'gc> {
    pool: Pool<'a, 'gc, u32>,
}

impl<'a, 'gc> Module<'a, 'gc> {
    /// Emits bytecode for function `function`, fusing 1- and 2-argument intrinsic tests into conditional branches
    /// unless jump targets exceed the 16-bit signed branch offset limit.
    /// Emits the bytecode of the procedure whose first clause is function `index` of `program`. The code of each clause follows the code
    /// of the clause before it. A procedure with several clauses gets a table of where each starts.
    fn function(&mut self, program: &Program<'_, 'gc>, index: u32, captures: &[Capture]) -> Result<Gc<'gc, Bytecode>, CompileError> {
        let function = &program.functions[index as usize];
        let mut clauses = vec![function];
        clauses.extend(function.more.iter().map(|&clause| &program.functions[clause as usize]));
        let mut arities = Vec::with_capacity(clauses.len());
        for &clause in &clauses {
            arities.push(clause.encoded_arity()?);
        }
        // Every clause finds the link where the widest clause has it.
        let link = frame::Link::slot_of_clauses(arities.iter().copied());
        let lines_start = self.pool.line_count();
        let mut code = Emitting::default();
        for (&clause, &arity) in clauses.iter().zip(&arities) {
            let pc = u32::try_from(code.ops.len()).map_err(|_| CompileError::TooLarge)?;
            self.clause(clause, link, &mut code)?;
            code.table.push(Clause { arity, pc });
        }
        self.pool.bytecode(code, function.id, arities[0], captures, lines_start)
    }

    /// Emits the code of `function`, a clause of a procedure, after the code of the clauses before it in `code`. The frame's link is at
    /// register `link`.
    fn clause(&mut self, function: &Function<'_, 'gc>, link: u8, code: &mut Emitting<'gc>) -> Result<(), CompileError> {
        // Scratch arena for intra-function compiler data structures, deallocated immediately after function emission.
        let scratch = Arena::new();
        let arena = &scratch;
        let selected = function.select(arena, (code.hint_keys.len(), code.owners.len()));
        let places = Places::allocate(self.pool.mc, arena, &selected, link)?;
        ragwort_common_compiler::Pipeline::admit_bytes(self.pool.mc, arena.used(), arena.used())?;
        let mut emitter = Emitter {
            module: self,
            arena,
            function: &selected,
            places: &places,
            ops: Vec::new(),
            sited: Vec::new(),
            moves: arena.vec(),
            fence: 0,
            starts: arena.vec_of(0, selected.blocks.len()),
            jumps: arena.vec(),
            entries: arena.vec(),
            closure_constants: HashMap::default(),
            current: 0,
            tests: arena.vec_of(None, selected.blocks.len()),
        };
        if let Some(dst) = places.spill {
            emitter.ops.push(Op::NewSpill { dst, count: places.slots });
        }
        // The last argument register holds the parameters that have no register of their own, as a list.
        let list = ARGS + MAX_PARAMS - 1;
        for &param in selected.unpacked {
            if emitter.used(param) {
                let target = emitter.target(param);
                emitter.ops.push(Op::Car { dst: target, a: list });
                emitter.store(param);
            }
            emitter.ops.push(Op::Cdr { dst: list, a: list });
        }
        for (i, &block) in selected.order.iter().enumerate() {
            emitter.block(block, selected.order.get(i + 1).copied())?;
        }
        let Emitter { mut ops, mut starts, mut jumps, mut sited, mut entries, .. } = emitter;
        let (hint_keys, owners) = (selected.hints.as_slice(), selected.owners.as_slice());
        // A jump to a block that starts with a jump goes on to the target of that jump. Such a block is left when its moves collapse to no-ops.
        let mut onward = arena.vec_of(None, ops.len() + 1);
        for &(at, to) in jumps.iter() {
            if matches!(ops[at], Op::Jump { .. }) {
                onward[at] = Some(to);
            }
        }
        for index in 0..jumps.len() {
            let (at, mut to) = jumps[index];
            // A chain of jumps that loops on itself ends after as many steps as there are jumps.
            let mut steps = 0;
            while let Some(next) = onward[starts[to.0 as usize]]
                && steps < jumps.len()
            {
                to = next;
                steps += 1;
            }
            jumps[index] = (at, to);
        }
        // Eliminates redundant jumps to the immediately following instruction (e.g. blocks where parallel moves collapsed to no-ops),
        // and jumps that nothing reaches.
        loop {
            // `gone[pc]` is set for each jump to remove. A flag for every instruction keeps one pass linear in the length of the function.
            let mut gone = arena.vec_of(false, ops.len() + 1);
            let mut targeted = arena.vec_of(false, ops.len() + 1);
            for &(_, to) in jumps.iter() {
                targeted[starts[to.0 as usize]] = true;
            }
            // The VM goes to a guard's handler when it catches a raise.
            for guard in &function.guards {
                targeted[starts[guard.handler.0 as usize]] = true;
            }
            let mut entry = arena.vec_of(false, ops.len() + 1);
            for &at in entries.iter() {
                entry[at] = true;
            }
            let mut removed = 0;
            for &(at, to) in jumps.iter() {
                if entry[at] {
                    continue;
                }
                let next = starts[to.0 as usize] == at + 1 && matches!(ops[at], Op::Jump { .. } | Op::JumpIfFalse { .. });
                // A jump after a jump or a return is reached only by a jump to it.
                let unreached = at > 0 && !targeted[at] && matches!(ops[at], Op::Jump { .. }) && matches!(ops[at - 1], Op::Jump { .. } | Op::Return { .. });
                if next || unreached {
                    gone[at] = true;
                    removed += 1;
                }
            }
            if removed == 0 {
                break;
            }
            let mut moved = AVec::with_capacity_in(ops.len() + 1, arena);
            let mut left = 0;
            for i in 0..=ops.len() {
                moved.push(i - left);
                if gone[i] {
                    left += 1;
                }
            }
            ops = ops.into_iter().enumerate().filter(|(i, _)| !gone[*i]).map(|(_, op)| op).collect();
            starts.iter_mut().for_each(|start| *start = moved[*start]);
            sited.iter_mut().for_each(|(pc, _)| *pc = moved[*pc]);
            entries.iter_mut().for_each(|at| *at = moved[*at]);
            jumps = jumps.into_iter().filter(|(at, _)| !gone[*at]).map(|(at, to)| (moved[at], to)).collect_in(arena);
        }
        // A fused branch holds an `i16` offset. One that can't reach its target branches the other way over a `Jump`, which holds an
        // `i32` offset. An inserted jump moves the code after it, so this repeats until every fused branch reaches.
        loop {
            let mut far = arena.vec_of(false, ops.len());
            let mut count = 0;
            for &(at, to) in jumps.iter() {
                if Module::near_branch(&mut ops[at]).is_some() && i16::try_from(to.offset(&starts, at)).is_err() {
                    far[at] = true;
                    count += 1;
                }
            }
            if count == 0 {
                break;
            }
            let mut moved = AVec::with_capacity_in(ops.len() + 1, arena);
            let mut relaxed = Vec::with_capacity(ops.len() + count);
            for (at, mut op) in ops.into_iter().enumerate() {
                moved.push(relaxed.len());
                if far[at]
                    && let Some((branch_if, jump)) = Module::near_branch(&mut op)
                {
                    *branch_if = !*branch_if;
                    *jump = 1;
                    relaxed.extend([op, Op::Jump { offset: 0 }]);
                } else {
                    relaxed.push(op);
                }
            }
            moved.push(relaxed.len());
            ops = relaxed;
            starts.iter_mut().for_each(|start| *start = moved[*start]);
            sited.iter_mut().for_each(|(pc, _)| *pc = moved[*pc]);
            entries.iter_mut().for_each(|at| *at = moved[*at]);
            // The inverted branch skips one op, so the jump after it goes to the target.
            for (at, _) in jumps.iter_mut() {
                *at = if far[*at] {
                    moved[*at] + 1
                } else {
                    moved[*at]
                };
            }
        }
        for (at, to) in jumps {
            let offset = to.offset(&starts, at);
            match &mut ops[at] {
                Op::Jump { offset: jump } | Op::JumpIfFalse { offset: jump, .. } => *jump = offset,
                op => match Module::near_branch(op) {
                    Some((_, jump)) => *jump = i16::try_from(offset).expect("every fused branch was relaxed to reach"),
                    None => unreachable!("only jumps go to blocks"),
                },
            }
        }
        // The clause's code starts where the code of the clauses before it ends, so its positions move by that much.
        let offset = code.ops.len();
        self.pool.lines(offset, &sited);
        code.hint_keys.extend_from_slice(hint_keys);
        code.owners.extend_from_slice(owners);
        for range in function.guard_ranges(&selected.order, &starts, ops.len(), &places) {
            let moved = offset as u32;
            code.ranges.push(GuardRange { start: range.start + moved, end: range.end + moved, handler: range.handler + moved, ..range });
        }
        code.ops.extend(ops);
        Ok(())
    }
}

/// The jump offsets of `L5` blocks.
trait Offset {
    fn offset(self, starts: &[usize], at: usize) -> i32;
}

impl Offset for Block {
    /// Returns the offset of a jump at `at` to the start of block `to`.
    fn offset(self, starts: &[usize], at: usize) -> i32 {
        i32::try_from(starts[self.0 as usize] as isize - (at as isize + 1)).expect("functions are shorter than 2^31 ops")
    }
}

impl Module<'_, '_> {
    /// Returns the condition and the `i16` offset of a fused branch.
    fn near_branch(op: &mut Op) -> Option<(&mut bool, &mut i16)> {
        match op {
            Op::BranchIntrinsic1 { branch_if, offset, .. }
            | Op::BranchIntrinsic2 { branch_if, offset, .. }
            | Op::BranchCmp { branch_if, offset, .. }
            | Op::BranchCmpImm { branch_if, offset, .. }
            | Op::LoopNext { branch_if, offset, .. }
            | Op::LoopNextImm { branch_if, offset, .. } => Some((branch_if, offset)),
            _ => None,
        }
    }
}

/// The arity and the guard table of an `L5` function in bytecode.
trait Encoded {
    fn encoded_arity(&self) -> Result<i64, CompileError>;
    fn guard_ranges(&self, order: &[usize], starts: &[usize], len: usize, places: &Places<'_>) -> Vec<GuardRange>;
}

impl Encoded for Function<'_, '_> {
    /// Returns the encoded arity of `function`, a clause of a procedure.
    fn encoded_arity(&self) -> Result<i64, CompileError> {
        if self.takes_none {
            return Ok(Shape::NONE);
        }
        let (count, optional) = (self.params.len() as u64, u64::from(self.optional));
        let shape = Shape { required: count - optional, optional, rest: self.rest.is_some() };
        // Optional parameters must reside in frame registers; reject parameter shapes exceeding `MAX_PARAMS`.
        if optional > 0 && shape.slots() > u64::from(MAX_PARAMS) {
            return Err(CompileError::TooManyRegisters);
        }
        shape.encode().ok_or(CompileError::TooManyRegisters)
    }

    /// Returns the guard table of `function`: for each guard, the runs of emitted instructions of the blocks in its body. `order` is the
    /// order the blocks were emitted in, `starts` holds where each block starts, and `len` is the number of instructions.
    fn guard_ranges(&self, order: &[usize], starts: &[usize], len: usize, places: &Places<'_>) -> Vec<GuardRange> {
        let mut ranges: Vec<GuardRange> = Vec::new();
        let mut last = None;
        for (i, &block) in order.iter().enumerate() {
            let Some(index) = self.blocks[block].guard else { continue };
            let start = starts[block] as u32;
            let end = order.get(i + 1).map_or(len, |&next| starts[next]) as u32;
            if start == end {
                continue;
            }
            // A run that goes on from the run before it in the same guard joins it.
            if let Some(range) = ranges.last_mut()
                && last == Some(index)
                && range.end == start
            {
                range.end = end;
                continue;
            }
            let guard = self.guards[index as usize];
            let handler = guard.handler.0 as usize;
            let winders = match self.blocks[handler].insts.first() {
                Some(l5::Inst::Caught { winders: Some(winders), .. }) => places.loc(*winders),
                _ => None,
            };
            let winders = winders.map(|loc| match loc {
                Loc::Reg(register) => Capture::Register(register),
                Loc::Slot(slot) => Capture::Spill { spill: places.spill.expect("a function with a spilled value has a spill array"), slot },
            });
            ranges.push(GuardRange { start, end, handler: starts[handler] as u32, winders, traced: guard.traced });
            last = Some(index);
        }
        ranges
    }
}

struct Emitter<'m, 'a, 't, 'gc> {
    module: &'m mut Module<'a, 'gc>,
    arena: &'t Arena,
    function: &'t l6::Function<'t, 'gc>,
    places: &'t Places<'t>,
    ops: Vec<Op>,
    /// Pairs of an instruction index and a source site. Each pair marks the start of a run of instructions that come from that site. Site 0 marks instructions with no known position.
    sited: Vec<(usize, u32)>,
    /// A buffer for parallel moves, kept between uses.
    moves: AVec<'t, (Loc, Loc)>,
    /// The starting opcode index of the basic block currently being emitted; moves cannot fuse across this boundary.
    fence: usize,
    /// The bytecode offset where each basic block begins.
    starts: AVec<'t, usize>,
    /// Jump instructions with unresolved target offsets, patched once all block start positions are determined.
    jumps: AVec<'t, (usize, Block)>,
    /// The positions of the jumps that are entries of a switch's table. See [`Op::Switch`]. They stay where they are.
    entries: AVec<'t, usize>,
    /// The values that hold constant closures, with the index of each closure in the constant pool.
    closure_constants: HashMap<Val, u32>,
    /// The block being emitted.
    current: usize,
    /// The branch of each block that was emitted as one branch instruction and nothing before it. See [`Emitter::rotate`].
    tests: AVec<'t, Option<Tested>>,
}

/// A block that is one branch instruction. A jump to it can be replaced by a copy of the branch.
#[derive(Clone, Copy)]
struct Tested {
    op: Op,
    /// The block that the branch jumps to.
    target: Block,
    /// The block that the branch falls through to.
    fall: Block,
    /// Whichever of `target` and `fall` goes on with the loop.
    body: Block,
    site: u32,
}

impl<'m, 'a, 't, 'gc> Emitter<'m, 'a, 't, 'gc> {
    /// Records that the instructions emitted from here on come from `site`.
    fn site(&mut self, site: u32) {
        if self.sited.last().map_or(0, |&(_, last)| last) != site {
            self.sited.push((self.ops.len(), site));
        }
    }

    /// Emits block `index`. `next` is the block that is emitted after it, which a jump to it can fall through to.
    fn block(&mut self, index: usize, next: Option<usize>) -> Result<(), CompileError> {
        self.starts[index] = self.ops.len();
        self.fence = self.ops.len();
        self.current = index;
        let block = &self.function.blocks[index];
        for (j, inst) in block.insts.iter().enumerate() {
            self.site(inst.site);
            self.inst(inst, self.places.base(index, j))?;
        }
        self.site(block.end_site);
        self.end(&block.end, next)
    }

    /// Emits bytecode for instruction `inst`. Outgoing calls are staged at or above register index `base`.
    fn inst(&mut self, inst: &Inst<'t, 'gc>, base: u8) -> Result<(), CompileError> {
        match inst.kind {
            Kind::Single(single) => {
                let &[dst] = inst.defs else { unreachable!("a single-value instruction defines one value") };
                self.single(inst, single, dst, base)
            }
            Kind::Take => self.take_values(inst, base),
            Kind::Closures(codes) => self.closures(inst.defs, codes),
            Kind::Store => {
                self.emit_move(self.loc(inst.args[0]), self.loc(inst.args[1]));
                Ok(())
            }
        }
    }

    /// Emits a call that takes as many values as `inst` defines. The VM leaves them in the registers from the call's base, and they
    /// are moved to their places from there.
    fn take_values(&mut self, inst: &Inst<'t, 'gc>, base: u8) -> Result<(), CompileError> {
        let callee = inst.head.expect("a call has a procedure");
        let count = u8::try_from(inst.defs.len()).map_err(|_| CompileError::TooManyArguments)?;
        // The values come back in registers, so the call is laid out in registers too.
        let base = self.stage_args(base, Some(callee), inst.args, false).ok_or(CompileError::TooManyArguments)?;
        if usize::from(base) + usize::from(count) > usize::from(SCRATCH) + STAGE {
            return Err(CompileError::TooManyArguments);
        }
        self.ops.push(Op::Call { base, args: inst.args.len() as u8 });
        self.ops.push(Op::TakeValues { base, count });
        // The place of one value can be a register that another value came back in.
        let mut clash = false;
        for (index, &value) in inst.defs.iter().enumerate() {
            if self.used(value)
                && let Loc::Reg(register) = self.loc(value)
                && (base..base + count).contains(&register)
                && register != base + index as u8
            {
                clash = true;
            }
        }
        if !clash {
            for (index, &value) in inst.defs.iter().enumerate() {
                if self.used(value) {
                    self.emit_move(self.loc(value), Loc::Reg(base + index as u8));
                }
            }
            return Ok(());
        }
        // Then every value goes through a scratch register. The two rows of registers can overlap, so the values are copied in
        // the order that reads each before it is written.
        if base >= SCRATCH {
            for index in 0..count {
                self.emit_move(Loc::Reg(SCRATCH + index), Loc::Reg(base + index));
            }
        } else {
            for index in (0..count).rev() {
                self.emit_move(Loc::Reg(SCRATCH + index), Loc::Reg(base + index));
            }
        }
        for (index, &value) in inst.defs.iter().enumerate() {
            if self.used(value) {
                self.emit_move(self.loc(value), Loc::Reg(SCRATCH + index as u8));
            }
        }
        Ok(())
    }

    /// Emits bytecode for instruction `inst` of form `single`, which defines the one value `dst`.
    fn single(&mut self, inst: &Inst<'t, 'gc>, single: Single<'gc>, dst: Val, base: u8) -> Result<(), CompileError> {
        let args = inst.args;
        match single {
            Single::Const(value) => {
                if self.used(dst) {
                    let index = self.module.pool.constant(value)?;
                    let target = self.target(dst);
                    self.ops.push(Op::LoadConst { dst: target, index });
                    self.store(dst);
                }
            }
            Single::Upvalue(index) => {
                if self.used(dst) {
                    let target = self.target(dst);
                    self.ops.push(Op::LoadUpvalue { dst: target, index });
                    self.store(dst);
                }
            }
            Single::AddImm(imm) => {
                let operand = self.read(args[0], 0);
                let target = self.target(dst);
                self.ops.push(Op::AddImm { dst: target, a: operand, imm });
                self.store(dst);
            }
            Single::Field(field) => {
                let operand = self.read(args[0], 0);
                let target = self.target(dst);
                self.ops.push(Op::StructField { dst: target, a: operand, k: field });
                self.store(dst);
            }
            Single::FieldOf(kind, field) => {
                let kind = self.module.pool.constant(kind)?;
                let operand = self.read(args[0], 0);
                let target = self.target(dst);
                self.ops.push(Op::StructRef { dst: target, a: operand, k: field, kind });
                self.store(dst);
            }
            Single::TableRef(hint) => {
                let table = self.read(inst.head.expect("a table instruction has a table"), 0);
                // A read whose default is `#f` has no default argument.
                if let Some(&default) = args.first() {
                    let default = self.read(default, 1);
                    let target = self.target(dst);
                    self.ops.push(Op::TableRefOrHinted { dst: target, table, default, hint });
                } else {
                    let target = self.target(dst);
                    self.ops.push(Op::TableRefHinted { dst: target, table, hint });
                }
                self.store(dst);
            }
            Single::TableHas(hint) => {
                let table = self.read(inst.head.expect("a table instruction has a table"), 0);
                let target = self.target(dst);
                self.ops.push(Op::TableHasHinted { dst: target, table, hint });
                self.store(dst);
            }
            Single::MetaRef(hint) => {
                let object = self.read(inst.head.expect("a meta instruction has an object"), 0);
                let target = self.target(dst);
                self.ops.push(Op::StructMetaRefHinted { dst: target, object, hint });
                self.store(dst);
            }
            Single::DotRef(hint, owner) => {
                let object = self.read(inst.head.expect("a dot instruction has an object"), 0);
                let target = self.target(dst);
                self.ops.push(Op::DotRefHinted { dst: target, object, hint, owner });
                self.store(dst);
            }
            Single::DotSet(hint, owner) => {
                let (object, value) = (self.read(inst.head.expect("a dot instruction has an object"), 0), self.read(args[0], 1));
                let target = self.target(dst);
                self.ops.push(Op::DotSetHinted { dst: target, object, value, hint, owner });
                self.store(dst);
            }
            Single::TableSet(hint) => {
                let (table, value) = (self.read(inst.head.expect("a table instruction has a table"), 0), self.read(args[0], 1));
                let target = self.target(dst);
                self.ops.push(Op::TableSetHinted { dst: target, table, value, hint });
                self.store(dst);
            }
            Single::Slot(op, slot) => self.slot(dst, op, slot, args)?,
            // A `values` whose result nothing reads has only run its arguments: it is a statement, or the value of a variable that
            // is never read. Emitted, it would fail unless it had one argument. A spread one still checks its list, as `void` does.
            Single::Prim { prim: Prim::Intrinsic(Intrinsic::Values), spread: false } if !self.used(dst) => {}
            Single::Prim { prim: Prim::Intrinsic(Intrinsic::Values), spread: true } if !self.used(dst) => self.prim(dst, Prim::Intrinsic(Intrinsic::Void), args, true, base)?,
            Single::Prim { prim, spread } => self.prim(dst, prim, args, spread, base)?,
            Single::Call => {
                let callee = inst.head.expect("a call has a procedure");
                if let Some(base) = self.stage_args(base, Some(callee), args, false) {
                    self.ops.push(Op::Call { base, args: args.len() as u8 });
                } else {
                    self.build_list(args, None);
                    self.emit_move(Loc::Reg(SCRATCH), self.loc(callee));
                    self.ops.push(Op::CallRequest { base: SCRATCH, args: 2, request: Request::Apply });
                }
                self.load_acc(dst);
            }
            Single::Pin => {
                if self.used(dst) {
                    self.emit_move(self.loc(dst), self.loc(args[0]));
                }
            }
            Single::Caught => {
                if self.used(dst) {
                    let target = self.target(dst);
                    self.ops.push(Op::LoadAcc { dst: target });
                    self.store(dst);
                }
            }
        }
        Ok(())
    }

    /// Emits an intrinsic, request or machine operation call in its general form.
    fn prim(&mut self, dst: Val, prim: Prim, args: &[Val], spread: bool, base: u8) -> Result<(), CompileError> {
        // `winders` has an instruction of its own, because a guard reads it.
        if !spread && args.is_empty() && prim == Prim::Machine(MachineOp::Winders) {
            let target = self.target(dst);
            self.ops.push(Op::LoadWinders { dst: target });
            self.store(dst);
            return Ok(());
        }
        if !spread && let Prim::Intrinsic(intrinsic) = prim {
            // An intrinsic with up to three arguments reads them from any registers.
            let op = match *args {
                [a0] => Some((self.read(a0, 0), 0, 0)),
                [a0, a1] => Some((self.read(a0, 0), self.read(a1, 1), 0)),
                [a0, a1, a2] => Some((self.read(a0, 0), self.read(a1, 1), self.read(a2, 2))),
                _ => None,
            };
            if let Some((first, second, third)) = op {
                let target = self.target(dst);
                self.ops.push(match args.len() {
                    1 => intrinsic.op1(target, first),
                    2 => intrinsic.op2(target, first, second),
                    _ => Op::Intrinsic3 { dst: target, a: first, b: second, c: third, intrinsic: intrinsic.to_u16() },
                });
                self.store(dst);
                return Ok(());
            }
        }
        if !spread && let Prim::Machine(op) = prim
            && args.len() <= 2
        {
            // A machine operation with up to two arguments reads them from any registers.
            let mut registers = [0; 2];
            for (position, &arg) in args.iter().enumerate() {
                registers[position] = self.read(arg, position as u8);
            }
            let [a, b] = registers;
            let target = self.target(dst);
            self.ops.push(match args.len() {
                0 => Op::Machine0 { dst: target, op },
                1 => Op::Machine1 { dst: target, a, op },
                _ => Op::Machine2 { dst: target, a, b, op },
            });
            self.store(dst);
            return Ok(());
        }
        let count = args.len() as u8;
        let staged = self.stage_args(base, None, args, !prim.calls());
        // A `collect` is a call whose values are loaded as a list.
        if let (Prim::Request(Request::Collect), false, Some(base)) = (prim, spread, staged) {
            self.ops.push(Op::Call { base, args: count - 1 });
            if self.used(dst) {
                let target = self.target(dst);
                self.ops.push(Op::LoadValues { dst: target });
                self.store(dst);
            }
            return Ok(());
        }
        let op = match (prim, spread, staged) {
            // The consumer is staged below the producer. The producer's frame starts above the consumer, so the consumer is still in place when the producer returns.
            (Prim::Request(Request::Receive), false, Some(base)) => {
                self.ops.push(Op::Call { base: base + 1, args: count - 2 });
                Op::CallReceived { base }
            }
            (Prim::Intrinsic(intrinsic), false, Some(base)) => Op::Intrinsic { base, args: count, intrinsic: intrinsic.to_u16() },
            (Prim::Intrinsic(intrinsic), true, Some(base)) => Op::ApplyIntrinsic { base, args: count, intrinsic: intrinsic.to_u16() },
            (Prim::Intrinsic(intrinsic), _, None) => Op::ApplyIntrinsic { base: self.build_spread_list(args, spread), args: 1, intrinsic: intrinsic.to_u16() },
            (Prim::Request(request), false, Some(base)) => Op::CallRequest { base, args: count, request },
            (Prim::Request(request), true, Some(base)) => Op::ApplyRequest { base, args: count, request },
            (Prim::Request(request), _, None) => Op::ApplyRequest { base: self.build_spread_list(args, spread), args: 1, request },
            (Prim::Machine(op), false, Some(base)) => Op::CallMachine { base, args: count, op },
            (Prim::Machine(op), true, Some(base)) => Op::ApplyMachine { base, args: count, op },
            (Prim::Machine(op), _, None) => Op::ApplyMachine { base: self.build_spread_list(args, spread), args: 1, op },
            (Prim::Host { index, .. }, false, Some(base)) => Op::CallHost { base, args: count, host: index },
            (Prim::Host { index, .. }, true, Some(base)) => Op::ApplyHost { base, args: count, host: index },
            (Prim::Host { index, .. }, _, None) => Op::ApplyHost { base: self.build_spread_list(args, spread), args: 1, host: index },
            (Prim::Slot(..), _, _) => unreachable!("a slot access has its own instruction form"),
        };
        self.ops.push(op);
        self.load_acc(dst);
        Ok(())
    }

    /// Emits a load or store operation for module variable `slot`. For stores, the value to write is provided in `args`.
    fn slot(&mut self, dst: Val, op: SlotOp, slot: u32, args: &[Val]) -> Result<(), CompileError> {
        let len = self.module.pool.owner.map_or(0, |module| module.items(self.module.pool.mc).len());
        if slot as usize >= len {
            return Err(CompileError::UnknownSlot(slot));
        }
        match (op, args) {
            (SlotOp::Load, []) => {
                if self.used(dst) {
                    let target = self.target(dst);
                    self.ops.push(Op::LoadSlot { dst: target, slot });
                    self.store(dst);
                }
            }
            (SlotOp::LoadChecked, []) => {
                let target = self.target(dst);
                self.ops.push(Op::LoadSlotChecked { dst: target, slot });
                self.store(dst);
            }
            (SlotOp::Store | SlotOp::StoreChecked, &[value]) => {
                if let Some(&index) = self.closure_constants.get(&value) {
                    self.module.pool.store(slot, index);
                }
                let src = self.read(value, 0);
                let store = if op == SlotOp::Store {
                    Op::StoreSlot { src, slot }
                } else {
                    Op::StoreSlotChecked { src, slot }
                };
                self.ops.push(store);
                if self.used(dst) {
                    let index = self.module.pool.constant(Value::VOID)?;
                    let target = self.target(dst);
                    self.ops.push(Op::LoadConst { dst: target, index });
                    self.store(dst);
                }
            }
            _ => unreachable!("lowering checks a slot access's arguments"),
        }
        Ok(())
    }

    #[inline(never)]
    fn closures(&mut self, dsts: &[Val], codes: &[Code<'_>]) -> Result<(), CompileError> {
        // A closure with no captured upvalues is emitted as a compile-time constant closure object.
        if codes.iter().all(|code| code.captures.is_empty()) {
            for (&dst, code) in dsts.iter().zip(codes) {
                if self.used(dst) {
                    let index = self.module.pool.defer(code.function, Vec::new(), true)?;
                    self.closure_constants.insert(dst, index);
                    let target = self.target(dst);
                    self.ops.push(Op::LoadConst { dst: target, index });
                    self.store(dst);
                }
            }
            return Ok(());
        }
        if let (&[dst], [code]) = (dsts, codes) {
            let captures = self.captures(&code.captures, &[]);
            let index = self.module.pool.defer(code.function, captures, false)?;
            let target = self.target(dst);
            self.ops.push(Op::NewClosure { dst: target, count: 1, code: index });
            self.store(dst);
            return Ok(());
        }
        // Mutually recursive closure groups are staged in scratch registers so they can capture one another's references.
        if codes.len() > STAGE {
            return Err(CompileError::TooManyRegisters);
        }
        let peers: Vec<(Val, u8)> = dsts.iter().copied().zip(SCRATCH..).collect();
        let all: Vec<Vec<Capture>> = codes.iter().map(|code| self.captures(&code.captures, &peers)).collect();
        let mut first = None;
        for (code, captures) in codes.iter().zip(all) {
            let slot = self.module.pool.defer(code.function, captures, false)?;
            first.get_or_insert(slot);
        }
        let code = first.expect("a group has closures");
        self.ops.push(Op::NewClosure { dst: SCRATCH, count: codes.len() as u8, code });
        for (dst, register) in peers {
            if self.used(dst) {
                self.emit_move(self.loc(dst), Loc::Reg(register));
            }
        }
        Ok(())
    }

    fn captures(&self, captured: &[Captured], peers: &[(Val, u8)]) -> Vec<Capture> {
        captured
            .iter()
            .map(|&source| match source {
                Captured::Upvalue(index) => Capture::Upvalue(index),
                Captured::Val(value) => match peers.iter().find(|&&(peer, _)| peer == value) {
                    Some(&(_, register)) => Capture::Register(register),
                    None => match self.loc(value) {
                        Loc::Reg(register) => Capture::Register(register),
                        Loc::Slot(slot) => Capture::Spill { spill: self.spill_reg(), slot },
                    },
                },
            })
            .collect()
    }

    /// Emits bytecode for block terminator `end`. If the target block matches `next`, redundant jumps can fall through.
    fn end(&mut self, end: &End<'t, 'gc>, next: Option<usize>) -> Result<(), CompileError> {
        match *end {
            // One value in a register. A call that produced it checked that when it loaded the value from the accumulator.
            End::Return(value) => {
                let src = self.read(value, 0);
                self.ops.push(Op::Return { src });
            }
            End::ReturnAll(value) => {
                // If the last instruction of this block loaded the returned value from the accumulator, drop the load and return the accumulator with `Op::ReturnReceived`. The result of the call is then returned unchanged, even if it is several values.
                // A value that lives in a spill slot was loaded into the scratch register and stored from there.
                let taken = match *self.ops.as_slice() {
                    [.., Op::LoadAcc { dst }] if self.ops.len() > self.fence && self.loc(value) == Loc::Reg(dst) => 1,
                    [.., Op::LoadAcc { dst: SCRATCH }, Op::StoreSpill { src: SCRATCH, slot, .. }] if self.ops.len() > self.fence + 1 && self.loc(value) == Loc::Slot(slot) => 2,
                    _ => 0,
                };
                if taken > 0 {
                    self.ops.truncate(self.ops.len() - taken);
                    // The return replaces the load, so it keeps the site of the load. The `sited` entry recorded for the end of the block now points past the last instruction, so remove it.
                    if self.sited.last().is_some_and(|&(at, _)| at > self.ops.len()) {
                        self.sited.pop();
                    }
                    self.ops.push(Op::ReturnReceived);
                } else {
                    let src = self.read(value, 0);
                    self.ops.push(Op::Return { src });
                }
            }
            End::ReturnPrim { prim, args, spread, .. } => self.return_prim(prim, args, spread),
            End::Jump(to, args) => {
                let params = &self.function.source.blocks[to.0 as usize].params;
                let mut moves = std::mem::replace(&mut self.moves, self.arena.vec());
                moves.clear();
                moves.extend(params.iter().zip(args).filter_map(|(param, &arg)| Some((self.places.loc(*param)?, self.loc(arg)))));
                self.emit_parallel_moves(moves);
                let header = self.function.to[to.0 as usize];
                let blocks = &self.function.source.blocks;
                match self.tests[header] {
                    Some(tested) if blocks[header].guard == blocks[self.current].guard => self.emit_rotated_loop(tested, next),
                    _ => self.jump_unless_next(to, next),
                }
            }
            End::LoopNext { to, args, at, counter, step, compare, limit, body, exit, branch_if } => {
                let params = &self.function.source.blocks[to.0 as usize].params;
                let mut moves = std::mem::replace(&mut self.moves, self.arena.vec());
                moves.clear();
                // The sum goes to the counter's own register, the parameter at `at`. The other arguments move first, so they read
                // the counter before the sum replaces it.
                for (position, (param, &arg)) in params.iter().zip(args).enumerate() {
                    if position != at
                        && let Some(dst) = self.places.loc(*param)
                    {
                        moves.push((dst, self.loc(arg)));
                    }
                }
                self.emit_parallel_moves(moves);
                match self.loc(counter) {
                    Loc::Reg(a) => {
                        let op = match limit {
                            Limit::Imm(limit) => Op::LoopNextImm { a, step, limit, compare, branch_if, offset: 0 },
                            Limit::Val(limit) => Op::LoopNext { a, b: self.read(limit, 1), step, compare, branch_if, offset: 0 },
                            // The moves put the limit's next value in the parameter's place.
                            Limit::Param(position) => {
                                let b = match self.places.loc(params[position]) {
                                    Some(Loc::Reg(register)) => register,
                                    Some(Loc::Slot(slot)) => {
                                        self.ops.push(Op::LoadSpill { dst: SCRATCH + 1, spill: self.spill_reg(), slot });
                                        SCRATCH + 1
                                    }
                                    None => unreachable!("the header reads its limit"),
                                };
                                Op::LoopNext { a, b, step, compare, branch_if, offset: 0 }
                            }
                        };
                        self.jump(op, body);
                        self.jump_unless_next(exit, next);
                    }
                    // A spilled counter is added to in a scratch register, and the header compares it.
                    spilled @ Loc::Slot(_) => {
                        self.emit_move(Loc::Reg(SCRATCH), spilled);
                        self.ops.push(Op::AddImm { dst: SCRATCH, a: SCRATCH, imm: i16::from(step) });
                        self.emit_move(spilled, Loc::Reg(SCRATCH));
                        self.jump_unless_next(to, next);
                    }
                }
            }
            End::Branch { test, then, other } => {
                let test = self.read(test, 0);
                self.jump(Op::JumpIfFalse { test, offset: 0 }, other);
                self.jump_unless_next(then, next);
            }
            End::Switch { index, on, targets, default } => {
                let index = self.read(index, 0);
                let op = match on {
                    On::From(low) => Op::Switch { index, low, count: u32::try_from(targets.len()).expect("a switch has fewer than 2^32 targets") },
                    On::Variant(kind) => {
                        let count = u16::try_from(targets.len()).expect("a switch on a variant has fewer than 2^16 targets");
                        Op::SwitchVariant { value: index, count, kind: self.module.pool.constant(kind)? }
                    }
                    On::Kind => Op::SwitchKind { value: index, count: u16::try_from(targets.len()).expect("a switch on a kind has fewer than 2^16 targets") },
                    On::Of(keys, equal) => {
                        let count = u8::try_from(targets.len()).expect("a switch compares fewer than 256 keys");
                        Op::SwitchKeys { value: index, count, equal, keys: self.module.pool.keys(keys, equal)? }
                    }
                    On::Table(keys, equal) => Op::SwitchTable { value: index, equal, table: self.module.pool.table(keys)? },
                };
                self.ops.push(op);
                // The table of `Op::SwitchTable` starts with the default. The others end with it.
                let (first, last) = if let On::Table(..) = on {
                    (Some(default), None)
                } else {
                    (None, Some(default))
                };
                for &target in first.iter().chain(targets).chain(last.iter()) {
                    self.entries.push(self.ops.len());
                    self.jump(Op::Jump { offset: 0 }, target);
                }
            }
            End::BranchPrim { intrinsic, args, imm, then, other, branch_if } => {
                let (target, fall) = if branch_if {
                    (then, other)
                } else {
                    (other, then)
                };
                let alone = self.ops.len() == self.fence;
                let op = match (args, imm) {
                    (&[a0], Some((compare, imm))) => Op::BranchCmpImm { a: self.read(a0, 0), imm, compare, branch_if, offset: 0 },
                    (&[a0], None) => Op::BranchIntrinsic1 { a: self.read(a0, 0), intrinsic: intrinsic.to_u16(), branch_if, offset: 0 },
                    (&[a0, a1], _) => {
                        let (left, right) = (self.read(a0, 0), self.read(a1, 1));
                        match intrinsic.compare() {
                            Some(compare) => Op::BranchCmp { a: left, b: right, compare, branch_if, offset: 0 },
                            None => Op::BranchIntrinsic2 { a: left, b: right, intrinsic: intrinsic.to_u16(), branch_if, offset: 0 },
                        }
                    }
                    _ => unreachable!("a fused test takes 1 or 2 arguments"),
                };
                if alone
                    && self.ops.len() == self.fence
                    && let Some(body) = self.function.bodies[self.current]
                {
                    let site = self.function.blocks[self.current].end_site;
                    self.tests[self.current] = Some(Tested { op, target, fall, body, site });
                }
                self.jump(op, target);
                self.jump_unless_next(fall, next);
            }
            End::TailCall { f: callee, args } => {
                if let Some(base) = self.stage_args(self.places.first, Some(callee), args, false) {
                    self.ops.push(Op::TailCall { base, args: args.len() as u8 });
                } else {
                    self.build_list(args, None);
                    self.emit_move(Loc::Reg(SCRATCH), self.loc(callee));
                    self.ops.push(Op::TailCallRequest { base: SCRATCH, args: 2, request: Request::Apply });
                }
            }
            End::TailPrim { prim: Prim::Request(request), args, spread } => {
                let count = args.len() as u8;
                match (self.stage_args(self.places.first, None, args, false), spread) {
                    (Some(base), false) if request == Request::Collect => self.ops.extend([Op::Call { base, args: count - 1 }, Op::LoadValues { dst: SCRATCH }, Op::Return { src: SCRATCH }]),
                    (Some(base), false) if request == Request::Receive => self.ops.extend([Op::Call { base: base + 1, args: count - 2 }, Op::TailCallReceived { base }]),
                    (Some(base), false) => self.ops.push(Op::TailCallRequest { base, args: count, request }),
                    (Some(base), true) => self.ops.push(Op::TailApplyRequest { base, args: count, request }),
                    (None, _) => {
                        let base = self.build_spread_list(args, spread);
                        self.ops.push(Op::TailApplyRequest { base, args: 1, request });
                    }
                }
            }
            End::TailPrim { prim: Prim::Host { index, .. }, args, spread } => {
                let count = args.len() as u8;
                match (self.stage_args(self.places.first, None, args, false), spread) {
                    (Some(base), false) => self.ops.push(Op::TailCallHost { base, args: count, host: index }),
                    (Some(base), true) => self.ops.push(Op::TailApplyHost { base, args: count, host: index }),
                    (None, _) => {
                        let base = self.build_spread_list(args, spread);
                        self.ops.push(Op::TailApplyHost { base, args: 1, host: index });
                    }
                }
            }
            End::TailPrim { .. } => unreachable!("only requests and host calls are tail ends"),
        }
        Ok(())
    }

    /// Emits an intrinsic whose result the function returns.
    fn return_prim(&mut self, prim: Prim, args: &[Val], spread: bool) {
        let count = args.len() as u8;
        let first = self.places.first;
        // `values` in tail position returns its arguments as values. With one argument, this is an ordinary return.
        if prim == Prim::Intrinsic(Intrinsic::Values) {
            let op = match (self.stage_args(first, None, args, true), spread) {
                (Some(base), false) => Op::ReturnValues { src: base, count },
                (Some(base), true) => Op::ReturnSpread { base, args: count },
                (None, _) => Op::ReturnSpread { base: self.build_spread_list(args, spread), args: 1 },
            };
            self.ops.push(op);
            return;
        }
        match (prim, self.stage_args(first, None, args, true)) {
            (Prim::Intrinsic(intrinsic), Some(base)) => self.ops.push(Op::TailIntrinsic { base, args: count, intrinsic: intrinsic.to_u16() }),
            (Prim::Machine(op), Some(base)) => self.ops.push(Op::TailCallMachine { base, args: count, op }),
            (Prim::Intrinsic(intrinsic), None) => {
                let base = self.build_list(args, None);
                self.ops.extend([Op::ApplyIntrinsic { base, args: 1, intrinsic: intrinsic.to_u16() }, Op::ReturnReceived]);
            }
            (Prim::Machine(op), None) => {
                let base = self.build_list(args, None);
                self.ops.extend([Op::ApplyMachine { base, args: 1, op }, Op::ReturnReceived]);
            }
            _ => unreachable!("only intrinsics return their own values"),
        }
    }

    /// Ends a block that goes to a block that was emitted as one branch at the start of a loop, `tested`. A copy of the branch jumps
    /// to the target that goes on with the loop, and the block goes on to the other target otherwise. So a loop whose test is at its
    /// start takes one jump a round instead of two.
    fn emit_rotated_loop(&mut self, tested: Tested, next: Option<usize>) {
        let mut back = tested.op;
        let (body, exit) = if self.function.to[tested.body.0 as usize] == self.function.to[tested.target.0 as usize] {
            (tested.target, tested.fall)
        } else {
            // The copy jumps where the branch falls through, so it tests the opposite way.
            if let Some((branch_if, _)) = Module::near_branch(&mut back) {
                *branch_if = !*branch_if;
            }
            (tested.fall, tested.target)
        };
        self.site(tested.site);
        self.jump(back, body);
        self.jump_unless_next(exit, next);
    }

    /// Emits a branch or jump instruction `op` targeting block `to` and records it for offset patching.
    fn jump(&mut self, op: Op, to: Block) {
        self.jumps.push((self.ops.len(), Block(self.function.to[to.0 as usize] as u32)));
        self.ops.push(op);
    }

    /// Emits an unconditional jump to block `to`, omitting the instruction if execution naturally falls through to `next`.
    fn jump_unless_next(&mut self, to: Block, next: Option<usize>) {
        if Some(self.function.to[to.0 as usize]) != next {
            self.jump(Op::Jump { offset: 0 }, to);
        }
    }

    /// Stages `head` (if present) followed by `vals` into contiguous registers starting at or above `base`.
    /// If they do not fit in available local registers, attempts staging into scratch registers.
    /// Returns the starting register index, or `None` if argument count exceeds available scratch registers.
    /// Values already arranged consecutively in eligible registers remain in place.
    fn stage_args(&mut self, base: u8, head: Option<Val>, vals: &[Val], free: bool) -> Option<u8> {
        let count = usize::from(head.is_some()) + vals.len();
        if let Some(start) = self.contiguous_row(head, vals)
            && (start >= base || free && start >= ARGS)
        {
            return Some(start);
        }
        let base = if usize::from(base) + count <= usize::from(LIMIT) {
            base
        } else if count <= STAGE {
            SCRATCH
        } else {
            return None;
        };
        let mut moves = std::mem::replace(&mut self.moves, self.arena.vec());
        moves.clear();
        moves.extend(head.iter().chain(vals).zip(base..).map(|(&value, register)| (Loc::Reg(register), self.loc(value))));
        self.emit_parallel_moves(moves);
        Some(base)
    }

    /// Returns the starting register index if `head` and then `vals` already occupy a contiguous sequence of frame registers, or `None` otherwise.
    fn contiguous_row(&self, head: Option<Val>, vals: &[Val]) -> Option<u8> {
        let mut values = head.iter().chain(vals);
        let Loc::Reg(start) = self.loc(*values.next()?) else { return None };
        let mut next = start;
        for &value in values {
            next = next.checked_add(1)?;
            if self.loc(value) != Loc::Reg(next) {
                return None;
            }
        }
        Some(start)
    }

    /// Builds a Scheme list from `args` into a scratch register and returns that register. If `spread` is true,
    /// prepends all leading arguments onto the final argument (which must already evaluate to a list).
    fn build_spread_list(&mut self, args: &[Val], spread: bool) -> u8 {
        if spread {
            let (last, rest) = args.split_last().expect("a spread call has a list");
            self.build_list(rest, Some(*last))
        } else {
            self.build_list(args, None)
        }
    }

    /// Builds a Scheme list from `vals` terminated by `tail` (or `'()`) into `SCRATCH + 1` and returns that register.
    fn build_list(&mut self, vals: &[Val], tail: Option<Val>) -> u8 {
        let list = SCRATCH + 1;
        match tail {
            Some(tail) => self.emit_move(Loc::Reg(list), self.loc(tail)),
            None => {
                let index = self.module.pool.constant(Value::NULL).expect("the constants have room for '()");
                self.ops.push(Op::LoadConst { dst: list, index });
            }
        }
        for &value in vals.iter().rev() {
            self.emit_move(Loc::Reg(SCRATCH), self.loc(value));
            self.ops.push(Op::Intrinsic2 { dst: list, a: SCRATCH, b: list, intrinsic: Intrinsic::Cons.to_u16() });
        }
        list
    }

    /// Emits a sequence of register/slot moves simulating parallel assignment, resolving cycles using a scratch register.
    /// Retains the allocated vector buffer for future reuse.
    fn emit_parallel_moves(&mut self, mut moves: AVec<'t, (Loc, Loc)>) {
        moves.retain(|(to, from)| to != from);
        while !moves.is_empty() {
            if let Some(i) = (0..moves.len()).find(|&i| !moves.iter().any(|&(_, from)| from == moves[i].0)) {
                let (to, from) = moves.remove(i);
                self.emit_move(to, from);
            } else {
                // Breaks a cyclic dependency permutation by buffering one source location through a scratch register.
                let from = moves[0].1;
                self.emit_move(Loc::Reg(SCRATCH), from);
                for entry in &mut moves {
                    if entry.1 == from {
                        entry.1 = Loc::Reg(SCRATCH);
                    }
                }
            }
        }
        self.moves = moves;
    }

    /// Emits a move from `from` to `to`, fusing adjacent independent register moves into [`Op::Move2`].
    fn emit_move(&mut self, to: Loc, from: Loc) {
        match (to, from) {
            _ if to == from => {}
            (Loc::Reg(dst2), Loc::Reg(src2)) => match (self.ops.len() > self.fence, self.ops.last_mut()) {
                (true, Some(last @ &mut Op::Move { dst: dst1, src: src1 })) if dst1 != dst2 && src2 != dst1 => {
                    *last = Op::Move2 { dst1, src1, dst2, src2 };
                }
                _ => self.ops.push(Op::Move { dst: dst2, src: src2 }),
            },
            (Loc::Reg(dst), Loc::Slot(slot)) => self.ops.push(Op::LoadSpill { dst, spill: self.spill_reg(), slot }),
            (Loc::Slot(slot), Loc::Reg(src)) => self.ops.push(Op::StoreSpill { src, spill: self.spill_reg(), slot }),
            (Loc::Slot(to), Loc::Slot(from)) => {
                let spill = self.spill_reg();
                self.ops.extend([Op::LoadSpill { dst: SCRATCH + 1, spill, slot: from }, Op::StoreSpill { src: SCRATCH + 1, spill, slot: to }]);
            }
        }
    }

    fn used(&self, value: Val) -> bool {
        self.function.uses[value.0 as usize] > 0
    }

    fn loc(&self, value: Val) -> Loc {
        self.places.loc(value).expect("a value used has a place")
    }

    fn spill_reg(&self) -> u8 {
        self.places.spill.expect("only a function with a spill has slots")
    }

    /// Moves the call result from the accumulator register into destination `dst`, if `dst` is used.
    fn load_acc(&mut self, dst: Val) {
        if self.used(dst) {
            let target = self.target(dst);
            self.ops.push(Op::LoadAcc { dst: target });
            self.store(dst);
        }
    }

    /// Resolves the physical register holding operand value `value` for instruction input `input`, loading spilled values into scratch if necessary.
    fn read(&mut self, value: Val, input: u8) -> u8 {
        match self.loc(value) {
            Loc::Reg(register) => register,
            Loc::Slot(slot) => {
                let dst = SCRATCH + input;
                self.ops.push(Op::LoadSpill { dst, spill: self.spill_reg(), slot });
                dst
            }
        }
    }

    /// Returns the register that the instruction defining `value` writes its result to. This is the register of `value`, or the scratch register if `value` is spilled or is never read. [`Emitter::store`] must follow the instruction.
    fn target(&self, value: Val) -> u8 {
        match self.places.loc(value).filter(|_| self.used(value)) {
            Some(Loc::Reg(register)) => register,
            Some(Loc::Slot(_)) | None => SCRATCH,
        }
    }

    /// Stores the scratch register in the spill slot of `value`, if `value` is spilled. It completes an instruction that wrote its result to [`Emitter::target`].
    fn store(&mut self, value: Val) {
        if let Some(Loc::Slot(slot)) = self.places.loc(value).filter(|_| self.used(value)) {
            let spill = self.spill_reg();
            self.ops.push(Op::StoreSpill { src: SCRATCH, spill, slot });
        }
    }
}
