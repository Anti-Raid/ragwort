//! The Wasm function of one region (see [`super::flow`]), emitted with structured control flow after Ramsey's "Beyond
//! Relooper": a region is a loop around an acyclic graph, so each block with two predecessors follows a `block` that
//! edges into it leave, and the rest of the code nests in its dominator. An explicit stack of actions does the walk, so
//! deep code needs no deep native stack.

use std::collections::HashMap;

use ragwort_common_compiler::l5::{Block, Captured, End, Function, Inst, Keys, Val};
use ragwort_common_compiler::{CompileError, Prim, SlotOp};
use ragwort_common_core::Fault;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::layout::{INLINE_STRING_TAG, TAG_MASK};
use ragwort_wasm_layout::{ERR_NOT_FOUND, HINT_CELL_BYTES, HINT_CELLS_MAX, PROGRAM_CONSTANTS, PROGRAM_MODULE, VECTOR};
use wasm_encoder::{BlockType, InstructionSink, MemArg, MemArgTarget, ValType};

use super::flow::Flow;
use super::{Constants, Extra, Plan, check_locals, is_object};
use crate::{Convention, Scratch};

/// A label that a branch can name, innermost last.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Label {
    /// The loop of the region's head.
    Loop(u32),
    /// A `block` whose end leads to the code of this merge block.
    Block(u32),
    /// Any other construct: an `if` or a block of a switch.
    Plain,
}

/// A step of the walk.
#[derive(Clone, Copy)]
enum Action {
    /// The code of a block and of the blocks it dominates.
    Tree(u32),
    /// The code of a block inside the `block`s of its first `merges` merge children.
    Within(u32, usize),
    /// Closes the innermost construct.
    End,
    /// Starts the `else` arm of the innermost `if`.
    Else,
    /// The edge from block `from` to block `to`.
    Edge { from: u32, to: u32 },
}

/// The emitter of one region's function.
pub(super) struct Emitter<'e, 'a, 'gc> {
    mc: &'e Mutation<'gc>,
    convention: Convention,
    plan: &'e Plan,
    constants: &'e mut Constants<'gc>,
    function: &'e Function<'a, 'gc>,
    flow: &'e Flow,
    /// The L5 function's index in the program.
    index: usize,
    head: u32,
    /// The local of each value, or `u32::MAX` for a value that the region does not hold.
    local_of: Vec<u32>,
    /// The region function's parameters.
    params: u32,
    /// The locals past the values: the program vector, the module vector, and spares.
    program: u32,
    module: u32,
    wide: u32,
    index_local: u32,
    status: u32,
    labels: Vec<Label>,
    actions: Vec<Action>,
    /// One more than the highest module slot that the region uses.
    slots: u32,
    locals: Vec<(u32, ValType)>,
    /// The constant that each value holds, for a value that an `Inst::Const` of the function defines.
    constant_of: HashMap<u32, Value<'gc>>,
    /// The number of the region's first inline table-read cell, and how many cells it has used.
    first_cell: u32,
    cells: u32,
}

impl<'e, 'a, 'gc> Emitter<'e, 'a, 'gc> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        mc: &'e Mutation<'gc>,
        convention: Convention,
        plan: &'e Plan,
        constants: &'e mut Constants<'gc>,
        function: &'e Function<'a, 'gc>,
        flow: &'e Flow,
        index: usize,
        head: u32,
        first_cell: u32,
    ) -> Result<Emitter<'e, 'a, 'gc>, CompileError> {
        let mut local_of = vec![u32::MAX; function.values as usize];
        let mut next = 0;
        if head == 0 {
            local_of[function.this.0 as usize] = next;
            next += 1;
            for param in function.params.iter() {
                local_of[param.0 as usize] = next;
                next += 1;
            }
            if let Some(rest) = function.rest {
                local_of[rest.0 as usize] = next;
                next += 1;
            }
        } else {
            for param in function.blocks[head as usize].params.iter() {
                local_of[param.0 as usize] = next;
                next += 1;
            }
            for value in &flow.live_in[head as usize] {
                local_of[value.0 as usize] = next;
                next += 1;
            }
        }
        let params = next;
        for &block in &flow.order {
            if flow.region[block as usize] != head {
                continue;
            }
            let data = &function.blocks[block as usize];
            if block != head {
                for param in data.params.iter() {
                    local_of[param.0 as usize] = next;
                    next += 1;
                }
            }
            for inst in data.insts.iter() {
                for value in inst.defs() {
                    local_of[value.0 as usize] = next;
                    next += 1;
                }
            }
        }
        let mut constant_of = HashMap::new();
        for data in function.blocks.iter() {
            for inst in data.insts.iter() {
                if let Inst::Const(dst, value) = inst {
                    constant_of.insert(dst.0, *value);
                }
            }
        }
        let values = next - params;
        let program = next;
        let scratch_first = program + 5;
        check_locals(scratch_first as usize + 5)?;
        let locals = vec![(values + 3, ValType::I64), (2, ValType::I32), Scratch::LOCALS[0], Scratch::LOCALS[1]];
        Ok(Emitter {
            mc,
            convention: convention.with_scratch(scratch_first),
            plan,
            constants,
            function,
            flow,
            index,
            head,
            local_of,
            params,
            program,
            module: program + 1,
            wide: program + 2,
            index_local: program + 3,
            status: program + 4,
            labels: Vec::new(),
            actions: Vec::new(),
            slots: 0,
            locals,
            constant_of,
            first_cell,
            cells: 0,
        })
    }

    pub(super) fn slots(&self) -> u32 {
        self.slots
    }

    /// Returns how many inline table-read cells the region used.
    pub(super) fn cells(&self) -> u32 {
        self.cells
    }

    fn local(&self, value: Val) -> u32 {
        self.local_of[value.0 as usize]
    }

    /// Emits the region's function.
    pub(super) fn region(&mut self) -> Result<wasm_encoder::Function, CompileError> {
        let mut wasm = wasm_encoder::Function::new(self.locals.clone());
        let mut code = wasm.instructions();
        self.load_program(&mut code);
        let loops = self.flow.loops[self.head as usize];
        if loops {
            code.loop_(BlockType::Empty);
            self.labels.push(Label::Loop(self.head));
        }
        let live: Vec<u32> = (0..self.params).collect();
        let resume = self.plan.resumes[self.index][&self.head];
        self.convention.charge(&mut code, self.flow.work[self.head as usize], resume, &live);
        self.actions.push(Action::Tree(self.head));
        while let Some(action) = self.actions.pop() {
            self.step(&mut code, action)?;
        }
        if loops {
            code.end();
            self.labels.pop();
        }
        code.unreachable().end();
        Ok(wasm)
    }

    /// Loads the program vector from its root slot, and the module vector from it.
    fn load_program(&mut self, code: &mut InstructionSink<'_>) {
        code.global_get(self.plan.roots).i32_load(self.memarg32(0));
        code.global_get(self.plan.program).i32_add().i64_load(self.memarg64(0)).local_set(self.program);
        code.i32_const(PROGRAM_MODULE as i32).local_set(self.index_local);
        self.convention.paths.vector_ref(code, self.program, self.index_local);
        code.local_set(self.module);
    }

    fn memarg32(&self, offset: u64) -> MemArg {
        MemArg { offset, align: 2, target: MemArgTarget::Memory(self.convention.paths.memory), ordering: None }
    }

    fn memarg64(&self, offset: u64) -> MemArg {
        MemArg { offset, align: 3, target: MemArgTarget::Memory(self.convention.paths.memory), ordering: None }
    }

    fn step(&mut self, code: &mut InstructionSink<'_>, action: Action) -> Result<(), CompileError> {
        match action {
            Action::Tree(block) => {
                let merges = self.flow.merges[block as usize].len();
                self.actions.push(Action::Within(block, merges));
            }
            Action::Within(block, 0) => self.body(code, block)?,
            Action::Within(block, merges) => {
                let last = self.flow.merges[block as usize][merges - 1];
                code.block(BlockType::Empty);
                self.labels.push(Label::Block(last));
                self.actions.push(Action::Tree(last));
                self.actions.push(Action::End);
                self.actions.push(Action::Within(block, merges - 1));
            }
            Action::End => {
                code.end();
                self.labels.pop();
            }
            Action::Else => {
                code.else_();
            }
            Action::Edge { from, to } => self.edge(code, from, to),
        }
        Ok(())
    }

    /// Returns the relative depth of `label` from the innermost construct.
    fn depth(&self, label: Label) -> u32 {
        let mut depth = 0;
        for found in self.labels.iter().rev() {
            if *found == label {
                return depth;
            }
            depth += 1;
        }
        depth
    }

    /// Emits the edge from `from` to `to`: sets the target's parameters from the jump's arguments, then branches, calls
    /// the target's region function, or goes on with the target's code here.
    fn edge(&mut self, code: &mut InstructionSink<'_>, from: u32, to: u32) {
        let function = self.function;
        let mut arguments: &[Val] = &[];
        if let End::Jump(_, args) = &function.blocks[from as usize].end {
            arguments = args.as_slice();
        }
        let target = to as usize;
        if self.flow.is_head[target] && to != self.head {
            for argument in arguments {
                code.local_get(self.local(*argument));
            }
            for value in &self.flow.live_in[target] {
                code.local_get(self.local(*value));
            }
            code.return_call(self.plan.regions[self.index][&to]);
            return;
        }
        // Every argument is read before any parameter is set, as the jump passes them all at once.
        for argument in arguments {
            code.local_get(self.local(*argument));
        }
        for param in function.blocks[target].params.iter().rev() {
            code.local_set(self.local(*param));
        }
        if to == self.head {
            code.br(self.depth(Label::Loop(to)));
        } else if self.flow.is_merge[target] {
            code.br(self.depth(Label::Block(to)));
        } else {
            self.actions.push(Action::Tree(to));
        }
    }

    /// Emits the instructions of `block` and its end.
    fn body(&mut self, code: &mut InstructionSink<'_>, block: u32) -> Result<(), CompileError> {
        let function = self.function;
        let data = &function.blocks[block as usize];
        for inst in data.insts.iter() {
            self.inst(code, inst)?;
        }
        match &data.end {
            End::Jump(to, _) => self.edge(code, block, to.0),
            End::Branch { test, then, other } => {
                if then == other {
                    self.edge(code, block, then.0);
                } else {
                    self.convention.paths.is_false(code, self.local(*test));
                    code.i32_eqz().if_(BlockType::Empty);
                    self.labels.push(Label::Plain);
                    self.actions.push(Action::End);
                    self.actions.push(Action::Edge { from: block, to: other.0 });
                    self.actions.push(Action::Else);
                    self.actions.push(Action::Edge { from: block, to: then.0 });
                }
            }
            End::Switch { index, keys, targets, default } => self.switch(code, block, *index, keys, targets, *default)?,
            End::Return(value) => self.convention.return_value(code, self.local(*value)),
            _ => return Err(CompileError::NotYet("this block end")),
        }
        Ok(())
    }

    /// Emits a switch: a `block` for each distinct target, innermost first, the dispatch inside them all, and after each
    /// `end` the edge to that target.
    fn switch(&mut self, code: &mut InstructionSink<'_>, block: u32, index: Val, keys: &Keys<'_, 'gc>, targets: &[Block], default: Block) -> Result<(), CompileError> {
        let mut distinct: Vec<u32> = Vec::new();
        for target in targets.iter().chain(std::iter::once(&default)) {
            if !distinct.contains(&target.0) {
                distinct.push(target.0);
            }
        }
        for _ in &distinct {
            code.block(BlockType::Empty);
            self.labels.push(Label::Plain);
        }
        let value = self.local(index);
        let default_depth = position(&distinct, default.0);
        match keys {
            Keys::From(low) => {
                code.local_get(value).i64_const(1).i64_and().i32_wrap_i64().br_if(default_depth);
                code.local_get(value).i64_const(1).i64_shr_s().i64_const(i64::from(*low)).i64_sub().local_tee(self.wide);
                code.i64_const(targets.len() as i64).i64_ge_u().br_if(default_depth);
                let mut depths = Vec::with_capacity(targets.len());
                for target in targets {
                    depths.push(position(&distinct, target.0));
                }
                code.local_get(self.wide).i32_wrap_i64().br_table(depths, default_depth);
            }
            Keys::Of { keys: values, equal } | Keys::Table { keys: values, equal } => {
                for (key, target) in values.iter().zip(targets) {
                    let depth = position(&distinct, target.0);
                    let bits = key.to_bits();
                    if !is_object(bits) && bits & TAG_MASK != INLINE_STRING_TAG {
                        code.local_get(value).i64_const(bits as i64).i64_eq().br_if(depth);
                        continue;
                    }
                    self.constant(code, *key, self.wide)?;
                    let op = if *equal {
                        Intrinsic::Equal
                    } else {
                        Intrinsic::Eqv
                    };
                    self.convention.paths.intrinsic_call(code, u32::from(op as u16), &[value, self.wide]);
                    code.local_set(self.wide);
                    self.convention.raise_on_error(code, self.wide);
                    code.local_get(self.wide).i64_const(Value::FALSE.to_bits() as i64).i64_ne().br_if(depth);
                }
                code.br(default_depth);
            }
        }
        for target in distinct.iter().rev() {
            self.actions.push(Action::Edge { from: block, to: *target });
            self.actions.push(Action::End);
        }
        Ok(())
    }

    /// Loads constant `value` into local `into`.
    fn constant(&mut self, code: &mut InstructionSink<'_>, value: Value<'gc>, into: u32) -> Result<(), CompileError> {
        let bits = value.to_bits();
        if !is_object(bits) {
            code.i64_const(bits as i64).local_set(into);
            return Ok(());
        }
        let position = self.constants.index(self.mc, value)?;
        code.i32_const((PROGRAM_CONSTANTS + position) as i32).local_set(self.index_local);
        self.convention.paths.vector_ref(code, self.program, self.index_local);
        code.local_set(into);
        Ok(())
    }

    fn inst(&mut self, code: &mut InstructionSink<'_>, inst: &Inst<'a, 'gc>) -> Result<(), CompileError> {
        match inst {
            Inst::Const(dst, value) => self.constant(code, *value, self.local(*dst))?,
            Inst::Upvalue(dst, upvalue) => {
                let into = self.local(*dst);
                code.local_get(self.local(self.function.this)).i32_const(*upvalue as i32).call(Extra::ClosureGet.index()).local_set(into);
                self.convention.raise_on_error(code, into);
            }
            Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::ModuleRef), args, .. } => self.module_ref(code, self.local(*dst), args)?,
            Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, .. } => self.intrinsic(code, *intrinsic, self.local(*dst), args),
            Inst::Prim { dst, prim: Prim::Slot(op, slot), args, .. } => self.slot(code, *op, *slot, self.local(*dst), args),
            Inst::Closures { dsts, codes } => {
                for (dst, made) in dsts.iter().zip(codes.iter()) {
                    let into = self.local(*dst);
                    self.convention.table_index(code, self.plan.table + made.function);
                    code.i32_const(self.plan.arities[made.function as usize] as i32).i32_const(made.captures.len() as i32);
                    code.call(Extra::MakeClosure.index()).local_set(into);
                    self.convention.raise_on_error(code, into);
                }
                for (dst, made) in dsts.iter().zip(codes.iter()) {
                    for (position, captured) in (0..).zip(made.captures.iter()) {
                        code.local_get(self.local(*dst)).i32_const(position);
                        match captured {
                            Captured::Val(value) => {
                                code.local_get(self.local(*value));
                            }
                            Captured::Upvalue(upvalue) => {
                                code.local_get(self.local(self.function.this)).i32_const(*upvalue as i32).call(Extra::ClosureGet.index());
                            }
                        }
                        code.call(Extra::ClosureSet.index()).local_tee(self.status).i32_const(0).i32_lt_s().if_(BlockType::Empty);
                        self.convention.paths.last_error(code);
                        self.convention.call_runtime(code, crate::Control::RaiseFault);
                        self.convention.control_result(code);
                        code.end();
                    }
                }
            }
            _ => return Err(CompileError::NotYet("this instruction")),
        }
        Ok(())
    }

    /// Emits a read or write of module variable `slot`.
    fn slot(&mut self, code: &mut InstructionSink<'_>, op: SlotOp, slot: u32, into: u32, args: &[Val]) {
        self.slots = self.slots.max(slot + 1);
        code.i32_const(slot as i32).local_set(self.index_local);
        let checked = matches!(op, SlotOp::LoadChecked | SlotOp::StoreChecked);
        if checked {
            self.convention.paths.vector_ref(code, self.module, self.index_local);
            code.i64_const(Value::UNDEFINED.to_bits() as i64).i64_eq().if_(BlockType::Empty);
            self.convention.raise_fault(code, Fault::Unbound);
            code.end();
        }
        match op {
            SlotOp::Load | SlotOp::LoadChecked => {
                self.convention.paths.vector_ref(code, self.module, self.index_local);
                code.local_set(into);
            }
            SlotOp::Store | SlotOp::StoreChecked => {
                self.convention.paths.vector_set(code, self.module, self.index_local, self.local(args[0]));
                code.drop();
                code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
            }
        }
    }

    /// Reads a variable of an imported library, as `(module-ref module slot)` does. The module must be a constant: the
    /// loader puts the library's own vector in its place, so the read sees later stores. The runtime's `gc_intrinsic` has
    /// no module objects, so any other module is refused.
    fn module_ref(&mut self, code: &mut InstructionSink<'_>, into: u32, args: &[Val]) -> Result<(), CompileError> {
        let [module, slot] = args else { return Err(CompileError::NotYet("a module-ref of a module that is no constant")) };
        let constant = self.constant_of.get(&module.0).copied();
        if constant.and_then(|value| value.downcast::<ragwort_common_core::objects::Module>(self.mc)).is_none() {
            return Err(CompileError::NotYet("a module-ref of a module that is no constant"));
        }
        let vector = self.local(*module);
        let slot = self.local(*slot);
        code.block(BlockType::Empty).block(BlockType::Empty).block(BlockType::Empty);
        code.local_get(slot).i64_const(1).i64_and().i32_wrap_i64().br_if(1);
        code.local_get(slot).i64_const(1).i64_shr_s().local_tee(self.wide).i64_const(i64::from(i32::MAX)).i64_gt_u().br_if(0);
        code.local_get(self.wide).i32_wrap_i64().local_set(self.index_local);
        self.convention.paths.is_vector_object(code, vector);
        code.i32_eqz().br_if(1);
        self.convention.paths.vector_count(code, vector);
        code.local_get(self.index_local).i32_le_u().br_if(0);
        self.convention.paths.vector_item(code, vector, self.index_local);
        code.local_tee(into).i64_const(Value::UNDEFINED.to_bits() as i64).i64_eq().if_(BlockType::Empty);
        self.convention.raise_fault(code, Fault::Unbound);
        code.end().br(2).end();
        self.convention.raise_fault(code, Fault::OutOfRange);
        code.br(1).end();
        self.convention.raise_fault(code, Fault::WrongType);
        code.end();
        Ok(())
    }

    /// Emits intrinsic `intrinsic` on `args` into local `into`: inline for the common cases on fixnums, else through
    /// `gc_intrinsic`. A fault raises.
    fn intrinsic(&mut self, code: &mut InstructionSink<'_>, intrinsic: Intrinsic, into: u32, args: &[Val]) {
        let op = u32::from(intrinsic as u16);
        let mut locals = Vec::with_capacity(args.len());
        for arg in args {
            locals.push(self.local(*arg));
        }
        if let [first, second] = locals[..] {
            match intrinsic {
                Intrinsic::Add | Intrinsic::FxAdd | Intrinsic::Sub | Intrinsic::FxSub => {
                    let adds = matches!(intrinsic, Intrinsic::Add | Intrinsic::FxAdd);
                    self.arithmetic(code, op, adds, first, second, into);
                    return;
                }
                Intrinsic::NumEq | Intrinsic::FxEq => return self.compare(code, op, Compare::Eq, first, second, into),
                Intrinsic::Lt | Intrinsic::FxLt => return self.compare(code, op, Compare::Lt, first, second, into),
                Intrinsic::Gt | Intrinsic::FxGt => return self.compare(code, op, Compare::Gt, first, second, into),
                Intrinsic::Le | Intrinsic::FxLe => return self.compare(code, op, Compare::Le, first, second, into),
                Intrinsic::Ge | Intrinsic::FxGe => return self.compare(code, op, Compare::Ge, first, second, into),
                Intrinsic::Eq => {
                    self.boolean(code, into);
                    code.local_get(first).local_get(second).i64_eq().select().local_set(into);
                    return;
                }
                Intrinsic::Mul | Intrinsic::FxMul => return self.multiply(code, op, first, second, into),
                Intrinsic::VectorRef => return self.vector_ref(code, op, first, second, into),
                _ => {}
            }
        }
        if let [table, key, default] = locals[..]
            && intrinsic == Intrinsic::TableRef
            && self.constant_of.contains_key(&args[1].0)
            && self.first_cell + self.cells < HINT_CELLS_MAX
        {
            return self.table_ref(code, table, key, default, into);
        }
        if let [vector, index, new] = locals[..]
            && intrinsic == Intrinsic::VectorSet
        {
            return self.vector_set(code, op, vector, index, new, into);
        }
        if let [only] = locals[..] {
            match intrinsic {
                Intrinsic::Car => {
                    self.convention.paths.car(code, only);
                    code.local_set(into);
                    self.convention.raise_on_error(code, into);
                    return;
                }
                Intrinsic::Cdr => {
                    self.convention.paths.cdr(code, only);
                    code.local_set(into);
                    self.convention.raise_on_error(code, into);
                    return;
                }
                Intrinsic::Not => {
                    self.boolean(code, into);
                    self.convention.paths.is_false(code, only);
                    code.select().local_set(into);
                    return;
                }
                Intrinsic::IsNull => {
                    self.boolean(code, into);
                    code.local_get(only).i64_const(Value::NULL.to_bits() as i64).i64_eq().select().local_set(into);
                    return;
                }
                Intrinsic::IsFixnum => {
                    self.boolean(code, into);
                    self.convention.paths.is_fixnum(code, only);
                    code.select().local_set(into);
                    return;
                }
                Intrinsic::VectorLength => return self.vector_length(code, op, only, into),
                _ => {}
            }
            // A type predicate that tests the kind alone reads no memory.
            if intrinsic.is_type_predicate()
                && let Some(kinds) = intrinsic.tested_by()
            {
                self.boolean(code, into);
                self.convention.paths.is_kind(code, only, kinds);
                code.select().local_set(into);
                return;
            }
        }
        self.convention.paths.intrinsic_call(code, op, &locals);
        code.local_set(into);
        self.convention.raise_on_error(code, into);
    }

    /// Pushes `#t` then `#f`, for a `select` on a test.
    fn boolean(&self, code: &mut InstructionSink<'_>, _into: u32) {
        code.i64_const(Value::TRUE.to_bits() as i64).i64_const(Value::FALSE.to_bits() as i64);
    }

    /// Adds or subtracts two fixnums inline, or calls intrinsic `op` when either is no fixnum or the result overflows.
    fn arithmetic(&mut self, code: &mut InstructionSink<'_>, op: u32, adds: bool, first: u32, second: u32, into: u32) {
        let result = self.wide;
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        code.local_get(first).local_get(second).i64_or().i64_const(1).i64_and().i32_wrap_i64().br_if(0);
        code.local_get(first).local_get(second);
        if adds {
            code.i64_add();
        } else {
            code.i64_sub();
        }
        code.local_set(result);
        // Signed overflow: for an addition both operands differ in sign from the result; for a subtraction the operands
        // differ in sign and the result differs from the first.
        if adds {
            code.local_get(first).local_get(result).i64_xor().local_get(second).local_get(result).i64_xor().i64_and();
        } else {
            code.local_get(first).local_get(second).i64_xor().local_get(first).local_get(result).i64_xor().i64_and();
        }
        code.i64_const(0).i64_lt_s().br_if(0);
        code.local_get(result).br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[first, second]);
        code.end().local_set(into);
        self.convention.raise_on_error(code, into);
    }

    /// Multiplies two fixnums inline, or calls intrinsic `op` when either is no fixnum, either is too large, or the product
    /// is no fixnum.
    fn multiply(&mut self, code: &mut InstructionSink<'_>, op: u32, first: u32, second: u32, into: u32) {
        let product = self.wide;
        let other = self.convention.scratch.link;
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        code.local_get(first).local_get(second).i64_or().i64_const(1).i64_and().i32_wrap_i64().br_if(0);
        // Each factor must fit in 32 bits, so the 64-bit product cannot overflow.
        code.local_get(first).i64_const(1).i64_shr_s().local_tee(product);
        code.local_get(product).i32_wrap_i64().i64_extend_i32_s().i64_ne().br_if(0);
        code.local_get(second).i64_const(1).i64_shr_s().local_tee(other);
        code.local_get(other).i32_wrap_i64().i64_extend_i32_s().i64_ne().br_if(0);
        code.local_get(product).local_get(other).i64_mul().local_tee(product);
        // The product is a fixnum if shifting it into place and back keeps it.
        code.i64_const(1).i64_shl().i64_const(1).i64_shr_s().local_get(product).i64_ne().br_if(0);
        code.local_get(product).i64_const(1).i64_shl().br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[first, second]);
        code.end().local_set(into);
        self.convention.raise_on_error(code, into);
    }

    /// Sets the `i32` index local to the fixnum in `index`, or branches to `fail` if it is no fixnum from 0 to `i32::MAX`.
    fn small_index(&mut self, code: &mut InstructionSink<'_>, index: u32, fail: u32) {
        code.local_get(index).i64_const(1).i64_and().i32_wrap_i64().br_if(fail);
        // A negative index is a large unsigned number.
        code.local_get(index).i64_const(1).i64_shr_s().local_tee(self.wide).i64_const(i64::from(i32::MAX)).i64_gt_u().br_if(fail);
        code.local_get(self.wide).i32_wrap_i64().local_set(self.index_local);
    }

    /// Reads item `index` of a vector inline, or calls intrinsic `op` for any other value, index or vector kind.
    fn vector_ref(&mut self, code: &mut InstructionSink<'_>, op: u32, vector: u32, index: u32, into: u32) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        self.small_index(code, index, 0);
        self.convention.paths.is_vector_object(code, vector);
        code.i32_eqz().br_if(0);
        self.convention.paths.vector_count(code, vector);
        code.local_get(self.index_local).i32_le_u().br_if(0);
        self.convention.paths.vector_item(code, vector, self.index_local);
        code.br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[vector, index]);
        code.end().local_set(into);
        self.convention.raise_on_error(code, into);
    }

    /// Stores item `index` of a mutable vector inline, or calls intrinsic `op` for any other value, index or vector kind.
    fn vector_set(&mut self, code: &mut InstructionSink<'_>, op: u32, vector: u32, index: u32, new: u32, into: u32) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        self.small_index(code, index, 0);
        self.convention.paths.is_object(code, vector, VECTOR);
        code.i32_eqz().br_if(0);
        self.convention.paths.vector_count(code, vector);
        code.local_get(self.index_local).i32_le_u().br_if(0);
        self.convention.paths.store_vector_item(code, vector, self.index_local, new);
        code.i64_const(Value::VOID.to_bits() as i64).br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[vector, index, new]);
        code.end().local_set(into);
        self.convention.raise_on_error(code, into);
    }

    /// Reads the length of a vector inline, or calls intrinsic `op` for any other value.
    fn vector_length(&mut self, code: &mut InstructionSink<'_>, op: u32, vector: u32, into: u32) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        self.convention.paths.is_vector_object(code, vector);
        code.i32_eqz().br_if(0);
        self.convention.paths.vector_count(code, vector);
        code.i64_extend_i32_u().i64_const(1).i64_shl().br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[vector]);
        code.end().local_set(into);
        self.convention.raise_on_error(code, into);
    }

    /// Reads the value of the constant key in `key` from `table` through an inline cache cell of this site, or `default` if
    /// the table has no such key. See `ABI.md`, section 4.12.
    fn table_ref(&mut self, code: &mut InstructionSink<'_>, table: u32, key: u32, default: u32, into: u32) {
        let cell = (self.first_cell + self.cells) * HINT_CELL_BYTES;
        self.cells += 1;
        self.convention.paths.table_ref_hinted(code, table, key, self.plan.cells, cell, self.wide);
        code.local_set(into);
        code.local_get(into).i64_const(ragwort_wasm_layout::ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        self.convention.paths.last_error(code);
        code.i32_const(ERR_NOT_FOUND).i32_eq().if_(BlockType::Empty);
        code.local_get(default).local_set(into);
        code.end().end();
        self.convention.raise_on_error(code, into);
    }

    /// Compares two fixnums inline, or calls intrinsic `op` when either is no fixnum.
    fn compare(&mut self, code: &mut InstructionSink<'_>, op: u32, compare: Compare, first: u32, second: u32, into: u32) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        code.local_get(first).local_get(second).i64_or().i64_const(1).i64_and().i32_wrap_i64().br_if(0);
        code.i64_const(Value::TRUE.to_bits() as i64).i64_const(Value::FALSE.to_bits() as i64);
        code.local_get(first).local_get(second);
        match compare {
            Compare::Eq => code.i64_eq(),
            Compare::Lt => code.i64_lt_s(),
            Compare::Gt => code.i64_gt_s(),
            Compare::Le => code.i64_le_s(),
            Compare::Ge => code.i64_ge_s(),
        };
        code.select().br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[first, second]);
        code.end().local_set(into);
        self.convention.raise_on_error(code, into);
    }
}

#[derive(Clone, Copy)]
enum Compare {
    Eq,
    Lt,
    Gt,
    Le,
    Ge,
}

/// Returns the branch depth of `target` from inside the blocks of a switch: the innermost block is the first target's.
fn position(distinct: &[u32], target: u32) -> u32 {
    let mut depth = 0;
    for found in distinct {
        if *found == target {
            return depth;
        }
        depth += 1;
    }
    depth
}
