//! The Wasm function of one region (see [`super::flow`]), emitted with structured control flow after Ramsey's "Beyond
//! Relooper": a region is a loop around an acyclic graph, so each block with two predecessors follows a `block` that
//! edges into it leave, and the rest of the code nests in its dominator. An explicit stack of actions does the walk, so
//! deep code needs no deep native stack.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use crate::passes::l5::{Block, BlockData, Captured, End, Function, Inst, Keys, Rep, UnboxedOp, Val};
use crate::passes::{CompileError, Prim, SlotOp, ir};
use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::objects::ModuleFields;
use ragwort_common_core::Fault;
use crate::front::{MachineOp, Request};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::table::Shape;
use ragwort_wasm_inline::{FixnumOp, FloatOp, Import, MAX_INLINE_ITEMS, MAX_INLINE_UPVALUES, TableHelpers, TableView};
use ragwort_wasm_layout::{
    KINDS,
    ContinuationKind, ERR_NO_FIELD, ERR_NOT_FOUND, ERROR_SENTINEL, HINT_CELL_BYTES, HINT_CELLS_MAX, HOST_TAIL_CALL, HOST_RAISE, HOST_VALUE, HOST_YIELD,
    ObjectLayout, PAIR, PAIR_HEAD, PAIR_TAIL, PARAMS_MAX, PROGRAM_CONSTANTS, PROGRAM_MODULE, VECTOR, WASM_CLOSURE, WASM_CLOSURE_ARITY, WASM_CLOSURE_FUNC, WASM_COROUTINE, WASM_COROUTINE_STATE,
    WINDOW_BASE, WINDOW_NATIVES, WINDOW_SP, WINDOW_VALUE, WINDOW_WINDERS,
    objects::{WasmContinuation, WasmWinder},
};
use wasm_encoder::{BlockType, InstructionSink, MemArg, MemArgTarget, ValType};

use super::floats::{FloatRun, Input, Integers, Lazy, Operand, Step};
use super::flow::{Flow, Resume, Stop, end_uses, inst_uses};
use super::known::Callee;
use super::locals::{Locals, NONE};
use super::views::{Use, Views};
use super::{Constants, Extra, HOST_CALL_IMPORT, Helper, Plan, READ_LAST_ERROR, entry_params, is_object};
use crate::wasm::{Control, Convention, NATIVE_RAISE, Record, Scratch};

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

/// What the emitters of a function's regions know of its values.
pub(super) struct Values<'gc> {
    /// The constant that each value holds, for a value that an `Inst::Const` of the function defines.
    constant_of: HashMap<u32, Value<'gc>>,
    /// The variable of the module that each value was read from, for a value that a load defines.
    loaded_from: HashMap<u32, u32>,
    /// How often the function reads each value.
    reads: Vec<u32>,
    /// The flonums that can stay unpacked.
    lazy: Lazy,
    /// The tables that several accesses share a check of.
    views: Views,
}

impl<'gc> Values<'gc> {
    pub(super) fn with_lazy(mc: &Mutation<'gc>, function: &Function<'_, 'gc>, flow: &Flow) -> Result<Values<'gc>, CompileError> {
        let mut values = Values::of(function);
        values.lazy = Lazy::of(mc, function, flow, &values)?;
        values.views = Views::of(mc, function, flow, &values)?;
        Ok(values)
    }

    /// Returns the value that `end` branches on, if nothing else reads it and its targets differ. `stop` is how the node ends that has `end`.
    pub(super) fn lone_test(&self, flow: &Flow, stop: Stop, end: &End<'_, '_>) -> Option<Val> {
        let (Stop::End, End::Branch { test, then, other }) = (stop, end) else { return None };
        if flow.entry_node[then.0 as usize] == flow.entry_node[other.0 as usize] || self.reads(*test) != 1 {
            return None;
        }
        Some(*test)
    }

    fn of(function: &Function<'_, 'gc>) -> Values<'gc> {
        let mut constant_of = HashMap::new();
        let mut loaded_from = HashMap::new();
        let mut reads = vec![0; function.values as usize];
        let mut seen = Vec::new();
        for data in function.blocks.iter() {
            for inst in data.insts.iter() {
                if let Inst::Const(dst, value) = inst {
                    constant_of.insert(dst.0, *value);
                }
                if let Inst::Prim { dst, prim: Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), .. } = inst {
                    loaded_from.insert(dst.0, *slot);
                }
                seen.clear();
                inst_uses(inst, function.this, &mut seen);
                for value in &seen {
                    reads[value.0 as usize] += 1;
                }
            }
            seen.clear();
            end_uses(&data.end, &mut seen);
            for value in &seen {
                reads[value.0 as usize] += 1;
            }
        }
        Values { constant_of, loaded_from, reads, lazy: Lazy::none(), views: Views::none() }
    }

    pub(super) fn constant(&self, value: Val) -> Option<Value<'gc>> {
        self.constant_of.get(&value.0).copied()
    }

    /// Returns how often the function reads `value`.
    pub(super) fn reads(&self, value: Val) -> u32 {
        self.reads[value.0 as usize]
    }
}

/// The emitter of one region's function.
pub(super) struct Emitter<'e, 'a, 'gc> {
    mc: &'e Mutation<'gc>,
    convention: Convention,
    plan: &'e Plan,
    /// In a cell, as a raise makes the site entry it gives only when the emitter writes the raise.
    constants: RefCell<&'e mut Constants<'gc>>,
    function: &'e Function<'a, 'gc>,
    flow: &'e Flow,
    /// The L5 function's index in the program.
    index: usize,
    head: u32,
    /// The local of each value, or [`NONE`] for a value that the region does not hold. See [`Locals`].
    local_of: Vec<u32>,
    /// The region function's parameters.
    params: u32,
    /// The parameters of the region that are unboxed in it. Each has the local that takes the tagged value.
    unboxed_params: Vec<(u32, Val)>,
    /// The first of the locals for the flonums that a jump to another region passes.
    edge_box_base: u32,
    /// The locals past the values: the program vector, the module vector, and spares.
    program: u32,
    module: u32,
    wide: u32,
    index_local: u32,
    /// The address of the program vector's header, which the region reads once it has the vector.
    program_at: u32,
    status: u32,
    /// The first of the locals of the [`Views`]: two `i64`s for each, then two `i32`s for each.
    first_view: u32,
    /// The view of the instruction being emitted, until its code uses it.
    view: Option<Use>,
    /// The first of the `f64` locals of [`Lazy`] values, which come last with those of [`FloatRun`]s after them, and the most that a run needs.
    first_lazy: u32,
    floats: u32,
    /// The values whose words the code being emitted can read as they are, since code before it settled them.
    settled: Vec<Val>,
    labels: Vec<Label>,
    actions: Vec<Action>,
    /// One more than the highest module slot that the region uses.
    slots: u32,
    locals: Vec<(u32, ValType)>,
    values: &'e Values<'gc>,
    /// The local of the trailing argument list parameter when `head == 0` and extra parameters must be unpacked from it.
    tail_list: Option<u32>,
    /// The number of the region's first inline table-read cell, and how many cells it has used.
    first_cell: u32,
    cells: u32,
    /// Enclosing guard of the node currently being emitted, or `None` outside guards (and after pushing a guarded call record).
    current_guard: Option<u32>,
    /// The locals that a runtime call of the instruction being emitted keeps below `sp`, as a collection inside the call
    /// would not see them in Wasm locals: the values live after it, or for a stop the values that it reads as well. See
    /// [`ragwort_wasm_inline::FastPaths::keep`].
    keep: Vec<u32>,
    /// Where the compile recorded the source positions of the program.
    origins: &'e ir::Origins<'gc>,
    /// The site number of the instruction being emitted. A raise that the emitter writes for it makes its site entry.
    site: Option<u32>,
    /// The first error of making a site entry where no `Result` can carry it out. [`Emitter::region`] returns it.
    failed: Cell<Option<CompileError>>,
    /// Whether the code emitted so far reads the program vector, and whether it reads the module.
    reads_program: Cell<bool>,
    reads_module: Cell<bool>,
}

/// The functions of a module that an access through a hint cell calls.
#[derive(Clone, Copy)]
struct CellHelpers {
    /// Does the access without the runtime, or returns `Value::BROKEN`.
    inline: u32,
    /// [`ragwort_wasm_inline::Helper::Hinted`], for the values that the site keeps.
    call: u32,
}

impl<'e, 'a, 'gc> Emitter<'e, 'a, 'gc> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        mc: &'e Mutation<'gc>,
        convention: Convention,
        plan: &'e Plan,
        constants: &'e mut Constants<'gc>,
        origins: &'e ir::Origins<'gc>,
        function: &'e Function<'a, 'gc>,
        values: &'e Values<'gc>,
        flow: &'e Flow,
        index: usize,
        head: u32,
        first_cell: u32,
        native: bool,
    ) -> Result<Emitter<'e, 'a, 'gc>, CompileError> {
        let mut assigned = Locals::of_region(mc, function, flow, head)?;
        let edge_box_base = assigned.count;
        let program = edge_box_base + Self::edge_floats(function, flow, head);
        let scratch_first = program + 6;
        let f64_base = scratch_first + Scratch::COUNT;
        let i32_base = f64_base + assigned.f64_count;
        let first_view = i32_base + assigned.i32_count;
        let views = values.views.count;
        let first_lazy = first_view + 4 * views;
        assigned.finalize(function, f64_base, i32_base);
        let mut locals = vec![(program - assigned.params + 3, ValType::I64), (3, ValType::I32), Scratch::LOCALS[0], Scratch::LOCALS[1]];
        if assigned.f64_count > 0 {
            locals.push((assigned.f64_count, ValType::F64));
        }
        if assigned.i32_count > 0 {
            locals.push((assigned.i32_count, ValType::I32));
        }
        if views > 0 {
            locals.extend([(2 * views, ValType::I64), (2 * views, ValType::I32)]);
        }
        Ok(Emitter {
            mc,
            convention: Convention { native, ..convention.with_scratch(scratch_first) },
            plan,
            constants: RefCell::new(constants),
            function,
            flow,
            index,
            head,
            local_of: assigned.of,
            params: assigned.params,
            unboxed_params: assigned.unboxed_params,
            edge_box_base,
            program,
            module: program + 1,
            wide: program + 2,
            index_local: program + 3,
            status: program + 4,
            program_at: program + 5,
            first_view,
            view: None,
            first_lazy,
            floats: 0,
            settled: Vec::new(),
            labels: Vec::new(),
            actions: Vec::new(),
            slots: 0,
            locals,
            values,
            tail_list: assigned.tail_list,
            first_cell,
            cells: 0,
            current_guard: None,
            keep: Vec::new(),
            origins,
            site: None,
            failed: Cell::new(None),
            reads_program: Cell::new(false),
            reads_module: Cell::new(false),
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

    /// Returns the `f64` local of `value`, if it is one of the [`Lazy`] values of this region.
    fn lazy(&self, value: Val) -> Option<u32> {
        self.values.lazy.get(value, self.head).map(|float| self.first_lazy + float)
    }

    /// Packs those of `values` that are flonums whose word is missing. Code that reads the word of a value other than for a [`FloatRun`], or that gives it to
    /// another function, must come after this.
    fn settle(&self, code: &mut InstructionSink<'_>, values: &[Val]) {
        for (at, value) in values.iter().enumerate() {
            if let Some(float) = self.lazy(*value)
                && !values[..at].contains(value)
                && !self.settled.contains(value)
            {
                self.convention.paths.settle_flonum(code, self.local(*value), float);
            }
        }
    }

    /// Returns the locals of `values`, once each, but those of `defined` and of constants. A constant needs no keeping:
    /// it is no object, or the program vector holds it.
    fn kept(&self, values: &[Val], defined: &[Val]) -> Result<Vec<u32>, CompileError> {
        let mut kept = Vec::with_capacity(values.len());
        for value in values {
            if defined.contains(value) || self.values.constant_of.contains_key(&value.0) || self.function.rep(*value) != Rep::Tagged {
                continue;
            }
            let local = self.local(*value);
            if local == NONE {
                return Err(CompileError::InvalidIrFound("a live value that the region does not hold"));
            }
            kept.push(local);
        }
        kept.sort_unstable();
        kept.dedup();
        Ok(kept)
    }

    /// Emits the region's function.
    pub(super) fn region(&mut self) -> Result<wasm_encoder::Function, CompileError> {
        // The body is written first: it tells what the region has to load before it.
        let mut body = wasm_encoder::Function::new([]);
        let mut code = body.instructions();
        // Before the loop, so that its rounds do not unbox them again.
        for &(wasm_param, val) in &self.unboxed_params {
            let dst = self.local(val);
            match self.function.rep(val) {
                Rep::Tagged => unreachable!(),
                Rep::I64 => {
                    code.local_get(wasm_param).i64_const(1).i64_shr_s().local_set(dst);
                }
                Rep::F64 => self.unbox_flonum(&mut code, wasm_param, dst),
                Rep::Bool => {
                    self.convention.paths.is_false(&mut code, wasm_param);
                    code.i32_eqz().local_set(dst);
                }
            }
        }
        let loops = self.flow.loops[self.head as usize];
        if loops {
            code.loop_(BlockType::Empty);
            self.labels.push(Label::Loop(self.head));
        }
        let work = self.flow.work[self.head as usize];
        if work > 0 {
            let live: Vec<u32> = (0..self.params).collect();
            let resume = self.plan.resumes[self.index][&self.head];
            let mut shared = None;
            if !self.convention.native {
                shared = self.helper(Helper::Pause(live.len()));
            }
            let head_values = self.flow.node_params(self.function, self.head).iter().chain(&self.flow.live_in[self.head as usize]);
            let mut lazy = Vec::new();
            // Without a loop, the values come from other regions, which pass words.
            for value in head_values.filter(|_| loops) {
                if let Some(float) = self.lazy(*value) {
                    lazy.push((self.local(*value), float));
                }
            }
            if self.convention.begin_charge(&mut code, work, &lazy) {
                self.box_params(&mut code);
                self.convention.end_charge(&mut code, work, resume, &live, shared);
            }
        }
        if let Some(list_local) = self.tail_list {
            let positional = entry_params(self.function) - 2;
            let null = Value::NULL.to_bits() as i64;
            let unsupplied = Value::UNSUPPLIED.to_bits() as i64;
            code.local_get(list_local).local_set(self.wide);
            for &param in &self.function.params[positional..] {
                code.local_get(self.wide).i64_const(null).i64_eq();
                code.if_(BlockType::Empty);
                code.i64_const(unsupplied).local_set(self.local(param));
                code.else_();
                self.convention.paths.car(&mut code, self.wide);
                code.local_set(self.local(param));
                self.convention.paths.cdr(&mut code, self.wide);
                code.local_set(self.wide);
                code.end();
            }
            if let Some(rest) = self.function.rest {
                code.local_get(self.wide).local_set(self.local(rest));
            }
        }
        self.actions.push(Action::Tree(self.head));
        while let Some(action) = self.actions.pop() {
            self.step(&mut code, action)?;
        }
        if loops {
            code.end();
            self.labels.pop();
        }
        code.unreachable().end();
        if let Some(error) = self.failed.get() {
            return Err(error);
        }
        let floats = self.values.lazy.count + self.floats;
        if floats > 0 {
            self.locals.push((floats, ValType::F64));
        }
        let mut wasm = wasm_encoder::Function::new(self.locals.clone());
        self.load_program(&mut wasm.instructions());
        // The first byte of the body is its count of locals, 0.
        wasm.raw(body.into_raw_body().into_iter().skip(1));
        Ok(wasm)
    }

    /// Loads what the region's body reads of the program: the address of the program vector's header, and the module.
    fn load_program(&self, code: &mut InstructionSink<'_>) {
        if !self.reads_program.get() && !self.reads_module.get() {
            return;
        }
        self.push_program(code);
        code.local_set(self.program);
        self.convention.paths.object_address(code, self.program);
        code.local_set(self.program_at);
        if self.reads_module.get() {
            self.program_item(code, PROGRAM_MODULE);
            code.local_set(self.module);
        }
    }

    /// Pushes the program vector from its root slot.
    fn push_program(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.plan.roots).i32_load(self.memarg32(0));
        code.global_get(self.plan.program).i32_add().i64_load(self.memarg64(0));
    }

    /// Returns the local that holds the module.
    fn module(&self) -> u32 {
        self.reads_module.set(true);
        self.module
    }

    /// Pushes item `item` of the program vector. The loader makes the vector with every item that the code reads, and the
    /// form's `init` checks its type and length once, so the read is a plain load
    /// (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18).
    fn program_item(&self, code: &mut InstructionSink<'_>, item: u32) {
        self.reads_program.set(true);
        let offset = u64::from(VECTOR.items_offset()) + 8 * u64::from(item);
        code.local_get(self.program_at).i64_load(self.memarg64(offset));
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

    /// Emits the edge from node `from` to node `to`: sets the target's parameters from the jump's arguments, then
    /// branches, calls the target's region function, or goes on with the target's code here.
    fn edge(&mut self, code: &mut InstructionSink<'_>, from: u32, to: u32) {
        let function = self.function;
        let from_block = self.flow.nodes[from as usize].block;
        let mut arguments: &[Val] = &[];
        if let (Stop::End, End::Jump(_, args)) = (self.flow.nodes[from as usize].stop, &function.blocks[from_block as usize].end) {
            arguments = args.as_slice();
        }
        let target = to as usize;
        if self.flow.is_head[target] && to != self.head {
            self.settle(code, arguments);
            self.settle(code, &self.flow.live_in[target]);
            // Making a flonum can start a collection, so they are made before anything is on the Wasm stack.
            let kept = self.keep.len();
            for value in arguments.iter().chain(&self.flow.live_in[target]) {
                if function.rep(*value) == Rep::F64 {
                    let into = self.edge_box_base + (self.keep.len() - kept) as u32;
                    self.box_flonum(code, self.local(*value), into);
                    self.keep.push(into);
                }
            }
            self.keep.truncate(kept);
            let mut flonum = self.edge_box_base;
            for value in arguments.iter().chain(&self.flow.live_in[target]) {
                if function.rep(*value) == Rep::F64 {
                    code.local_get(flonum);
                    flonum += 1;
                } else {
                    self.push_tagged(code, *value);
                }
            }
            code.return_call(self.plan.regions[self.index][&to]);
            return;
        }
        // Every argument is read before any parameter is set, as the jump passes them all at once.
        let params = self.flow.node_params(function, to);
        let mut floats = Vec::new();
        for (param, argument) in params.iter().zip(arguments) {
            match (self.lazy(*param), self.lazy(*argument)) {
                (Some(param), Some(argument)) => floats.push((param, argument)),
                (None, Some(_)) => self.settle(code, &[*argument]),
                _ => {}
            }
        }
        for argument in arguments {
            code.local_get(self.local(*argument));
        }
        for (_, argument) in &floats {
            code.local_get(*argument);
        }
        for (param, _) in floats.iter().rev() {
            code.local_set(*param);
        }
        for param in params.iter().rev() {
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

    /// Pushes the self-catch record for the current node's innermost guard before a direct raise or fault inside a guard
    /// body, so `gcc_raise` / `gcc_raise_fault` lands in the guard without leaving orphaned records on the stack.
    fn push_guard_records(&self, code: &mut InstructionSink<'_>) {
        let Some(guard) = self.current_guard else { return };
        if let Some(slot) = self.plan.guard_self[self.index][guard as usize] {
            let handler_node = self.flow.entry_node[self.function.guards[guard as usize].handler.0 as usize];
            let live = self.flow.live_into(handler_node);
            self.settle(code, &live);
            let live = self.locals_of(&live);
            self.convention.push_record(code, Record::call(slot), &live);
        }
    }

    /// Raises `fault`, pushing self-catch records first if inside a guard body.
    fn raise_fault(&self, code: &mut InstructionSink<'_>, fault: Fault) {
        if self.raise_by_helper(code, i64::from(-(fault.kind() as i32 + 2))) {
            return;
        }
        self.note_site(code);
        self.push_guard_records(code);
        self.convention.raise_fault(code, fault);
    }

    /// Tail-calls a raise helper of the module with this site and `status`. In a guard's body it is the one that writes the guard's record.
    /// Returns whether it did: a native function has no helper, and neither has a guard whose handler reads too many values.
    fn raise_by_helper(&self, code: &mut InstructionSink<'_>, status: i64) -> bool {
        if self.convention.native {
            return false;
        }
        let mut caught = None;
        if let Some(guard) = self.current_guard
            && let Some(slot) = self.plan.guard_self[self.index][guard as usize]
        {
            let live = self.flow.live_into(self.flow.entry_node[self.function.guards[guard as usize].handler.0 as usize]);
            let Some(helper) = self.helper(Helper::Raise(live.len())) else { return false };
            self.settle(code, &live);
            for value in live {
                code.local_get(self.local(value));
            }
            caught = Some((helper, slot));
        }
        let item = match self.site_position() {
            Some(position) => i64::from(PROGRAM_CONSTANTS + position),
            None => -1,
        };
        self.push_program(code);
        code.i64_const(item).i64_const(status);
        match caught {
            Some((helper, slot)) => code.i64_const(i64::from(slot)).return_call(helper),
            None => code.return_call(self.plan.raise),
        };
        true
    }

    /// Makes `site`, a site number of the compile, the place that the raises of the instructions after it give the runtime.
    fn set_site(&mut self, site: u32) {
        self.site = Some(site);
    }

    /// Returns the position in the constants of the site entry of the instruction being emitted, making the entry the first
    /// time a raise asks for it. An error is kept for [`Emitter::region`] to return.
    fn site_position(&self) -> Option<u32> {
        let site = self.site?;
        let mut constants = self.constants.borrow_mut();
        let made = constants.site_entry(self.mc, self.origins, self.index, self.function, site);
        match made.and_then(|entry| constants.index(self.mc, entry)) {
            Ok(position) => Some(position),
            Err(error) => {
                if self.failed.get().is_none() {
                    self.failed.set(Some(error));
                }
                None
            }
        }
    }

    /// Gives the runtime the site entry of the instruction being emitted, for the trace of the raise that follows. The runtime
    /// reads it from the program vector. It reads no last-error word and writes none.
    fn note_site(&self, code: &mut InstructionSink<'_>) {
        let Some(position) = self.site_position() else { return };
        self.push_program(code);
        code.i32_const((PROGRAM_CONSTANTS + position) as i32).call(Extra::RaiseSite.index()).drop();
    }

    /// Raises if `local` holds `ERROR_SENTINEL`, saving `last_error` before pushing any guard records (since
    /// `gc_stack_grow` clears `last_error`).
    fn raise_on_error(&self, code: &mut InstructionSink<'_>, local: u32) {
        code.local_get(local).i64_const(ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        if self.raise_by_helper(code, READ_LAST_ERROR) {
            code.end();
            return;
        }
        // The status is read first: every export call, `gcc_raise_site` too, clears the last-error word.
        self.convention.paths.last_error(code);
        code.local_set(self.status);
        self.note_site(code);
        self.push_guard_records(code);
        code.local_get(self.status);
        self.convention.control_call(code, Control::RaiseFault);
        code.end();
    }

    /// Raises if `i32` status local `status` is negative, preserving `last_error` across guard-record pushes.
    fn raise_on_negative(&self, code: &mut InstructionSink<'_>, status: u32) {
        code.local_get(status).i32_const(0).i32_lt_s().if_(BlockType::Empty);
        if self.raise_by_helper(code, READ_LAST_ERROR) {
            code.end();
            return;
        }
        self.convention.paths.last_error(code);
        code.local_set(self.status);
        self.note_site(code);
        self.push_guard_records(code);
        code.local_get(self.status);
        self.convention.control_call(code, Control::RaiseFault);
        code.end();
    }

    /// Takes the `i32` on the operand stack, and goes on with node `then` unless it is 0, else with node `other`.
    fn branch(&mut self, code: &mut InstructionSink<'_>, node: u32, then: u32, other: u32) {
        code.if_(BlockType::Empty);
        self.labels.push(Label::Plain);
        self.actions.push(Action::End);
        self.actions.push(Action::Edge { from: node, to: other });
        self.actions.push(Action::Else);
        self.actions.push(Action::Edge { from: node, to: then });
    }

    /// Emits `inst` and the branch `end` of node `node` together, if `inst` is a test that nothing but the branch reads. Then no boolean is made. Returns whether it did.
    fn branch_on(&mut self, code: &mut InstructionSink<'_>, node: u32, inst: &Inst<'_, '_>, end: &End<'_, '_>) -> bool {
        let (Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false }, End::Branch { test, then, other }) = (inst, end) else { return false };
        let then = self.flow.entry_node[then.0 as usize];
        let other = self.flow.entry_node[other.0 as usize];
        if dst != test || self.values.reads[dst.0 as usize] != 1 || then == other {
            return false;
        }
        let locals = self.locals_of(args);
        if Self::is_plain_test(*intrinsic, locals.len()) {
            self.plain_test(code, *intrinsic, &locals);
            self.branch(code, node, then, other);
            return true;
        }
        let (Some(compare), &[first, second]) = (Compare::of(*intrinsic), locals.as_slice()) else { return false };
        // The code of `other` is in the outer block, and that of `then` comes after it.
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.compare_and_leave(code, *intrinsic, compare, first, second, self.local(*dst));
        self.end_compare(code, node, then, other);
        true
    }

    /// Ends the inner one of the two blocks around a comparison of node `node`, and goes on with the code of its two targets.
    fn end_compare(&mut self, code: &mut InstructionSink<'_>, node: u32, then: u32, other: u32) {
        code.end();
        self.labels.push(Label::Plain);
        self.actions.push(Action::Edge { from: node, to: then });
        self.actions.push(Action::End);
        self.actions.push(Action::Edge { from: node, to: other });
    }

    /// Emits the instructions of `data` from `start` to the end of `run`: first the code for flonums, then that of each instruction, which runs if a number is no flonum.
    /// If the run has a test, this ends node `node`. `after` holds the values live after each instruction from `start` on.
    fn float_run(&mut self, code: &mut InstructionSink<'_>, node: u32, data: &BlockData<'a, 'gc>, start: usize, run: &FloatRun, after: &[Vec<Val>]) -> Result<(), CompileError> {
        self.floats = self.floats.max(run.floats);
        // The code for flonums leaves the inner block to give up, and the one around it when it is done. With a test there is one more block, as for `compare_and_leave`.
        code.block(BlockType::Empty).block(BlockType::Empty);
        if run.test.is_some() {
            code.block(BlockType::Empty);
        }
        self.compute(code, run);
        for &at in &run.others {
            self.inst(code, &data.insts[at])?;
        }
        if let Some((op, operands)) = run.test {
            self.operands(code, &operands);
            op.emit(code);
            code.br_if(2);
        }
        code.br(1).end();
        let mut read = Vec::with_capacity(run.inputs.len());
        for input in &run.inputs {
            read.push(input.value);
        }
        self.settle(code, &read);
        // The code of each instruction makes the words of its own results.
        for output in &run.outputs {
            read.push(output.value);
        }
        self.settled = read;
        let made = self.give_up(code, node, data, start, run, after);
        self.settled.clear();
        made
    }

    /// Emits the code of each instruction of `run`, for [`Emitter::float_run`], and ends the blocks around it.
    fn give_up(&mut self, code: &mut InstructionSink<'_>, node: u32, data: &BlockData<'a, 'gc>, start: usize, run: &FloatRun, after: &[Vec<Val>]) -> Result<(), CompileError> {
        if run.test.is_none() {
            for at in start..run.end {
                self.plain(code, data, at, &after[at - start])?;
            }
            code.end();
            return Ok(());
        }
        let last = run.end - 1;
        for at in start..last {
            self.plain(code, data, at, &after[at - start])?;
        }
        let (Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, .. }, End::Branch { then, other, .. }) = (&data.insts[last], &data.end) else {
            return Err(CompileError::InvalidIrFound("a float test that is no comparison"));
        };
        let (Some(compare), &[first, second]) = (Compare::of(*intrinsic), args.as_slice()) else {
            return Err(CompileError::InvalidIrFound("a float test that is no comparison"));
        };
        self.start_inst(code, data, last, &after[last - start])?;
        self.compare_and_leave(code, *intrinsic, compare, self.local(first), self.local(second), self.local(*dst));
        self.end_compare(code, node, self.flow.entry_node[then.0 as usize], self.flow.entry_node[other.0 as usize]);
        Ok(())
    }

    /// Computes `run` in `f64` locals, and puts what the code after it reads into the values' locals. It is emitted directly inside a block, which it leaves before it
    /// changes any value's local if a number is no flonum.
    fn compute(&mut self, code: &mut InstructionSink<'_>, run: &FloatRun) {
        let paths = self.convention.paths;
        let first = self.first_float();
        let mut plain = Vec::with_capacity(run.inputs.len());
        for input in &run.inputs {
            let Some(unpacked) = self.lazy(input.value) else {
                plain.push(input);
                continue;
            };
            code.local_get(self.local(input.value)).i64_const(ragwort_wasm_layout::BROKEN as i64).i64_eq().if_(BlockType::Result(ValType::F64));
            code.local_get(unpacked).else_();
            self.unpack(code, input, 1);
            code.end().local_set(first + input.local);
        }
        self.unpack_all(code, run, &plain);
        for (left, right) in &run.pairs {
            if self.lazy(*left).is_some() || self.lazy(*right).is_some() {
                paths.are_fixnums(code, self.local(*left), self.local(*right));
                code.br_if(0);
            }
        }
        for step in &run.steps {
            match *step {
                Step::Load { slot, to } => {
                    self.slots = self.slots.max(slot + 1);
                    code.i32_const(slot as i32).local_set(self.index_local);
                    paths.module_item(code, self.module(), self.index_local);
                    code.local_set(self.wide);
                    paths.are_flonums(code, &[self.wide]);
                    code.i32_eqz().br_if(0);
                    paths.unpack_flonum(code, self.wide, 0);
                    code.local_set(first + to);
                }
                Step::Compute { op: op @ (FloatOp::Max | FloatOp::Min), operands: [left, right], to } => {
                    let mut compare = FloatOp::Gt;
                    if op == FloatOp::Min {
                        compare = FloatOp::Lt;
                    }
                    // The first of two equal numbers counts, as in the runtime, and a NaN counts in either position.
                    self.operands(code, &[right, left, right, left]);
                    compare.emit(code);
                    self.operands(code, &[right, right]);
                    code.f64_ne().i32_or().select().local_set(first + to);
                }
                Step::Compute { op, operands, to } => {
                    self.operands(code, &operands[..op.operands()]);
                    op.emit(code);
                    code.local_set(first + to);
                    if op == FloatOp::Sqrt {
                        // The root of a negative number is complex.
                        code.local_get(first + to).local_get(first + to).f64_ne().br_if(0);
                    }
                }
            }
        }
        // All results are on the stack before the first is stored, as a result can share its local with an input.
        for output in &run.outputs {
            let float = first + output.local;
            if output.exact {
                code.local_get(float).i64_reinterpret_f64().local_set(self.wide);
                paths.exact_integer(code, self.wide, 0);
            } else if self.lazy(output.value).is_some() {
                paths.is_rotated(code, float);
                code.if_(BlockType::Result(ValType::I64)).i64_const(ragwort_wasm_layout::BROKEN as i64).else_();
                code.local_get(float);
                paths.pack_flonum(code, 1);
                code.end();
            } else {
                code.local_get(float);
                paths.pack_flonum(code, 0);
            }
        }
        for output in run.outputs.iter().rev() {
            code.local_set(self.local(output.value));
        }
        for output in &run.outputs {
            if let Some(unpacked) = self.lazy(output.value) {
                code.local_get(first + output.local).local_set(unpacked);
            }
        }
    }

    /// Unpacks the words of `inputs`. It is emitted directly inside a block, which it leaves if the run cannot go on with them.
    fn unpack_all(&self, code: &mut InstructionSink<'_>, run: &FloatRun, inputs: &[&Input]) {
        if inputs.is_empty() {
            return;
        }
        let paths = self.convention.paths;
        let mut words = Vec::with_capacity(inputs.len());
        for input in inputs {
            words.push(self.local(input.value));
        }
        let mixed = inputs.iter().any(|input| input.integers != Integers::None);
        // Most often all of them are flonums, which is one test.
        let mut leave = 0;
        if mixed {
            code.block(BlockType::Empty).block(BlockType::Empty);
            leave = 2;
        }
        paths.are_flonums(code, &words);
        code.i32_eqz().br_if(0);
        for input in inputs {
            paths.unpack_flonum(code, self.local(input.value), leave);
            code.local_set(self.first_float() + input.local);
        }
        if !mixed {
            return;
        }
        code.br(1).end();
        for (left, right) in &run.pairs {
            if self.lazy(*left).is_none() && self.lazy(*right).is_none() {
                paths.are_fixnums(code, self.local(*left), self.local(*right));
                code.br_if(1);
            }
        }
        for input in inputs {
            self.unpack(code, input, 1);
            code.local_set(self.first_float() + input.local);
        }
        code.end();
    }

    /// Pushes the word of `input` as an `f64`, or branches to the label `leave` if the run cannot go on with it.
    fn unpack(&self, code: &mut InstructionSink<'_>, input: &Input, leave: u32) {
        let paths = self.convention.paths;
        let word = self.local(input.value);
        if input.integers == Integers::None {
            paths.are_flonums(code, &[word]);
            code.i32_eqz().br_if(leave);
            paths.unpack_flonum(code, word, leave);
        } else {
            paths.unpack_number(code, word, input.integers == Integers::Any, leave);
        }
    }

    /// Returns the first of the `f64` locals of runs.
    fn first_float(&self) -> u32 {
        self.first_lazy + self.values.lazy.count
    }

    fn operands(&self, code: &mut InstructionSink<'_>, operands: &[Operand]) {
        for operand in operands {
            match *operand {
                Operand::Local(float) => code.local_get(self.first_float() + float),
                Operand::Constant(number) => code.f64_const(number.into()),
            };
        }
    }

    /// Notes what the code of the instruction at `at` keeps and where its errors are, and settles what it reads. `after` holds the values live after it.
    fn start_inst(&mut self, code: &mut InstructionSink<'_>, data: &BlockData<'a, 'gc>, at: usize, after: &[Val]) -> Result<(), CompileError> {
        let inst = &data.insts[at];
        if self.values.lazy.count > 0 {
            let mut read = Vec::new();
            inst_uses(inst, self.function.this, &mut read);
            self.settle(code, &read);
        }
        self.keep = self.kept(after, inst.defs())?;
        if !matches!(inst, Inst::Const(..) | Inst::Upvalue(..)) {
            self.set_site(data.sites.get(at).copied().unwrap_or(0));
        }
        Ok(())
    }

    /// Emits the instruction at `at`.
    fn plain(&mut self, code: &mut InstructionSink<'_>, data: &BlockData<'a, 'gc>, at: usize, after: &[Val]) -> Result<(), CompileError> {
        self.start_inst(code, data, at, after)?;
        match &data.insts[at] {
            Inst::Call { .. } | Inst::Take { .. } => self.native_call(code, data, at),
            inst => self.inst(code, inst),
        }
    }

    /// Emits the instructions of `node` and its stop (call or block end).
    fn body(&mut self, code: &mut InstructionSink<'_>, node: u32) -> Result<(), CompileError> {
        let function = self.function;
        let info = self.flow.nodes[node as usize];
        let data = &function.blocks[info.block as usize];
        self.current_guard = data.guard;
        let (after, out) = self.flow.live_after(self.mc, function, node)?;
        let test = self.values.lone_test(self.flow, info.stop, &data.end);
        let mut at = info.start;
        while at < info.end {
            let live = &after[at - info.start..];
            if let Some(run) = FloatRun::of(self.mc, self.values, &self.values.lazy, data, at, info.end, test) {
                self.float_run(code, node, data, at, &run, live)?;
                if run.test.is_some() {
                    return Ok(());
                }
                at = run.end;
                continue;
            }
            if at + 1 == data.insts.len() && matches!(info.stop, Stop::End) {
                self.start_inst(code, data, at, &live[0])?;
                if self.branch_on(code, node, &data.insts[at], &data.end) {
                    return Ok(());
                }
            }
            self.plain(code, data, at, &live[0])?;
            at += 1;
        }
        // The edges of a jump settle what they pass on.
        let mut settles = Vec::new();
        match info.stop {
            Stop::Call { inst, next } => {
                inst_uses(&data.insts[inst], function.this, &mut settles);
                settles.extend_from_slice(&self.flow.live_in[next as usize]);
            }
            Stop::End if !matches!(data.end, End::Jump(..)) => end_uses(&data.end, &mut settles),
            Stop::End | Stop::Cut { .. } => {}
        }
        self.settle(code, &settles);
        // A call stop's record holds the values live after it, so its own code keeps only what it reads.
        let mut stop_values = Vec::new();
        match info.stop {
            Stop::Call { inst, .. } => inst_uses(&data.insts[inst], function.this, &mut stop_values),
            Stop::Cut { .. } => stop_values = out,
            Stop::End => {
                stop_values = out;
                end_uses(&data.end, &mut stop_values);
            }
        }
        self.keep = self.kept(&stop_values, &[])?;
        let stop_site = match info.stop {
            Stop::Call { inst, .. } => data.sites.get(inst).copied().unwrap_or(0),
            Stop::Cut { .. } | Stop::End => data.end_site,
        };
        if !matches!(data.end, End::Jump(..) | End::Branch { .. }) || matches!(info.stop, Stop::Call { .. }) {
            self.set_site(stop_site);
        }
        match info.stop {
            Stop::Call { inst, next } => self.call_stop(code, &data.insts[inst], next)?,
            Stop::Cut { next } => self.edge(code, node, next),
            Stop::End => match &data.end {
                End::Jump(to, _) => self.edge(code, node, self.flow.entry_node[to.0 as usize]),
                End::Guard { body, .. } => self.edge(code, node, self.flow.entry_node[body.0 as usize]),
                End::Branch { test, then, other } => {
                    let then_node = self.flow.entry_node[then.0 as usize];
                    let other_node = self.flow.entry_node[other.0 as usize];
                    if then_node == other_node {
                        self.edge(code, node, then_node);
                    } else {
                        if self.function.rep(*test) == Rep::Bool {
                            code.local_get(self.local(*test));
                        } else {
                            self.convention.paths.is_false(code, self.local(*test));
                            code.i32_eqz();
                        }
                        self.branch(code, node, then_node, other_node);
                    }
                }
                End::Switch { index, keys, targets, default } => self.switch(code, node, *index, keys, targets, *default)?,
                // The resume function returns the values itself, unless it had to make a list of them.
                End::ReturnAll(value) if matches!(info.resume, Resume::ReturnAll) => self.tail_values(code, &[*value], true),
                End::Return(value) | End::ReturnAll(value) => self.convention.return_value(code, self.local(*value)),
                End::TailCall { f, args } => {
                    self.convention.mark_tail(code);
                    self.tail_call(code, *f, args)?;
                }
                End::ReturnValues { args, spread } => self.tail_values(code, args, *spread),
                End::TailPrim { prim: Prim::Request(request), args, spread } => {
                    if matches!(request, Request::Apply | Request::WithMark | Request::CallCc | Request::CallEc) {
                        self.convention.mark_tail(code);
                    }
                    self.request_call(code, *request, args, *spread, true)?;
                }
                End::TailPrim { prim: Prim::Host { index, .. }, args, spread } => {
                    self.convention.mark_tail(code);
                    self.host_call(code, *index, args, *spread, true);
                }
                _ => return Err(CompileError::InvalidIrFound("unexpected block terminator")),
            },
        }
        Ok(())
    }

    /// Emits a non-tail call or control request instruction that resumes at continuation node `next`.
    fn call_stop(&mut self, code: &mut InstructionSink<'_>, inst: &Inst<'a, 'gc>, next: u32) -> Result<(), CompileError> {
        let mut live = Vec::with_capacity(self.flow.live_in[next as usize].len());
        for value in &self.flow.live_in[next as usize] {
            live.push(self.local(*value));
        }
        let resume = self.plan.resumes[self.index][&next];
        let marked = matches!(inst, Inst::Prim { prim: Prim::Request(Request::WithMark), .. });
        let record = Record { marked, ..Record::call(resume) };
        let checked = self.call_without_record(code, inst, next, &live)?;
        self.convention.push_record(code, record, &live);
        if let (true, Inst::Call { f, args, .. } | Inst::Take { f, args, .. }) = (checked, inst) {
            self.call_checked(code, *f, args)?;
            return Ok(());
        }
        // `record` is now on the stack and registered with `gcc_add_guard` if guarded, so subsequent faults/raises land on it.
        let saved_guard = self.current_guard.take();
        let result = match inst {
            Inst::Call { f, args, .. } | Inst::Take { f, args, .. } => {
                self.tail_call(code, *f, args)?;
                Ok(())
            }
            Inst::Prim { prim: Prim::Request(request), args, spread, .. } => self.request_call(code, *request, args, *spread, false),
            Inst::Prim { prim: Prim::Host { index, .. }, args, spread, .. } => {
                self.host_call(code, *index, args, *spread, false);
                Ok(())
            }
            _ => Err(CompileError::InvalidIrFound("unexpected call stop instruction")),
        };
        self.current_guard = saved_guard;
        result
    }

    /// Emits the part of a call of an unknown procedure that needs no record: if `inst` calls a closure or a `case-lambda` clause of exactly this arity whose
    /// function has a native variant, the code runs that variant and goes on at `next`. For any other procedure it only leaves the table slot of a function of
    /// this arity in `scratch.record`, or 0, for [`Emitter::call_checked`]. Returns whether it emitted this.
    ///
    /// If the callee raises, or returns several values where one is wanted, `status` holds what to raise and `wide` the raised value. The record is written after
    /// all then, so a guard and a traceback see this call.
    fn call_without_record(&mut self, code: &mut InstructionSink<'_>, inst: &Inst<'a, 'gc>, next: u32, live: &[u32]) -> Result<bool, CompileError> {
        let (Inst::Call { f, args, .. } | Inst::Take { f, args, .. }) = inst else { return Ok(false) };
        let several = match self.flow.nodes[next as usize].resume {
            Resume::Single { pass_all: true } => None,
            Resume::Single { pass_all: false } => Some(Fault::ValueCount),
            Resume::Take { count: 1 } => Some(Fault::Arity),
            _ => return Ok(false),
        };
        if args.len() > PARAMS_MAX as usize || self.plan.known.direct(self.index, *f, args.len()).is_some() {
            return Ok(false);
        }
        if self.values.loaded_from.get(&f.0).is_some_and(|slot| self.plan.framed.contains(slot)) {
            return Ok(false);
        }
        let kept = self.kept(&self.flow.live_in[next as usize], &[])?;
        let before = std::mem::replace(&mut self.keep, kept);
        let (procedure, result) = (self.local(*f), self.wide);
        let (entry, status) = (self.convention.scratch.record, self.status);
        code.i32_const(0).local_tee(entry).local_set(status);
        code.block(BlockType::Empty);
        self.convention.paths.is_object(code, procedure, WASM_CLOSURE);
        code.if_(BlockType::Empty);
        self.convention.paths.object_field(code, procedure, WASM_CLOSURE, WASM_CLOSURE_ARITY);
        code.i64_const(args.len() as i64).i64_ne().br_if(1);
        let func = u64::from(WASM_CLOSURE.field_offset(WASM_CLOSURE_FUNC));
        self.convention.paths.object_address(code, procedure);
        code.i32_load(self.memarg32(func)).local_set(entry).else_();
        let clause = self.helper(Helper::Path(ragwort_wasm_inline::Helper::CaseTarget(args.len() as u32))).expect("a helper of one value");
        code.local_get(procedure).call(clause).i32_wrap_i64().local_tee(entry).i32_eqz().br_if(1).end();
        code.local_get(entry);
        self.native_slot(code);
        code.local_tee(status);
        code.i32_eqz().br_if(0);
        // The callee may collect, and the values that this function still needs are only in its locals.
        self.convention.paths.keep(code, &self.keep);
        self.push_arguments(code, *f, args, args.len());
        code.local_get(status).call_indirect(self.convention.table, self.convention.types.calls[args.len()]);
        self.release_returned(code, result, false);

        code.local_get(result).i64_const(ERROR_SENTINEL as i64).i64_ne().if_(BlockType::Empty);
        if several.is_some() {
            self.convention.is_values(code, result);
            code.i32_eqz().if_(BlockType::Empty);
        }
        code.local_get(result);
        for &value in live {
            code.local_get(value);
        }
        code.return_call(self.plan.regions[self.index][&next]);
        if let Some(fault) = several {
            code.end().i32_const(-(fault.kind() as i32 + 2)).local_set(status);
        }
        // Both are read before the record is written, which may grow the segment and clear the last-error word.
        code.else_();
        self.convention.paths.last_error(code);
        code.local_set(status);
        code.global_get(self.convention.paths.window).i64_load(self.memarg64(u64::from(WINDOW_VALUE))).local_set(result);
        code.end().end();
        self.keep = before;
        Ok(true)
    }

    /// Raises what a native variant raised, or calls `f` with `args` as a tail call after [`Emitter::call_without_record`] has looked at it: the entry in
    /// `scratch.record`, or if that is 0, whatever the module's call helper finds.
    fn call_checked(&self, code: &mut InstructionSink<'_>, f: Val, args: &[Val]) -> Result<(), CompileError> {
        let entry = self.convention.scratch.record;
        code.local_get(self.status).if_(BlockType::Empty);
        self.raise_from_native(code, self.status);
        code.end();
        code.local_get(entry).if_(BlockType::Empty);
        self.push_arguments(code, f, args, args.len());
        code.local_get(entry).return_call_indirect(self.convention.table, self.convention.types.calls[args.len()]);
        code.end();
        match self.helper(Helper::Call(args.len())) {
            Some(shared) => {
                self.push_arguments(code, f, args, args.len());
                code.return_call(shared);
                Ok(())
            }
            None => self.tail_call(code, f, args),
        }
    }

    /// Raises into the top record what a native variant raised: the value in `wide` for the status [`NATIVE_RAISE`], else the fault of the status.
    fn raise_from_native(&self, code: &mut InstructionSink<'_>, status: u32) {
        code.local_get(self.wide).local_get(status).i64_extend_i32_s();
        match self.helper(Helper::RaiseFromNative) {
            Some(helper) => code.return_call(helper),
            None => code.unreachable(),
        };
    }

    /// Emits a tail call to procedure `f` with `args`: straight to the entry of a known callee, else through
    /// [`Convention::call_procedure`].
    fn tail_call(&self, code: &mut InstructionSink<'_>, f: Val, args: &[Val]) -> Result<(), CompileError> {
        if self.convention.native {
            return self.native_tail_call(code, f, args);
        }
        if let Some((callee, positional)) = self.plan.known.direct(self.index, f, args.len()) {
            self.push_arguments(code, f, args, positional);
            code.return_call(match callee {
                Callee::Own(function) => self.plan.regions[function as usize][&0],
                Callee::Earlier(callee) => self.plan.own_base + callee.entry,
                Callee::Elsewhere(_) => return Err(CompileError::InvalidIrFound("a direct call of a function in another Wasm module")),
            });
            return Ok(());
        }
        let mut locals = Vec::with_capacity(args.len());
        for arg in args {
            locals.push(self.local(*arg));
        }
        self.convention.call_procedure(code, self.local(f), &locals, self.helper(Helper::Call(locals.len())));
        Ok(())
    }

    /// Emits a tail call of a native function in a native function: a plain Wasm `call`, whose results are this function's. The calls below a native call are
    /// limited, so the Wasm stack is too. If the callee raises, the trace gets the gap of the tail call.
    fn native_tail_call(&self, code: &mut InstructionSink<'_>, f: Val, args: &[Val]) -> Result<(), CompileError> {
        let Some((callee, positional)) = self.plan.known.native_callee(self.index, f, args.len()) else {
            return Err(CompileError::InvalidIrFound("a native function that ends in a call of one that is not"));
        };
        let result = self.wide;
        self.call_native_variant(code, callee, f, args, positional)?;
        code.local_tee(result);
        code.i64_const(ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        // The export call clears the last-error word, which the caller reads.
        self.convention.paths.last_error(code);
        code.local_set(self.status);
        code.i64_const(Value::FALSE.to_bits() as i64).i32_const(0).call(Extra::RaiseSite.index()).drop();
        code.global_get(self.convention.paths.last_error).local_get(self.status).i32_store(self.memarg32(0)).end();
        code.local_get(result).return_();
        Ok(())
    }

    /// Emits a Wasm `call` of the native variant of `callee`, with the parameters that [`Emitter::push_arguments`] pushes.
    fn call_native_variant(&self, code: &mut InstructionSink<'_>, callee: Callee, f: Val, args: &[Val], positional: usize) -> Result<(), CompileError> {
        self.push_arguments(code, f, args, positional);
        let native = match callee {
            Callee::Own(function) => self.plan.natives[function as usize],
            Callee::Earlier(callee) => callee.native.map(|native| self.plan.own_base + native),
            Callee::Elsewhere(_) => {
                // The form that made the closure has run, so its native variant is in the list.
                self.convention.paths.object_address(code, self.local(f));
                code.i32_load(self.memarg32(u64::from(WASM_CLOSURE.field_offset(WASM_CLOSURE_FUNC))));
                self.native_slot(code);
                code.call_indirect(self.convention.table, self.convention.types.calls[positional]);
                return Ok(());
            }
        };
        code.call(native.ok_or(CompileError::InvalidIrFound("a native call of a function with no native variant"))?);
        Ok(())
    }

    /// Replaces the table slot of a function on the stack with that of its native variant, or 0 if it has none.
    fn native_slot(&self, code: &mut InstructionSink<'_>) {
        code.i32_const(2).i32_shl().global_get(self.convention.paths.window).i32_load(self.memarg32(u64::from(WINDOW_NATIVES))).i32_add();
        code.i32_load(self.memarg32(0));
    }

    /// Pushes the parameters of a direct call: the closure `f`, `args`, and `Value::UNSUPPLIED` for each omitted optional
    /// parameter up to `positional`.
    fn push_arguments(&self, code: &mut InstructionSink<'_>, f: Val, args: &[Val], positional: usize) {
        code.local_get(self.local(f));
        for arg in args {
            code.local_get(self.local(*arg));
        }
        for _ in args.len()..positional {
            code.i64_const(Value::UNSUPPLIED.to_bits() as i64);
        }
    }

    /// Emits `inst`, a call of a native function, in place: a plain Wasm `call` of its native variant. A raise that the
    /// callee left (`ERROR_SENTINEL`) is raised here, in the caller's guard. Then the values that it returned are checked
    /// and bound as a resume function of the call's continuation would.
    fn native_call(&self, code: &mut InstructionSink<'_>, block: &BlockData<'a, 'gc>, index: usize) -> Result<(), CompileError> {
        let inst = &block.insts[index];
        let Some((callee, positional)) = self.plan.known.native_call(self.index, inst) else {
            return Err(CompileError::InvalidIrFound("a call that splits no block"));
        };
        let (Inst::Call { f, args, .. } | Inst::Take { f, args, .. }) = inst else { return Err(CompileError::InvalidIrFound("a native call that is no call")) };
        let result = self.wide;
        // The callee may collect, and the values that this function still needs are only in its locals.
        self.convention.paths.keep(code, &self.keep);
        self.call_native_variant(code, callee, *f, args, positional)?;
        let returned_all = matches!(inst, Inst::Call { dst, .. } if index + 1 == block.insts.len() && matches!(block.end, End::ReturnAll(value) if value == *dst));
        self.release_returned(code, result, returned_all);
        code.local_get(result).i64_const(ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        // Both are read before a guard's record is written, which may grow the segment and clear the last-error word.
        self.convention.paths.last_error(code);
        code.local_set(self.status);
        code.global_get(self.convention.paths.window).i64_load(self.memarg64(u64::from(WINDOW_VALUE))).local_set(result);
        // The callee gave the place of its raise. This frame, which has no record, gives the place of the call after it.
        self.note_site(code);
        self.push_guard_records(code);
        code.local_get(self.status).i32_const(NATIVE_RAISE).i32_eq().if_(BlockType::Empty);
        code.local_get(result);
        self.convention.control_call(code, Control::Raise);
        code.end();
        code.local_get(self.status);
        self.convention.control_call(code, Control::RaiseFault);
        code.end();
        match inst {
            Inst::Call { dst, .. } => {
                if self.values.reads[dst.0 as usize] != 0 && !returned_all {
                    self.convention.is_values(code, result);
                    code.if_(BlockType::Empty);
                    self.raise_fault(code, Fault::ValueCount);
                    code.end();
                }
                code.local_get(result).local_set(self.local(*dst));
            }
            Inst::Take { dsts, .. } => self.take(code, result, dsts),
            _ => {}
        }
        Ok(())
    }

    /// Releases the kept values after a call that may have returned several, and moves the call's result into local `result`.
    /// Returned values are above the kept ones. With `returned_all` they move down into their place, for the caller to return.
    /// Otherwise they are popped, and [`Emitter::take`] reads them where they were.
    fn release_returned(&self, code: &mut InstructionSink<'_>, result: u32, returned_all: bool) {
        code.local_set(result);
        if !returned_all {
            self.convention.is_values(code, result);
            code.if_(BlockType::Empty);
            self.convention.pop_values(code);
            code.end();
        }
        code.local_get(result);
        self.convention.paths.release(code, &self.keep);
        code.local_set(result);
        if returned_all && !self.keep.is_empty() {
            self.convention.is_values(code, result);
            code.if_(BlockType::Empty);
            self.convention.close_gap(code, self.keep.len() as u32);
            code.end();
        }
    }

    /// Binds `dsts` to the values that a native call returned in `result`, which must be exactly as many, as the resume of an
    /// `Inst::Take` does. `sp` is already below the kept values, and the returned ones are above those.
    fn take(&self, code: &mut InstructionSink<'_>, result: u32, dsts: &[Val]) {
        self.convention.is_values(code, result);
        if let [only] = dsts {
            code.if_(BlockType::Empty);
            self.raise_fault(code, Fault::Arity);
            code.end();
            code.local_get(result).local_set(self.local(*only));
            return;
        }
        code.if_(BlockType::Result(ValType::I32));
        self.convention.value_count(code);
        code.i64_const(dsts.len() as i64).i64_ne().else_().i32_const(1).end();
        code.if_(BlockType::Empty);
        self.raise_fault(code, Fault::Arity);
        code.end();
        let first = self.convention.scratch.address;
        code.global_get(self.convention.paths.window).i32_load(self.memarg32(u64::from(WINDOW_SP))).local_set(first);
        for (position, dst) in (self.keep.len() as u64..).zip(dsts) {
            code.local_get(first).i64_load(self.memarg64(8 * position)).local_set(self.local(*dst));
        }
    }

    /// Emits a host call (`Prim::Host`): uses the typed `ragwort.host/<name>` import when declared for exact arity
    /// and `!spread`, otherwise passes arguments on the running segment through `ragwort.host_call`.
    ///
    /// For non-tail calls `call_stop` has already pushed the continuation record, so `HOST_VALUE`, `HOST_RAISE`,
    /// `HOST_TAIL_CALL`, `HOST_YIELD`, and `HOST_FAULT` all return or transfer control cleanly through the convention.
    fn host_call(&self, code: &mut InstructionSink<'_>, index: u16, args: &[Val], spread: bool, tail: bool) {
        if !spread
            && let Some(&(func_idx, arity)) = self.plan.typed_hosts.get(&index)
            && args.len() == arity as usize
        {
            for &arg in args {
                code.local_get(self.local(arg));
            }
            code.call(func_idx);
            code.local_set(self.wide).local_set(self.status);
            self.host_dispatch_reply(code, tail);
            return;
        }

        // Untyped segment path (`ragwort.host_call(index, base_slot, count) -> status`).
        let scratch = self.convention.paths.scratch;
        let window = self.convention.paths.window;
        // The block leaves the sentinel if the segment had no room and could not grow; the error is in the last-error word.
        let pushed = self.convention.paths.result;
        code.block(BlockType::Empty);
        self.convention.paths.push(code, &self.locals_of(args));
        code.i64_const(0).local_set(pushed).end();
        code.local_get(pushed).i64_const(ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        self.raise_status(code, READ_LAST_ERROR);
        code.end();
        // Record `base_slot = (sp - base) >> 3` in `index_local` (survives segment growth).
        code.local_get(scratch)
            .global_get(window)
            .i32_load(self.memarg32(u64::from(WINDOW_BASE)))
            .i32_sub()
            .i32_const(3)
            .i32_shr_u()
            .local_set(self.index_local);
        if spread {
            // A failure pops the pushed slots and leaves its error in the last-error word: the refused fault for an improper
            // list or a wrong number of arguments, or the status of a fatal error.
            code.i32_const(i32::from(index)).i32_const(args.len() as i32);
            code.call(self.convention.control[Control::HostSpread as usize]).local_tee(self.status);
            code.i32_const(0).i32_lt_s().if_(BlockType::Empty);
            if tail {
                self.push_guard_records(code);
            }
            self.convention.paths.last_error(code);
            self.convention.control_call(code, Control::RaiseFault);
            code.end();
        } else {
            code.i32_const(args.len() as i32).local_set(self.status);
        }
        code.i32_const(i32::from(index))
            .local_get(self.index_local)
            .local_get(self.status)
            .call(HOST_CALL_IMPORT)
            .local_set(self.status);
        // Reload `slot_addr = Window.base + base_slot * 8`, since `host_call` may have grown the segment.
        code.global_get(window)
            .i32_load(self.memarg32(u64::from(WINDOW_BASE)))
            .local_get(self.index_local)
            .i32_const(3)
            .i32_shl()
            .i32_add()
            .local_set(scratch);
        // Read the reply before lowering `sp`.
        code.local_get(self.status).i32_const(0).i32_ge_s().if_(BlockType::Empty);
        code.local_get(scratch).i64_load(self.memarg64(0)).local_set(self.wide);
        code.end();
        // Restore `sp = slot_addr` (drops the reply or untouched argument slots on fault). The slots of `HOST_TAIL_CALL` stay for the
        // call, and those of the yields for the runtime.
        code.local_get(self.status).i32_const(HOST_TAIL_CALL).i32_lt_s().if_(BlockType::Empty);
        code.global_get(window).local_get(scratch).i32_store(self.memarg32(u64::from(WINDOW_SP)));
        code.end();
        self.host_dispatch_reply(code, tail);
    }

    /// Dispatches the result of a host call: `self.status` is `HOST_*`, and `self.wide` is the reply word. For `HOST_TAIL_CALL` that is
    /// the procedure, which is also on the stack, below its arguments.
    fn host_dispatch_reply(&self, code: &mut InstructionSink<'_>, tail: bool) {
        code.local_get(self.status).i32_const(HOST_VALUE).i32_eq().if_(BlockType::Empty);
        self.convention.return_value(code, self.wide);
        code.end();
        code.local_get(self.status).i32_const(HOST_RAISE).i32_eq().if_(BlockType::Empty);
        if tail {
            self.push_guard_records(code);
        }
        code.local_get(self.wide);
        self.convention.control_call(code, Control::Raise);
        code.end();
        code.local_get(self.status).i32_const(HOST_TAIL_CALL).i32_eq().if_(BlockType::Empty);
        self.convention.host_requested_call(code, self.wide, self.helper(Helper::HostCall));
        code.end();
        // `HOST_YIELD` and `HOST_CO_YIELD`.
        code.local_get(self.status).i32_const(HOST_YIELD).i32_ge_s().if_(BlockType::Empty);
        code.local_get(self.status);
        self.convention.control_call(code, Control::CoroutineHostYield);
        code.end();
        // `HOST_FAULT`: the host wrote `-(fault.kind() + 2)` to `last_error`.
        self.convention.paths.last_error(code);
        code.local_tee(self.status).i32_eqz().if_(BlockType::Empty);
        code.i32_const(-(Fault::Malformed.kind() as i32 + 2)).local_set(self.status);
        code.end();
        if tail {
            self.push_guard_records(code);
        }
        code.local_get(self.status);
        self.convention.control_call(code, Control::RaiseFault);
    }

    /// Emits a `Request` (either in tail position or after `call_stop` pushed the continuation record).
    fn request_call(&self, code: &mut InstructionSink<'_>, request: Request, args: &[Val], spread: bool, tail: bool) -> Result<(), CompileError> {
        if tail && request.makes_list() {
            let resume = self.plan.collect_tail_resume.ok_or(CompileError::InvalidIrFound("missing tail collect continuation shim"))?;
            self.convention.push_record(code, Record::call(resume), &[]);
        }
        match request {
            Request::Apply => self.apply_call(code, args),
            Request::Raise => {
                let [value] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                self.note_site(code);
                self.push_guard_records(code);
                code.local_get(self.local(*value));
                self.convention.control_call(code, Control::Raise);
            }
            Request::RaiseAgain => {
                let [value, trace] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                self.note_site(code);
                self.push_guard_records(code);
                code.local_get(self.local(*value)).local_get(self.local(*trace));
                self.convention.control_call(code, Control::RaiseAgain);
            }
            Request::WithMark => {
                if args.len() < 3 {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                }
                code.local_get(self.local(args[0])).local_get(self.local(args[1]));
                self.convention.call_runtime(code, Control::SetMark);
                code.local_set(self.status);
                self.raise_on_negative(code, self.status);
                self.tail_call(code, args[2], &args[3..])?;
            }
            Request::CallCc | Request::CallEc => {
                let [procedure] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                let kind = if request == Request::CallCc {
                    ContinuationKind::Full
                } else {
                    ContinuationKind::Escape
                };
                code.i32_const(kind as i32);
                self.convention.call_runtime(code, Control::Capture);
                code.local_set(self.wide);
                self.raise_on_error(code, self.wide);
                self.convention.call_procedure(code, self.local(*procedure), &[self.wide], self.helper(Helper::Call(1)));
            }
            Request::Receive => {
                if args.len() < 2 {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                }
                let resume = self.plan.receive_resume.ok_or(CompileError::InvalidIrFound("missing receive continuation shim"))?;
                self.convention.push_record(code, Record::call(resume), &[self.local(args[0])]);
                self.tail_call(code, args[1], &args[2..])?;
            }
            Request::Collect => {
                let Some((&producer, prod_args)) = args.split_first() else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                self.tail_call(code, producer, prod_args)?;
            }
            Request::Resume | Request::ResumeList => {
                let Some((&co, passed)) = args.split_first() else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                self.pack_values(code, passed, spread);
                code.local_get(self.local(co)).local_get(self.wide);
                self.convention.control_call(code, Control::CoroutineResume);
            }
            Request::Yield => {
                self.pack_values(code, args, spread);
                code.local_get(self.wide);
                self.convention.control_call(code, Control::CoroutineSuspend);
            }
            Request::YieldTo => {
                let [tag, value] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                code.local_get(self.local(*tag)).local_get(self.local(*value));
                self.convention.control_call(code, Control::CoroutineYieldTo);
            }
            Request::ResumeError => {
                let [co, err] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                code.local_get(self.local(*co)).local_get(self.local(*err));
                self.convention.control_call(code, Control::CoroutineResumeError);
            }
            Request::Close => {
                let [co] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                code.local_get(self.local(*co)).i64_const(Value::FALSE.to_bits() as i64);
                self.convention.control_call(code, Control::CoroutineClose);
            }
            Request::Reset => {
                let [co, thunk] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                code.local_get(self.local(*co)).local_get(self.local(*thunk));
                self.convention.control_call(code, Control::CoroutineClose);
            }
            Request::Finally => {
                let [co, finalizer] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                code.local_get(self.local(*co)).local_get(self.local(*finalizer));
                self.convention.control_call(code, Control::CoroutineFinally);
            }
            Request::DebugInfo | Request::DebugTraceback => {
                self.debug_request(code, request, args, tail, self.wide);
                if tail {
                    self.convention.return_value(code, self.wide);
                }
            }
            _ => return Err(CompileError::InvalidIrFound("a request that is not a call stop or a tail request")),
        }
        Ok(())
    }

    /// Emits `debug-info` or `debug-traceback` through `gcc_debug`, with its arguments below `sp` as an intrinsic takes
    /// them, into local `into`. A request in tail position replaced the frame that made it, so it gives the runtime no site.
    fn debug_request(&self, code: &mut InstructionSink<'_>, request: Request, args: &[Val], tail: bool, into: u32) {
        let mut kind = 0;
        if request == Request::DebugTraceback {
            kind |= 1;
        }
        if tail {
            kind |= 2;
        }
        self.convention.paths.keep(code, &self.keep);
        let result = self.convention.paths.result;
        code.block(BlockType::Empty);
        self.convention.paths.push(code, &self.locals_of(args));
        code.i32_const(kind).i32_const(args.len() as i32);
        let position = if tail {
            None
        } else {
            self.site_position()
        };
        match position {
            Some(position) => {
                self.program_item(code, PROGRAM_CONSTANTS + position);
            }
            None => {
                code.i64_const(Value::FALSE.to_bits() as i64);
            }
        }
        code.call(Extra::Debug.index()).local_set(result).end().local_get(result);
        self.release_returned(code, into, tail);
        self.raise_on_error(code, into);
    }

    /// Emits `(apply f a0 .. ak rest)` as a tail call.
    fn apply_call(&self, code: &mut InstructionSink<'_>, args: &[Val]) {
        let Some((&procedure, rest)) = args.split_first() else {
            self.raise_fault(code, Fault::Arity);
            return;
        };
        let Some((&tail_list, leading)) = rest.split_last() else {
            self.raise_fault(code, Fault::Arity);
            return;
        };
        code.local_get(self.local(tail_list)).local_set(self.wide);
        self.cons_leading(code, leading);
        code.local_get(self.local(procedure)).local_get(self.wide);
        self.convention.control_call(code, Control::Apply);
    }

    /// Leaves in `self.wide` what stands for `vals`: the value if there is one, else `VALUES` with the values on top of the stack.
    /// With `spread`, the last of `vals` is a list whose items take its place.
    fn pack_values(&self, code: &mut InstructionSink<'_>, vals: &[Val], spread: bool) {
        if spread {
            if vals.is_empty() {
                self.raise_fault(code, Fault::Arity);
                return;
            }
            self.convention.spread_values(code, &self.locals_of(vals), self.wide);
        } else if let [only] = vals {
            code.local_get(self.local(*only)).local_set(self.wide);
            return;
        } else {
            self.convention.push_values(code, &self.locals_of(vals), self.wide);
        }
        self.raise_on_error(code, self.wide);
    }

    /// Conses the values of `leading` onto the list in `self.wide`, the last first. A cons that fails raises. The conses
    /// keep [`Emitter::keep`], which holds the values not yet in the list.
    fn cons_leading(&self, code: &mut InstructionSink<'_>, leading: &[Val]) {
        if leading.is_empty() {
            return;
        }
        // The inline cons calls the runtime only when the bump window is full or the collector marks.
        for &arg in leading.iter().rev() {
            self.convention.paths.cons(code, self.local(arg), self.wide, &self.keep, self.helper(Helper::kept(Import::Cons, self.keep.len())));
            code.local_set(self.wide);
            self.raise_on_error(code, self.wide);
        }
    }

    /// Raises `improper-list` unless the local `list` holds a proper list. The check pays for the list's length. Uses `self.wide`.
    fn check_proper_list(&self, code: &mut InstructionSink<'_>, list: u32) {
        self.intrinsic_call(code, Intrinsic::IsList, &[list]);
        code.local_set(self.wide);
        self.raise_on_error(code, self.wide);
        code.local_get(self.wide).i64_const(Value::FALSE.to_bits() as i64).i64_eq().if_(BlockType::Empty);
        self.raise_fault(code, Fault::ImproperList);
        code.end();
    }

    /// Emits `(values args...)` (or `(apply values a0 .. tail)` when `spread`) in tail position.
    fn tail_values(&self, code: &mut InstructionSink<'_>, args: &[Val], spread: bool) {
        self.pack_values(code, args, spread);
        self.convention.return_value(code, self.wide);
    }

    /// Emits a switch: a `block` for each distinct target, innermost first, the dispatch inside them all, and after each
    /// `end` the edge to that target.
    fn switch(&mut self, code: &mut InstructionSink<'_>, node: u32, index: Val, keys: &Keys<'_, 'gc>, targets: &[Block], default: Block) -> Result<(), CompileError> {
        let mut distinct: Vec<u32> = Vec::new();
        for target in targets.iter().chain(std::iter::once(&default)) {
            let target_node = self.flow.entry_node[target.0 as usize];
            if !distinct.contains(&target_node) {
                distinct.push(target_node);
            }
        }
        for _ in &distinct {
            code.block(BlockType::Empty);
            self.labels.push(Label::Plain);
        }
        let value = self.local(index);
        let default_depth = position(&distinct, self.flow.entry_node[default.0 as usize]);
        match keys {
            Keys::From(low) => {
                code.local_get(value).i64_const(1).i64_and().i32_wrap_i64().br_if(default_depth);
                code.local_get(value).i64_const(1).i64_shr_s().i64_const(i64::from(*low)).i64_sub().local_tee(self.wide);
                code.i64_const(targets.len() as i64).i64_ge_u().br_if(default_depth);
                let mut depths = Vec::with_capacity(targets.len());
                for target in targets {
                    depths.push(position(&distinct, self.flow.entry_node[target.0 as usize]));
                }
                code.local_get(self.wide).i32_wrap_i64().br_table(depths, default_depth);
            }
            Keys::Of { keys: values, equal } | Keys::Table { keys: values, equal } => {
                for (key, target) in values.iter().zip(targets) {
                    let depth = position(&distinct, self.flow.entry_node[target.0 as usize]);
                    let bits = key.to_bits();
                    // Such a value equals only itself, short strings included.
                    if !is_object(bits) {
                        code.local_get(value).i64_const(bits as i64).i64_eq().br_if(depth);
                        continue;
                    }
                    self.constant(code, *key, self.wide)?;
                    let by_word = match Kind::of_in(*key, &KINDS) {
                        // These have no other object that equals them.
                        Kind::Symbol | Kind::Keyword => true,
                        // `eqv?` looks into numbers only.
                        Kind::Number => false,
                        _ => !*equal,
                    };
                    if by_word {
                        code.local_get(value).local_get(self.wide).i64_eq().br_if(depth);
                        continue;
                    }
                    let op = if *equal {
                        Intrinsic::Equal
                    } else {
                        Intrinsic::Eqv
                    };
                    if Kind::of_in(*key, &KINDS) == Kind::String {
                        code.local_get(value).local_get(self.wide).i64_eq().br_if(depth);
                        // Another string of the arena has other characters. Only a string outside of it is left to compare.
                        self.convention.paths.is_object(code, value, ragwort_wasm_layout::EXTERN_STRING);
                        code.if_(BlockType::Empty);
                        self.slow_call(code, op, &[value, self.wide]);
                        code.local_set(self.wide).else_().i64_const(Value::FALSE.to_bits() as i64).local_set(self.wide).end();
                    } else {
                        self.intrinsic_call(code, op, &[value, self.wide]);
                        code.local_set(self.wide);
                    }
                    self.raise_on_error(code, self.wide);
                    code.local_get(self.wide).i64_const(Value::FALSE.to_bits() as i64).i64_ne().br_if(depth);
                }
                code.br(default_depth);
            }
        }
        for target in distinct.iter().rev() {
            self.actions.push(Action::Edge { from: node, to: *target });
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
        let position = self.constants.borrow_mut().index(self.mc, value)?;
        self.program_item(code, PROGRAM_CONSTANTS + position);
        code.local_set(into);
        Ok(())
    }

    fn inst(&mut self, code: &mut InstructionSink<'_>, inst: &Inst<'a, 'gc>) -> Result<(), CompileError> {
        match inst {
            Inst::Const(dst, value) => self.constant(code, *value, self.local(*dst))?,
            Inst::Upvalue(dst, upvalue) => {
                let into = self.local(*dst);
                self.convention.paths.closure_item(code, self.local(self.function.this), *upvalue);
                code.local_set(into);
            }
            Inst::Item { dst, vector, index } => {
                let into = self.local(*dst);
                self.convention.paths.packed_item(code, self.local(*vector), *index);
                code.local_set(into);
            }
            Inst::ConstI64(dst, number) => {
                code.i64_const(*number).local_set(self.local(*dst));
            }
            Inst::ConstF64(dst, number) => {
                code.f64_const((*number).into()).local_set(self.local(*dst));
            }
            Inst::UnboxI64 { dst, src } => {
                code.local_get(self.local(*src)).i64_const(1).i64_shr_s().local_set(self.local(*dst));
            }
            Inst::BoxI64 { dst, src } | Inst::BoxBool { dst, src } => {
                self.push_tagged(code, *src);
                code.local_set(self.local(*dst));
            }
            Inst::UnboxF64 { dst, src } => self.unbox_flonum(code, self.local(*src), self.local(*dst)),
            Inst::BoxF64 { dst, src } => self.box_flonum(code, self.local(*src), self.local(*dst)),
            Inst::Unboxed { dst, op, args } => {
                self.unboxed(code, *op, args, self.local(*dst));
            }
            Inst::TestFlonum { dst, src } => {
                self.convention.paths.is_word_flonum(code, self.local(*src));
                code.local_set(self.local(*dst));
            }
            Inst::Caught { .. } => {}
            Inst::Pin { dst, src } => {
                code.local_get(self.local(*src)).local_set(self.local(*dst));
            }
            Inst::Store { operands: [home, value] } => {
                code.local_get(self.local(*value)).local_set(self.local(*home));
            }
            Inst::Prim { dst, prim: Prim::Values, args, spread: false } => {
                let into = self.local(*dst);
                if let [only] = args.as_slice() {
                    code.local_get(self.local(*only)).local_set(into);
                } else if self.values.reads[dst.0 as usize] == 0 {
                    code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
                } else {
                    self.raise_fault(code, Fault::ValueCount);
                }
            }
            Inst::Prim { dst, prim: Prim::Values, args, spread: true } => {
                let into = self.local(*dst);
                let Some((&tail_list, leading)) = args.split_last() else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                let tail = self.local(tail_list);
                self.check_proper_list(code, tail);
                if self.values.reads[dst.0 as usize] == 0 {
                    code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
                } else {
                    match leading {
                        [] => {
                            self.convention.paths.is_pair(code, tail);
                            code.local_tee(self.status).if_(BlockType::Empty);
                            self.convention.paths.cdr(code, tail);
                            code.i64_const(Value::NULL.to_bits() as i64).i64_eq().local_set(self.status).end();
                            code.local_get(self.status).if_(BlockType::Empty);
                            self.convention.paths.car(code, tail);
                            code.local_set(into);
                            code.else_();
                            self.raise_fault(code, Fault::ValueCount);
                            code.end();
                        }
                        [only] => {
                            code.local_get(tail).i64_const(Value::NULL.to_bits() as i64).i64_eq().if_(BlockType::Empty);
                            code.local_get(self.local(*only)).local_set(into);
                            code.else_();
                            self.raise_fault(code, Fault::ValueCount);
                            code.end();
                        }
                        _ => self.raise_fault(code, Fault::ValueCount),
                    }
                }
            }
            Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::ModuleRef), args, spread: false } => {
                self.module_ref(code, self.local(*dst), args)?;
            }
            Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: true } => {
                self.intrinsic_apply(code, *intrinsic, self.local(*dst), args);
            }
            Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } => {
                self.view = self.values.views.get(*dst);
                self.intrinsic(code, *intrinsic, self.local(*dst), args);
                if self.view.is_some() {
                    // The runtime made the access, so there is no view. The result can already be in the local of the table.
                    self.check_views(code);
                    self.view = None;
                }
            }
            Inst::Prim { dst, prim: Prim::Slot(op, slot), args, .. } => self.slot(code, *op, *slot, self.local(*dst), args),
            Inst::Prim { dst, prim: Prim::Machine(op), args, .. } => self.machine_op(code, *op, self.local(*dst), args),
            Inst::Prim { prim: Prim::Request(request @ (Request::Raise | Request::RaiseAgain)), args, spread: false, .. } => {
                self.request_call(code, *request, args, false, false)?;
            }
            Inst::Prim { dst, prim: Prim::Request(request @ (Request::DebugInfo | Request::DebugTraceback)), args, .. } => {
                let into = self.local(*dst);
                self.debug_request(code, *request, args, false, into);
                if self.values.reads[dst.0 as usize] != 0 {
                    code.local_get(into).i64_const(Value::VALUES.to_bits() as i64).i64_eq().if_(BlockType::Empty);
                    self.raise_fault(code, Fault::ValueCount);
                    code.end();
                }
            }
            Inst::Closures { dsts, codes } => {
                // Each closure is made before any is filled, so while one is made the ones before it and every captured
                // value are only in locals.
                let mut kept = self.keep.clone();
                for made in codes.iter() {
                    for captured in made.captures.iter() {
                        let value = match captured {
                            Captured::Val(value) => *value,
                            Captured::Upvalue(_) => self.function.this,
                        };
                        if !self.values.constant_of.contains_key(&value.0) {
                            kept.push(self.local(value));
                        }
                    }
                }
                kept.sort_unstable();
                kept.dedup();
                for (dst, made) in dsts.iter().zip(codes.iter()) {
                    let into = self.local(*dst);
                    if let Some(clauses_const) = self.plan.clauses[made.function as usize] {
                        self.program_item(code, PROGRAM_CONSTANTS + clauses_const);
                        code.local_set(self.wide);
                        self.convention.paths.keep(code, &kept);
                        self.convention.table_index(code, self.plan.table);
                        code.local_get(self.wide)
                            .i32_const(made.captures.len() as i32)
                            .call(Extra::MakeCaseClosure.index());
                        self.convention.paths.release(code, &kept);
                        code.local_set(into);
                        self.raise_on_error(code, into);
                    } else {
                        let mut shared = None;
                        if made.captures.len() <= MAX_INLINE_UPVALUES as usize {
                            shared = self.helper(Helper::kept(Import::MakeClosure, kept.len()));
                        }
                        self.convention.paths.make_closure(
                            code,
                            |code| self.convention.table_index(code, self.plan.table + made.function),
                            self.plan.arities[made.function as usize],
                            made.captures.len() as u32,
                            &kept,
                            shared,
                        );
                        code.local_set(into);
                        self.raise_on_error(code, into);
                    }
                    kept.push(into);
                }
                for (dst, made) in dsts.iter().zip(codes.iter()) {
                    for (position, captured) in (0..).zip(made.captures.iter()) {
                        code.local_get(self.local(*dst)).i32_const(position);
                        match captured {
                            Captured::Val(value) => {
                                code.local_get(self.local(*value));
                            }
                            Captured::Upvalue(upvalue) => {
                                self.convention.paths.closure_item(code, self.local(self.function.this), *upvalue);
                            }
                        }
                        code.call(Extra::ClosureSet.index()).local_set(self.status);
                        self.raise_on_negative(code, self.status);
                    }
                }
            }
            _ => return Err(CompileError::InvalidIrFound("unexpected instruction")),
        }
        Ok(())
    }

    /// Emits a spread intrinsic call `(rg/intr/apply op args...)`: pushes the arguments, spreads the list in the last of them
    /// onto the stack with `gcc_stack_spread`, then calls the intrinsic's export on all of them, as for any intrinsic call.
    fn intrinsic_apply(&self, code: &mut InstructionSink<'_>, intrinsic: Intrinsic, into: u32, args: &[Val]) {
        self.convention.paths.keep(code, &self.keep);
        let result = self.convention.paths.result;
        code.block(BlockType::Empty);
        self.convention.paths.push(code, &self.locals_of(args));
        // The list's items replace it on the stack. A failure pops the pushed slots and leaves its error in the last-error word,
        // so the block leaves the sentinel and the error raises after the kept values are released, as for any failed call.
        code.i32_const(args.len() as i32).call(self.convention.control[Control::StackSpread as usize]).local_tee(self.status);
        code.i32_const(0).i32_lt_s().if_(BlockType::Empty);
        code.i64_const(ERROR_SENTINEL as i64).local_set(result).br(1).end();
        code.local_get(self.status).call(self.import(intrinsic));
        code.local_set(result).end().local_get(result);
        self.convention.paths.release(code, &self.keep);
        code.local_set(into);
        self.raise_on_error(code, into);
    }

    /// Emits a call of intrinsic `op` on the values in locals `args`, which keeps [`Emitter::keep`] and pushes the result. It is
    /// emitted in place: a shared call takes about 3 ns more, which counts for an operation that always calls the runtime.
    fn intrinsic_call(&self, code: &mut InstructionSink<'_>, op: Intrinsic, args: &[u32]) {
        self.convention.paths.intrinsic_call(code, self.import(op), args, &self.keep, None);
    }

    /// Emits the same call where it seldom runs, such as the slow path of an inline operation. The module's shared intrinsic
    /// call makes it, which keeps the site small.
    fn slow_call(&self, code: &mut InstructionSink<'_>, op: Intrinsic, args: &[u32]) {
        self.convention.paths.intrinsic_call(code, self.import(op), args, &self.keep, self.shared_call(op, args.len()));
    }

    /// Returns the module's import of intrinsic `op`, which the module has from now on.
    fn import(&self, op: Intrinsic) -> u32 {
        self.plan.intrinsics.borrow_mut().function(op)
    }

    /// Returns the module's shared call of intrinsic `op` with `args` arguments and the values of [`Emitter::keep`], if it has one.
    fn shared_call(&self, op: Intrinsic, args: usize) -> Option<u32> {
        self.helper(Helper::Path(ragwort_wasm_inline::Helper::Intrinsic { function: self.import(op), args, kept: self.keep.len() }))
    }

    /// Returns the module's write barrier for a stored object.
    fn barrier(&self) -> Option<u32> {
        self.helper(Helper::Path(ragwort_wasm_inline::Helper::WriteBarrier))
    }

    /// Returns the function of `helper`, which the module has from now on, or `None` if it would take too many values.
    fn helper(&self, helper: Helper) -> Option<u32> {
        self.plan.helpers.borrow_mut().function(helper)
    }

    /// Returns the locals that hold `args`, in order.
    fn locals_of(&self, args: &[Val]) -> Vec<u32> {
        let mut locals = Vec::with_capacity(args.len());
        for arg in args {
            locals.push(self.local(*arg));
        }
        locals
    }

    /// Raises with `status`: [`READ_LAST_ERROR`] for the last-error word. The raise does not return.
    fn raise_status(&self, code: &mut InstructionSink<'_>, status: i64) {
        if self.raise_by_helper(code, status) {
            return;
        }
        if status == READ_LAST_ERROR {
            self.convention.paths.last_error(code);
            code.local_set(self.status);
        } else {
            code.i32_const(status as i32).local_set(self.status);
        }
        self.note_site(code);
        self.push_guard_records(code);
        code.local_get(self.status);
        self.convention.control_call(code, Control::RaiseFault);
    }

    /// Emits one [`MachineOp`] into local `into`.
    fn machine_op(&self, code: &mut InstructionSink<'_>, op: MachineOp, into: u32, args: &[Val]) {
        match op {
            MachineOp::MarkValue => {
                code.local_get(self.local(args[0])).local_get(self.local(args[1]));
                self.convention.call_runtime(code, Control::MarkValue);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
            MachineOp::Running => {
                self.convention.paths.keep(code, &self.keep);
                code.call(Extra::Running.index());
                self.convention.paths.release(code, &self.keep);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
            MachineOp::CaughtTrace => {
                code.call(Extra::CaughtTrace.index()).local_set(into);
            }
            MachineOp::Winders => {
                code.global_get(self.convention.paths.window).i64_load(self.memarg64(u64::from(WINDOW_WINDERS))).local_set(into);
            }
            MachineOp::SetWinders => self.set_winders(code, self.local(args[0]), into),
            MachineOp::MakeWinder => {
                self.convention.paths.make_winder(code, self.local(args[0]), self.local(args[1]), None, &self.keep);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
            MachineOp::MakeCoroutine | MachineOp::MakeTaggedCoroutine => {
                let body = self.local(args[0]);
                self.convention.paths.is_kind(code, body, Kinds::of(Kind::Procedure));
                code.i32_eqz().if_(BlockType::Empty);
                self.raise_fault(code, Fault::WrongType);
                code.end();
                self.convention.paths.keep(code, &self.keep);
                code.local_get(body);
                if op == MachineOp::MakeCoroutine {
                    code.i32_const(0).call(Extra::MakeCoroutine.index());
                } else {
                    code.local_get(self.local(args[1])).call(Extra::MakeTaggedCoroutine.index());
                }
                self.convention.paths.release(code, &self.keep);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
            MachineOp::CopyResumption | MachineOp::OwnResumption => {
                let export = if op == MachineOp::CopyResumption {
                    Extra::CopyResumption
                } else {
                    Extra::OwnResumption
                };
                self.convention.paths.keep(code, &self.keep);
                code.local_get(self.local(args[0])).call(export.index());
                self.convention.paths.release(code, &self.keep);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
            MachineOp::CoroutineState => {
                let co = self.local(args[0]);
                self.convention.paths.is_object(code, co, WASM_COROUTINE);
                code.i32_eqz().if_(BlockType::Empty);
                self.raise_fault(code, Fault::WrongType);
                code.end();
                self.convention.paths.object_field(code, co, WASM_COROUTINE, WASM_COROUTINE_STATE);
                // A fixnum is its number shifted left by one.
                code.i64_const(1).i64_shl().local_set(into);
            }
            MachineOp::ErrorObjectIrritants => {
                self.convention.paths.keep(code, &self.keep);
                code.local_get(self.local(args[0])).call(Extra::ErrorIrritants.index());
                self.convention.paths.release(code, &self.keep);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
            MachineOp::ErrorObjectWho | MachineOp::ErrorObjectTraceback => {
                let extra = if op == MachineOp::ErrorObjectWho {
                    Extra::ErrorWho
                } else {
                    Extra::ErrorTraceback
                };
                self.convention.paths.keep(code, &self.keep);
                code.local_get(self.local(args[0])).call(extra.index());
                self.convention.paths.release(code, &self.keep);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
        }
    }

    /// Emits `set-winders!` with an inline O(1) fast path for the common `dynamic-wind` transitions
    /// (empty, unchanged, push `(WasmWinder . current)`, pop `cdr(current)`), falling back to `gcc_set_winders`
    /// for full validation of arbitrary chains.
    fn set_winders(&self, code: &mut InstructionSink<'_>, arg: u32, into: u32) {
        let paths = &self.convention.paths;
        let current = self.wide;
        let head = self.convention.scratch.link;
        let winder = ObjectLayout::of::<WasmWinder>();
        let window_winders = self.memarg64(u64::from(WINDOW_WINDERS));

        code.block(BlockType::Empty).block(BlockType::Empty);
        code.local_get(arg).i64_const(Value::NULL.to_bits() as i64).i64_eq().br_if(0);
        code.global_get(paths.window).i64_load(window_winders).local_tee(current);
        code.local_get(arg).i64_eq().br_if(0);

        // Push: `(cons (make-winder ...) current)`.
        paths.is_pair(code, arg);
        code.if_(BlockType::Empty);
        paths.object_field(code, arg, PAIR, PAIR_TAIL);
        code.local_get(current).i64_eq().if_(BlockType::Empty);
        paths.object_field(code, arg, PAIR, PAIR_HEAD);
        code.local_set(head);
        paths.is_object(code, head, winder);
        code.br_if(2);
        code.end().end();

        // Pop: `arg == cdr(current)` (`current` is already validated, so its tail is a valid chain).
        paths.is_pair(code, current);
        code.if_(BlockType::Empty);
        paths.object_field(code, current, PAIR, PAIR_TAIL);
        code.local_get(arg).i64_eq().br_if(1);
        code.end();

        // Slow path: arbitrary chain validated with fuel in `gcc_set_winders`.
        code.local_get(arg).call(Extra::SetWinders.index()).local_set(self.status);
        self.raise_on_negative(code, self.status);
        code.br(1);
        code.end();

        // `Window.winders` is kept in a GC root slot, so storing directly needs no write barrier.
        code.global_get(paths.window).local_get(arg).i64_store(window_winders);
        code.end();
        code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
    }

    /// Emits a read or write of module variable `slot`.
    fn slot(&mut self, code: &mut InstructionSink<'_>, op: SlotOp, slot: u32, into: u32, args: &[Val]) {
        self.slots = self.slots.max(slot + 1);
        code.i32_const(slot as i32).local_set(self.index_local);
        let checked = matches!(op, SlotOp::LoadChecked | SlotOp::StoreChecked);
        // The loader checks that the module has a variable for each slot that the code uses, so no access is checked here.
        if checked {
            self.convention.paths.module_item(code, self.module(), self.index_local);
            code.i64_const(Value::UNDEFINED.to_bits() as i64).i64_eq().if_(BlockType::Empty);
            self.raise_fault(code, Fault::Unbound);
            code.end();
        }
        match op {
            SlotOp::Load | SlotOp::LoadChecked => {
                self.convention.paths.module_item(code, self.module(), self.index_local);
                code.local_set(into);
            }
            SlotOp::Store | SlotOp::StoreChecked => {
                self.convention.paths.store_module_item(code, self.module(), self.index_local, self.local(args[0]), self.barrier());
                code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
            }
        }
    }

    /// Reads a variable of an imported library, as `(module-ref module slot)` does. Both must be constants: the loader puts the
    /// library's module in place of the first, so the read sees later stores.
    fn module_ref(&mut self, code: &mut InstructionSink<'_>, into: u32, args: &[Val]) -> Result<(), CompileError> {
        let [module, slot] = args else { return Err(CompileError::InvalidIrFound("a module-ref without a module and a slot")) };
        let constant = self.values.constant_of.get(&module.0).copied();
        let Some(library) = constant.and_then(|value| value.downcast::<ragwort_common_core::objects::Module>(self.mc)) else {
            return Err(CompileError::InvalidIrFound("a module-ref of a module that is no constant"));
        };
        let index = self.values.constant_of.get(&slot.0).and_then(|value| value.as_fixnum()).and_then(|index| u32::try_from(index).ok());
        // A module keeps its number of variables, so the code needs no check of its own.
        let Some(index) = index.filter(|&index| (index as usize) < library.items(self.mc).len()) else {
            return Err(CompileError::InvalidIrFound("a module-ref of a slot that is no variable of the module"));
        };
        self.convention.paths.module_slot(code, self.local(*module), index);
        code.local_tee(into).i64_const(Value::UNDEFINED.to_bits() as i64).i64_eq().if_(BlockType::Empty);
        self.raise_fault(code, Fault::Unbound);
        code.end();
        Ok(())
    }

    /// Emits intrinsic `intrinsic` on `args` into local `into`: inline for the common cases on fixnums, else through
    /// its export. A fault raises.
    fn intrinsic(&mut self, code: &mut InstructionSink<'_>, intrinsic: Intrinsic, into: u32, args: &[Val]) {
        let mut locals = Vec::with_capacity(args.len());
        for arg in args {
            locals.push(self.local(*arg));
        }
        if Self::is_plain_test(intrinsic, locals.len()) {
            self.boolean(code, into);
            self.plain_test(code, intrinsic, &locals);
            code.select().local_set(into);
            return;
        }
        if intrinsic == Intrinsic::MakeVectorOf {
            // An object that is not allocated inline always calls the runtime.
            let shared = if locals.len() <= MAX_INLINE_ITEMS {
                self.shared_call(intrinsic, locals.len())
            } else {
                None
            };
            self.convention.paths.make_vector(code, self.import(intrinsic), &locals, &self.keep, shared);
            code.local_set(into);
            self.raise_on_error(code, into);
            return;
        }
        // The inline code checks neither the shape nor the number of values, so both are checked here. The runtime reports a wrong call.
        if let Some(shape) = args.first().and_then(|shape| self.values.constant_of.get(&shape.0))
            && let Some(shape) = intrinsic.makes_table_of(self.mc, *shape, args.len() - 1)
        {
            let shared = if locals.len() <= MAX_INLINE_ITEMS + 1 { self.shared_call(intrinsic, locals.len()) } else { None };
            if shape.is_root(self.mc) {
                self.convention.paths.make_empty_table(code, self.import(intrinsic), locals[0], &self.keep, shared);
            } else {
                self.convention.paths.make_shaped_table(code, self.import(intrinsic), &locals, &self.keep, shared);
            }
            code.local_set(into);
            self.raise_on_error(code, into);
            return;
        }
        if let (3 | 4, Some(Arithmetic { floats: Some(float), .. })) = (locals.len(), Arithmetic::of(intrinsic, 2)) {
            return self.fold(code, intrinsic, float, &locals, into);
        }
        if let Some(operation) = Arithmetic::of(intrinsic, locals.len()) {
            return self.numbers(code, intrinsic, operation, args, locals, into);
        }
        if let [first, second] = locals[..] {
            if let Some(compare) = Compare::of(intrinsic) {
                return self.compare(code, intrinsic, compare, first, second, into);
            }
            match intrinsic {
                Intrinsic::VectorRef => return self.vector_ref(code, intrinsic, first, second, into),
                Intrinsic::TableHas => return self.table_has(code, intrinsic, first, second, into),
                // The helpers do not check that the second argument is a type or an enum.
                Intrinsic::IsTableOfType if self.values.constant_of.get(&args[1].0).is_some_and(|kind| Shape::of_type(self.mc, *kind).is_some()) => {
                    return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::TableOfType, &locals, into);
                }
                Intrinsic::VariantIndex if self.values.constant_of.get(&args[1].0).is_some_and(|kind| Shape::of_enum(self.mc, *kind).is_some()) => {
                    return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::VariantIndex, &locals, into);
                }
                Intrinsic::StringRef => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::StringRef, &locals, into),
                Intrinsic::StringCursorAfter => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::CursorAfter, &locals, into),
                Intrinsic::StringCursorEq => return self.cursor_eq(code, intrinsic, first, second, into),
                Intrinsic::Equal | Intrinsic::Eqv => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::Same, &locals, into),
                Intrinsic::SetTableMeta => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::SetTableMeta, &locals, into),
                Intrinsic::StringEq => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::SameString, &locals, into),
                Intrinsic::Cons => {
                    self.convention.paths.cons(code, first, second, &self.keep, self.helper(Helper::kept(Import::Cons, self.keep.len())));
                    code.local_set(into);
                    self.raise_on_error(code, into);
                    return;
                }
                Intrinsic::SetBox => {
                    self.convention.paths.box_set(code, first, second, self.barrier());
                    code.local_set(self.status);
                    self.raise_on_negative(code, self.status);
                    code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
                    return;
                }
                _ => {}
            }
        }
        if let [table, key, default @ ..] = &locals[..]
            && intrinsic == Intrinsic::TableRef
        {
            let default = default.first().copied();
            if !self.values.constant_of.contains_key(&args[1].0) {
                return self.keyed_read(code, *table, *key, default, into);
            }
            if self.first_cell + self.cells < HINT_CELLS_MAX {
                return self.table_ref(code, *table, *key, default, into);
            }
        }
        if let [table, key, new] = locals[..]
            && intrinsic == Intrinsic::TableSet
            && self.values.constant_of.contains_key(&args[1].0)
            && self.first_cell + self.cells < HINT_CELLS_MAX
            && self.table_set(code, table, key, new, into)
        {
            return;
        }
        if intrinsic == Intrinsic::TableSet && !self.values.constant_of.contains_key(&args[1].0) {
            return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::KeyedWrite, &locals, into);
        }
        if let [vector, index, new] = locals[..]
            && intrinsic == Intrinsic::VectorSet
        {
            return self.vector_set(code, intrinsic, vector, index, new, into);
        }
        if let [only] = locals[..] {
            match intrinsic {
                Intrinsic::Car => {
                    self.convention.paths.car(code, only);
                    code.local_set(into);
                    self.raise_on_error(code, into);
                    return;
                }
                Intrinsic::Cdr => {
                    self.convention.paths.cdr(code, only);
                    code.local_set(into);
                    self.raise_on_error(code, into);
                    return;
                }
                Intrinsic::MakeBox => {
                    self.convention.paths.make_box(code, only, &self.keep);
                    code.local_set(into);
                    self.raise_on_error(code, into);
                    return;
                }
                Intrinsic::Unbox => {
                    self.convention.paths.box_get(code, only);
                    code.local_set(into);
                    self.raise_on_error(code, into);
                    return;
                }
                Intrinsic::Defined => {
                    code.local_get(only).local_tee(into).i64_const(Value::UNDEFINED.to_bits() as i64).i64_eq().if_(BlockType::Empty);
                    self.raise_fault(code, Fault::Unbound);
                    code.end();
                    return;
                }
                Intrinsic::VectorLength => return self.vector_length(code, intrinsic, only, into),
                Intrinsic::StringLength => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::StringLength, &locals, into),
                Intrinsic::TableLength => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::TableLength, &locals, into),
                Intrinsic::TableMeta => return self.through_helper(code, intrinsic, ragwort_wasm_inline::Helper::TableMeta, &locals, into),
                Intrinsic::CharToInteger => return self.char_to_integer(code, intrinsic, only, into),
                _ => {}
            }
        }
        if matches!(intrinsic, Intrinsic::FailWrongType | Intrinsic::FailOutOfRange) {
            // These always raise.
            self.slow_call(code, intrinsic, &locals);
        } else {
            self.intrinsic_call(code, intrinsic, &locals);
        }
        code.local_set(into);
        self.raise_on_error(code, into);
    }

    /// Returns whether [`Emitter::plain_test`] can do `intrinsic` on `count` values.
    fn is_plain_test(intrinsic: Intrinsic, count: usize) -> bool {
        match (intrinsic, count) {
            (Intrinsic::Eq, 2) | (Intrinsic::Not | Intrinsic::IsNull | Intrinsic::IsFixnum | Intrinsic::IsContinuation, 1) => true,
            (predicate, 1) => predicate.is_type_predicate() && predicate.tested_by().is_some(),
            _ => false,
        }
    }

    /// Pushes an `i32` that is not 0 if test `intrinsic` holds for `locals`. Such a test cannot fail.
    fn plain_test(&self, code: &mut InstructionSink<'_>, intrinsic: Intrinsic, locals: &[u32]) {
        let paths = &self.convention.paths;
        match (intrinsic, locals) {
            (Intrinsic::Eq, &[first, second]) => _ = code.local_get(first).local_get(second).i64_eq(),
            (Intrinsic::Not, &[only]) => paths.is_false(code, only),
            (Intrinsic::IsNull, &[only]) => _ = code.local_get(only).i64_const(Value::NULL.to_bits() as i64).i64_eq(),
            (Intrinsic::IsFixnum, &[only]) => paths.is_fixnum(code, only),
            (Intrinsic::IsContinuation, &[only]) => paths.is_object(code, only, ObjectLayout::of::<WasmContinuation>()),
            (predicate, &[only]) => {
                if let Some(kinds) = predicate.tested_by() {
                    paths.is_kind(code, only, kinds);
                }
            }
            _ => {}
        }
    }

    /// Pushes `#t` then `#f`, for a `select` on a test.
    fn boolean(&self, code: &mut InstructionSink<'_>, _into: u32) {
        code.i64_const(Value::TRUE.to_bits() as i64).i64_const(Value::FALSE.to_bits() as i64);
    }

    /// Computes `op` on numbers that are not all fixnums, through the module's helper for flonums. It is emitted directly inside a
    /// block: with the result in `into` it leaves that block, and it goes on after its own code if the runtime must compute it.
    fn float(&self, code: &mut InstructionSink<'_>, op: FloatOp, numbers: &[u32], into: u32) {
        self.try_helper(code, ragwort_wasm_inline::Helper::Float(op), numbers, into);
    }

    /// Computes `operation` on fixnums inline or through a helper of the module, and on flonums through a helper, or calls intrinsic `op`.
    fn numbers(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, operation: Arithmetic, args: &[Val], mut locals: Vec<u32>, into: u32) {
        let mut constants = Vec::with_capacity(args.len());
        for arg in args {
            constants.push(self.values.constant(*arg));
        }
        let given = locals.clone();
        if matches!(operation.fixnums, Some(FixnumOp::Add | FixnumOp::Mul)) && constants[0].is_some() {
            constants.reverse();
            locals.reverse();
        }
        let mut constant = None;
        if let [_, second] = constants[..] {
            constant = second;
        }
        let second = constant.and_then(|value| value.as_fixnum());
        code.block(BlockType::Empty);
        if let Some(fixnums) = operation.fixnums
            && second.is_some() == constant.is_some()
            && second.is_none_or(|second| fixnums.takes(second))
        {
            if fixnums.is_shared(second) {
                self.try_helper(code, ragwort_wasm_inline::Helper::Fixnums(fixnums), &locals, into);
            } else {
                code.block(BlockType::Empty);
                self.convention.paths.fixnums(code, fixnums, &locals, second, [self.wide, self.convention.scratch.link]);
                code.local_set(into).br(1).end();
            }
        }
        if let Some(float) = operation.floats {
            self.float(code, float, &given, into);
        }
        self.slow_call(code, op, &given);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Computes `float` on the first two of three or four numbers, then on the result and the next one, through the module's helper for flonums. Calls intrinsic
    /// `op` on all of them if the helper cannot compute one of the results. The libraries have the case of fixnums only.
    fn fold(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, float: FloatOp, numbers: &[u32], into: u32) {
        code.block(BlockType::Empty);
        if let Some(function) = self.helper(Helper::Path(ragwort_wasm_inline::Helper::Float(float))) {
            code.block(BlockType::Empty);
            code.local_get(numbers[0]).local_set(self.wide);
            for number in &numbers[1..] {
                code.local_get(self.wide).local_get(*number).call(function).local_tee(self.wide);
                code.i64_const(ragwort_wasm_layout::BROKEN as i64).i64_eq().br_if(0);
            }
            code.local_get(self.wide).local_set(into).br(1).end();
        }
        self.slow_call(code, op, numbers);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Calls `helper` on `args`, which returns `Value::BROKEN` if the runtime must do the operation. It is emitted directly inside a block:
    /// with the result in `into` it leaves that block, else it goes on after its own code.
    fn try_helper(&self, code: &mut InstructionSink<'_>, helper: ragwort_wasm_inline::Helper, args: &[u32], into: u32) {
        let Some(function) = self.helper(Helper::Path(helper)) else { return };
        for arg in args {
            code.local_get(*arg);
        }
        // `into` may be the local of an operand, which the runtime call still needs.
        code.call(function).local_tee(self.wide);
        code.i64_const(ragwort_wasm_layout::BROKEN as i64).i64_ne().if_(BlockType::Empty);
        code.local_get(self.wide).local_set(into).br(1).end();
    }

    /// Computes intrinsic `op` on `args` through `helper`, or by calling the intrinsic if the helper cannot.
    fn through_helper(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, helper: ragwort_wasm_inline::Helper, args: &[u32], into: u32) {
        code.block(BlockType::Empty);
        self.try_helper(code, helper, args, into);
        self.slow_call(code, op, args);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Reads the value of a key that is no constant, or `default` if the table has no such key. Without a default that is `#nil`, or an error if the
    /// table is strict: the helper leaves strict tables to the runtime.
    fn keyed_read(&mut self, code: &mut InstructionSink<'_>, table: u32, key: u32, default: Option<u32>, into: u32) {
        if let Some(default) = default {
            return self.through_helper(code, Intrinsic::TableRef, ragwort_wasm_inline::Helper::KeyedRead, &[table, key, default], into);
        }
        code.block(BlockType::Empty);
        if let Some(function) = self.helper(Helper::Path(ragwort_wasm_inline::Helper::KeyedRead)) {
            code.local_get(table).local_get(key).i64_const(Value::NIL.to_bits() as i64).call(function).local_tee(self.wide);
            code.i64_const(ragwort_wasm_layout::BROKEN as i64).i64_ne().if_(BlockType::Empty);
            code.local_get(self.wide).local_set(into).br(1).end();
        }
        self.slow_call(code, Intrinsic::TableRef, &[table, key]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Tells whether a table has a key, through the helper that reads its value. No table holds the default that it passes.
    fn table_has(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, table: u32, key: u32, into: u32) {
        code.block(BlockType::Empty);
        if let Some(function) = self.helper(Helper::Path(ragwort_wasm_inline::Helper::KeyedRead)) {
            let absent = Value::UNDEFINED.to_bits() as i64;
            code.block(BlockType::Empty);
            code.local_get(table).local_get(key).i64_const(absent).call(function).local_tee(self.wide);
            code.i64_const(ragwort_wasm_layout::BROKEN as i64).i64_eq().br_if(0);
            self.boolean(code, into);
            code.local_get(self.wide).i64_const(absent).i64_ne().select().local_set(into).br(1).end();
        }
        self.slow_call(code, op, &[table, key]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Compares two cursors inline, or calls intrinsic `op` when either is none. A cursor is its offset and the hash of its text.
    fn cursor_eq(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, first: u32, second: u32, into: u32) {
        self.convention.paths.are_cursors(code, first, second);
        code.if_(BlockType::Empty);
        self.boolean(code, into);
        code.local_get(first).local_get(second).i64_eq().select().local_set(into).else_();
        self.slow_call(code, op, &[first, second]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Sets the `i32` index local to the fixnum in `index`, or branches to `fail` if it is no fixnum from 0 to `i32::MAX`.
    fn small_index(&mut self, code: &mut InstructionSink<'_>, index: u32, fail: u32) {
        code.local_get(index).i64_const(1).i64_and().i32_wrap_i64().br_if(fail);
        // A negative index is a large unsigned number.
        code.local_get(index).i64_const(1).i64_shr_s().local_tee(self.wide).i64_const(i64::from(i32::MAX)).i64_gt_u().br_if(fail);
        code.local_get(self.wide).i32_wrap_i64().local_set(self.index_local);
    }

    /// Reads item `index` of a vector inline, or calls intrinsic `op` for any other value, index or vector kind.
    fn vector_ref(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, vector: u32, index: u32, into: u32) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.small_index(code, index, 0);
        self.convention.paths.is_vector_object(code, vector);
        code.i32_eqz().br_if(0);
        self.convention.paths.vector_count(code, vector);
        code.local_get(self.index_local).i32_le_u().br_if(0);
        self.convention.paths.vector_item(code, vector, self.index_local);
        code.local_set(into).br(1).end();
        self.slow_call(code, op, &[vector, index]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Stores item `index` of a mutable vector inline, or calls intrinsic `op` for any other value, index or vector kind.
    fn vector_set(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, vector: u32, index: u32, new: u32, into: u32) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.small_index(code, index, 0);
        self.convention.paths.is_object(code, vector, VECTOR);
        code.i32_eqz().br_if(0);
        self.convention.paths.vector_count(code, vector);
        code.local_get(self.index_local).i32_le_u().br_if(0);
        self.convention.paths.store_vector_item(code, vector, self.index_local, new, self.barrier());
        code.i64_const(Value::VOID.to_bits() as i64).local_set(into).br(1).end();
        self.slow_call(code, op, &[vector, index, new]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Reads the length of a vector inline, or calls intrinsic `op` for any other value.
    fn vector_length(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, vector: u32, into: u32) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.convention.paths.is_vector_object(code, vector);
        code.i32_eqz().br_if(0);
        self.convention.paths.vector_count(code, vector);
        code.i64_extend_i32_u().i64_const(1).i64_shl().local_set(into).br(1).end();
        self.slow_call(code, op, &[vector]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Reads the value of the constant key in `key` from `table` through an inline cache cell of this site, or `default` if
    /// the table has no such key. Without a default that is `#nil`, or an error if the table is strict. See
    /// `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
    fn table_ref(&mut self, code: &mut InstructionSink<'_>, table: u32, key: u32, default: Option<u32>, into: u32) {
        let cell = self.next_cell();
        let read = self.helper(Helper::Path(ragwort_wasm_inline::Helper::TableRead)).expect("a helper of three values");
        let helpers = TableHelpers { read, get: self.helper(Helper::kept(Import::TableGetHinted, self.keep.len())) };
        let view = self.view(code, table);
        self.convention.paths.table_ref_hinted(code, table, key, self.plan.cells, cell, view, &self.keep, helpers);
        self.view = None;
        code.local_set(into);
        code.local_get(into).i64_const(ragwort_wasm_layout::ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        self.convention.paths.last_error(code);
        code.i32_const(ERR_NOT_FOUND).i32_eq();
        if let Some(default) = default {
            self.convention.paths.last_error(code);
            code.i32_const(ERR_NO_FIELD).i32_eq().i32_or().if_(BlockType::Empty);
            code.local_get(default).local_set(into);
        } else {
            code.if_(BlockType::Empty);
            code.i64_const(Value::NIL.to_bits() as i64).local_set(into);
        }
        code.end().end();
        self.raise_on_error(code, into);
    }

    /// Returns the locals of view `number`.
    fn view_locals(&self, number: u32) -> TableView {
        let first = self.first_view;
        let views = self.values.views.count;
        TableView { shape: first + number, owner: first + views + number, items: first + 2 * views + number, count: first + 3 * views + number }
    }

    /// Returns the view of `table` for the access being emitted, after the code that makes it if the access is the first one.
    fn view(&self, code: &mut InstructionSink<'_>, table: u32) -> TableView {
        let Use { number, known, .. } = self.view.expect("each access to a constant key has a view");
        let view = self.view_locals(number);
        if !known {
            self.convention.paths.view_table(code, table, view);
        }
        view
    }

    /// Makes those views fail that code after the access can use and that are not right any more. The access may have added a key, most likely to its own table,
    /// but other views can be of the same one.
    fn check_views(&self, code: &mut InstructionSink<'_>) {
        let Some(Use { number: own, live, .. }) = self.view else { return };
        for number in (0..self.values.views.count).filter(|number| live >> number & 1 == 1) {
            let view = self.view_locals(number);
            if number != own
                && let Some(check) = self.helper(Helper::Path(ragwort_wasm_inline::Helper::ViewShape))
            {
                code.local_get(view.owner).local_get(view.shape).call(check).local_set(view.shape);
            } else {
                self.convention.paths.forget_view(code, view);
            }
        }
    }

    /// Writes `new` to the constant key in `key` of `table` through an inline cache cell of this site. Emits nothing and returns `false`
    /// if the site keeps too many values for a helper. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
    fn table_set(&mut self, code: &mut InstructionSink<'_>, table: u32, key: u32, new: u32, into: u32) -> bool {
        let args = [table, key, new];
        let Some(helpers) = self.cell_helpers(ragwort_wasm_inline::Helper::TableWrite, Import::TableSetHinted, args.len()) else { return false };
        let view = self.view(code, table);
        let cell = self.next_cell();
        code.block(BlockType::Empty);
        self.convention.paths.write_viewed(code, view, self.plan.cells, cell, new, self.barrier());
        code.i64_const(Value::VOID.to_bits() as i64).local_set(into).br(1).end();
        code.block(BlockType::Empty);
        for local in args {
            code.local_get(local);
        }
        self.cell_address(code, cell);
        code.call(helpers.inline);
        self.call_unless_done(code, helpers, cell, &args, into);
        self.check_views(code);
        self.view = None;
        code.end();
        true
    }

    /// Returns the helpers of an access through a cell that passes `args` arguments to the import `call`, or `None` if the site keeps
    /// too many values for them.
    fn cell_helpers(&self, inline: ragwort_wasm_inline::Helper, call: Import, args: usize) -> Option<CellHelpers> {
        let call = self.helper(Helper::Path(ragwort_wasm_inline::Helper::Hinted(call, self.keep.len() + args)))?;
        let inline = self.helper(Helper::Path(inline))?;
        Some(CellHelpers { inline, call })
    }

    /// Returns the byte offset of a new cell of this site.
    fn next_cell(&mut self) -> u32 {
        let cell = (self.first_cell + self.cells) * HINT_CELL_BYTES;
        self.cells += 1;
        cell
    }

    /// Pushes the address of the cell at byte offset `cell`, as a helper takes it.
    fn cell_address(&self, code: &mut InstructionSink<'_>, cell: u32) {
        code.global_get(self.plan.cells).i32_const(cell as i32).i32_add().i64_extend_i32_u();
    }

    /// Ends the block of an access through a cell, whose result is on the stack. If that is `Value::BROKEN`, the runtime does the access on
    /// `args`. Puts the result into `into`, or raises.
    fn call_unless_done(&self, code: &mut InstructionSink<'_>, helpers: CellHelpers, cell: u32, args: &[u32], into: u32) {
        code.local_tee(self.wide).i64_const(ragwort_wasm_layout::BROKEN as i64).i64_ne().br_if(0);
        for local in self.keep.iter().chain(args) {
            code.local_get(*local);
        }
        self.cell_address(code, cell);
        code.call(helpers.call).local_set(self.wide).end();
        code.local_get(self.wide).local_set(into);
        self.raise_on_error(code, into);
    }

    /// Turns a character into the fixnum of its code point inline, or calls intrinsic `op` when `value` is no character. A
    /// character is a constant whose ID has the character flag set and holds the code point below it.
    fn char_to_integer(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, value: u32, into: u32) {
        // The character U+0000: the constant tag in the low half and the character flag in the high half.
        let base = Value::char('\0').to_bits();
        let mask = base & !0xFFFF_FFFF | 0xFFFF_FFFF;
        code.block(BlockType::Empty).block(BlockType::Empty);
        code.local_get(value).i64_const(mask as i64).i64_and().i64_const(base as i64).i64_ne().br_if(0);
        // Taking the base away leaves the code point in the high half; shifting it down by 31 makes it a fixnum.
        code.local_get(value).i64_const(base as i64).i64_sub().i64_const(31).i64_shr_u().local_set(into).br(1).end();
        self.slow_call(code, op, &[value]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Compares two fixnums inline, or calls intrinsic `op` when either is no fixnum.
    fn compare(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, compare: Compare, first: u32, second: u32, into: u32) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        code.local_get(first).local_get(second).i64_or().i64_const(1).i64_and().i32_wrap_i64().br_if(0);
        code.i64_const(Value::TRUE.to_bits() as i64).i64_const(Value::FALSE.to_bits() as i64);
        compare.emit(code, first, second);
        code.select().local_set(into).br(1).end();
        self.float(code, compare.float(), &[first, second], into);
        self.slow_call(code, op, &[first, second]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Like [`Emitter::compare`], but leaves the innermost block if the comparison fails, and the one around it if it holds. Only a comparison that is
    /// not done inline makes a boolean, in `into`.
    fn compare_and_leave(&mut self, code: &mut InstructionSink<'_>, op: Intrinsic, compare: Compare, first: u32, second: u32, into: u32) {
        code.block(BlockType::Empty);
        code.local_get(first).local_get(second).i64_or().i64_const(1).i64_and().i32_wrap_i64().br_if(0);
        compare.emit(code, first, second);
        code.br_if(2).br(1).end();
        code.block(BlockType::Empty);
        self.float(code, compare.float(), &[first, second], into);
        self.slow_call(code, op, &[first, second]);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
        self.convention.paths.is_false(code, into);
        code.br_if(0).br(1);
    }

    /// Computes `op` on unboxed values.
    fn unboxed(&self, code: &mut InstructionSink<'_>, op: UnboxedOp, args: &[Val], dst: u32) {
        for arg in args {
            code.local_get(self.local(*arg));
        }
        match op {
            UnboxedOp::I64Add => code.i64_add(),
            UnboxedOp::I64Sub => code.i64_sub(),
            UnboxedOp::I64Mul => code.i64_mul(),
            UnboxedOp::I64BitAnd => code.i64_and(),
            UnboxedOp::I64Eq => code.i64_eq(),
            UnboxedOp::I64Lt => code.i64_lt_s(),
            UnboxedOp::I64Le => code.i64_le_s(),
            UnboxedOp::I64Gt => code.i64_gt_s(),
            UnboxedOp::I64Ge => code.i64_ge_s(),
            UnboxedOp::F64Add => code.f64_add(),
            UnboxedOp::F64Sub => code.f64_sub(),
            UnboxedOp::F64Mul => code.f64_mul(),
            UnboxedOp::F64Div => code.f64_div(),
            UnboxedOp::F64Eq => code.f64_eq(),
            UnboxedOp::F64Lt => code.f64_lt(),
            UnboxedOp::F64Le => code.f64_le(),
            UnboxedOp::F64Gt => code.f64_gt(),
            UnboxedOp::F64Ge => code.f64_ge(),
            UnboxedOp::BoolNot => code.i32_eqz(),
            UnboxedOp::I64ToF64 => code.f64_convert_i64_s(),
        };
        code.local_set(dst);
    }

    /// Pushes the tagged value for `value`, which is no unboxed flonum.
    fn push_tagged(&self, code: &mut InstructionSink<'_>, value: Val) {
        let local = self.local(value);
        match self.function.rep(value) {
            Rep::Tagged | Rep::F64 => _ = code.local_get(local),
            Rep::I64 => _ = code.local_get(local).i64_const(1).i64_shl(),
            Rep::Bool => {
                self.boolean(code, local);
                code.local_get(local).select();
            }
        }
    }

    /// Puts the flonum for the `f64` in local `float` into local `into`. Few flonums need the runtime, which can start a collection.
    fn box_flonum(&mut self, code: &mut InstructionSink<'_>, float: u32, into: u32) {
        let pack = self.helper(Helper::PackFlonum).expect("it takes one value");
        code.local_get(float).i64_reinterpret_f64().call(pack).local_tee(into);
        code.i64_const(ragwort_wasm_layout::BROKEN as i64).i64_eq().if_(BlockType::Empty);
        self.convention.paths.keep(code, &self.keep);
        self.convention.paths.make_flonum(code, float);
        self.convention.paths.release(code, &self.keep);
        code.local_set(into);
        self.raise_on_error(code, into);
        code.end();
    }

    /// Puts the `f64` of the flonum in local `value` into local `into`.
    fn unbox_flonum(&self, code: &mut InstructionSink<'_>, value: u32, into: u32) {
        let unpack = self.helper(Helper::UnpackFlonum).expect("it takes one value");
        self.convention.paths.unbox_flonum(code, value, unpack);
        code.local_set(into);
    }

    /// Puts the unboxed parameters of the region back into the locals that took them, for a pause.
    fn box_params(&mut self, code: &mut InstructionSink<'_>) {
        let unboxed = self.unboxed_params.clone();
        let mut tagged: Vec<u32> = (0..self.params).filter(|param| !unboxed.iter().any(|(taken, _)| taken == param)).collect();
        // Making a flonum can start a collection, which must not see an old value. So the values that take no memory come first.
        for &(param, value) in &unboxed {
            if self.function.rep(value) != Rep::F64 {
                self.push_tagged(code, value);
                code.local_set(param);
                tagged.push(param);
            }
        }
        let kept = std::mem::replace(&mut self.keep, tagged);
        for &(param, value) in &unboxed {
            if self.function.rep(value) == Rep::F64 {
                self.box_flonum(code, self.local(value), param);
                self.keep.push(param);
            }
        }
        self.keep = kept;
    }

    /// Returns the most flonums that a jump from the region to another one passes unboxed values for.
    fn edge_floats(function: &Function<'_, '_>, flow: &Flow, head: u32) -> u32 {
        if !function.has_unboxed() {
            return 0;
        }
        let mut most = 0;
        for &member in &flow.members[head as usize] {
            let node = flow.nodes[member as usize];
            let end = &function.blocks[node.block as usize].end;
            let mut targets = Vec::new();
            let mut args: &[Val] = &[];
            match node.stop {
                Stop::Cut { next } => targets.push(next),
                Stop::End => {
                    targets.extend(end.successors().map(|to| flow.entry_node[to.0 as usize]));
                    if let End::Jump(_, passed) = end {
                        args = passed;
                    }
                }
                Stop::Call { .. } => {}
            }
            for target in targets {
                if flow.is_head[target as usize] && target != head {
                    let values = args.iter().chain(&flow.live_in[target as usize]);
                    most = most.max(values.filter(|value| function.rep(**value) == Rep::F64).count() as u32);
                }
            }
        }
        most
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

impl Compare {
    fn of(intrinsic: Intrinsic) -> Option<Compare> {
        match intrinsic {
            Intrinsic::NumEq => Some(Compare::Eq),
            Intrinsic::Lt => Some(Compare::Lt),
            Intrinsic::Gt => Some(Compare::Gt),
            Intrinsic::Le => Some(Compare::Le),
            Intrinsic::Ge => Some(Compare::Ge),
            _ => None,
        }
    }

    /// Pushes whether the comparison holds for two fixnums, as an `i32`.
    fn emit(self, code: &mut InstructionSink<'_>, first: u32, second: u32) {
        code.local_get(first).local_get(second);
        match self {
            Compare::Eq => code.i64_eq(),
            Compare::Lt => code.i64_lt_s(),
            Compare::Gt => code.i64_gt_s(),
            Compare::Le => code.i64_le_s(),
            Compare::Ge => code.i64_ge_s(),
        };
    }

    fn float(self) -> FloatOp {
        match self {
            Compare::Eq => FloatOp::Eq,
            Compare::Lt => FloatOp::Lt,
            Compare::Gt => FloatOp::Gt,
            Compare::Le => FloatOp::Le,
            Compare::Ge => FloatOp::Ge,
        }
    }
}

/// How compiled code computes an intrinsic on numbers without the runtime: on fixnums, and if one is a flonum.
#[derive(Clone, Copy)]
struct Arithmetic {
    fixnums: Option<FixnumOp>,
    floats: Option<FloatOp>,
}

impl Arithmetic {
    /// Returns how to compute `intrinsic` with `count` arguments. Comparisons have code of their own.
    fn of(intrinsic: Intrinsic, count: usize) -> Option<Arithmetic> {
        let (fixnums, floats) = match (intrinsic, count) {
            (Intrinsic::Add, 2) => (Some(FixnumOp::Add), Some(FloatOp::Add)),
            (Intrinsic::Sub, 2) => (Some(FixnumOp::Sub), Some(FloatOp::Sub)),
            (Intrinsic::Mul, 2) => (Some(FixnumOp::Mul), Some(FloatOp::Mul)),
            (Intrinsic::Div, 2) => (None, Some(FloatOp::Div)),
            (Intrinsic::Sub, 1) => (Some(FixnumOp::Negate), Some(FloatOp::Negate)),
            (Intrinsic::Abs, 1) => (Some(FixnumOp::Abs), Some(FloatOp::Abs)),
            (Intrinsic::Max, 2) => (Some(FixnumOp::Max), Some(FloatOp::Max)),
            (Intrinsic::Min, 2) => (Some(FixnumOp::Min), Some(FloatOp::Min)),
            (Intrinsic::Floor, 1) => (Some(FixnumOp::Same), Some(FloatOp::Floor)),
            (Intrinsic::Ceiling, 1) => (Some(FixnumOp::Same), Some(FloatOp::Ceiling)),
            (Intrinsic::Truncate, 1) => (Some(FixnumOp::Same), Some(FloatOp::Truncate)),
            (Intrinsic::Round, 1) => (Some(FixnumOp::Same), Some(FloatOp::Round)),
            (Intrinsic::Exact, 1) => (Some(FixnumOp::Same), Some(FloatOp::Exact)),
            (Intrinsic::Inexact, 1) => (None, Some(FloatOp::Inexact)),
            (Intrinsic::Sqrt, 1) => (None, Some(FloatOp::Sqrt)),
            (Intrinsic::Quotient, 2) => (Some(FixnumOp::Quotient), None),
            (Intrinsic::Remainder, 2) => (Some(FixnumOp::Remainder), None),
            (Intrinsic::Modulo, 2) => (Some(FixnumOp::Modulo), None),
            (Intrinsic::FloorQuotient, 2) => (Some(FixnumOp::FloorQuotient), None),
            (Intrinsic::BitwiseAnd, 2) => (Some(FixnumOp::And), None),
            (Intrinsic::BitwiseIor, 2) => (Some(FixnumOp::Or), None),
            (Intrinsic::BitwiseXor, 2) => (Some(FixnumOp::Xor), None),
            (Intrinsic::BitwiseNot, 1) => (Some(FixnumOp::Not), None),
            (Intrinsic::ArithmeticShift, 2) => (Some(FixnumOp::Shift), None),
            _ => return None,
        };
        Some(Arithmetic { fixnums, floats })
    }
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
