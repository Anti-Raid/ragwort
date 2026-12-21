//! The Wasm function of one region (see [`super::flow`]), emitted with structured control flow after Ramsey's "Beyond
//! Relooper": a region is a loop around an acyclic graph, so each block with two predecessors follows a `block` that
//! edges into it leave, and the rest of the code nests in its dominator. An explicit stack of actions does the walk, so
//! deep code needs no deep native stack.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use ragwort_common_compiler::l5::{Block, BlockData, Captured, End, Function, Inst, Keys, Val};
use ragwort_common_compiler::{CompileError, Prim, SlotOp, ir};
use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::{Fault, MachineOp, Request};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::layout::{INLINE_STRING_TAG, TAG_MASK};
use ragwort_wasm_inline::Import;
use ragwort_wasm_layout::{
    ContinuationKind, ERR_NOT_FOUND, ERROR_SENTINEL, HINT_CELL_BYTES, HINT_CELLS_MAX, HOST_CALL, HOST_RAISE, HOST_VALUE, HOST_YIELD,
    ObjectLayout, PAIR, PAIR_HEAD, PAIR_TAIL, PROGRAM_CONSTANTS, PROGRAM_MODULE, RecordKind, VECTOR, WASM_COROUTINE, WASM_COROUTINE_STATE,
    WINDOW_BASE, WINDOW_END, WINDOW_SP, WINDOW_VALUE, WINDOW_VALUES, WINDOW_WINDERS,
    objects::{WasmContinuation, WasmWinder},
};
use wasm_encoder::{BlockType, InstructionSink, MemArg, MemArgTarget, ValType};

use super::flow::{Flow, Stop, end_uses, inst_uses};
use super::{Constants, Extra, HOST_CALL_IMPORT, Plan, READ_LAST_ERROR, check_locals, entry_params, is_listed, is_object};
use crate::{Control, Convention, NATIVE_RAISE, Record, Scratch};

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
    /// In a cell, as a raise makes the site entry it gives only when the emitter writes the raise.
    constants: RefCell<&'e mut Constants<'gc>>,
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
    /// The address of the program vector's header, which the region reads once it has the vector.
    program_at: u32,
    status: u32,
    labels: Vec<Label>,
    actions: Vec<Action>,
    /// One more than the highest module slot that the region uses.
    slots: u32,
    locals: Vec<(u32, ValType)>,
    /// The constant that each value holds, for a value that an `Inst::Const` of the function defines.
    constant_of: HashMap<u32, Value<'gc>>,
    /// The local of the trailing argument list parameter when `head == 0` and extra parameters must be unpacked from it.
    tail_list: Option<u32>,
    /// Which SSA values are read anywhere in the function (for unused non-tail `(values ...)`).
    used: Vec<bool>,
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
        flow: &'e Flow,
        index: usize,
        head: u32,
        first_cell: u32,
        native: bool,
    ) -> Result<Emitter<'e, 'a, 'gc>, CompileError> {
        let mut local_of = vec![u32::MAX; function.values as usize];
        let mut next = 0;
        let mut tail_list = None;
        let mut extra_params: &[Val] = &[];
        let mut extra_rest: Option<Val> = None;
        if head == 0 {
            local_of[function.this.0 as usize] = next;
            next += 1;
            if is_listed(function) {
                let positional = entry_params(function) - 2;
                for param in &function.params[..positional] {
                    local_of[param.0 as usize] = next;
                    next += 1;
                }
                let list_local = next;
                next += 1;
                if function.params.len() == positional {
                    if let Some(rest) = function.rest {
                        local_of[rest.0 as usize] = list_local;
                    }
                } else {
                    tail_list = Some(list_local);
                    extra_params = &function.params[positional..];
                    extra_rest = function.rest;
                }
            } else {
                for param in function.params.iter() {
                    local_of[param.0 as usize] = next;
                    next += 1;
                }
            }
        } else {
            for param in flow.node_params(function, head) {
                local_of[param.0 as usize] = next;
                next += 1;
            }
            for value in &flow.live_in[head as usize] {
                local_of[value.0 as usize] = next;
                next += 1;
            }
        }
        let params = next;
        for param in extra_params {
            local_of[param.0 as usize] = next;
            next += 1;
        }
        if let Some(rest) = extra_rest {
            local_of[rest.0 as usize] = next;
            next += 1;
        }
        for &node in &flow.order {
            if flow.region[node as usize] != head {
                continue;
            }
            let info = flow.nodes[node as usize];
            let data = &function.blocks[info.block as usize];
            if node != head {
                for param in flow.node_params(function, node) {
                    local_of[param.0 as usize] = next;
                    next += 1;
                }
            }
            for inst in &data.insts[info.start..info.end] {
                for value in inst.defs() {
                    local_of[value.0 as usize] = next;
                    next += 1;
                }
            }
        }
        let mut constant_of = HashMap::new();
        let mut used = vec![false; function.values as usize];
        let mut seen = Vec::new();
        for data in function.blocks.iter() {
            for inst in data.insts.iter() {
                if let Inst::Const(dst, value) = inst {
                    constant_of.insert(dst.0, *value);
                }
                seen.clear();
                inst_uses(inst, function.this, &mut seen);
                for value in &seen {
                    used[value.0 as usize] = true;
                }
            }
            seen.clear();
            end_uses(&data.end, &mut seen);
            for value in &seen {
                used[value.0 as usize] = true;
            }
        }
        let values = next - params;
        let program = next;
        let scratch_first = program + 6;
        check_locals(scratch_first as usize + 5)?;
        let locals = vec![(values + 3, ValType::I64), (3, ValType::I32), Scratch::LOCALS[0], Scratch::LOCALS[1]];
        Ok(Emitter {
            mc,
            convention: Convention { native, ..convention.with_scratch(scratch_first) },
            plan,
            constants: RefCell::new(constants),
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
            program_at: program + 5,
            labels: Vec::new(),
            actions: Vec::new(),
            slots: 0,
            locals,
            constant_of,
            tail_list,
            used,
            first_cell,
            cells: 0,
            current_guard: None,
            keep: Vec::new(),
            origins,
            site: None,
            failed: Cell::new(None),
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

    /// Returns the locals of `values`, once each, but those of `defined` and of constants. A constant needs no keeping:
    /// it is no object, or the program vector holds it.
    fn kept(&self, values: &[Val], defined: &[Val]) -> Result<Vec<u32>, CompileError> {
        let mut kept = Vec::with_capacity(values.len());
        for value in values {
            if defined.contains(value) || self.constant_of.contains_key(&value.0) {
                continue;
            }
            let local = self.local(*value);
            if local == u32::MAX {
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
        let mut wasm = wasm_encoder::Function::new(self.locals.clone());
        let mut code = wasm.instructions();
        self.load_program(&mut code);
        let loops = self.flow.loops[self.head as usize];
        if loops {
            code.loop_(BlockType::Empty);
            self.labels.push(Label::Loop(self.head));
        }
        let work = self.flow.work[self.head as usize];
        if work > 0 {
            let live: Vec<u32> = (0..self.params).collect();
            let resume = self.plan.resumes[self.index][&self.head];
            self.convention.charge(&mut code, work, resume, &live);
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
        Ok(wasm)
    }

    /// Loads the program vector from its root slot, the address of its header, and the module from it.
    fn load_program(&mut self, code: &mut InstructionSink<'_>) {
        code.global_get(self.plan.roots).i32_load(self.memarg32(0));
        code.global_get(self.plan.program).i32_add().i64_load(self.memarg64(0)).local_set(self.program);
        self.convention.paths.object_address(code, self.program);
        code.local_set(self.program_at);
        self.program_item(code, PROGRAM_MODULE);
        code.local_set(self.module);
    }

    /// Pushes item `item` of the program vector. The loader makes the vector with every item that the code reads, and the
    /// form's `init` checks its type and length once, so the read is a plain load
    /// (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18).
    fn program_item(&self, code: &mut InstructionSink<'_>, item: u32) {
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
        if let End::Jump(_, args) = &function.blocks[from_block as usize].end {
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
        for param in self.flow.node_params(function, to).iter().rev() {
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
    /// body, so `gc_raise` / `gc_raise_fault` lands in the guard without leaving orphaned records on the stack.
    fn push_guard_records(&self, code: &mut InstructionSink<'_>) {
        let Some(guard) = self.current_guard else { return };
        if let Some(slot) = self.plan.guard_self[self.index][guard as usize] {
            let handler_node = self.flow.entry_node[self.function.guards[guard as usize].handler.0 as usize];
            let live: Vec<u32> = self.flow.live_in[handler_node as usize].iter().map(|&v| self.local(v)).collect();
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

    /// Tail-calls the module's raise helper with this site and `status`, when the raise needs nothing of the region: it is
    /// outside a guard, so it pushes no records, and the function is not native. Returns whether it did.
    fn raise_by_helper(&self, code: &mut InstructionSink<'_>, status: i64) -> bool {
        if self.current_guard.is_some() || self.convention.native {
            return false;
        }
        let item = match self.site_position() {
            Some(position) => i64::from(PROGRAM_CONSTANTS + position),
            None => -1,
        };
        code.local_get(self.program).i64_const(item).i64_const(status).return_call(self.plan.raise);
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
        code.local_get(self.program).i32_const((PROGRAM_CONSTANTS + position) as i32).call(Extra::RaiseSite.index()).drop();
    }

    /// Raises if `local` holds `ERROR_SENTINEL`, saving `last_error` before pushing any guard records (since
    /// `gc_stack_grow` clears `last_error`).
    fn raise_on_error(&self, code: &mut InstructionSink<'_>, local: u32) {
        code.local_get(local).i64_const(ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        if self.raise_by_helper(code, READ_LAST_ERROR) {
            code.end();
            return;
        }
        // The status is read first: every export call, `gc_raise_site` too, clears the last-error word.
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

    /// Emits the instructions of `node` and its stop (call or block end).
    fn body(&mut self, code: &mut InstructionSink<'_>, node: u32) -> Result<(), CompileError> {
        let function = self.function;
        let info = self.flow.nodes[node as usize];
        let data = &function.blocks[info.block as usize];
        self.current_guard = data.guard;
        let (after, out) = self.flow.live_after(self.mc, function, node)?;
        for at in info.start..info.end {
            let inst = &data.insts[at];
            self.keep = self.kept(&after[at - info.start], inst.defs())?;
            if !matches!(inst, Inst::Const(..) | Inst::Upvalue(..)) {
                self.set_site(data.sites.get(at).copied().unwrap_or(0));
            }
            match inst {
                Inst::Call { .. } | Inst::Take { .. } => self.native_call(code, data, at)?,
                inst => self.inst(code, inst)?,
            }
        }
        // A call stop's record holds the values live after it, so its own code keeps only what it reads.
        let mut stop_values = Vec::new();
        match info.stop {
            Stop::Call { inst, .. } => inst_uses(&data.insts[inst], function.this, &mut stop_values),
            Stop::End => {
                stop_values = out;
                end_uses(&data.end, &mut stop_values);
            }
        }
        self.keep = self.kept(&stop_values, &[])?;
        let stop_site = match info.stop {
            Stop::Call { inst, .. } => data.sites.get(inst).copied().unwrap_or(0),
            Stop::End => data.end_site,
        };
        if !matches!(data.end, End::Jump(..) | End::Branch { .. }) || matches!(info.stop, Stop::Call { .. }) {
            self.set_site(stop_site);
        }
        match info.stop {
            Stop::Call { inst, next } => self.call_stop(code, &data.insts[inst], next)?,
            Stop::End => match &data.end {
                End::Jump(to, _) => self.edge(code, node, self.flow.entry_node[to.0 as usize]),
                End::Guard { body, .. } => self.edge(code, node, self.flow.entry_node[body.0 as usize]),
                End::Branch { test, then, other } => {
                    let then_node = self.flow.entry_node[then.0 as usize];
                    let other_node = self.flow.entry_node[other.0 as usize];
                    if then_node == other_node {
                        self.edge(code, node, then_node);
                    } else {
                        self.convention.paths.is_false(code, self.local(*test));
                        code.i32_eqz().if_(BlockType::Empty);
                        self.labels.push(Label::Plain);
                        self.actions.push(Action::End);
                        self.actions.push(Action::Edge { from: node, to: other_node });
                        self.actions.push(Action::Else);
                        self.actions.push(Action::Edge { from: node, to: then_node });
                    }
                }
                End::Switch { index, keys, targets, default } => self.switch(code, node, *index, keys, targets, *default)?,
                End::Return(value) | End::ReturnAll(value) => self.convention.return_value(code, self.local(*value)),
                End::TailCall { f, args } => {
                    self.convention.mark_tail(code);
                    self.tail_call(code, *f, args);
                }
                End::TailPrim { prim: Prim::Intrinsic(Intrinsic::Values), args, spread } => self.tail_values(code, args, *spread),
                End::TailPrim { prim: Prim::Request(request), args, spread } => {
                    if matches!(request, Request::Apply | Request::WithMark | Request::CallCc | Request::CallEc | Request::CallOneShot) {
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
        let record = Record { resume, kind: RecordKind::Call, marked };
        self.convention.push_record(code, record, &live);
        // `record` is now on the stack and registered with `gc_add_guard` if guarded, so subsequent faults/raises land on it.
        let saved_guard = self.current_guard.take();
        let result = match inst {
            Inst::Call { f, args, .. } | Inst::Take { f, args, .. } => {
                self.tail_call(code, *f, args);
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

    /// Emits a tail call to procedure `f` with `args`: straight to the entry of a known callee, else through
    /// [`Convention::call_procedure`].
    fn tail_call(&self, code: &mut InstructionSink<'_>, f: Val, args: &[Val]) {
        if let Some((callee, positional)) = self.plan.known.direct(self.index, f, args.len()) {
            self.push_arguments(code, f, args, positional);
            code.return_call(self.plan.regions[callee as usize][&0]);
            return;
        }
        let mut locals = Vec::with_capacity(args.len());
        for arg in args {
            locals.push(self.local(*arg));
        }
        self.convention.call_procedure(code, self.local(f), &locals);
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
        let Some(native) = self.plan.natives[callee as usize] else { return Err(CompileError::InvalidIrFound("a native call of a function with no native variant")) };
        let (Inst::Call { f, args, .. } | Inst::Take { f, args, .. }) = inst else { return Err(CompileError::InvalidIrFound("a native call that is no call")) };
        let result = self.wide;
        // The callee may collect, and the values that this function still needs are only in its locals.
        self.convention.paths.keep(code, &self.keep);
        self.push_arguments(code, *f, args, positional);
        code.call(native);
        self.convention.paths.release(code, &self.keep);
        code.local_set(result);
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
                let returned_all = index + 1 == block.insts.len() && matches!(block.end, End::ReturnAll(value) if value == *dst);
                if self.used[dst.0 as usize] && !returned_all {
                    code.local_get(result).i64_const(Value::VALUES.to_bits() as i64).i64_eq().if_(BlockType::Empty);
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

    /// Binds `dsts` to the values in `result`, which must be exactly as many, as the resume of an `Inst::Take` does.
    fn take(&self, code: &mut InstructionSink<'_>, result: u32, dsts: &[Val]) {
        let values = Value::VALUES.to_bits() as i64;
        let null = Value::NULL.to_bits() as i64;
        if let [only] = dsts {
            code.local_get(result).i64_const(values).i64_eq().if_(BlockType::Empty);
            self.raise_fault(code, Fault::Arity);
            code.end();
            code.local_get(result).local_set(self.local(*only));
            return;
        }
        code.local_get(result).i64_const(values).i64_ne().if_(BlockType::Empty);
        self.raise_fault(code, Fault::Arity);
        code.end();
        code.global_get(self.convention.paths.window).i64_load(self.memarg64(u64::from(WINDOW_VALUES))).local_set(result);
        for dst in dsts {
            self.convention.paths.is_pair(code, result);
            code.i32_eqz().if_(BlockType::Empty);
            self.raise_fault(code, Fault::Arity);
            code.end();
            self.convention.paths.car(code, result);
            code.local_set(self.local(*dst));
            self.convention.paths.cdr(code, result);
            code.local_set(result);
        }
        code.local_get(result).i64_const(null).i64_ne().if_(BlockType::Empty);
        self.raise_fault(code, Fault::Arity);
        code.end();
    }

    /// Emits a host call (`Prim::Host`): uses the typed `ragwort.host/<name>` import when declared for exact arity
    /// and `!spread`, otherwise passes arguments on the running segment through `ragwort.host_call`.
    ///
    /// For non-tail calls `call_stop` has already pushed the continuation record, so `HOST_VALUE`, `HOST_RAISE`,
    /// `HOST_CALL`, `HOST_YIELD`, and `HOST_FAULT` all return or transfer control cleanly through the convention.
    fn host_call(&self, code: &mut InstructionSink<'_>, index: u16, args: &[Val], spread: bool, tail: bool) {
        let second = self.convention.scratch.value;
        if !spread
            && let Some(&(func_idx, arity)) = self.plan.typed_hosts.get(&index)
            && args.len() == arity as usize
        {
            for &arg in args {
                code.local_get(self.local(arg));
            }
            code.call(func_idx);
            code.local_set(second).local_set(self.wide).local_set(self.status);
            self.host_dispatch_reply(code, second, tail);
            return;
        }

        // Untyped segment path (`ragwort.host_call(index, base_slot, count) -> status`).
        let bytes = (args.len() * 8) as i32;
        let scratch = self.convention.paths.scratch;
        let window = self.convention.paths.window;
        code.global_get(window).i32_load(self.memarg32(u64::from(WINDOW_SP))).local_set(scratch);
        if !args.is_empty() {
            code.local_get(scratch)
                .i32_const(bytes)
                .i32_add()
                .global_get(window)
                .i32_load(self.memarg32(u64::from(WINDOW_END)))
                .i32_gt_u();
            code.if_(BlockType::Empty);
            code.i32_const(args.len() as i32)
                .call(self.convention.paths.imports[Import::StackGrow as usize])
                .local_set(self.status);
            self.raise_on_negative(code, self.status);
            code.global_get(window).i32_load(self.memarg32(u64::from(WINDOW_SP))).local_set(scratch);
            code.end();
        }
        // Record `base_slot = (sp - base) >> 3` in `index_local` (survives segment growth).
        code.local_get(scratch)
            .global_get(window)
            .i32_load(self.memarg32(u64::from(WINDOW_BASE)))
            .i32_sub()
            .i32_const(3)
            .i32_shr_u()
            .local_set(self.index_local);
        for (position, arg) in (0..).zip(args) {
            code.local_get(scratch).local_get(self.local(*arg)).i64_store(self.memarg64(position * 8));
        }
        code.global_get(window)
            .local_get(scratch)
            .i32_const(bytes)
            .i32_add()
            .i32_store(self.memarg32(u64::from(WINDOW_SP)));
        if spread {
            code.i32_const(args.len() as i32).call(Extra::StackSpread.index()).local_set(self.status);
            code.local_get(self.status).i32_const(0).i32_lt_s().if_(BlockType::Empty);
            // Restore `sp` to `base_slot` before raising `ImproperList` (`i32::MIN`) or a fatal error.
            code.global_get(window)
                .global_get(window)
                .i32_load(self.memarg32(u64::from(WINDOW_BASE)))
                .local_get(self.index_local)
                .i32_const(3)
                .i32_shl()
                .i32_add()
                .i32_store(self.memarg32(u64::from(WINDOW_SP)));
            code.local_get(self.status).i32_const(i32::MIN).i32_eq().if_(BlockType::Empty);
            if tail {
                self.push_guard_records(code);
            }
            code.i32_const(-1);
            self.convention.control_call(code, Control::RaiseFault);
            code.else_();
            if tail {
                self.push_guard_records(code);
            }
            code.i32_const(0).local_get(self.status).i32_sub();
            self.convention.control_call(code, Control::RaiseFault);
            code.end();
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
        // Read reply slots before lowering `sp`.
        code.local_get(self.status).i32_const(0).i32_ge_s().if_(BlockType::Empty);
        code.local_get(scratch).i64_load(self.memarg64(0)).local_set(self.wide);
        code.local_get(self.status).i32_const(HOST_CALL).i32_eq().if_(BlockType::Empty);
        code.local_get(scratch).i64_load(self.memarg64(8)).local_set(second);
        code.end();
        code.end();
        // Restore `sp = slot_addr` (drops reply slots or untouched argument slots on fault).
        code.global_get(window).local_get(scratch).i32_store(self.memarg32(u64::from(WINDOW_SP)));
        self.host_dispatch_reply(code, second, tail);
    }

    /// Dispatches the result of a host call: `self.status` is `HOST_*`, `self.wide` is the first reply word, and
    /// `second` is the second reply word (for `HOST_CALL`).
    fn host_dispatch_reply(&self, code: &mut InstructionSink<'_>, second: u32, tail: bool) {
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
        code.local_get(self.status).i32_const(HOST_CALL).i32_eq().if_(BlockType::Empty);
        code.local_get(self.wide).local_get(second);
        self.convention.control_call(code, Control::Apply);
        code.end();
        code.local_get(self.status).i32_const(HOST_YIELD).i32_eq().if_(BlockType::Empty);
        code.local_get(self.wide);
        self.convention.control_call(code, Control::CoroutineHostYield);
        code.end();
        // `HOST_FAULT`: `HostDispatch` wrote `-(fault.kind() + 2)` to `last_error`.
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
        match request {
            Request::Apply => self.apply_call(code, args, spread),
            Request::Raise => {
                let [value] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                if !tail {
                    self.note_site(code);
                }
                self.push_guard_records(code);
                code.local_get(self.local(*value));
                self.convention.control_call(code, Control::Raise);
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
                self.tail_call(code, args[2], &args[3..]);
            }
            Request::CallCc | Request::CallEc | Request::CallOneShot => {
                let [procedure] = args else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                let kind = match request {
                    Request::CallCc => ContinuationKind::Full,
                    Request::CallEc => ContinuationKind::Escape,
                    _ => ContinuationKind::OneShot,
                };
                code.i32_const(kind as i32);
                self.convention.call_runtime(code, Control::Capture);
                code.local_set(self.wide);
                self.raise_on_error(code, self.wide);
                self.convention.call_procedure(code, self.local(*procedure), &[self.wide]);
            }
            Request::Receive => {
                if args.len() < 2 {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                }
                let resume = self.plan.receive_resume.ok_or(CompileError::InvalidIrFound("missing receive continuation shim"))?;
                self.convention.push_record(code, Record::call(resume), &[self.local(args[0])]);
                self.tail_call(code, args[1], &args[2..]);
            }
            Request::Collect => {
                let Some((&producer, prod_args)) = args.split_first() else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                if tail {
                    let resume = self.plan.collect_tail_resume.ok_or(CompileError::InvalidIrFound("missing tail collect continuation shim"))?;
                    self.convention.push_record(code, Record::call(resume), &[]);
                }
                self.tail_call(code, producer, prod_args);
            }
            Request::Resume => {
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
            Request::DebugInfo | Request::DebugTraceback => {
                self.debug_request(code, request, args, spread, tail, self.wide);
                if tail {
                    self.convention.return_value(code, self.wide);
                }
            }
            _ => return Err(CompileError::InvalidIrFound("a request that is not a call stop or a tail request")),
        }
        Ok(())
    }

    /// Emits `debug-info` or `debug-traceback` through `gc_debug`, with its arguments below `sp` as `gc_intrinsic` takes
    /// them, into local `into`. A request in tail position that does not spread replaced the frame that made it, so it gives
    /// the runtime no site.
    fn debug_request(&self, code: &mut InstructionSink<'_>, request: Request, args: &[Val], spread: bool, tail: bool, into: u32) {
        let mut kind = 0;
        if request == Request::DebugTraceback {
            kind |= 1;
        }
        if tail {
            kind |= 2;
        }
        if spread {
            kind |= 4;
        }
        let bytes = (args.len() * 8) as i32;
        let scratch = self.convention.paths.scratch;
        let window = self.convention.paths.window;
        self.convention.paths.keep(code, &self.keep);
        code.block(BlockType::Result(ValType::I64));
        code.global_get(window).i32_load(self.memarg32(u64::from(WINDOW_SP))).local_set(scratch);
        code.local_get(scratch).i32_const(bytes).i32_add().global_get(window).i32_load(self.memarg32(u64::from(WINDOW_END))).i32_gt_u();
        code.if_(BlockType::Empty);
        code.i32_const(args.len() as i32).call(self.convention.paths.imports[Import::StackGrow as usize]).i32_const(0).i32_lt_s().if_(BlockType::Empty);
        code.i64_const(ERROR_SENTINEL as i64).br(2).end();
        code.global_get(window).i32_load(self.memarg32(u64::from(WINDOW_SP))).local_set(scratch);
        code.end();
        for (position, arg) in (0..).zip(args) {
            code.local_get(scratch).local_get(self.local(*arg)).i64_store(self.memarg64(position * 8));
        }
        code.global_get(window).local_get(scratch).i32_const(bytes).i32_add().i32_store(self.memarg32(u64::from(WINDOW_SP)));
        code.i32_const(kind).i32_const(args.len() as i32);
        // A spread request in tail position keeps the frame that made it, as the bytecode back end does; another replaces it.
        let position = if !tail || spread {
            self.site_position()
        } else {
            None
        };
        match position {
            Some(position) => {
                self.program_item(code, PROGRAM_CONSTANTS + position);
            }
            None => {
                code.i64_const(Value::FALSE.to_bits() as i64);
            }
        }
        code.call(Extra::Debug.index()).end();
        self.convention.paths.release(code, &self.keep);
        code.local_set(into);
        self.raise_on_error(code, into);
    }

    /// Emits `(apply f a0 .. ak rest)` (or spread `(rg/req/apply apply f a0 .. args_list)`) as a tail call.
    fn apply_call(&self, code: &mut InstructionSink<'_>, args: &[Val], spread: bool) {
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
        if spread {
            code.call(Extra::ApplySpread.index());
            self.convention.control_result(code);
        } else {
            self.convention.control_call(code, Control::Apply);
        }
    }

    /// Packs `vals` (or `leading...` + spread `tail_list`) into `self.wide` (single value or `Value::VALUES` with the
    /// list stored in `Window.values`), validating any spread list via fuel-charged `list?`.
    fn pack_values(&self, code: &mut InstructionSink<'_>, vals: &[Val], spread: bool) {
        if !spread {
            if let [only] = vals {
                code.local_get(self.local(*only)).local_set(self.wide);
                return;
            }
            code.i64_const(Value::NULL.to_bits() as i64).local_set(self.wide);
            self.cons_leading(code, vals);
            self.values_in_window(code);
            return;
        }
        let Some((&tail_list, leading)) = vals.split_last() else {
            self.raise_fault(code, Fault::Arity);
            return;
        };
        self.check_proper_list(code, self.local(tail_list));
        code.local_get(self.local(tail_list)).local_set(self.wide);
        self.cons_leading(code, leading);
        if leading.len() <= 1 {
            self.convention.paths.is_pair(code, self.wide);
            code.if_(BlockType::Result(ValType::I32));
            self.convention.paths.cdr(code, self.wide);
            code.i64_const(Value::NULL.to_bits() as i64).i64_eq();
            code.else_().i32_const(0).end();
            code.if_(BlockType::Empty);
            self.convention.paths.car(code, self.wide);
            code.local_set(self.wide);
            code.else_();
            self.values_in_window(code);
            code.end();
        } else {
            self.values_in_window(code);
        }
    }

    /// Conses the values of `leading` onto the list in `self.wide`, the last first. A cons that fails raises. The conses
    /// keep [`Emitter::keep`], which holds the values not yet in the list.
    fn cons_leading(&self, code: &mut InstructionSink<'_>, leading: &[Val]) {
        if leading.is_empty() {
            return;
        }
        self.convention.paths.keep(code, &self.keep);
        for &arg in leading.iter().rev() {
            code.local_get(self.local(arg)).local_get(self.wide);
            self.convention.call_runtime(code, Control::Cons);
            code.local_set(self.wide);
            self.raise_on_error(code, self.wide);
        }
        if self.keep.is_empty() {
            return;
        }
        code.local_get(self.wide);
        self.convention.paths.release(code, &self.keep);
        code.local_set(self.wide);
        self.raise_on_error(code, self.wide);
    }

    /// Raises `improper-list` unless the local `list` holds a proper list. The check pays for the list's length. Uses `self.wide`.
    fn check_proper_list(&self, code: &mut InstructionSink<'_>, list: u32) {
        self.convention.paths.intrinsic_call(code, u32::from(Intrinsic::IsList as u16), &[list], &self.keep);
        code.local_set(self.wide);
        self.raise_on_error(code, self.wide);
        code.local_get(self.wide).i64_const(Value::FALSE.to_bits() as i64).i64_eq().if_(BlockType::Empty);
        self.raise_fault(code, Fault::ImproperList);
        code.end();
    }

    /// Stores the list of values in `self.wide` at `Window.values`, and sets `self.wide` to `#<values>`, which stands for them.
    fn values_in_window(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.convention.paths.window).local_get(self.wide).i64_store(self.memarg64(u64::from(WINDOW_VALUES)));
        code.i64_const(Value::VALUES.to_bits() as i64).local_set(self.wide);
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
                    self.convention.paths.intrinsic_call(code, u32::from(op as u16), &[value, self.wide], &self.keep);
                    code.local_set(self.wide);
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
                code.local_get(self.local(self.function.this)).i32_const(*upvalue as i32).call(Extra::ClosureGet.index()).local_set(into);
                self.raise_on_error(code, into);
            }
            Inst::Caught { .. } => {}
            Inst::Pin { dst, src } => {
                code.local_get(self.local(*src)).local_set(self.local(*dst));
            }
            Inst::Store { operands: [home, value] } => {
                code.local_get(self.local(*value)).local_set(self.local(*home));
            }
            Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::Values), args, spread: false } => {
                let into = self.local(*dst);
                if let [only] = args.as_slice() {
                    code.local_get(self.local(*only)).local_set(into);
                } else if !self.used[dst.0 as usize] {
                    code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
                } else {
                    self.raise_fault(code, Fault::ValueCount);
                }
            }
            Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::Values), args, spread: true } => {
                let into = self.local(*dst);
                let Some((&tail_list, leading)) = args.split_last() else {
                    self.raise_fault(code, Fault::Arity);
                    return Ok(());
                };
                let tail = self.local(tail_list);
                self.check_proper_list(code, tail);
                if !self.used[dst.0 as usize] {
                    code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
                } else {
                    match leading {
                        [] => {
                            self.convention.paths.is_pair(code, tail);
                            code.if_(BlockType::Result(ValType::I32));
                            self.convention.paths.cdr(code, tail);
                            code.i64_const(Value::NULL.to_bits() as i64).i64_eq();
                            code.else_().i32_const(0).end();
                            code.if_(BlockType::Empty);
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
                self.intrinsic(code, *intrinsic, self.local(*dst), args);
            }
            Inst::Prim { dst, prim: Prim::Slot(op, slot), args, .. } => self.slot(code, *op, *slot, self.local(*dst), args),
            Inst::Prim { dst, prim: Prim::Machine(op), args, .. } => self.machine_op(code, *op, self.local(*dst), args),
            Inst::Prim { prim: Prim::Request(Request::Raise), args, spread: false, .. } => {
                self.request_call(code, Request::Raise, args, false, false)?;
            }
            Inst::Prim { dst, prim: Prim::Request(request @ (Request::DebugInfo | Request::DebugTraceback)), args, spread } => {
                let into = self.local(*dst);
                self.debug_request(code, *request, args, *spread, false, into);
                if self.used[dst.0 as usize] {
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
                        if !self.constant_of.contains_key(&value.0) {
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
                        code.global_get(self.convention.table_base)
                            .local_get(self.wide)
                            .i32_const(made.captures.len() as i32)
                            .call(Extra::MakeCaseClosure.index());
                        self.convention.paths.release(code, &kept);
                        code.local_set(into);
                        self.raise_on_error(code, into);
                    } else {
                        self.convention.paths.make_closure(
                            code,
                            |code| self.convention.table_index(code, self.plan.table + made.function),
                            self.plan.arities[made.function as usize],
                            made.captures.len() as u32,
                            &kept,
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
                                code.local_get(self.local(self.function.this)).i32_const(*upvalue as i32).call(Extra::ClosureGet.index());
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

    /// Emits a spread intrinsic call `(rg/intr/apply op args...)` through `gc_intrinsic_apply`.
    fn intrinsic_apply(&self, code: &mut InstructionSink<'_>, intrinsic: Intrinsic, into: u32, args: &[Val]) {
        let op = u32::from(intrinsic as u16);
        let bytes = (args.len() * 8) as i32;
        let scratch = self.convention.paths.scratch;
        let window = self.convention.paths.window;
        self.convention.paths.keep(code, &self.keep);
        code.block(BlockType::Result(ValType::I64));
        code.global_get(window).i32_load(self.memarg32(u64::from(WINDOW_SP))).local_set(scratch);
        code.local_get(scratch).i32_const(bytes).i32_add().global_get(window).i32_load(self.memarg32(u64::from(WINDOW_END))).i32_gt_u();
        code.if_(BlockType::Empty);
        code.i32_const(args.len() as i32).call(self.convention.paths.imports[Import::StackGrow as usize]).i32_const(0).i32_lt_s().if_(BlockType::Empty);
        code.i64_const(ERROR_SENTINEL as i64).br(2).end();
        code.global_get(window).i32_load(self.memarg32(u64::from(WINDOW_SP))).local_set(scratch);
        code.end();
        for (position, arg) in (0..).zip(args) {
            code.local_get(scratch).local_get(self.local(*arg)).i64_store(self.memarg64(position * 8));
        }
        code.global_get(window).local_get(scratch).i32_const(bytes).i32_add().i32_store(self.memarg32(u64::from(WINDOW_SP)));
        code.i32_const(op as i32).i32_const(args.len() as i32).call(Extra::IntrinsicApply.index()).end();
        self.convention.paths.release(code, &self.keep);
        code.local_set(into);
        self.raise_on_error(code, into);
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
            MachineOp::Winders => {
                code.global_get(self.convention.paths.window).i64_load(self.memarg64(u64::from(WINDOW_WINDERS))).local_set(into);
            }
            MachineOp::SetWinders => self.set_winders(code, self.local(args[0]), into),
            MachineOp::MakeWinder => {
                self.convention.paths.make_winder(code, self.local(args[0]), self.local(args[1]), None, &self.keep);
                code.local_set(into);
                self.raise_on_error(code, into);
            }
            MachineOp::MakeCoroutine => {
                let body = self.local(args[0]);
                self.convention.paths.is_kind(code, body, Kinds::of(Kind::Procedure));
                code.i32_eqz().if_(BlockType::Empty);
                self.raise_fault(code, Fault::WrongType);
                code.end();
                self.convention.paths.keep(code, &self.keep);
                code.local_get(body).i32_const(0).call(Extra::MakeCoroutine.index());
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
                code.i32_wrap_i64().local_set(self.status);
                // Map Wasm states (0=NEW, 1=RUNNING, 2=SUSPENDED, 3=DEAD, 4=FAILED, 5=CLOSING, 6=WAITING) to Scheme
                // fixnum indices (0=pending, 1=running, 2=dead, 3=error, 4=closing/running, 5=waiting), shifted left 1.
                code.i64_const(1 << 1).i64_const(0).local_get(self.status).i32_const(1).i32_eq().select();
                code.i64_const(2 << 1).local_set(self.wide);
                code.local_set(into);
                code.local_get(self.wide).local_get(into).local_get(self.status).i32_const(3).i32_eq().select().local_set(into);
                code.i64_const(3 << 1).local_get(into).local_get(self.status).i32_const(4).i32_eq().select().local_set(into);
                code.i64_const(4 << 1).local_get(into).local_get(self.status).i32_const(5).i32_eq().select().local_set(into);
                code.i64_const(5 << 1).local_get(into).local_get(self.status).i32_const(6).i32_eq().select().local_set(into);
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
    /// (empty, unchanged, push `(WasmWinder . current)`, pop `cdr(current)`), falling back to `gc_set_winders`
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

        // Slow path: arbitrary chain validated with fuel in `gc_set_winders`.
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
            self.convention.paths.module_item(code, self.module, self.index_local);
            code.i64_const(Value::UNDEFINED.to_bits() as i64).i64_eq().if_(BlockType::Empty);
            self.raise_fault(code, Fault::Unbound);
            code.end();
        }
        match op {
            SlotOp::Load | SlotOp::LoadChecked => {
                self.convention.paths.module_item(code, self.module, self.index_local);
                code.local_set(into);
            }
            SlotOp::Store | SlotOp::StoreChecked => {
                self.convention.paths.store_module_item(code, self.module, self.index_local, self.local(args[0]));
                code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
            }
        }
    }

    /// Reads a variable of an imported library, as `(module-ref module slot)` does. The module must be a constant: the
    /// loader puts the library's module in its place, so the read sees later stores.
    fn module_ref(&mut self, code: &mut InstructionSink<'_>, into: u32, args: &[Val]) -> Result<(), CompileError> {
        let [module, slot] = args else { return Err(CompileError::InvalidIrFound("a module-ref of a module that is no constant")) };
        let constant = self.constant_of.get(&module.0).copied();
        if constant.and_then(|value| value.downcast::<ragwort_common_core::objects::Module>(self.mc)).is_none() {
            return Err(CompileError::InvalidIrFound("a module-ref of a module that is no constant"));
        }
        let module = self.local(*module);
        let slot = self.local(*slot);
        code.block(BlockType::Empty).block(BlockType::Empty).block(BlockType::Empty);
        code.local_get(slot).i64_const(1).i64_and().i32_wrap_i64().br_if(1);
        code.local_get(slot).i64_const(1).i64_shr_s().local_tee(self.wide).i64_const(i64::from(i32::MAX)).i64_gt_u().br_if(0);
        code.local_get(self.wide).i32_wrap_i64().local_set(self.index_local);
        self.convention.paths.is_module(code, module);
        code.i32_eqz().br_if(1);
        self.convention.paths.module_count(code, module);
        code.local_get(self.index_local).i32_le_u().br_if(0);
        self.convention.paths.module_item(code, module, self.index_local);
        code.local_tee(into).i64_const(Value::UNDEFINED.to_bits() as i64).i64_eq().if_(BlockType::Empty);
        self.raise_fault(code, Fault::Unbound);
        code.end().br(2).end();
        self.raise_fault(code, Fault::OutOfRange);
        code.br(1).end();
        self.raise_fault(code, Fault::WrongType);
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
                Intrinsic::Add | Intrinsic::Sub => {
                    let adds = matches!(intrinsic, Intrinsic::Add);
                    self.arithmetic(code, op, adds, first, second, into);
                    return;
                }
                Intrinsic::NumEq => return self.compare(code, op, Compare::Eq, first, second, into),
                Intrinsic::Lt => return self.compare(code, op, Compare::Lt, first, second, into),
                Intrinsic::Gt => return self.compare(code, op, Compare::Gt, first, second, into),
                Intrinsic::Le => return self.compare(code, op, Compare::Le, first, second, into),
                Intrinsic::Ge => return self.compare(code, op, Compare::Ge, first, second, into),
                Intrinsic::Eq => {
                    self.boolean(code, into);
                    code.local_get(first).local_get(second).i64_eq().select().local_set(into);
                    return;
                }
                Intrinsic::Mul => return self.multiply(code, op, first, second, into),
                Intrinsic::BitwiseAnd => return self.bit_and(code, op, first, second, into),
                Intrinsic::VectorRef => return self.vector_ref(code, op, first, second, into),
                Intrinsic::Cons => {
                    self.convention.paths.cons(code, first, second, &self.keep);
                    code.local_set(into);
                    self.raise_on_error(code, into);
                    return;
                }
                Intrinsic::SetBox => {
                    self.convention.paths.box_set(code, first, second);
                    code.local_set(self.status);
                    self.raise_on_negative(code, self.status);
                    code.i64_const(Value::VOID.to_bits() as i64).local_set(into);
                    return;
                }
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
                Intrinsic::IsContinuation => {
                    self.boolean(code, into);
                    self.convention.paths.is_object(code, only, ObjectLayout::of::<WasmContinuation>());
                    code.select().local_set(into);
                    return;
                }
                Intrinsic::VectorLength => return self.vector_length(code, op, only, into),
                Intrinsic::CharToInteger => return self.char_to_integer(code, op, only, into),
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
        self.convention.paths.intrinsic_call(code, op, &locals, &self.keep);
        code.local_set(into);
        self.raise_on_error(code, into);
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
        self.convention.paths.intrinsic_call(code, op, &[first, second], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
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
        self.convention.paths.intrinsic_call(code, op, &[first, second], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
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
        self.convention.paths.intrinsic_call(code, op, &[vector, index], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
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
        self.convention.paths.intrinsic_call(code, op, &[vector, index, new], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
    }

    /// Reads the length of a vector inline, or calls intrinsic `op` for any other value.
    fn vector_length(&mut self, code: &mut InstructionSink<'_>, op: u32, vector: u32, into: u32) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        self.convention.paths.is_vector_object(code, vector);
        code.i32_eqz().br_if(0);
        self.convention.paths.vector_count(code, vector);
        code.i64_extend_i32_u().i64_const(1).i64_shl().br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[vector], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
    }

    /// Reads the value of the constant key in `key` from `table` through an inline cache cell of this site, or `default` if
    /// the table has no such key. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
    fn table_ref(&mut self, code: &mut InstructionSink<'_>, table: u32, key: u32, default: u32, into: u32) {
        let cell = (self.first_cell + self.cells) * HINT_CELL_BYTES;
        self.cells += 1;
        self.convention.paths.table_ref_hinted(code, table, key, self.plan.cells, cell, self.wide, &self.keep);
        code.local_set(into);
        code.local_get(into).i64_const(ragwort_wasm_layout::ERROR_SENTINEL as i64).i64_eq().if_(BlockType::Empty);
        self.convention.paths.last_error(code);
        code.i32_const(ERR_NOT_FOUND).i32_eq().if_(BlockType::Empty);
        code.local_get(default).local_set(into);
        code.end().end();
        self.raise_on_error(code, into);
    }

    /// Ands two fixnums inline, or calls intrinsic `op` when either is no fixnum. The tag bit of a fixnum is 0, so the and of
    /// two fixnums is the fixnum of the and of their numbers.
    fn bit_and(&mut self, code: &mut InstructionSink<'_>, op: u32, first: u32, second: u32, into: u32) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        code.local_get(first).local_get(second).i64_or().i64_const(1).i64_and().i32_wrap_i64().br_if(0);
        code.local_get(first).local_get(second).i64_and().br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[first, second], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
    }

    /// Turns a character into the fixnum of its code point inline, or calls intrinsic `op` when `value` is no character. A
    /// character is a constant whose ID has the character flag set and holds the code point below it.
    fn char_to_integer(&mut self, code: &mut InstructionSink<'_>, op: u32, value: u32, into: u32) {
        // The character U+0000: the constant tag in the low half and the character flag in the high half.
        let base = Value::char('\0').to_bits();
        let mask = base & !0xFFFF_FFFF | 0xFFFF_FFFF;
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        code.local_get(value).i64_const(mask as i64).i64_and().i64_const(base as i64).i64_ne().br_if(0);
        // Taking the base away leaves the code point in the high half; shifting it down by 31 makes it a fixnum.
        code.local_get(value).i64_const(base as i64).i64_sub().i64_const(31).i64_shr_u().br(1).end();
        self.convention.paths.intrinsic_call(code, op, &[value], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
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
        self.convention.paths.intrinsic_call(code, op, &[first, second], &self.keep);
        code.end().local_set(into);
        self.raise_on_error(code, into);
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
