//! Which Wasm local holds each value of a region.
//!
//! Values that are never live at the same time share a local. Cranelift keeps a table of the blocks for every local, so with
//! one local per value its memory would grow with the square of a function's size.

use crate::passes::CompileError;
use crate::passes::l5::{Function, Rep, Val};
use ragwort_common_types::gc::Mutation;

use super::flow::{Flow, Stop, VISIT_WORK, end_uses, has, inst_uses};
use super::{entry_params, is_listed};

/// The local of a value that the region does not hold.
pub(super) const NONE: u32 = u32::MAX;

/// The locals of one region function that hold values. The function's parameters come first (all `ValType::I64`).
pub(super) struct Locals {
    /// The local of each value of the function, or [`NONE`].
    /// Before [`Locals::finalize`], `F64` and `Bool` values hold 0-based indices into their own type pools.
    pub of: Vec<u32>,
    /// The number of parameters.
    pub params: u32,
    /// The number of `ValType::I64` locals (parameters included).
    pub count: u32,
    /// The number of `ValType::F64` locals allocated for [`Rep::F64`] values.
    pub f64_count: u32,
    /// The number of `ValType::I32` locals allocated for [`Rep::Bool`] values.
    pub i32_count: u32,
    /// Unboxed loop-head parameters: `(wasm_param_local, val)`. The Wasm function receives a tagged `i64` in
    /// `wasm_param_local` on region entry (and writes it back on a cold pause), while the loop body uses `of[val]`.
    pub unboxed_params: Vec<(u32, Val)>,
    /// The parameter with the list of trailing arguments, if the entry must unpack parameters from it.
    pub tail_list: Option<u32>,
}

impl Locals {
    /// Assigns the locals of the region of `function` that starts at `head`.
    ///
    /// The parameters keep their locals to themselves, as a pause writes them all into its record. Any other value takes the
    /// lowest local of its Wasm type that no live value holds. An instruction's results take theirs before its arguments give
    /// theirs up, since the emitter may read an argument after it writes a result.
    pub(super) fn of_region(mc: &Mutation<'_>, function: &Function<'_, '_>, flow: &Flow, head: u32) -> Result<Locals, CompileError> {
        let mut locals = Locals {
            of: vec![NONE; function.values as usize],
            params: 0,
            count: 0,
            f64_count: 0,
            i32_count: 0,
            unboxed_params: Vec::new(),
            tail_list: None,
        };
        if head == 0 {
            locals.add(function.this);
            if is_listed(function) {
                let positional = entry_params(function) - 2;
                for &param in &function.params[..positional] {
                    locals.add(param);
                }
                let list = locals.count;
                locals.count += 1;
                locals.params = locals.count;
                if function.params.len() == positional {
                    if let Some(rest) = function.rest {
                        locals.of[rest.0 as usize] = list;
                    }
                } else {
                    locals.tail_list = Some(list);
                    for &param in function.params[positional..].iter().chain(&function.rest) {
                        locals.add(param);
                    }
                }
            } else {
                for &param in function.params.iter() {
                    locals.add(param);
                }
                locals.params = locals.count;
            }
        } else {
            // Allocate Wasm `i64` parameter slots first (all region heads take tagged `i64` params, including `live_in` across cuts).
            let node_params = flow.node_params(function, head);
            let mut unboxed = Vec::new();
            for &value in node_params.iter().chain(&flow.live_in[head as usize]) {
                if function.rep(value) == Rep::Tagged {
                    locals.add(value);
                } else {
                    let wasm_param = locals.count;
                    locals.count += 1;
                    unboxed.push((wasm_param, value));
                }
            }
            locals.params = locals.count;
            // Give each unboxed loop-head parameter a dedicated working local of its unboxed Wasm type.
            for (wasm_param, value) in unboxed {
                let working = match function.rep(value) {
                    Rep::Tagged => unreachable!(),
                    Rep::I64 => {
                        let slot = locals.count;
                        locals.count += 1;
                        slot
                    }
                    Rep::F64 => {
                        let slot = locals.f64_count;
                        locals.f64_count += 1;
                        slot
                    }
                    Rep::Bool => {
                        let slot = locals.i32_count;
                        locals.i32_count += 1;
                        slot
                    }
                };
                locals.of[value.0 as usize] = working;
                locals.unboxed_params.push((wasm_param, value));
            }
        }
        locals.share(mc, function, flow, head)?;
        Ok(locals)
    }

    /// Translates `F64` and `Bool` pool-relative indices in [`Locals::of`] into absolute Wasm local indices
    /// starting at `f64_base` and `i32_base`.
    pub(super) fn finalize(&mut self, function: &Function<'_, '_>, f64_base: u32, i32_base: u32) {
        if !function.has_unboxed() {
            return;
        }
        for (index, slot) in self.of.iter_mut().enumerate() {
            if *slot == NONE {
                continue;
            }
            match function.rep(Val(index as u32)) {
                Rep::Tagged | Rep::I64 => {}
                Rep::F64 => *slot += f64_base,
                Rep::Bool => *slot += i32_base,
            }
        }
    }

    /// Gives `value` an `i64` local of its own.
    fn add(&mut self, value: Val) {
        self.of[value.0 as usize] = self.count;
        self.count += 1;
    }

    /// Assigns the values that the region's nodes define. Dominators come first in the order, so every value live into a node
    /// already has its local.
    fn share(&mut self, mc: &Mutation<'_>, function: &Function<'_, '_>, flow: &Flow, head: u32) -> Result<(), CompileError> {
        let mut pools = Pools { words: Pool::after(self.count), floats: Pool::after(self.f64_count), booleans: Pool::after(self.i32_count) };
        // The position of each value's last use in the node at hand, for the values that the node names.
        let mut last = vec![0; function.values as usize];
        let mut named = Vec::new();
        for &node in &flow.members[head as usize] {
            let info = flow.nodes[node as usize];
            let block = &function.blocks[info.block as usize];
            let out = flow.live_out(function, node);
            mc.spend_work(((out.len() + info.end - info.start) as u64).saturating_mul(VISIT_WORK))?;
            pools.words.clear();
            pools.floats.clear();
            pools.booleans.clear();
            for value in flow.live_into(node) {
                pools.of(function.rep(value)).hold(self.of[value.0 as usize]);
            }
            let mut params: &[Val] = &[];
            if node != head {
                params = flow.node_params(function, node);
            }
            for param in params {
                last[param.0 as usize] = info.start;
            }
            for at in info.start..info.end {
                let inst = &block.insts[at];
                named.clear();
                inst_uses(inst, function.this, &mut named);
                named.extend_from_slice(inst.defs());
                for value in &named {
                    last[value.0 as usize] = at + 1;
                }
            }
            named.clear();
            match info.stop {
                Stop::Call { inst, .. } => inst_uses(&block.insts[inst], function.this, &mut named),
                Stop::Cut { .. } => {}
                Stop::End => end_uses(&block.end, &mut named),
            }
            for value in &named {
                last[value.0 as usize] = usize::MAX;
            }
            for param in params {
                self.of[param.0 as usize] = pools.of(function.rep(*param)).take();
            }
            for param in params {
                if last[param.0 as usize] == info.start && !has(&out, *param) {
                    pools.of(function.rep(*param)).free(self.of[param.0 as usize]);
                }
            }
            for at in info.start..info.end {
                let inst = &block.insts[at];
                for value in inst.defs() {
                    self.of[value.0 as usize] = pools.of(function.rep(*value)).take();
                }
                named.clear();
                inst_uses(inst, function.this, &mut named);
                named.extend_from_slice(inst.defs());
                for value in &named {
                    if last[value.0 as usize] == at + 1 && !has(&out, *value) {
                        pools.of(function.rep(*value)).free(self.of[value.0 as usize]);
                    }
                }
            }
        }
        self.count = pools.words.end();
        self.f64_count = pools.floats.end();
        self.i32_count = pools.booleans.end();
        Ok(())
    }
}

/// The locals of each Wasm type.
struct Pools {
    words: Pool,
    floats: Pool,
    booleans: Pool,
}

impl Pools {
    fn of(&mut self, rep: Rep) -> &mut Pool {
        match rep {
            Rep::Tagged | Rep::I64 => &mut self.words,
            Rep::F64 => &mut self.floats,
            Rep::Bool => &mut self.booleans,
        }
    }
}

/// The locals from `first` on, which values share.
struct Pool {
    first: u32,
    /// Whether a live value holds each local.
    taken: Vec<bool>,
    /// A position that no free local comes before.
    lowest: usize,
}

impl Pool {
    fn after(first: u32) -> Pool {
        Pool { first, taken: Vec::new(), lowest: 0 }
    }

    /// Returns the local after the last one of the pool.
    fn end(&self) -> u32 {
        self.first + self.taken.len() as u32
    }

    fn clear(&mut self) {
        self.taken.fill(false);
        self.lowest = 0;
    }

    /// Marks `local` as taken, unless it is not in the pool.
    fn hold(&mut self, local: u32) {
        if local != NONE && local >= self.first {
            self.taken[(local - self.first) as usize] = true;
        }
    }

    /// Takes the lowest free local, adding one if none is free.
    fn take(&mut self) -> u32 {
        while self.taken.get(self.lowest) == Some(&true) {
            self.lowest += 1;
        }
        if self.lowest == self.taken.len() {
            self.taken.push(false);
        }
        self.taken[self.lowest] = true;
        self.first + self.lowest as u32
    }

    /// Frees `local`, unless it is not in the pool.
    fn free(&mut self, local: u32) {
        if local != NONE && local >= self.first {
            let position = (local - self.first) as usize;
            self.taken[position] = false;
            self.lowest = self.lowest.min(position);
        }
    }
}
