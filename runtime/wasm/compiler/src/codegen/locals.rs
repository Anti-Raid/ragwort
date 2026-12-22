//! Which Wasm local holds each value of a region.
//!
//! Values that are never live at the same time share a local. Cranelift keeps a table of the blocks for every local, so with
//! one local per value its memory would grow with the square of a function's size.

use ragwort_common_compiler::CompileError;
use ragwort_common_compiler::l5::{Function, Val};
use ragwort_common_types::gc::Mutation;

use super::flow::{Flow, Stop, VISIT_WORK, end_uses, has, inst_uses};
use super::{entry_params, is_listed};

/// The local of a value that the region does not hold.
pub(super) const NONE: u32 = u32::MAX;

/// The locals of one region function that hold values. The function's parameters come first.
pub(super) struct Locals {
    /// The local of each value of the function, or [`NONE`].
    pub of: Vec<u32>,
    /// The number of parameters.
    pub params: u32,
    /// The number of locals, parameters included.
    pub count: u32,
    /// The parameter with the list of trailing arguments, if the entry must unpack parameters from it.
    pub tail_list: Option<u32>,
}

impl Locals {
    /// Assigns the locals of the region of `function` that starts at `head`.
    ///
    /// The parameters keep their locals to themselves, as a pause writes them all into its record. Any other value takes the
    /// lowest local that no live value holds. An instruction's results take theirs before its arguments give theirs up, since
    /// the emitter may read an argument after it writes a result.
    pub(super) fn of_region(mc: &Mutation<'_>, function: &Function<'_, '_>, flow: &Flow, head: u32) -> Result<Locals, CompileError> {
        let mut locals = Locals { of: vec![NONE; function.values as usize], params: 0, count: 0, tail_list: None };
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
            for &value in flow.node_params(function, head).iter().chain(&flow.live_in[head as usize]) {
                locals.add(value);
            }
            locals.params = locals.count;
        }
        locals.share(mc, function, flow, head)?;
        Ok(locals)
    }

    /// Gives `value` a local of its own.
    fn add(&mut self, value: Val) {
        self.of[value.0 as usize] = self.count;
        self.count += 1;
    }

    /// Assigns the values that the region's nodes define. Dominators come first in the order, so every value live into a node
    /// already has its local.
    fn share(&mut self, mc: &Mutation<'_>, function: &Function<'_, '_>, flow: &Flow, head: u32) -> Result<(), CompileError> {
        let mut pool = Pool { first: self.count, taken: Vec::new(), lowest: 0 };
        // The position of each value's last use in the node at hand, for the values that the node names.
        let mut last = vec![0; function.values as usize];
        let mut named = Vec::new();
        for &node in &flow.members[head as usize] {
            let info = flow.nodes[node as usize];
            let block = &function.blocks[info.block as usize];
            let out = flow.live_out(function, node);
            mc.spend_work(((out.len() + info.end - info.start) as u64).saturating_mul(VISIT_WORK))?;
            pool.clear();
            for value in flow.live_into(node) {
                pool.hold(self.of[value.0 as usize]);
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
                self.of[param.0 as usize] = pool.take();
            }
            for param in params {
                if last[param.0 as usize] == info.start && !has(&out, *param) {
                    pool.free(self.of[param.0 as usize]);
                }
            }
            for at in info.start..info.end {
                let inst = &block.insts[at];
                for value in inst.defs() {
                    self.of[value.0 as usize] = pool.take();
                }
                named.clear();
                inst_uses(inst, function.this, &mut named);
                named.extend_from_slice(inst.defs());
                for value in &named {
                    if last[value.0 as usize] == at + 1 && !has(&out, *value) {
                        pool.free(self.of[value.0 as usize]);
                    }
                }
            }
        }
        self.count = pool.first + pool.taken.len() as u32;
        Ok(())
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
