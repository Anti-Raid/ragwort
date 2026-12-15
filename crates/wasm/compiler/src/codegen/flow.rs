//! The shape of one L5 function that the emitter needs: its regions, the dominator tree inside each region, and the
//! values live into each region's head.
//!
//! A region is a part of the function that one Wasm function holds. Its head is the function's entry, the target of a
//! retreating edge (a loop head), or a block reached from two regions. Every other block belongs to the region of its
//! predecessors, so a region has one entry, and its only cycles go back to its head. That makes each region a loop
//! around an acyclic graph, which structured control flow always expresses, however irreducible the whole function is.
//! An edge into another region is a tail call of that region's function with the values live there.

use ragwort_common_compiler::CompileError;
use ragwort_common_compiler::l5::{End, Function, Inst, Val};
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_types::gc::Mutation;

/// A block that no path from the entry reaches.
pub(super) const UNREACHED: u32 = u32::MAX;

/// The most bits of liveness sets that one function may take, past which it fails with [`CompileError::TooLarge`].
const MAX_LIVENESS_WORDS: usize = 1 << 22;

/// The units of compile work that a pass pays for each block and each edge it visits, and liveness for each word of a
/// block's set. See [`Mutation::spend_work`].
const VISIT_WORK: u64 = 64;

pub(super) struct Flow {
    /// The reached blocks in reverse postorder.
    pub order: Vec<u32>,
    /// Each block's position in `order`, or [`UNREACHED`].
    pub rank: Vec<u32>,
    /// Each block's distinct reached predecessors.
    pub preds: Vec<Vec<u32>>,
    /// Each block's region head, or [`UNREACHED`].
    pub region: Vec<u32>,
    /// Whether a block is the head of its region.
    pub is_head: Vec<bool>,
    /// Whether a head is the target of an edge from its own region, so its region is a loop.
    pub loops: Vec<bool>,
    /// The children of each block in its region's dominator tree that have more than one predecessor, by rank.
    pub merges: Vec<Vec<u32>>,
    /// Whether a block has more than one predecessor in its region. Its code follows a `block` that edges into it leave.
    pub is_merge: Vec<bool>,
    /// The values each head's region function takes after the head's own block parameters, in order.
    pub live_in: Vec<Vec<Val>>,
    /// The work that each region's head charges when the region starts and at each iteration of its loop: one unit of
    /// fuel, as the VM charges for a call or a jump.
    pub work: Vec<u64>,
}

impl Flow {
    /// Returns the flow of `function`. Each pass charges compile work for the blocks and edges it visits, once per sweep,
    /// so a function that is too large for the compile's allowance fails with [`CompileError::OutOfFuel`].
    pub(super) fn of(mc: &Mutation<'_>, function: &Function<'_, '_>) -> Result<Flow, CompileError> {
        let count = function.blocks.len();
        let mut edges = 0u64;
        for block in function.blocks.iter() {
            edges += block.end.successors().count() as u64;
        }
        let sweep = (count as u64).saturating_add(edges).saturating_mul(VISIT_WORK);
        let mut flow = Flow {
            order: Vec::new(),
            rank: vec![UNREACHED; count],
            preds: vec![Vec::new(); count],
            region: vec![UNREACHED; count],
            is_head: vec![false; count],
            loops: vec![false; count],
            merges: vec![Vec::new(); count],
            is_merge: vec![false; count],
            live_in: vec![Vec::new(); count],
            work: vec![0; count],
        };
        mc.spend_work(sweep)?;
        flow.number(function);
        mc.spend_work(sweep)?;
        flow.split();
        flow.dominate(mc, sweep)?;
        flow.liveness(mc, function, sweep)?;
        for &block in &flow.order {
            if flow.is_head[block as usize] {
                flow.work[block as usize] = PER_FUEL;
            }
        }
        Ok(flow)
    }

    /// Numbers the reached blocks in reverse postorder with an explicit stack, and records their predecessors.
    fn number(&mut self, function: &Function<'_, '_>) {
        let count = function.blocks.len();
        let mut visited = vec![false; count];
        let mut postorder = Vec::with_capacity(count);
        // Each entry is a block and how many of its successors it has pushed.
        let mut stack: Vec<(u32, usize)> = vec![(0, 0)];
        visited[0] = true;
        while let Some(top) = stack.last_mut() {
            let (block, next) = *top;
            let successor = function.blocks[block as usize].end.successors().nth(next);
            if let Some(target) = successor {
                top.1 += 1;
                if !visited[target.0 as usize] {
                    visited[target.0 as usize] = true;
                    stack.push((target.0, 0));
                }
            } else {
                postorder.push(block);
                stack.pop();
            }
        }
        postorder.reverse();
        for (position, block) in (0..).zip(&postorder) {
            self.rank[*block as usize] = position;
        }
        for &block in &postorder {
            for target in function.blocks[block as usize].end.successors() {
                let preds = &mut self.preds[target.0 as usize];
                if !preds.contains(&block) {
                    preds.push(block);
                }
            }
        }
        self.order = postorder;
    }

    /// Picks the heads and gives every reached block its region, in reverse postorder.
    fn split(&mut self) {
        self.is_head[0] = true;
        for &block in &self.order {
            for &pred in &self.preds[block as usize] {
                if self.rank[pred as usize] >= self.rank[block as usize] {
                    self.is_head[block as usize] = true;
                }
            }
        }
        for position in 0..self.order.len() {
            let block = self.order[position] as usize;
            if self.is_head[block] {
                self.region[block] = block as u32;
                continue;
            }
            // Every predecessor comes earlier, as only heads have retreating edges into them.
            let mut region = UNREACHED;
            let mut mixed = false;
            for &pred in &self.preds[block] {
                let pred_region = self.region[pred as usize];
                if region == UNREACHED {
                    region = pred_region;
                } else if region != pred_region {
                    mixed = true;
                }
            }
            if mixed {
                self.is_head[block] = true;
                self.region[block] = block as u32;
            } else {
                self.region[block] = region;
            }
        }
        for &block in &self.order {
            if self.is_head[block as usize] {
                for &pred in &self.preds[block as usize] {
                    if self.region[pred as usize] == block {
                        self.loops[block as usize] = true;
                    }
                }
            }
        }
    }

    /// Finds the dominator tree of each region over its forward edges (Cooper, Harvey and Kennedy), then each block's
    /// merge children. Each sweep over the blocks charges `sweep` units of compile work.
    fn dominate(&mut self, mc: &Mutation<'_>, sweep: u64) -> Result<(), CompileError> {
        let count = self.rank.len();
        let mut idom = vec![UNREACHED; count];
        for &block in &self.order {
            if self.is_head[block as usize] {
                idom[block as usize] = block;
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            mc.spend_work(sweep)?;
            for &block in &self.order {
                if self.is_head[block as usize] {
                    continue;
                }
                let mut found = UNREACHED;
                for &pred in &self.preds[block as usize] {
                    // A predecessor in another region would break `meet`; `split` leaves none, and this keeps a bug
                    // there from hanging the compile.
                    if idom[pred as usize] == UNREACHED || self.region[pred as usize] != self.region[block as usize] {
                        continue;
                    }
                    if found == UNREACHED {
                        found = pred;
                    } else {
                        found = self.meet(&idom, found, pred);
                    }
                }
                if found != idom[block as usize] {
                    idom[block as usize] = found;
                    changed = true;
                }
            }
        }
        // Reverse postorder pushes each block's merge children by rank.
        for &block in &self.order {
            let index = block as usize;
            if self.is_head[index] {
                continue;
            }
            if self.preds[index].len() > 1 {
                self.is_merge[index] = true;
                self.merges[idom[index] as usize].push(block);
            }
        }
        Ok(())
    }

    /// Returns the nearest common dominator of `one` and `other`, two blocks of the same region.
    fn meet(&self, idom: &[u32], one: u32, other: u32) -> u32 {
        let mut first = one;
        let mut second = other;
        while first != second {
            while self.rank[first as usize] > self.rank[second as usize] {
                first = idom[first as usize];
            }
            while self.rank[second as usize] > self.rank[first as usize] {
                second = idom[second as usize];
            }
        }
        first
    }

    /// Computes the values live into each head, over bit sets, until nothing changes. Each sweep charges `sweep` units of
    /// compile work for each word of a set, and the first one each instruction as well.
    fn liveness(&mut self, mc: &Mutation<'_>, function: &Function<'_, '_>, sweep: u64) -> Result<(), CompileError> {
        let words = (function.values as usize).div_ceil(64).max(1);
        let count = function.blocks.len();
        let set_words = words.saturating_mul(count).saturating_mul(3);
        if set_words > MAX_LIVENESS_WORDS || !mc.fits(set_words.saturating_mul(8)) {
            return Err(CompileError::TooLarge);
        }
        let mut insts = 0u64;
        for block in function.blocks.iter() {
            insts += block.insts.len() as u64;
        }
        mc.spend_work(insts.saturating_mul(VISIT_WORK))?;
        let word_sweep = sweep.saturating_mul(words as u64);
        let mut uses = vec![0u64; words * count];
        let mut defs = vec![0u64; words * count];
        let mut uses_seen = Vec::new();
        for &block in &self.order {
            let base = block as usize * words;
            let data = &function.blocks[block as usize];
            for param in &data.params {
                set(&mut defs[base..base + words], *param);
            }
            for inst in &data.insts {
                uses_seen.clear();
                inst_uses(inst, function.this, &mut uses_seen);
                for value in &uses_seen {
                    if !has(&defs[base..base + words], *value) {
                        set(&mut uses[base..base + words], *value);
                    }
                }
                for value in inst.defs() {
                    set(&mut defs[base..base + words], *value);
                }
            }
            uses_seen.clear();
            end_uses(&data.end, &mut uses_seen);
            for value in &uses_seen {
                if !has(&defs[base..base + words], *value) {
                    set(&mut uses[base..base + words], *value);
                }
            }
        }
        let mut live = vec![0u64; words * count];
        let mut out = vec![0u64; words];
        let mut changed = true;
        while changed {
            changed = false;
            mc.spend_work(word_sweep)?;
            for &block in self.order.iter().rev() {
                out.fill(0);
                for target in function.blocks[block as usize].end.successors() {
                    let target_base = target.0 as usize * words;
                    for word in 0..words {
                        out[word] |= live[target_base + word];
                    }
                }
                let base = block as usize * words;
                for word in 0..words {
                    let next = uses[base + word] | (out[word] & !defs[base + word]);
                    if next != live[base + word] {
                        live[base + word] = next;
                        changed = true;
                    }
                }
            }
        }
        for &block in &self.order {
            if !self.is_head[block as usize] || block == 0 {
                continue;
            }
            let base = block as usize * words;
            let mut values = Vec::new();
            for word in 0..words {
                let mut bits = live[base + word];
                while bits != 0 {
                    let bit = bits.trailing_zeros();
                    values.push(Val(word as u32 * 64 + bit));
                    bits &= bits - 1;
                }
            }
            self.live_in[block as usize] = values;
        }
        Ok(())
    }
}

fn set(words: &mut [u64], value: Val) {
    words[value.0 as usize / 64] |= 1 << (value.0 % 64);
}

fn has(words: &[u64], value: Val) -> bool {
    words[value.0 as usize / 64] & (1 << (value.0 % 64)) != 0
}

/// Appends the values that `inst` reads to `out`. An upvalue read also reads the closure `this`.
pub(super) fn inst_uses(inst: &Inst<'_, '_>, this: Val, out: &mut Vec<Val>) {
    match inst {
        Inst::Const(..) => {}
        Inst::Upvalue(..) => out.push(this),
        Inst::Prim { args, .. } => out.extend(args.iter().copied()),
        Inst::Call { f, args, .. } | Inst::Take { f, args, .. } => {
            out.push(*f);
            out.extend(args.iter().copied());
        }
        Inst::Closures { codes, .. } => {
            for code in codes.iter() {
                for captured in code.captures.iter() {
                    match captured {
                        ragwort_common_compiler::l5::Captured::Val(value) => out.push(*value),
                        ragwort_common_compiler::l5::Captured::Upvalue(_) => out.push(this),
                    }
                }
            }
        }
        Inst::Caught { winders, .. } => out.extend(winders.iter().copied()),
        Inst::Pin { src, .. } => out.push(*src),
        Inst::Store { operands } => out.extend(operands.iter().copied()),
    }
}

/// Appends the values that `end` reads to `out`.
pub(super) fn end_uses(end: &End<'_, '_>, out: &mut Vec<Val>) {
    match end {
        End::Jump(_, args) | End::TailPrim { args, .. } => out.extend(args.iter().copied()),
        End::Branch { test, .. } | End::Switch { index: test, .. } | End::Return(test) | End::ReturnAll(test) => out.push(*test),
        End::TailCall { f, args } => {
            out.push(*f);
            out.extend(args.iter().copied());
        }
        End::Guard { .. } => {}
    }
}
