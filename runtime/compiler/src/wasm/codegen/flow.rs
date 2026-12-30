//! The shape of one L5 function that the emitter needs: its call-split nodes, regions, dominator tree inside each region,
//! and the values live into each region's head.
//!
//! Each L5 block is split at every non-tail call (`Inst::Call`, `Inst::Take`, or non-tail `Request::Apply`) into a chain
//! of [`Node`]s, except at a native call, which returns in place (see `super::known`). Every continuation node after a call is a region head so its live-in values become the record slots saved
//! across the call. Other region heads are entry node 0, retreating-edge targets (loop heads), and nodes reached from two
//! regions. Every region is therefore a loop around an acyclic graph, expressed with structured Wasm control flow.

use crate::passes::l5::{End, Function, Inst, Val};
use crate::passes::{CompileError, Prim};
use crate::front::Request;
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_types::gc::Mutation;
use ragwort_wasm_layout::RECORD_HEADER_SLOTS;

use super::MAX_REGION_PARAMS;

/// A node that no path from the entry reaches.
pub(super) const UNREACHED: u32 = u32::MAX;

/// The most bits of liveness sets that one function may take, past which it fails with [`CompileError::TooLarge`].
const MAX_LIVENESS_WORDS: usize = 1 << 22;

/// The units of compile work that a pass pays for each node and each edge it visits, and liveness for each word of a
/// node's set. See [`Mutation::spend_work`].
pub(super) const VISIT_WORK: u64 = 64;

/// The code that one region should have at most, as [`Flow::costs`] estimates it. The engine takes about 400 bytes of memory for
/// each byte of a function while it compiles it, for several functions at once, so a larger region is cut.
const REGION_BYTES: u64 = 32 << 10;

/// The most code of a node in a function that is cut, in the same estimate. A region is cut between nodes.
const NODE_BYTES: u64 = REGION_BYTES / 4;

/// The estimated code of an instruction, and of each value live after it, which a call in its slow path keeps on the stack.
const INST_BYTES: u64 = 100;
const LIVE_BYTES: u64 = 8;

/// How a [`Node`] ends: at a non-tail call (resuming at `next`), at a cut (going on at `next`), or at its L5 block's `End`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Stop {
    Call { inst: usize, next: u32 },
    Cut { next: u32 },
    End,
}

/// How a region head's resume function delivers its incoming value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Resume {
    /// Entry node 0 or a loop/merge head paused by `charge`.
    Pause,
    /// Continuation of a single-value call or request. `pass_all` skips `one_value` for a result that nothing reads.
    Single { pass_all: bool },
    /// Continuation of a call whose results the function returns, however many they are.
    ReturnAll,
    /// Continuation of a request that [makes a list](Request::makes_list) whose items the function returns after `leading` values of its
    /// own. No list is made: the values move down in the stack.
    PassOn { leading: usize },
    /// Continuation of `Inst::Take`, expecting `count` return values.
    Take { count: usize },
    /// Continuation of a non-tail request that [makes a list](Request::makes_list), turning returned values into a list via `gcc_values_list`.
    Collect,
    /// Entry node of a guard handler (starts with `Inst::Caught`), entered via a guard catch shim.
    Caught,
    /// The rest of a block after a cut, which nothing resumes.
    Cut,
}

/// A slice of one L5 block between non-tail calls and cuts.
#[derive(Clone, Copy, Debug)]
pub(super) struct Node {
    pub block: u32,
    pub start: usize,
    pub end: usize,
    pub stop: Stop,
    pub resume: Resume,
}

impl Node {
    /// Adds up the `costs` of the node's instructions and of its stop.
    fn cost(&self, costs: &[Vec<u64>]) -> u64 {
        let block = &costs[self.block as usize];
        let mut sum = 0;
        for cost in &block[self.start..self.end] {
            sum += cost;
        }
        if !matches!(self.stop, Stop::Cut { .. }) {
            sum += block[self.end];
        }
        sum
    }
}

/// Returns whether `inst` performs a non-tail continuation call that splits its block.
pub(super) fn is_call_inst(inst: &Inst<'_, '_>) -> bool {
    matches!(
        inst,
        Inst::Call { .. }
            | Inst::Take { .. }
            | Inst::Prim {
                prim: Prim::Host { .. }
                    | Prim::Request(
                        Request::Apply
                            | Request::WithMark
                            | Request::CallCc
                            | Request::CallEc
                            | Request::Receive
                            | Request::Collect
                            | Request::Resume
                            | Request::ResumeList
                            | Request::ResumeError
                            | Request::Close
                            | Request::Reset
                            | Request::Finally
                            | Request::Yield
                    ),
                ..
            }
    )
}

pub(super) struct Flow {
    /// Every node of the function; node 0 is the entry of block 0.
    pub nodes: Vec<Node>,
    /// The first node of each L5 block.
    pub entry_node: Vec<u32>,
    /// The reached nodes in reverse postorder.
    pub order: Vec<u32>,
    /// Each node's position in `order`, or [`UNREACHED`].
    pub rank: Vec<u32>,
    /// Each node's distinct reached predecessors.
    pub preds: Vec<Vec<u32>>,
    /// Each node's region head, or [`UNREACHED`].
    pub region: Vec<u32>,
    /// The nodes of each head's region, in reverse postorder.
    pub members: Vec<Vec<u32>>,
    /// Whether a node is the head of its region.
    pub is_head: Vec<bool>,
    /// Whether a head is the target of an edge from its own region, so its region is a loop.
    pub loops: Vec<bool>,
    /// The children of each node in its region's dominator tree that have more than one predecessor, by rank.
    pub merges: Vec<Vec<u32>>,
    /// Whether a node has more than one predecessor in its region. Its code follows a `block` that edges into it leave.
    pub is_merge: Vec<bool>,
    /// The values each head's region function takes after the head's own parameters, in order.
    pub live_in: Vec<Vec<Val>>,
    /// The work that each region's head charges when the region starts and at each iteration of its loop.
    pub work: Vec<u64>,
    /// The values live into each node, as bit sets of `words` words each.
    live: Vec<u64>,
    /// The words of one set in `live`.
    words: usize,
}

impl Flow {
    /// Returns the flow of `function`. Each pass charges compile work for the nodes and edges it visits, once per sweep,
    /// so a function that is too large for the compile's allowance fails with [`CompileError::OutOfFuel`].
    ///
    /// A call for which `inline` holds does not split its block: it is a native call, which returns in place.
    ///
    /// A region with more code than [`REGION_BYTES`] is cut into several. That fails with [`CompileError::TooLarge`] if a cut
    /// would pass more than [`MAX_REGION_PARAMS`] live values on: the engine's memory grows with the locals of a function
    /// times its blocks, so a large function with that many is never compiled whole.
    pub(super) fn of(mc: &Mutation<'_>, function: &Function<'_, '_>, inline: impl Fn(&Inst<'_, '_>) -> bool) -> Result<Flow, CompileError> {
        let flow = Flow::build(mc, function, &inline, None)?;
        let mut insts = 0;
        for block in function.blocks.iter() {
            insts += block.insts.len() as u64 + 1;
        }
        if insts.saturating_mul(INST_BYTES + LIVE_BYTES * u64::from(function.values)) <= REGION_BYTES {
            return Ok(flow);
        }
        let costs = flow.costs(mc, function)?;
        if !flow.is_large(&costs) {
            return Ok(flow);
        }
        let cut = Flow::build(mc, function, &inline, Some(&costs))?;
        for &node in &cut.order {
            if cut.is_head[node as usize] && cut.node_params(function, node).len() + cut.live_in[node as usize].len() > MAX_REGION_PARAMS {
                return Err(CompileError::TooLarge);
            }
        }
        Ok(cut)
    }

    /// Estimates the code of each instruction of each block, and of the block's end after them.
    fn costs(&self, mc: &Mutation<'_>, function: &Function<'_, '_>) -> Result<Vec<Vec<u64>>, CompileError> {
        let mut costs = Vec::with_capacity(function.blocks.len());
        for block in function.blocks.iter() {
            costs.push(vec![INST_BYTES; block.insts.len() + 1]);
        }
        for &node in &self.order {
            let info = self.nodes[node as usize];
            let (after, _) = self.live_after(mc, function, node)?;
            for (at, live) in (info.start..info.end).zip(&after) {
                costs[info.block as usize][at] += LIVE_BYTES * live.len() as u64;
            }
        }
        Ok(costs)
    }

    /// Returns whether a region has more code than [`REGION_BYTES`], given the instructions' `costs`.
    fn is_large(&self, costs: &[Vec<u64>]) -> bool {
        let mut regions = vec![0u64; self.nodes.len()];
        for &node in &self.order {
            let region = &mut regions[self.region[node as usize] as usize];
            *region += self.nodes[node as usize].cost(costs);
            if *region > REGION_BYTES {
                return true;
            }
        }
        false
    }

    /// Builds the flow of `function`, cutting its large regions if the instructions' `costs` are given. See [`Flow::of`].
    fn build(mc: &Mutation<'_>, function: &Function<'_, '_>, inline: &impl Fn(&Inst<'_, '_>) -> bool, costs: Option<&[Vec<u64>]>) -> Result<Flow, CompileError> {
        let mut used = vec![false; function.values as usize];
        let mut seen = Vec::new();
        for block in function.blocks.iter() {
            for inst in block.insts.iter() {
                seen.clear();
                inst_uses(inst, function.this, &mut seen);
                for value in &seen {
                    used[value.0 as usize] = true;
                }
            }
            seen.clear();
            end_uses(&block.end, &mut seen);
            for value in &seen {
                used[value.0 as usize] = true;
            }
        }
        let mut nodes = Vec::with_capacity(function.blocks.len());
        let mut entry_node = Vec::with_capacity(function.blocks.len());
        let mut edges = 0u64;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let block_id = block_index as u32;
            entry_node.push(nodes.len() as u32);
            let (mut start, mut resume) = if matches!(block.insts.first(), Some(Inst::Caught { .. })) {
                (1, Resume::Caught)
            } else {
                (0, Resume::Pause)
            };
            let mut bytes = 0;
            for (index, inst) in block.insts.iter().enumerate().skip(start) {
                if let Some(costs) = costs {
                    let cost = costs[block_index][index];
                    if bytes > 0 && bytes + cost > NODE_BYTES {
                        let next = nodes.len() as u32 + 1;
                        nodes.push(Node { block: block_id, start, end: index, stop: Stop::Cut { next }, resume });
                        edges += 1;
                        resume = Resume::Cut;
                        start = index;
                        bytes = 0;
                    }
                    bytes += cost;
                }
                if !is_call_inst(inst) || inline(inst) {
                    continue;
                }
                bytes = 0;
                let next = nodes.len() as u32 + 1;
                nodes.push(Node { block: block_id, start, end: index, stop: Stop::Call { inst: index, next }, resume });
                edges += 1;
                resume = match inst {
                    Inst::Prim { dst, prim: Prim::Request(request), .. } if request.makes_list() => match &block.end {
                        // The values take the slots of the call's record, whose header has room for the leading ones.
                        End::ReturnValues { args, spread: true }
                            if index + 1 == block.insts.len()
                                && args.len() <= RECORD_HEADER_SLOTS as usize
                                && args.iter().position(|value| value == dst) == Some(args.len() - 1) =>
                        {
                            Resume::PassOn { leading: args.len() - 1 }
                        }
                        _ => Resume::Collect,
                    },
                    Inst::Call { dst, .. } | Inst::Prim { dst, .. } => {
                        if index + 1 == block.insts.len() && matches!(block.end, End::ReturnAll(value) if value == *dst) {
                            Resume::ReturnAll
                        } else {
                            Resume::Single { pass_all: !used[dst.0 as usize] }
                        }
                    }
                    Inst::Take { dsts, .. } => Resume::Take { count: dsts.len() },
                    _ => Resume::Pause,
                };
                start = index + 1;
            }
            nodes.push(Node { block: block_id, start, end: block.insts.len(), stop: Stop::End, resume });
            edges += block.end.successors().count() as u64;
        }

        let count = nodes.len();
        let sweep = (count as u64).saturating_add(edges).saturating_mul(VISIT_WORK);
        let mut flow = Flow {
            nodes,
            entry_node,
            order: Vec::new(),
            rank: vec![UNREACHED; count],
            preds: vec![Vec::new(); count],
            region: vec![UNREACHED; count],
            members: vec![Vec::new(); count],
            is_head: vec![false; count],
            loops: vec![false; count],
            merges: vec![Vec::new(); count],
            is_merge: vec![false; count],
            live_in: vec![Vec::new(); count],
            work: vec![0; count],
            live: Vec::new(),
            words: 0,
        };
        mc.spend_work(sweep)?;
        flow.number(function);
        mc.spend_work(sweep)?;
        flow.split(costs);
        flow.dominate(mc, sweep)?;
        flow.liveness(mc, function, sweep)?;
        for &node in &flow.order {
            if flow.is_head[node as usize] && matches!(flow.nodes[node as usize].resume, Resume::Pause) {
                flow.work[node as usize] = PER_FUEL;
            }
        }
        Ok(flow)
    }

    /// Returns whether every reached node is in the entry's region, and that region has no loop.
    pub(super) fn is_single(&self) -> bool {
        !self.loops[0] && self.order.iter().all(|&node| self.region[node as usize] == 0)
    }

    /// Returns the SSA values defined on entry to `node` (block parameters for block starts, caught value for guard
    /// handlers, call results for continuations).
    pub(super) fn node_params<'f>(&self, function: &'f Function<'_, '_>, node: u32) -> &'f [Val] {
        let info = self.nodes[node as usize];
        let block = &function.blocks[info.block as usize];
        if matches!(info.resume, Resume::Caught) {
            block.insts[0].defs()
        } else if matches!(info.resume, Resume::Cut) {
            &[]
        } else if info.start == 0 {
            block.params.as_slice()
        } else {
            block.insts[info.start - 1].defs()
        }
    }

    /// Returns the `nth` successor node of `node`, if any.
    fn nth_successor(&self, function: &Function<'_, '_>, node: u32, nth: usize) -> Option<u32> {
        let info = self.nodes[node as usize];
        match info.stop {
            Stop::Call { next, .. } | Stop::Cut { next } => (nth == 0).then_some(next),
            Stop::End => function.blocks[info.block as usize].end.successors().nth(nth).map(|target| self.entry_node[target.0 as usize]),
        }
    }

    /// Calls `visit` for each successor node of `node`.
    fn each_successor(&self, function: &Function<'_, '_>, node: u32, mut visit: impl FnMut(u32)) {
        let info = self.nodes[node as usize];
        match info.stop {
            Stop::Call { next, .. } | Stop::Cut { next } => visit(next),
            Stop::End => {
                for target in function.blocks[info.block as usize].end.successors() {
                    visit(self.entry_node[target.0 as usize]);
                }
            }
        }
    }

    /// Numbers the reached nodes in reverse postorder with an explicit stack, and records their predecessors.
    fn number(&mut self, function: &Function<'_, '_>) {
        let count = self.nodes.len();
        let mut visited = vec![false; count];
        let mut postorder = Vec::with_capacity(count);
        let mut stack: Vec<(u32, usize)> = vec![(0, 0)];
        visited[0] = true;
        while let Some(top) = stack.last_mut() {
            let (node, next) = *top;
            if let Some(target) = self.nth_successor(function, node, next) {
                top.1 += 1;
                if !visited[target as usize] {
                    visited[target as usize] = true;
                    stack.push((target, 0));
                }
            } else {
                postorder.push(node);
                stack.pop();
            }
        }
        postorder.reverse();
        for (position, node) in (0..).zip(&postorder) {
            self.rank[*node as usize] = position;
        }
        for &node in &postorder {
            let info = self.nodes[node as usize];
            match info.stop {
                Stop::Call { next, .. } | Stop::Cut { next } => {
                    let preds = &mut self.preds[next as usize];
                    if !preds.contains(&node) {
                        preds.push(node);
                    }
                }
                Stop::End => {
                    for target in function.blocks[info.block as usize].end.successors() {
                        let target_node = self.entry_node[target.0 as usize];
                        let preds = &mut self.preds[target_node as usize];
                        if !preds.contains(&node) {
                            preds.push(node);
                        }
                    }
                }
            }
        }
        self.order = postorder;
    }

    /// Picks the heads and gives every reached node its region, in reverse postorder. With the instructions' `costs`, a node
    /// that would take its region past [`REGION_BYTES`] starts a region of its own.
    fn split(&mut self, costs: Option<&[Vec<u64>]>) {
        let mut bytes = vec![0u64; self.nodes.len()];
        self.is_head[0] = true;
        for &node in &self.order {
            let index = node as usize;
            if !matches!(self.nodes[index].resume, Resume::Pause | Resume::Cut) {
                self.is_head[index] = true;
            }
            for &pred in &self.preds[index] {
                if self.rank[pred as usize] >= self.rank[index] {
                    self.is_head[index] = true;
                }
            }
        }
        for position in 0..self.order.len() {
            let node = self.order[position] as usize;
            let cost = match costs {
                Some(costs) => self.nodes[node].cost(costs),
                None => 0,
            };
            if self.is_head[node] {
                self.region[node] = node as u32;
                bytes[node] = cost;
                continue;
            }
            // Every predecessor comes earlier, as only heads have retreating edges into them.
            let mut region = UNREACHED;
            let mut mixed = false;
            for &pred in &self.preds[node] {
                let pred_region = self.region[pred as usize];
                if region == UNREACHED {
                    region = pred_region;
                } else if region != pred_region {
                    mixed = true;
                }
            }
            if mixed || bytes[region as usize] + cost > REGION_BYTES {
                self.is_head[node] = true;
                self.region[node] = node as u32;
                bytes[node] = cost;
            } else {
                self.region[node] = region;
                bytes[region as usize] += cost;
            }
        }
        for &node in &self.order {
            self.members[self.region[node as usize] as usize].push(node);
            if self.is_head[node as usize] {
                for &pred in &self.preds[node as usize] {
                    if self.region[pred as usize] == node {
                        self.loops[node as usize] = true;
                    }
                }
            }
        }
    }

    /// Finds the dominator tree of each region over its forward edges (Cooper, Harvey and Kennedy), then each node's
    /// merge children. Each sweep over the nodes charges `sweep` units of compile work.
    fn dominate(&mut self, mc: &Mutation<'_>, sweep: u64) -> Result<(), CompileError> {
        let count = self.rank.len();
        let mut idom = vec![UNREACHED; count];
        for &node in &self.order {
            if self.is_head[node as usize] {
                idom[node as usize] = node;
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            mc.spend_work(sweep)?;
            for &node in &self.order {
                if self.is_head[node as usize] {
                    continue;
                }
                let mut found = UNREACHED;
                for &pred in &self.preds[node as usize] {
                    // A predecessor in another region would break `meet`; `split` leaves none, and this keeps a bug
                    // there from hanging the compile.
                    if idom[pred as usize] == UNREACHED || self.region[pred as usize] != self.region[node as usize] {
                        continue;
                    }
                    if found == UNREACHED {
                        found = pred;
                    } else {
                        found = self.meet(&idom, found, pred);
                    }
                }
                if found != idom[node as usize] {
                    idom[node as usize] = found;
                    changed = true;
                }
            }
        }
        // Reverse postorder pushes each node's merge children by rank.
        for &node in &self.order {
            let index = node as usize;
            if self.is_head[index] {
                continue;
            }
            if self.preds[index].len() > 1 {
                self.is_merge[index] = true;
                self.merges[idom[index] as usize].push(node);
            }
        }
        Ok(())
    }

    /// Returns the nearest common dominator of `one` and `other`, two nodes of the same region.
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
        let count = self.nodes.len();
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
        for &node in &self.order {
            let base = node as usize * words;
            let info = self.nodes[node as usize];
            let block = &function.blocks[info.block as usize];
            for &param in self.node_params(function, node) {
                set(&mut defs[base..base + words], param);
            }
            // A guard handler's leading `Inst::Caught` is skipped by `start = 1`, but its saved `winders` value is read by
            // `gcc_add_guard` from every guarded record and must stay live into the handler.
            if matches!(info.resume, Resume::Caught)
                && let Some(Inst::Caught { winders: Some(winders), .. }) = block.insts.first()
            {
                set(&mut uses[base..base + words], *winders);
            }
            for inst in &block.insts[info.start..info.end] {
                // The closures of a group can capture each other, so an instruction can read what it defines.
                for value in inst.defs() {
                    set(&mut defs[base..base + words], *value);
                }
                uses_seen.clear();
                inst_uses(inst, function.this, &mut uses_seen);
                for value in &uses_seen {
                    if !has(&defs[base..base + words], *value) {
                        set(&mut uses[base..base + words], *value);
                    }
                }
            }
            uses_seen.clear();
            match info.stop {
                Stop::Call { inst, .. } => inst_uses(&block.insts[inst], function.this, &mut uses_seen),
                Stop::Cut { .. } => {}
                Stop::End => end_uses(&block.end, &mut uses_seen),
            }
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
            for &node in self.order.iter().rev() {
                self.live_out_of(function, node, &live, words, &mut out);
                let base = node as usize * words;
                for word in 0..words {
                    let next = uses[base + word] | (out[word] & !defs[base + word]);
                    if next != live[base + word] {
                        live[base + word] = next;
                        changed = true;
                    }
                }
            }
        }
        for &node in &self.order {
            if !self.is_head[node as usize] || node == 0 {
                continue;
            }
            let base = node as usize * words;
            let mut values = Vec::new();
            for word in 0..words {
                let mut bits = live[base + word];
                while bits != 0 {
                    let bit = bits.trailing_zeros();
                    values.push(Val(word as u32 * 64 + bit));
                    bits &= bits - 1;
                }
            }
            self.live_in[node as usize] = values;
        }
        self.live = live;
        self.words = words;
        // The values that a guard's handler reads come first in the records of its body, so one catch function serves them all.
        for &node in &self.order {
            let Some(guard) = function.blocks[self.nodes[node as usize].block as usize].guard else { continue };
            if !self.is_head[node as usize] || node == 0 {
                continue;
            }
            let caught = self.live_into(self.entry_node[function.guards[guard as usize].handler.0 as usize]);
            let (mut first, mut rest) = (Vec::new(), Vec::new());
            for &value in &self.live_in[node as usize] {
                if caught.binary_search(&value).is_ok() {
                    first.push(value);
                } else {
                    rest.push(value);
                }
            }
            first.append(&mut rest);
            self.live_in[node as usize] = first;
        }
        Ok(())
    }

    /// Writes the values live out of `node` to `out`, given the sets `live` of `words` words that hold the values live into
    /// each node: those live into its successors and into the handler of its block's guard.
    fn live_out_of(&self, function: &Function<'_, '_>, node: u32, live: &[u64], words: usize, out: &mut [u64]) {
        out.fill(0);
        self.each_successor(function, node, |target| {
            let target_base = target as usize * words;
            for word in 0..words {
                out[word] |= live[target_base + word];
            }
        });
        // Any raise inside a guarded block transfers control to its handler, keeping handler live-ins alive across the body.
        if let Some(guard) = function.blocks[self.nodes[node as usize].block as usize].guard {
            let handler = self.entry_node[function.guards[guard as usize].handler.0 as usize] as usize;
            let handler_base = handler * words;
            for word in 0..words {
                out[word] |= live[handler_base + word];
            }
        }
    }

    /// Returns the values live into `node`.
    pub(super) fn live_into(&self, node: u32) -> Vec<Val> {
        let base = node as usize * self.words;
        values_of(&self.live[base..base + self.words])
    }

    /// Returns the bit set of the values live out of `node`.
    pub(super) fn live_out(&self, function: &Function<'_, '_>, node: u32) -> Vec<u64> {
        let mut out = vec![0; self.words];
        self.live_out_of(function, node, &self.live, self.words, &mut out);
        out
    }

    /// Returns the values live after each instruction of `node` up to its stop, and the values live out of the node. A
    /// collection inside an instruction's runtime call must keep the first; see [`super::function`]. Charges compile work
    /// for each word of a set at each instruction.
    pub(super) fn live_after(&self, mc: &Mutation<'_>, function: &Function<'_, '_>, node: u32) -> Result<(Vec<Vec<Val>>, Vec<Val>), CompileError> {
        let info = self.nodes[node as usize];
        let block = &function.blocks[info.block as usize];
        let words = self.words;
        let mut live = vec![0u64; words];
        self.live_out_of(function, node, &self.live, words, &mut live);
        let out = values_of(&live);
        let mut seen = Vec::new();
        match info.stop {
            Stop::Call { inst, .. } => {
                for value in block.insts[inst].defs() {
                    clear(&mut live, *value);
                }
                inst_uses(&block.insts[inst], function.this, &mut seen);
            }
            Stop::Cut { .. } => {}
            Stop::End => end_uses(&block.end, &mut seen),
        }
        for value in &seen {
            set(&mut live, *value);
        }
        let count = info.end - info.start;
        mc.spend_work((count as u64).saturating_mul(words as u64).saturating_mul(VISIT_WORK))?;
        let mut after = vec![Vec::new(); count];
        for at in (info.start..info.end).rev() {
            let inst = &block.insts[at];
            after[at - info.start] = values_of(&live);
            seen.clear();
            inst_uses(inst, function.this, &mut seen);
            for value in &seen {
                set(&mut live, *value);
            }
            // This comes last, since the closures of a group can capture each other.
            for value in inst.defs() {
                clear(&mut live, *value);
            }
        }
        Ok((after, out))
    }
}

/// Returns the values in the bit set `words`, in order.
fn values_of(words: &[u64]) -> Vec<Val> {
    let mut values = Vec::new();
    for (index, word) in words.iter().enumerate() {
        let mut bits = *word;
        while bits != 0 {
            let bit = bits.trailing_zeros();
            values.push(Val(index as u32 * 64 + bit));
            bits &= bits - 1;
        }
    }
    values
}

fn clear(words: &mut [u64], value: Val) {
    words[value.0 as usize / 64] &= !(1 << (value.0 % 64));
}

fn set(words: &mut [u64], value: Val) {
    words[value.0 as usize / 64] |= 1 << (value.0 % 64);
}

pub(super) fn has(words: &[u64], value: Val) -> bool {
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
                        crate::passes::l5::Captured::Val(value) => out.push(*value),
                        crate::passes::l5::Captured::Upvalue(_) => out.push(this),
                    }
                }
            }
        }
        Inst::Caught { winders, .. } => out.extend(winders.iter().copied()),
        Inst::Pin { src, .. } | Inst::Item { vector: src, .. } => out.push(*src),
        Inst::Store { operands } => out.extend(operands.iter().copied()),
    }
}

/// Appends the values that `end` reads to `out`.
pub(super) fn end_uses(end: &End<'_, '_>, out: &mut Vec<Val>) {
    match end {
        End::Jump(_, args) | End::ReturnValues { args, .. } | End::TailPrim { args, .. } => out.extend(args.iter().copied()),
        End::Branch { test, .. } | End::Switch { index: test, .. } | End::Return(test) | End::ReturnAll(test) => out.push(*test),
        End::TailCall { f, args } => {
            out.push(*f);
            out.extend(args.iter().copied());
        }
        End::Guard { .. } => {}
    }
}
