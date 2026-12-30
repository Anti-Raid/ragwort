//! Limits how many values a function holds at once.
//!
//! Before a call, compiled code writes each value that it still needs to the stack, and reads it back after the call. Without a limit, the size of
//! that code is the number of calls times the number of values. So where a function holds more than [`MOST`] values, this pass moves some of them
//! into a vector and reads them from there where they are used. Only the vector is saved at the calls between.
//!
//! No program can see such a vector. It never changes, so a continuation that is entered again finds the values that it was captured with.

use super::*;
use crate::passes::hash::HashMap;

/// The most values that a function should hold at once. Few functions of ordinary programs reach it.
const MOST: usize = 32;

/// The most values that one vector takes. Compiled code allocates vectors of up to this size inline.
const TOGETHER: usize = 16;

/// The fewest values that are worth a vector.
const FEWEST: usize = 4;

/// The units of compile work that each word of a set and each instruction costs here.
const VISIT_WORK: u64 = 8;

impl<'a, 'gc> Program<'a, 'gc> {
    /// Moves values of functions that hold too many into vectors. See the [module's docs](self).
    pub fn pack(&mut self, mc: &Mutation<'gc>, arena: &'a Arena) -> Result<(), CompileError> {
        for function in &mut self.functions {
            if function.values as usize <= MOST {
                continue;
            }
            if let Some(flow) = Flow::of(function) {
                Packer::new(mc, arena, function, &flow)?.run()?;
            }
        }
        #[cfg(debug_assertions)]
        self.check();
        Ok(())
    }
}

/// A set of values, one bit for each.
#[derive(Clone)]
pub(super) struct Set(std::vec::Vec<u64>);

impl Set {
    pub fn new(values: usize) -> Self {
        Set(vec![0; values.div_ceil(64)])
    }

    pub fn has(&self, value: Val) -> bool {
        self.0[value.0 as usize / 64] & (1 << (value.0 % 64)) != 0
    }

    /// Adds `value`, and returns whether it was missing.
    pub fn add(&mut self, value: Val) -> bool {
        let missing = !self.has(value);
        self.0[value.0 as usize / 64] |= 1 << (value.0 % 64);
        missing
    }

    /// Takes `value` out, and returns whether it was there.
    pub fn remove(&mut self, value: Val) -> bool {
        let there = self.has(value);
        self.0[value.0 as usize / 64] &= !(1 << (value.0 % 64));
        there
    }

    /// Adds the values of `other`, and returns whether one was missing.
    pub fn join(&mut self, other: &Set) -> bool {
        let mut grew = false;
        for (word, &more) in self.0.iter_mut().zip(&other.0) {
            grew |= more & !*word != 0;
            *word |= more;
        }
        grew
    }

    /// Returns the values in order.
    pub fn values(&self) -> std::vec::Vec<Val> {
        let mut values = std::vec::Vec::new();
        for (index, &word) in self.0.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                values.push(Val(index as u32 * 64 + bits.trailing_zeros()));
                bits &= bits - 1;
            }
        }
        values
    }
}

enum Step {
    Into(usize),
    /// Leaves a block and those that it dominates: what was packed there after the first `.0` values is not packed elsewhere.
    Out(usize),
}

/// What a block does with the values of the function as it was before this pass.
#[derive(Default)]
struct Uses {
    /// The values that an instruction uses last, with its position, from the last instruction to the first.
    dies: std::vec::Vec<(usize, Val)>,
    /// The values that an instruction defines and a later one uses, in the same order.
    born: std::vec::Vec<(usize, Val)>,
}

struct Packer<'f, 'a, 'gc> {
    mc: &'f Mutation<'gc>,
    arena: &'a Arena,
    function: &'f mut Function<'a, 'gc>,
    flow: &'f Flow,
    /// The blocks that each block immediately dominates.
    under: std::vec::Vec<std::vec::Vec<usize>>,
    /// The number of each block in a walk of the dominator tree, and the number after the last block that it dominates.
    spans: std::vec::Vec<(usize, usize)>,
    /// The values that each block needs from the blocks before it.
    into: std::vec::Vec<Set>,
    /// The number of values before this pass. Later ones are vectors and what is read from them.
    values: usize,
    /// Whether a value has to stay as it is, by value: a home that instructions write to, the `dynamic-wind` state of a guard, and an unboxed value.
    fixed: std::vec::Vec<bool>,
    /// The vector that a value was moved into and its position there, by value.
    packed: std::vec::Vec<Option<(Val, u32)>>,
    /// The packed values in the order in which they were packed.
    order: std::vec::Vec<Val>,
    /// The values that each vector holds, also those in vectors inside it.
    contents: HashMap<Val, std::vec::Vec<Val>>,
    /// The values that the function holds here, the oldest first. Some of them may have no use any more.
    held: std::vec::Vec<Val>,
    /// For a value in `held`, how many of the original values it stands for are still needed, by value.
    needed: std::vec::Vec<u32>,
    /// How many values of `held` are still needed.
    count: usize,
    /// Below this count there is no point in packing, since too few values could move the last time.
    enough: usize,
}

impl<'f, 'a, 'gc> Packer<'f, 'a, 'gc> {
    fn new(mc: &'f Mutation<'gc>, arena: &'a Arena, function: &'f mut Function<'a, 'gc>, flow: &'f Flow) -> Result<Self, CompileError> {
        let values = function.values as usize;
        let blocks = function.blocks.len();
        let set_bytes = values.div_ceil(64).saturating_mul(8);
        if !mc.fits(set_bytes.saturating_mul(blocks).saturating_mul(2)) {
            return Err(CompileError::TooLarge);
        }
        let mut under = vec![std::vec::Vec::new(); blocks];
        for block in 1..blocks {
            under[flow.idom[block]].push(block);
        }
        let mut fixed = vec![false; values];
        fixed[function.this.0 as usize] = true;
        // A vector holds tagged values only.
        for (fixed, &rep) in fixed.iter_mut().zip(&function.reps) {
            *fixed |= rep != Rep::Tagged;
        }
        for inst in function.blocks.iter().flat_map(|block| block.insts.iter()) {
            match inst {
                Inst::Caught { winders: Some(value), .. } | Inst::Pin { dst: value, .. } | Inst::Store { operands: [value, _] } => fixed[value.0 as usize] = true,
                _ => {}
            }
        }
        let mut packer = Packer {
            mc,
            arena,
            function,
            flow,
            under,
            spans: vec![(0, 0); blocks],
            into: vec![Set::new(values); blocks],
            values,
            fixed,
            packed: vec![None; values],
            order: std::vec::Vec::new(),
            contents: HashMap::default(),
            held: std::vec::Vec::new(),
            needed: vec![0; values],
            count: 0,
            enough: 0,
        };
        packer.number_blocks();
        packer.find_needed()?;
        Ok(packer)
    }

    fn number_blocks(&mut self) {
        let mut next = 0;
        let mut todo = vec![Step::Into(0)];
        while let Some(step) = todo.pop() {
            match step {
                Step::Into(block) => {
                    self.spans[block].0 = next;
                    next += 1;
                    todo.push(Step::Out(block));
                    todo.extend(self.under[block].iter().map(|&child| Step::Into(child)));
                }
                Step::Out(block) => self.spans[block].1 = next,
            }
        }
    }

    fn dominates(&self, above: usize, below: usize) -> bool {
        let (first, after) = self.spans[above];
        (first..after).contains(&self.spans[below].0)
    }

    /// Finds the values that each block needs from the blocks before it.
    fn find_needed(&mut self) -> Result<(), CompileError> {
        let mut insts = 0;
        for block in &self.function.blocks {
            insts += block.insts.len() as u64 + 1;
        }
        let words = self.values.div_ceil(64) as u64;
        let mut changed = true;
        while changed {
            changed = false;
            self.mc.spend_work((insts + words * self.function.blocks.len() as u64).saturating_mul(VISIT_WORK))?;
            for block in (0..self.function.blocks.len()).rev() {
                let mut live = self.needed_after(block);
                self.uses_of(block, &mut live);
                for param in &self.function.blocks[block].params {
                    live.remove(*param);
                }
                changed |= self.into[block].join(&live);
            }
        }
        Ok(())
    }

    /// Returns the values that the blocks after `block` need, also the handler of its guard.
    fn needed_after(&self, block: usize) -> Set {
        let mut live = Set::new(self.values);
        let data = &self.function.blocks[block];
        for to in data.end.successors() {
            live.join(&self.into[to.0 as usize]);
        }
        if let Some(guard) = data.guard {
            live.join(&self.into[self.function.guards[guard as usize].handler.0 as usize]);
        }
        live
    }

    /// Changes `live` from the values needed after `block` to those needed at its start, with its parameters.
    fn uses_of(&self, block: usize, live: &mut Set) -> Uses {
        let data = &self.function.blocks[block];
        let mut uses = Uses::default();
        data.end.each_use(|value| {
            if live.add(value) {
                uses.dies.push((data.insts.len(), value));
            }
        });
        for (at, inst) in data.insts.iter().enumerate().rev() {
            for &value in inst.defs() {
                if live.remove(value) {
                    uses.born.push((at, value));
                }
            }
            inst.each_use(|value| {
                // Closures of a group can capture each other.
                if !inst.defs().contains(&value) && live.add(value) {
                    uses.dies.push((at, value));
                }
            });
        }
        uses
    }

    fn run(&mut self) -> Result<(), CompileError> {
        let mut todo = vec![Step::Into(0)];
        while let Some(step) = todo.pop() {
            match step {
                Step::Into(block) => {
                    todo.push(Step::Out(self.order.len()));
                    todo.extend(self.under[block].iter().map(|&child| Step::Into(child)));
                    self.block(block)?;
                }
                Step::Out(count) => {
                    for value in self.order.drain(count..) {
                        self.packed[value.0 as usize] = None;
                    }
                }
            }
        }
        Ok(())
    }

    fn block(&mut self, block: usize) -> Result<(), CompileError> {
        let mut live = self.needed_after(block);
        let mut uses = self.uses_of(block, &mut live);
        let entered = live.values();
        self.mc.spend_work((live.0.len() + entered.len() + uses.dies.len() + uses.born.len()) as u64 * VISIT_WORK)?;
        if self.order.is_empty() && entered.len() + uses.born.len() <= MOST {
            return Ok(());
        }
        for value in self.held.drain(..) {
            self.needed[value.0 as usize] = 0;
        }
        (self.count, self.enough) = (0, 0);
        for value in entered {
            self.hold(value);
        }
        let empty = self.arena.vec();
        let data = &mut self.function.blocks[block];
        let insts = std::mem::replace(&mut data.insts, empty);
        let sites = std::mem::take(&mut data.sites);
        let total = insts.len();
        let mut exits = None;
        if !matches!(insts.first(), Some(Inst::Caught { .. })) {
            self.pack(block, 0, &uses, &mut exits)?;
        }
        for (at, mut inst) in insts.into_iter().enumerate() {
            let mut read = HashMap::default();
            inst.each_use_mut(|value| *value = self.read(block, *value, &mut read));
            let data = &mut self.function.blocks[block];
            data.insts.push(inst);
            // What this pass adds before an instruction gets the site of that instruction.
            data.sites.resize(data.insts.len(), sites.get(at).copied().unwrap_or(0));
            self.pass(&mut uses, at);
            // Nothing may come between the last call of a block and an end that returns all of its values.
            if at + 1 < total {
                self.pack(block, at + 1, &uses, &mut exits)?;
            }
        }
        let mut end = std::mem::replace(&mut self.function.blocks[block].end, End::ReturnAll(Val(0)));
        let mut read = HashMap::default();
        end.each_use_mut(|value| *value = self.read(block, *value, &mut read));
        let data = &mut self.function.blocks[block];
        data.end = end;
        data.sites.resize(data.insts.len(), data.end_site);
        Ok(())
    }

    /// Notes that the function holds `value`, one of the original values.
    fn hold(&mut self, value: Val) {
        let holder = self.holder(value).0 as usize;
        if self.needed[holder] == 0 {
            self.held.push(Val(holder as u32));
            self.count += 1;
        }
        self.needed[holder] += 1;
    }

    /// Returns the value that has to be kept for `value`: itself, or the outermost vector that it is in.
    fn holder(&self, mut value: Val) -> Val {
        while let Some((vector, _)) = self.packed[value.0 as usize] {
            value = vector;
        }
        value
    }

    /// Notes what the function still holds after instruction `at` of a block with `uses`.
    fn pass(&mut self, uses: &mut Uses, at: usize) {
        while let Some((_, value)) = uses.dies.pop_if(|(last, _)| *last == at) {
            let holder = self.holder(value).0 as usize;
            self.needed[holder] -= 1;
            if self.needed[holder] == 0 {
                self.count -= 1;
            }
        }
        while let Some((_, value)) = uses.born.pop_if(|(first, _)| *first == at) {
            self.hold(value);
        }
    }

    /// Returns a value that is `value` here. For one in a vector, it adds instructions to `block` that read it, once for each `read`.
    fn read(&mut self, block: usize, value: Val, read: &mut HashMap<Val, Val>) -> Val {
        // From the value to the outermost vector, which need not be read.
        let mut path = std::vec::Vec::new();
        let mut from = value;
        while let Some((vector, index)) = self.packed[from.0 as usize] {
            if let Some(&found) = read.get(&from) {
                from = found;
                break;
            }
            path.push((from, index));
            from = vector;
        }
        while let Some((item, index)) = path.pop() {
            let dst = self.value();
            self.function.blocks[block].insts.push(Inst::Item { dst, vector: from, index });
            read.insert(item, dst);
            from = dst;
        }
        from
    }

    /// Returns a new value.
    fn value(&mut self) -> Val {
        let value = Val(self.function.values);
        self.function.values += 1;
        if !self.function.reps.is_empty() {
            self.function.reps.push(Rep::Tagged);
        }
        self.fixed.push(false);
        self.packed.push(None);
        self.needed.push(0);
        value
    }

    /// Moves values into vectors before instruction `at` of `block`, until the function holds few enough. `exits` has the result of [`Packer::exits`]
    /// once it is known.
    fn pack(&mut self, block: usize, at: usize, uses: &Uses, exits: &mut Option<Set>) -> Result<(), CompileError> {
        while self.count > MOST.max(self.enough) {
            if exits.is_none() {
                *exits = Some(self.exits(block)?);
            }
            let Some(exits) = &*exits else { return Ok(()) };
            self.held.retain(|value| self.needed[value.0 as usize] > 0);
            let mut soon = Set::new(self.function.values as usize);
            for &(_, value) in &uses.dies {
                soon.add(self.holder(value));
            }
            self.mc.spend_work((self.held.len() + uses.dies.len()) as u64 * VISIT_WORK)?;
            // The values that this block does not use last come first, since the others are read again at once.
            let (mut chosen, mut others) = (std::vec::Vec::new(), std::vec::Vec::new());
            for &value in &self.held {
                if self.can_move(value, exits) {
                    if soon.has(value) {
                        others.push(value);
                    } else {
                        chosen.push(value);
                    }
                }
            }
            chosen.append(&mut others);
            chosen.truncate(TOGETHER);
            if chosen.len() < FEWEST {
                self.enough = self.count + FEWEST;
                return Ok(());
            }
            let vector = self.value();
            let mut args = self.arena.vec();
            let (mut contents, mut needed) = (std::vec::Vec::new(), 0);
            for (index, value) in (0..).zip(chosen) {
                args.push(value);
                self.packed[value.0 as usize] = Some((vector, index));
                self.order.push(value);
                needed += std::mem::take(&mut self.needed[value.0 as usize]);
                match self.contents.get(&value) {
                    Some(inner) => contents.extend_from_slice(inner),
                    None => contents.push(value),
                }
                self.count -= 1;
            }
            self.mc.spend_work(contents.len() as u64 * VISIT_WORK)?;
            self.contents.insert(vector, contents);
            self.needed[vector.0 as usize] = needed;
            self.held.push(vector);
            self.count += 1;
            let data = &mut self.function.blocks[block];
            data.insts.push(Inst::Prim { dst: vector, prim: Prim::Intrinsic(Intrinsic::MakeVectorOf), args, spread: false });
            let site = data.sites.get(at.saturating_sub(1)).copied().unwrap_or(0);
            data.sites.resize(data.insts.len(), site);
        }
        Ok(())
    }

    /// Returns whether the function need not hold `value` any more once it is in a vector. `exits` is that of the block.
    fn can_move(&self, value: Val, exits: &Set) -> bool {
        if self.fixed[value.0 as usize] {
            return false;
        }
        match self.contents.get(&value) {
            Some(contents) => !contents.iter().any(|&inner| exits.has(inner)),
            None => !exits.has(value),
        }
    }

    /// Returns the values that are needed where a path from `block` leaves the blocks that it dominates. Those blocks can be reached without `block`, so they
    /// cannot read a vector that was made in it.
    fn exits(&self, block: usize) -> Result<Set, CompileError> {
        let mut exits = Set::new(self.values);
        if let Some(guard) = self.function.blocks[block].guard {
            exits.join(&self.into[self.function.guards[guard as usize].handler.0 as usize]);
        }
        let mut visits = 0;
        for (to, preds) in self.flow.preds.iter().enumerate() {
            visits += preds.len() as u64;
            let own = to != block && self.dominates(block, to);
            if !own && preds.iter().any(|&pred| self.dominates(block, pred)) {
                exits.join(&self.into[to]);
            }
        }
        self.mc.spend_work(visits + (exits.0.len() * self.flow.preds.len()) as u64)?;
        Ok(exits)
    }
}
