//! Optional pass (`L5 -> L5`, before `select`): common subexpression and redundant load elimination (read reuse).
//!
//! Module-variable loads can reuse an earlier value only when every incoming path provides that
//! value and no intervening operation could assign the variable. A loop's header knows no value,
//! so each round loads the variable again: a jump can pause the run, and another task can assign
//! the variable during the pause. Calls, requests, and
//! stores invalidate the relevant facts. For example, the branch in `(if (pair? origin) (car
//! origin) 0)` can reuse the test's load of `origin`.
//!
//! A call of an intrinsic whose result depends only on its arguments can reuse a dominating call
//! with the same arguments. For example, `(+ (string-length s) (string-length s))` needs only one
//! `string-length`. A constant argument is compared by its value, and the arguments of a commutative
//! intrinsic in either order. An intrinsic that reads something a program can change, such as
//! `vector-ref`, can reuse an earlier call in the same block when nothing between them can write.
//! See [`Intrinsic::is_stable`].
//!
//! Repeated loads of a captured variable identify the same captured value, allowing calls
//! on it to be reused across those loads. The upvalue loads themselves are not merged: loading costs as much as
//! moving the reused value, and unused loads are omitted during emission.
//!
//! A function that was made from bytecode does not reuse the result of a call of an intrinsic across a call that a frame can wait for. The
//! frame goes on in this function with the values that the bytecode keeps, and the bytecode calls the intrinsic again. See [`Calls`].
//!
//! Cached results remain live until their last use, so each cache is limited to [`MOST`] entries to
//! control register pressure.

use ragwort_common_types::gc::Value;
use ragwort_common_intrinsics::Intrinsic;

use crate::passes::hash::{HashMap, HashSet};
use crate::passes::l5::{BlockData, End, Flow, Function, Inst, Val};
use crate::passes::{Prim, SlotOp};

/// Maximum number of cached reads per category.
const MOST: usize = 32;

/// Identifies a read whose result remains unchanged throughout the function.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Fixed {
    /// A captured upvalue.
    Upvalue(u32),
    /// A call of a [`FOLD`](Intrinsic::is_pure_foldable) intrinsic with up to three arguments.
    Op(Intrinsic, [Option<Arg>; 3]),
}

/// An argument of a [`Fixed::Op`]: a value, or the bits of a constant.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Arg {
    Val(Val),
    Const(u64),
}

impl Inst<'_, '_> {
    /// Returns whether `inst` can change what an intrinsic that is not [stable](Intrinsic::is_stable) reads.
    pub(crate) fn writes(&self) -> bool {
        match self {
            Inst::Call { .. } | Inst::Take { .. } => true,
            Inst::Prim { prim: Prim::Slot(..), .. } => false,
            Inst::Prim { prim, .. } => prim.calls() || (!prim.is_reorderable() && !prim.is_pure_foldable()),
            _ => false,
        }
    }
}

impl Val {
    /// Returns the value that replaces this one in `same`, or this one if none does.
    pub(crate) fn replaced(self, same: &[Option<Val>]) -> Val {
        same[self.0 as usize].unwrap_or(self)
    }
}

/// Known values of module slots, valid until an operation may assign those slots.
type Slots = HashMap<u32, Val>;

/// The calls in [`Function::waits`], by block.
pub(crate) struct Calls(Vec<Vec<usize>>);

impl Calls {
    /// The most blocks between two instructions that [`Calls::are_between`] looks at.
    const FAR: usize = 64;

    /// Returns the calls of `function`, or `None` if it was not made from bytecode or makes none.
    pub(crate) fn of(function: &Function<'_, '_>) -> Option<Self> {
        if function.waits.is_empty() {
            return None;
        }
        let results: HashSet<Val> = function.waits.iter().map(|wait| wait.result).collect();
        let mut calls = vec![Vec::new(); function.blocks.len()];
        for (block, calls) in function.blocks.iter().zip(&mut calls) {
            for (at, inst) in block.insts.iter().enumerate() {
                if inst.defs().first().is_some_and(|result| results.contains(result)) {
                    calls.push(at);
                }
            }
        }
        Some(Calls(calls))
    }

    pub(crate) fn are_in(&self, block: usize) -> bool {
        !self.0[block].is_empty()
    }

    /// Returns whether a path from instruction `from` to instruction `to`, each a block and a position in it, can have such a call. `from` dominates `to`. The body
    /// of a guard is on the way to its handler.
    fn are_between(&self, blocks: &[BlockData<'_, '_>], preds: &[Vec<usize>], from: (usize, usize), to: (usize, usize)) -> bool {
        let (first, last) = (&self.0[from.0], &self.0[to.0]);
        let after = first.partition_point(|&at| at <= from.1);
        let before = last.partition_point(|&at| at < to.1);
        if from.0 == to.0 {
            return after < before;
        }
        if after < first.len() || before > 0 {
            return true;
        }
        let mut seen = vec![to.0];
        let mut next = 0;
        while let Some(&block) = seen.get(next) {
            next += 1;
            for &pred in &preds[block] {
                if matches!(blocks[pred].end, End::Guard { handler, .. } if handler.0 as usize == block) {
                    return true;
                }
                if pred == from.0 {
                    continue;
                }
                if self.are_in(pred) || seen.len() > Self::FAR {
                    return true;
                }
                if !seen.contains(&pred) {
                    seen.push(pred);
                }
            }
        }
        false
    }
}

/// A task in the dominator-tree traversal.
enum Step {
    Into(usize),
    /// Leaves a dominator subtree, discarding cached reads added after the first `count` entries because
    /// they do not dominate subsequent sibling subtrees.
    Out(usize),
}

impl Inst<'_, '_> {
    /// Updates `slots` for `inst`. For a reusable load, returns the load's result and its earlier
    /// equivalent value.
    fn update_slots(&self, slots: &mut Slots) -> Option<(Val, Val)> {
        match self {
            Inst::Call { .. } | Inst::Take { .. } => slots.clear(),
            Inst::Prim { prim, .. } if prim.calls() => slots.clear(),
            Inst::Prim { prim: Prim::Slot(SlotOp::Store | SlotOp::StoreChecked, slot), .. } => _ = slots.remove(slot),
            Inst::Prim { dst, prim: Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), .. } => {
                if let Some(&earlier) = slots.get(slot) {
                    return Some((*dst, earlier));
                }
                if slots.len() < MOST {
                    slots.insert(*slot, *dst);
                }
            }
            _ => {}
        }
        None
    }
}

impl<'gc> Function<'_, 'gc> {
    /// Computes available module-slot values at each block's entry by intersecting predecessor facts.
    /// Unreachable blocks have no entry state. After initialization, entry states only lose facts,
    /// ensuring convergence. A block that `headers` marks as a loop's header starts with no facts.
    fn slots_into(&self, headers: &[bool]) -> Vec<Option<Slots>> {
        let mut into: Vec<Option<Slots>> = vec![None; self.blocks.len()];
        into[0] = Some(Slots::default());
        let mut todo = vec![0];
        while let Some(block) = todo.pop() {
            let mut slots = into[block].clone().expect("a block that's reached");
            for inst in &self.blocks[block].insts {
                inst.update_slots(&mut slots);
            }
            let end = &self.blocks[block].end;
            for to in end.successors() {
                // The body of a guard may store into a slot before it raises, so nothing is known at the start of the handler.
                let handles = matches!(end, End::Guard { handler, .. } if *handler == to);
                let to = to.0 as usize;
                if handles || headers[to] {
                    // A block is done again only if what is known at its start changed. A loop of one block goes to itself.
                    if into[to].as_ref().is_none_or(|known| !known.is_empty()) {
                        into[to] = Some(Slots::default());
                        todo.push(to);
                    }
                    continue;
                }
                let Some(known) = &mut into[to] else {
                    into[to] = Some(slots.clone());
                    todo.push(to);
                    continue;
                };
                let before = known.len();
                known.retain(|slot, value| slots.get(slot) == Some(value));
                if known.len() != before {
                    todo.push(to);
                }
            }
        }
        into
    }

    /// Reuses eligible reads in `function`, whose control flow is `flow`.
    pub(crate) fn merge(&mut self, flow: &Flow) {
        let mut constants: Vec<Option<Value<'gc>>> = vec![None; self.values as usize];
        for block in &self.blocks {
            for inst in &block.insts {
                if let Inst::Const(dst, value) = inst {
                    constants[dst.0 as usize] = Some(*value);
                }
            }
        }
        let mut under = vec![Vec::new(); self.blocks.len()];
        for (block, &above) in flow.idom.iter().enumerate().skip(1) {
            under[above].push(block);
        }
        let mut slots_into = self.slots_into(&flow.headers);
        // Replacement values for eliminated reads and the instructions to remove.
        let mut same: Vec<Option<Val>> = vec![None; self.values as usize];
        let mut merged = Vec::new();
        let calls = Calls::of(self);
        // The place of each result in `fixed`.
        let mut made = HashMap::<Val, (usize, usize)>::default();
        // Maps repeated upvalue loads to the first load of that captured variable.
        let mut loaded: Vec<Option<Val>> = vec![None; self.values as usize];
        // Caches immutable reads encountered along the current dominator path.
        let (mut fixed, mut noted) = (HashMap::<Fixed, Val>::default(), Vec::new());
        // Caches the calls of the current block that read what a program can change, until something writes.
        let mut changing = HashMap::<Fixed, Val>::default();
        let mut todo = vec![Step::Into(0)];
        while let Some(step) = todo.pop() {
            let block = match step {
                Step::Into(block) => block,
                Step::Out(count) => {
                    noted.drain(count..).for_each(|read| _ = fixed.remove(&read));
                    continue;
                }
            };
            todo.push(Step::Out(noted.len()));
            todo.extend(under[block].iter().map(|&child| Step::Into(child)));
            let Some(mut slots) = slots_into[block].take() else { continue };
            changing.clear();
            for (i, inst) in self.blocks[block].insts.iter().enumerate() {
                let (dst, read) = match inst {
                    Inst::Upvalue(dst, index) => (*dst, Fixed::Upvalue(*index)),
                    Inst::Prim { dst, prim: prim @ Prim::Intrinsic(_), args, spread: false } if prim.is_pure_foldable() && args.len() <= 3 => {
                        let mut keyed = [None; 3];
                        for (slot, &arg) in keyed.iter_mut().zip(args.iter()) {
                            let arg = match constants[arg.0 as usize] {
                                Some(constant) => Arg::Const(constant.to_bits()),
                                None => Arg::Val(arg.replaced(&same).replaced(&loaded)),
                            };
                            *slot = Some(arg);
                        }
                        let (operation, commutes) = match *prim {
                            Prim::Intrinsic(intrinsic) => (intrinsic, intrinsic.is_commutative_binary()),
                            Prim::Request(_) | Prim::Machine(_) | Prim::Slot(..) | Prim::Host { .. } | Prim::Values | Prim::Taken => continue,
                        };
                        if commutes && args.len() == 2 && keyed[1] < keyed[0] {
                            keyed.swap(0, 1);
                        }
                        let read = Fixed::Op(operation, keyed);
                        if prim.is_stable() {
                            (*dst, read)
                        } else {
                            match changing.get(&read) {
                                Some(&earlier) => {
                                    same[dst.0 as usize] = Some(earlier);
                                    merged.push((block, i));
                                }
                                None if changing.len() < MOST => _ = changing.insert(read, *dst),
                                None => {}
                            }
                            continue;
                        }
                    }
                    other => {
                        if other.writes() {
                            changing.clear();
                        }
                        if let Some((dst, earlier)) = other.update_slots(&mut slots) {
                            same[dst.0 as usize] = Some(earlier);
                            merged.push((block, i));
                        }
                        continue;
                    }
                };
                let mut found = fixed.get(&read).copied();
                if let (Some(calls), Fixed::Op(..)) = (&calls, read) {
                    if found.and_then(|earlier| made.get(&earlier)).is_some_and(|&from| calls.are_between(&self.blocks, &flow.preds, from, (block, i))) {
                        found = None;
                    }
                    if found.is_none() {
                        made.insert(dst, (block, i));
                    }
                }
                let Some(earlier) = found else {
                    if fixed.len() < MOST {
                        fixed.insert(read, dst);
                        noted.push(read);
                    }
                    continue;
                };
                if let Fixed::Upvalue(_) = read {
                    loaded[dst.0 as usize] = Some(earlier);
                } else {
                    same[dst.0 as usize] = Some(earlier);
                    merged.push((block, i));
                }
            }
        }
        self.replace_merged(&same, merged);
    }

    /// Removes the instructions at `merged`, each a block and a position in it, and reads the values in `same` in place of their results.
    pub(crate) fn replace_merged(&mut self, same: &[Option<Val>], mut merged: Vec<(usize, usize)>) {
        if merged.is_empty() {
            return;
        }
        merged.sort_unstable();
        // Each block is compacted in one pass. Removing the instructions one by one is quadratic in a long block.
        let mut rest = merged.as_slice();
        while let Some(&(block, _)) = rest.first() {
            let (gone, later) = rest.split_at(rest.partition_point(|&(of, _)| of == block));
            rest = later;
            let data = &mut self.blocks[block];
            let mut gone = gone.iter().map(|&(_, index)| index).peekable();
            let mut kept = 0;
            for index in 0..data.insts.len() {
                if gone.peek() == Some(&index) {
                    gone.next();
                    continue;
                }
                data.insts.swap(kept, index);
                data.sites.swap(kept, index);
                kept += 1;
            }
            data.insts.truncate(kept);
            data.sites.truncate(kept);
        }
        for block in &mut self.blocks {
            block.insts.iter_mut().for_each(|inst| inst.each_use_mut(|value| *value = value.replaced(same)));
            block.end.each_use_mut(|value| *value = value.replaced(same));
        }
        for (value, _) in self.waits.iter_mut().flat_map(|wait| &mut wait.registers) {
            *value = value.replaced(same);
        }
    }
}
