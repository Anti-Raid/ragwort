//! Optional pass (`L5 -> L5`, after `merge`): loop-invariant code motion, moving code that gives the same value in every round of a loop to before the loop.
//!
//! A loop is found from a block that jumps back to a block that dominates it, the loop's header. The loop is the header and every block
//! that reaches that jump without passing the header. Code moves to the end of the block before the loop: the one block outside the
//! loop that goes to the header, by a jump. A loop without such a block keeps its code. So does a loop whose block before it is in
//! another guard, since a fault there would reach another handler. Inner loops are done first, so code can leave several loops.
//!
//! An instruction moves when every value it reads is made before the loop, and it is one of these:
//!
//! - a constant, or a load of a captured variable;
//! - a call of a [stable](Intrinsic::is_stable) intrinsic that cannot fault, such as `null?`.
//!
//! A stable intrinsic that can fault, such as `vector-length`, moves only from the header. The header runs in every round, including the
//! first. Such an instruction moves only if nothing that stays before it in the header can fault or write. So if it faults before the
//! loop, it would have faulted at the same point of the first round.
//!
//! A load of a module variable stays in the loop. A jump can pause the run when its fuel runs out, and another task can assign the
//! variable during the pause.
//!
//! In a function that was made from bytecode, only constants and captured variables leave a loop with a call that a frame can wait for, for the
//! reason in `merge`.
//!
//! A value that moves is kept in a register for the whole loop. So at most [`MOST`] instructions leave one loop.

use crate::passes::l5::{End, Flow, Function, Inst};
use crate::passes::Prim;
use crate::passes::merge::Calls;

/// The most instructions that leave one loop.
const MOST: usize = 16;

/// A loop of a function: its header, its blocks, and the block before it.
pub(crate) struct Loop {
    pub header: usize,
    /// The blocks of the loop, the header first.
    pub blocks: Vec<usize>,
    pub before: usize,
}

impl Function<'_, '_> {
    /// Moves the loop-invariant code of `function`, whose control flow is `flow`.
    pub(crate) fn hoist(&mut self, flow: &Flow) {
        let mut loops = Vec::new();
        for header in 1..self.blocks.len() {
            if flow.headers[header]
                && let Some(found) = Loop::find(self, flow, header)
            {
                loops.push(found);
            }
        }
        if loops.is_empty() {
            return;
        }
        loops.sort_by_key(|found| found.blocks.len());
        let calls = Calls::of(self);
        let mut invariant = vec![true; self.values as usize];
        for found in &loops {
            invariant.fill(true);
            let waits = calls.as_ref().is_some_and(|calls| found.blocks.iter().any(|&block| calls.are_in(block)));
            self.hoist_from(found, waits, &mut invariant);
        }
    }
}

impl Loop {
    /// Returns the loop whose header is `header`, if the loop has a block before it. A block that `header` dominates jumps back to it.
    pub fn find(function: &Function<'_, '_>, flow: &Flow, header: usize) -> Option<Loop> {
        let preds = &flow.preds;
        let mut blocks = vec![header];
        let mut inside = vec![false; function.blocks.len()];
        inside[header] = true;
        let mut todo = Vec::new();
        for &pred in &preds[header] {
            if flow.dominates(header, pred) && !inside[pred] {
                inside[pred] = true;
                blocks.push(pred);
                todo.push(pred);
            }
        }
        if blocks.len() == 1 && !preds[header].contains(&header) {
            return None;
        }
        while let Some(block) = todo.pop() {
            for &pred in &preds[block] {
                if !inside[pred] {
                    inside[pred] = true;
                    blocks.push(pred);
                    todo.push(pred);
                }
            }
        }
        let mut outside = preds[header].iter().filter(|&&pred| !inside[pred]);
        let before = *outside.next()?;
        if outside.next().is_some() {
            return None;
        }
        let jumps = matches!(function.blocks[before].end, End::Jump(to, _) if to.0 as usize == header);
        if !jumps || function.blocks[before].guard != function.blocks[header].guard {
            return None;
        }
        Some(Loop { header, blocks, before })
    }
}

impl Function<'_, '_> {
    /// Moves the invariant instructions of `found` to the end of the block before it. `invariant` holds `true` for every value. The values
    /// made in `found` are marked as not invariant first. With `waits`, only constants and captured variables move.
    fn hoist_from(&mut self, found: &Loop, waits: bool, invariant: &mut [bool]) {
        for &block in &found.blocks {
            let data = &self.blocks[block];
            for &param in data.params.iter() {
                invariant[param.0 as usize] = false;
            }
            for inst in data.insts.iter() {
                for &def in inst.defs() {
                    invariant[def.0 as usize] = false;
                }
            }
        }
        let mut moved = 0;
        let mut changed = true;
        while changed && moved < MOST {
            changed = false;
            for &block in &found.blocks {
                let header = block == found.header;
                // Whether nothing that stays before the current instruction of the header can write.
                let mut clean = header;
                let mut at = 0;
                while at < self.blocks[block].insts.len() && moved < MOST {
                    let inst = &self.blocks[block].insts[at];
                    let mut reads = true;
                    inst.each_use(|value| reads &= invariant[value.0 as usize]);
                    if reads && inst.is_movable(clean) && (!waits || matches!(inst, Inst::Const(..) | Inst::Upvalue(..))) {
                        let inst = self.blocks[block].insts.remove(at);
                        let site = self.blocks[block].sites.remove(at);
                        for &def in inst.defs() {
                            invariant[def.0 as usize] = true;
                        }
                        self.blocks[found.before].insts.push(inst);
                        self.blocks[found.before].sites.push(site);
                        moved += 1;
                        changed = true;
                        continue;
                    }
                    if !inst.is_quiet() {
                        clean = false;
                    }
                    at += 1;
                }
            }
        }
    }
}

impl Inst<'_, '_> {
    /// Returns whether `inst`, whose arguments are invariant, can leave its loop. `first` says whether it runs in every round before
    /// anything that can fault or write.
    fn is_movable(&self, first: bool) -> bool {
        match self {
            Inst::Const(..) | Inst::Upvalue(..) => true,
            // An internal intrinsic can rely on a test that the compiler made before it, so it runs only where it was.
            Inst::Prim { prim: prim @ (Prim::Intrinsic(_) | Prim::Machine(_)), spread: false, .. } if prim.is_stable() => (prim.is_discardable() && !prim.is_compiler_only()) || first,
            _ => false,
        }
    }

    /// Returns whether `inst` can neither fault nor write.
    fn is_quiet(&self) -> bool {
        match self {
            Inst::Const(..) | Inst::Upvalue(..) => true,
            Inst::Prim { prim: prim @ (Prim::Intrinsic(_) | Prim::Machine(_) | Prim::Values), spread: false, .. } => prim.is_discardable() && !prim.is_dynamic(),
            _ => false,
        }
    }
}
