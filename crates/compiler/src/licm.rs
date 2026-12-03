//! Loop-invariant code motion (`L5 -> L5`): moves code that gives the same value in every round of a loop to before the loop.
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
//! A stable intrinsic that can fault, such as `vector-length`, moves only from the header. So does a read of an immutable struct
//! field: it does not check the type, and a test in the loop may be what made it safe. The header runs in every round, including the
//! first. Such an instruction moves only if nothing that stays before it in the header can fault or write. So if it faults before the
//! loop, it would have faulted at the same point of the first round.
//!
//! A load of a module variable stays in the loop. A jump can pause the run when its fuel runs out, and another task can assign the
//! variable during the pause.
//!
//! A value that moves is kept in a register for the whole loop. So at most [`MOST`] instructions leave one loop.

use ragwort_vm::Intrinsic;

use crate::l5::{End, Function, Inst, Program, dominators};
use crate::merge::dominates;
use crate::Prim;

/// The most instructions that leave one loop.
const MOST: usize = 16;

/// Moves the loop-invariant code of every function of `program`.
pub(crate) fn hoist(program: &mut Program<'_, '_>) {
    for function in &mut program.functions {
        hoist_in(function);
    }
}

/// A loop of a function: its header, its blocks, and the block before it.
struct Loop {
    header: usize,
    /// The blocks of the loop, the header first.
    blocks: Vec<usize>,
    before: usize,
}

fn hoist_in(function: &mut Function<'_, '_>) {
    let count = function.blocks.len();
    let mut preds = vec![Vec::new(); count];
    for (index, block) in function.blocks.iter().enumerate() {
        for to in block.end.successors() {
            preds[to.0 as usize].push(index);
        }
    }
    let Ok(idom) = dominators(&function.blocks, &preds) else { return };
    let mut loops = Vec::new();
    for header in 1..count {
        if let Some(found) = loop_of(function, &preds, &idom, header) {
            loops.push(found);
        }
    }
    loops.sort_by_key(|found| found.blocks.len());
    let mut invariant = vec![true; function.values as usize];
    for found in &loops {
        invariant.fill(true);
        hoist_from(function, found, &mut invariant);
    }
}

/// Returns the loop whose header is `header`, if a block that `header` dominates jumps back to it and the loop has a block before it.
fn loop_of(function: &Function<'_, '_>, preds: &[Vec<usize>], idom: &[usize], header: usize) -> Option<Loop> {
    let mut blocks = vec![header];
    let mut inside = vec![false; function.blocks.len()];
    inside[header] = true;
    let mut todo = Vec::new();
    for &pred in &preds[header] {
        if dominates(idom, header, pred) && !inside[pred] {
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

/// Moves the invariant instructions of `found` to the end of the block before it. `invariant` holds `true` for every value. The values
/// made in `found` are marked as not invariant first.
fn hoist_from(function: &mut Function<'_, '_>, found: &Loop, invariant: &mut [bool]) {
    for &block in &found.blocks {
        let data = &function.blocks[block];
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
            while at < function.blocks[block].insts.len() && moved < MOST {
                let inst = &function.blocks[block].insts[at];
                let mut reads = true;
                inst.each_use(|value| reads &= invariant[value.0 as usize]);
                if reads && movable(inst, clean) {
                    let inst = function.blocks[block].insts.remove(at);
                    let site = function.blocks[block].sites.remove(at);
                    for &def in inst.defs() {
                        invariant[def.0 as usize] = true;
                    }
                    function.blocks[found.before].insts.push(inst);
                    function.blocks[found.before].sites.push(site);
                    moved += 1;
                    changed = true;
                    continue;
                }
                if !quiet(inst) {
                    clean = false;
                }
                at += 1;
            }
        }
    }
}

/// Returns whether `inst`, whose arguments are invariant, can leave its loop. `first` says whether it runs in every round before
/// anything that can fault or write.
fn movable(inst: &Inst<'_, '_>, first: bool) -> bool {
    match inst {
        Inst::Const(..) | Inst::Upvalue(..) => true,
        Inst::Prim { prim: Prim::Intrinsic(Intrinsic::StructFixedField), spread: false, .. } => first,
        // An internal intrinsic can rely on a test that the compiler made before it, so it runs only where it was.
        Inst::Prim { prim: Prim::Intrinsic(intrinsic), spread: false, .. } if intrinsic.is_stable() => (intrinsic.is_discardable() && !intrinsic.is_internal()) || first,
        _ => false,
    }
}

/// Returns whether `inst` can neither fault nor write.
fn quiet(inst: &Inst<'_, '_>) -> bool {
    match inst {
        Inst::Const(..) | Inst::Upvalue(..) => true,
        Inst::Prim { prim: Prim::Intrinsic(intrinsic), spread: false, .. } => intrinsic.is_discardable() && !intrinsic.is_dynamic(),
        _ => false,
    }
}
