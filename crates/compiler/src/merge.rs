//! Read reuse (`L5 -> L5`): replaces redundant reads with earlier SSA values.
//!
//! Immutable field reads can reuse a dominating read of the same field on the same struct. For
//! example, `(* (point-x p) (point-x p))` needs only one field read.
//!
//! Module-variable loads can reuse an earlier value only when every incoming path provides that
//! value and no intervening operation could assign the variable. A loop's header knows no value,
//! so each round loads the variable again: a jump can pause the run, and another task can assign
//! the variable during the pause. Calls, requests, host calls, and
//! stores invalidate the relevant facts. For example, the branch in `(if (point? origin) (point-x
//! origin) 0)` can reuse the test's load of `origin`.
//!
//! A call of an intrinsic whose result depends only on its arguments can reuse a dominating call
//! with the same arguments. For example, `(+ (string-length s) (string-length s))` needs only one
//! `string-length`. A constant argument is compared by its value, and the arguments of a commutative
//! intrinsic in either order. An intrinsic that reads something a program can change, such as
//! `vector-ref`, can reuse an earlier call in the same block when nothing between them can write.
//! See [`Intrinsic::is_stable`].
//!
//! Repeated loads of a captured variable identify the same captured value, allowing field-read
//! reuse across those loads. The upvalue loads themselves are not merged: loading costs as much as
//! moving the reused value, and unused loads are omitted during emission.
//!
//! Cached results remain live until their last use, so each cache is limited to [`MOST`] entries to
//! control register pressure.

use ragwort_types::gc::{Mutation, Value};
use ragwort_vm::objects::{StructType, StructTypeFields};
use ragwort_vm::{Intrinsic, structs};

use crate::hash::HashMap;
use crate::l5::{End, Function, Inst, Program, Val, dominators};
use crate::{Prim, SlotOp};

/// Maximum number of cached reads per category.
const MOST: usize = 32;

/// Reuses eligible reads in every function of `program`.
pub(crate) fn merge<'gc>(mc: &Mutation<'gc>, program: &mut Program<'_, 'gc>) {
    for function in &mut program.functions {
        merge_in(mc, function);
    }
}

/// Identifies a read whose result remains unchanged throughout the function.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Fixed {
    /// A captured upvalue.
    Upvalue(u32),
    /// An immutable struct field.
    Field(Val, usize),
    /// A call of a [`FOLD`](Intrinsic::is_pure_foldable) intrinsic with up to three arguments.
    Op(Intrinsic, [Option<Arg>; 3]),
}

/// An argument of a [`Fixed::Op`]: a value, or the bits of a constant.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Arg {
    Val(Val),
    Const(u64),
}

/// Returns whether `inst` can change what an intrinsic that is not [stable](Intrinsic::is_stable) reads.
pub(crate) fn writes(inst: &Inst<'_, '_>) -> bool {
    match inst {
        Inst::Call { .. } => true,
        Inst::Prim { prim: Prim::Intrinsic(intrinsic), .. } => !intrinsic.is_reorderable() && !intrinsic.is_pure_foldable(),
        Inst::Prim { prim: Prim::Request(_) | Prim::Host(_), .. } => true,
        _ => false,
    }
}

/// Known values of module slots, valid until an operation may assign those slots.
type Slots = HashMap<u32, Val>;

/// A task in the dominator-tree traversal.
enum Step {
    Into(usize),
    /// Leaves a dominator subtree, discarding cached reads added after the first `count` entries because
    /// they do not dominate subsequent sibling subtrees.
    Out(usize),
}

/// Updates `slots` for `inst`. For a reusable load, returns the load's result and its earlier
/// equivalent value.
fn slot_step(slots: &mut Slots, inst: &Inst<'_, '_>) -> Option<(Val, Val)> {
    match inst {
        Inst::Call { .. } | Inst::Prim { prim: Prim::Request(_) | Prim::Host(_), .. } => slots.clear(),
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

/// Computes available module-slot values at each block's entry by intersecting predecessor facts.
/// Unreachable blocks have no entry state. After initialization, entry states only lose facts,
/// ensuring convergence. A block that `headers` marks as a loop's header starts with no facts.
fn slots_into(function: &Function<'_, '_>, headers: &[bool]) -> Vec<Option<Slots>> {
    let mut into: Vec<Option<Slots>> = vec![None; function.blocks.len()];
    into[0] = Some(Slots::default());
    let mut todo = vec![0];
    while let Some(block) = todo.pop() {
        let mut slots = into[block].clone().expect("a block that's reached");
        for inst in &function.blocks[block].insts {
            slot_step(&mut slots, inst);
        }
        let end = &function.blocks[block].end;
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

/// Returns whether block `above` dominates block `below`, given the immediate dominator of each block.
pub(crate) fn dominates(idom: &[usize], above: usize, mut below: usize) -> bool {
    loop {
        if below == above {
            return true;
        }
        if below == 0 {
            return false;
        }
        below = idom[below];
    }
}

fn merge_in<'gc>(mc: &Mutation<'gc>, function: &mut Function<'_, 'gc>) {
    let mut constants: Vec<Option<Value<'gc>>> = vec![None; function.values as usize];
    let mut preds = vec![Vec::new(); function.blocks.len()];
    for (index, block) in function.blocks.iter().enumerate() {
        block.end.successors().for_each(|to| preds[to.0 as usize].push(index));
        for inst in &block.insts {
            if let Inst::Const(dst, value) = inst {
                constants[dst.0 as usize] = Some(*value);
            }
        }
    }
    let Ok(before) = dominators(&function.blocks, &preds) else { return };
    let mut under = vec![Vec::new(); function.blocks.len()];
    for (block, &above) in before.iter().enumerate().skip(1) {
        under[above].push(block);
    }
    // A block is a loop's header if it dominates a block that goes to it.
    let mut headers = vec![false; function.blocks.len()];
    for (block, block_preds) in preds.iter().enumerate() {
        headers[block] = block_preds.iter().any(|&pred| dominates(&before, block, pred));
    }
    let mut slots_into = slots_into(function, &headers);
    // Replacement values for eliminated reads and the instructions to remove.
    let mut same: Vec<Option<Val>> = vec![None; function.values as usize];
    let mut merged = Vec::new();
    fn of(same: &[Option<Val>], value: Val) -> Val {
        same[value.0 as usize].unwrap_or(value)
    }
    // Maps repeated upvalue loads to the first load of that captured variable.
    let mut loaded: Vec<Option<Val>> = vec![None; function.values as usize];
    fn fixnum(constants: &[Option<Value<'_>>], value: Val) -> Option<usize> {
        constants[value.0 as usize].and_then(|constant| constant.as_fixnum()).and_then(|number| usize::try_from(number).ok())
    }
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
        for (i, inst) in function.blocks[block].insts.iter().enumerate() {
            let (dst, read, checks) = match inst {
                Inst::Upvalue(dst, index) => (*dst, Fixed::Upvalue(*index), false),
                Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::StructFixedField), args, spread: false } => {
                    let &[object, field] = args.as_slice() else { continue };
                    let Some(field) = fixnum(&constants, field) else { continue };
                    (*dst, Fixed::Field(of(&loaded, of(&same, object)), field), false)
                }
                // A successful typed read identifies the field, but the instruction must remain to perform its type
                // check.
                Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::StructRef), args, spread: false } => {
                    let &[object, kind, field] = args.as_slice() else { continue };
                    let kind = constants[kind.0 as usize].and_then(|kind| kind.downcast::<StructType>(mc));
                    let Some((kind, field)) = kind.zip(fixnum(&constants, field)) else { continue };
                    if field >= StructTypeFields::fields(kind, mc) as usize || structs::is_mutable(mc, kind, field) {
                        continue;
                    }
                    (*dst, Fixed::Field(of(&loaded, of(&same, object)), field), true)
                }
                Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } if intrinsic.is_pure_foldable() && args.len() <= 3 => {
                    let mut keyed = [None; 3];
                    for (slot, &arg) in keyed.iter_mut().zip(args.iter()) {
                        let arg = match constants[arg.0 as usize] {
                            Some(constant) => Arg::Const(constant.to_bits()),
                            None => Arg::Val(of(&loaded, of(&same, arg))),
                        };
                        *slot = Some(arg);
                    }
                    if intrinsic.is_commutative_binary() && args.len() == 2 && keyed[1] < keyed[0] {
                        keyed.swap(0, 1);
                    }
                    let read = Fixed::Op(*intrinsic, keyed);
                    if intrinsic.is_stable() {
                        (*dst, read, false)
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
                    if writes(other) {
                        changing.clear();
                    }
                    if let Some((dst, earlier)) = slot_step(&mut slots, other) {
                        same[dst.0 as usize] = Some(earlier);
                        merged.push((block, i));
                    }
                    continue;
                }
            };
            let Some(&earlier) = fixed.get(&read) else {
                if fixed.len() < MOST {
                    fixed.insert(read, dst);
                    noted.push(read);
                }
                continue;
            };
            if let Fixed::Upvalue(_) = read {
                loaded[dst.0 as usize] = Some(earlier);
            } else if !checks {
                same[dst.0 as usize] = Some(earlier);
                merged.push((block, i));
            }
        }
    }
    if merged.is_empty() {
        return;
    }
    merged.sort_unstable();
    for &(block, i) in merged.iter().rev() {
        function.blocks[block].insts.remove(i);
        function.blocks[block].sites.remove(i);
    }
    for block in &mut function.blocks {
        block.insts.iter_mut().for_each(|inst| inst.each_use_mut(|value| *value = of(&same, *value)));
        block.end.each_use_mut(|value| *value = of(&same, *value));
    }
}
