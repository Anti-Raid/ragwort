//! Optional pass (`L5 -> L5`, before `select`): common subexpression and redundant load elimination (read reuse).
//!
//! Immutable field reads can reuse a dominating read of the same field on the same struct. For
//! example, `(* (point-x p) (point-x p))` needs only one field read.
//!
//! Module-variable loads can reuse an earlier value only when every incoming path provides that
//! value and no intervening operation could assign the variable. A loop's header knows no value,
//! so each round loads the variable again: a jump can pause the run, and another task can assign
//! the variable during the pause. Calls, requests, reply intrinsics, and
//! stores invalidate the relevant facts. For example, the branch in `(if (point? origin) (point-x
//! origin) 0)` can reuse the test's load of `origin`.
//!
//! A call of an intrinsic whose result depends only on its arguments can reuse a dominating call
//! with the same arguments. For example, `(+ (string-length s) (string-length s))` needs only one
//! `string-length`. A constant argument is compared by its value, and the arguments of a commutative
//! intrinsic in either order. An intrinsic that reads something a program can change, such as
//! `vector-ref`, can reuse an earlier call in the same block when nothing between them can write.
//! See [`CoreIntrinsic::is_stable`].
//!
//! Repeated loads of a captured variable identify the same captured value, allowing field-read
//! reuse across those loads. The upvalue loads themselves are not merged: loading costs as much as
//! moving the reused value, and unused loads are omitted during emission.
//!
//! Cached results remain live until their last use, so each cache is limited to [`MOST`] entries to
//! control register pressure.

use ragwort_types::gc::{Mutation, Value};
use ragwort_vm_core::objects::{StructType, StructTypeFields};
use ragwort_vm_core::CoreIntrinsic;

use crate::hash::HashMap;
use crate::l5::{End, Flow, Function, Inst, Val};
use crate::{Prim, SlotOp};
use ragwort_vm_core::structs::Structs;

/// Maximum number of cached reads per category.
const MOST: usize = 32;

/// Identifies a read whose result remains unchanged throughout the function.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Fixed {
    /// A captured upvalue.
    Upvalue(u32),
    /// An immutable struct field.
    Field(Val, usize),
    /// A call of a [`FOLD`](CoreIntrinsic::is_pure_foldable) core intrinsic or intrinsic with up to three arguments.
    Op(Operation, [Option<Arg>; 3]),
}

/// The operation of a [`Fixed::Op`]: a core intrinsic, or the numbers of an intrinsic's group and operation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Operation {
    Core(CoreIntrinsic),
    Intrinsic(u8, u16),
}

/// An argument of a [`Fixed::Op`]: a value, or the bits of a constant.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Arg {
    Val(Val),
    Const(u64),
}

impl Inst<'_, '_> {
    /// Returns whether `inst` can change what an intrinsic that is not [stable](CoreIntrinsic::is_stable) reads.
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
    fn replaced(self, same: &[Option<Val>]) -> Val {
        same[self.0 as usize].unwrap_or(self)
    }

    /// Returns the fixnum that this value is in `constants`, if it is a constant one.
    fn constant_index(self, constants: &[Option<Value<'_>>]) -> Option<usize> {
        constants[self.0 as usize].and_then(|constant| constant.as_fixnum()).and_then(|number| usize::try_from(number).ok())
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
    pub(crate) fn merge(&mut self, mc: &Mutation<'gc>, flow: &Flow) {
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
                let (dst, read, checks) = match inst {
                    Inst::Upvalue(dst, index) => (*dst, Fixed::Upvalue(*index), false),
                    Inst::Prim { dst, prim: Prim::Core(CoreIntrinsic::StructFixedField), args, spread: false } => {
                        let &[object, field] = args.as_slice() else { continue };
                        let Some(field) = field.constant_index(&constants) else { continue };
                        (*dst, Fixed::Field(object.replaced(&same).replaced(&loaded), field), false)
                    }
                    // A successful typed read identifies the field, but the instruction must remain to perform its type
                    // check.
                    Inst::Prim { dst, prim: Prim::Core(CoreIntrinsic::StructRef), args, spread: false } => {
                        let &[object, kind, field] = args.as_slice() else { continue };
                        let kind = constants[kind.0 as usize].and_then(|kind| kind.downcast::<StructType>(mc));
                        let Some((kind, field)) = kind.zip(field.constant_index(&constants)) else { continue };
                        if field >= StructTypeFields::fields(kind, mc) as usize || Structs(mc).is_mutable(kind, field) {
                            continue;
                        }
                        (*dst, Fixed::Field(object.replaced(&same).replaced(&loaded), field), true)
                    }
                    Inst::Prim { dst, prim: prim @ (Prim::Core(_) | Prim::Intrinsic(_)), args, spread: false } if prim.is_pure_foldable() && args.len() <= 3 => {
                        let mut keyed = [None; 3];
                        for (slot, &arg) in keyed.iter_mut().zip(args.iter()) {
                            let arg = match constants[arg.0 as usize] {
                                Some(constant) => Arg::Const(constant.to_bits()),
                                None => Arg::Val(arg.replaced(&same).replaced(&loaded)),
                            };
                            *slot = Some(arg);
                        }
                        let (operation, commutes) = match *prim {
                            Prim::Intrinsic(intrinsic) => (Operation::Intrinsic(intrinsic.group(), intrinsic.op()), intrinsic.def().is_commutative_binary()),
                            Prim::Core(intrinsic) => (Operation::Core(intrinsic), intrinsic.is_commutative_binary()),
                            Prim::Request(_) | Prim::Slot(..) => continue,
                        };
                        if commutes && args.len() == 2 && keyed[1] < keyed[0] {
                            keyed.swap(0, 1);
                        }
                        let read = Fixed::Op(operation, keyed);
                        if prim.is_stable() {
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
            block.insts.iter_mut().for_each(|inst| inst.each_use_mut(|value| *value = value.replaced(&same)));
            block.end.each_use_mut(|value| *value = value.replaced(&same));
        }
    }
}
