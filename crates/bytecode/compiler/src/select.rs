//! Pass 8 (`L5 -> L6`): instruction selection and block layout.
//!
//! Chooses the VM instruction that each operation of an [`L5`](crate::l5) function is emitted as, and
//! the order its blocks are emitted in. The result is an [`L6`](crate::l6) function. No registers are
//! assigned here.
//!
//! The choices, each made from the constant arguments and the uses of an instruction:
//!
//! - **Immediate operands.** `(+ x 1)` and struct field reads with a constant index take the constant
//!   inside the instruction. The constant is then no longer read.
//! - **Table hints.** A `table-ref`, `table-has?` or `table-set!` with a constant key gets a hint number.
//! - **Fused tests.** A test of one or two arguments whose only use is the branch at the end of its
//!   block becomes [`l6::End::BranchPrim`]. A fused comparison with a fixnum
//!   constant second operand that fits in 16 bits, such as `(< i 100)`, takes the constant inside the branch.
//! - **Fused returns.** An intrinsic whose only use is the return at the end of its block becomes
//!   [`l6::End::ReturnPrim`].
//! - **Fused switches.** A `variant-index` of a constant enum type whose only use is the switch at the end of its block becomes part
//!   of the switch, [`l6::On::Variant`].
//! - **Unread parameters.** A jump does not pass a value to a block parameter that nothing reads. The
//!   value is then not read there.
//! - **Block order.** Blocks that only jump on are skipped, and the rest are ordered so that the
//!   likely next block follows without a jump.

#[cfg(test)]
#[path = "tests/l6.rs"]
mod tests;

use ragwort_common_alloc::{Arena, CollectIn, Vec as AVec};
use ragwort_common_types::gc::Value;
use ragwort_bytecode_core::Compare;
use ragwort_bytecode_intrinsics::BytecodeOps;
use ragwort_bytecode_intrinsics::Intrinsic;
use ragwort_bytecode_core::frame::MAX_PARAMS;

use crate::l5::{self, Block, Val};
use crate::l6::{self, End, Inst, Kind, On, Single};
use crate::Prim;

/// The select pass of an `L5` function. The methods of the shared `L5` types are in traits, since inherent methods must be in the crate of the type.
pub(crate) trait Select<'t, 'gc> {
    fn select(&'t self, arena: &'t Arena, first: (usize, usize)) -> l6::Function<'t, 'gc>;
}

impl<'t, 'gc> Select<'t, 'gc> for l5::Function<'t, 'gc> {
    /// Selects the instructions of `function`. The hints of the function are numbered
    /// from `first.0` and its owner tokens from `first.1`: the earlier clauses of the same bytecode have the numbers below.
    fn select(&'t self, arena: &'t Arena, first: (usize, usize)) -> l6::Function<'t, 'gc> {
        let count = self.blocks.len();
        let values = self.values as usize;
        // When the parameters outnumber the argument registers, the last register holds the surplus arguments as a list.
        let total = self.params.len() + usize::from(self.rest.is_some());
        let unpacked = if total <= usize::from(MAX_PARAMS) {
            &[][..]
        } else {
            &self.params[usize::from(MAX_PARAMS - 1)..]
        };
        let Operands { imms, hinted, constants } = Operands::of(arena, self, first.0);
        let mut uses = arena.vec_of(0u32, values);
        for block in &self.blocks {
            for inst in &block.insts {
                inst.count_reads(&mut uses, &imms, &hinted);
            }
            block.end.each_use(|value| uses[value.0 as usize] += 1);
        }
        self.unread_arguments(arena, &mut uses);
        let returned: AVec<'_, bool> = self.blocks.iter().map(|block| block.fused_return(&uses, &imms, &hinted)).collect_in(arena);
        let fusable: AVec<'_, bool> = self.blocks.iter().map(|block| block.fused_test(&uses, &imms, &hinted)).collect_in(arena);
        let switched: AVec<'_, Option<Value<'gc>>> = self.blocks.iter().map(|block| block.fused_switch(&uses, &constants)).collect_in(arena);
        let kinded: AVec<'_, bool> = self.blocks.iter().map(|block| block.fused_kind_switch(&uses)).collect_in(arena);
        let mut compared: AVec<'_, Option<(Compare, i16)>> = arena.vec_of(None, count);
        for (index, block) in self.blocks.iter().enumerate() {
            if fusable[index] {
                compared[index] = block.compared_with_constant(&constants);
            }
        }
        // The value that held the result of a fused instruction no longer exists, so the branch or return no longer reads it.
        for (index, block) in self.blocks.iter().enumerate() {
            if (returned[index] || fusable[index] || switched[index].is_some() || kinded[index])
                && let Some(fused) = block.insts.last()
            {
                fused.defs().iter().for_each(|def| uses[def.0 as usize] = 0);
            }
            // A fused comparison with a small integer takes the integer as a constant, so it does not read the value that holds it.
            if compared[index].is_some()
                && let Some(l5::Inst::Prim { args, .. }) = block.insts.last()
            {
                uses[args[1].0 as usize] -= 1;
            }
            // A fused switch takes the enum's type as a constant, so it does not read the value that holds the type.
            if switched[index].is_some()
                && let Some(l5::Inst::Prim { args, .. }) = block.insts.last()
            {
                uses[args[1].0 as usize] -= 1;
            }
        }
        let to = self.forwarding_targets(arena, &uses);
        let (order, inverted, bodies) = self.layout(arena, &to, &fusable);
        // Hints are numbered in the order their instructions are emitted. `operands` marks at most 65,535 instructions, so every number fits.
        let mut hint_of = arena.vec_of(None, values);
        let mut hints = AVec::new_in(arena);
        // The owner tokens of the dot instructions are numbered in the same order. There are no more of them than hints.
        let mut owner_of = arena.vec_of(None, values);
        let mut owners = AVec::new_in(arena);
        for &index in order.iter() {
            for inst in &self.blocks[index].insts {
                if let l5::Inst::Prim { dst, .. } = inst
                    && let Some(hint) = hinted[dst.0 as usize]
                {
                    hint_of[dst.0 as usize] = u16::try_from(first.0 + hints.len()).ok();
                    hints.push(hint.key);
                    if let Some(owner) = hint.owner {
                        owner_of[dst.0 as usize] = u16::try_from(first.1 + owners.len()).ok();
                        owners.push(owner);
                    }
                }
            }
        }
        let mut blocks = AVec::with_capacity_in(count, arena);
        for (index, block) in self.blocks.iter().enumerate() {
            let next = Counted::find(self, index, &fusable, &compared, &imms, &uses, &bodies);
            let fused = returned[index] || fusable[index] || switched[index].is_some() || kinded[index] || next.is_some();
            let kept = block.insts.len() - usize::from(fused);
            let mut insts = AVec::with_capacity_in(kept, arena);
            for (inst, &site) in block.insts[..kept].iter().zip(&block.sites) {
                insts.push(inst.selected(site, &imms, &hinted, &hint_of, &owner_of));
            }
            let end = match (block.insts.last(), &block.end) {
                // The end computes the sum in the counter's register, so no instruction defines it, and the end reads the limit.
                (Some(added), l5::End::Jump(to, args)) if let Some(next) = next => {
                    added.defs().iter().for_each(|def| uses[def.0 as usize] = 0);
                    if let l6::Limit::Val(limit) = next.limit {
                        uses[limit.0 as usize] += 1;
                    }
                    End::LoopNext { to: *to, args, at: next.at, counter: next.counter, step: next.step, compare: next.compare, limit: next.limit, body: next.body, exit: next.exit, branch_if: next.branch_if }
                }
                (Some(l5::Inst::Prim { prim, args, spread, .. }), l5::End::Return(_)) if returned[index] => End::ReturnPrim { prim: *prim, args, spread: *spread },
                (Some(l5::Inst::Prim { prim: Prim::Intrinsic(intrinsic), args, .. }), l5::End::Branch { then, other, .. }) if fusable[index] => {
                    let imm = compared[index];
                    let args = if imm.is_some() {
                        &args[..1]
                    } else {
                        args.as_slice()
                    };
                    End::BranchPrim { intrinsic: *intrinsic, args, imm, then: *then, other: *other, branch_if: inverted[index] }
                }
                (_, l5::End::Jump(target, args)) => End::Jump(*target, args),
                (_, l5::End::Branch { test, then, other }) => End::Branch { test: *test, then: *then, other: *other },
                (Some(l5::Inst::Prim { args, .. }), l5::End::Switch { targets, default, .. }) if let Some(kind) = switched[index] => End::Switch { index: args[0], on: On::Variant(kind), targets, default: *default },
                (Some(l5::Inst::Prim { args, .. }), l5::End::Switch { targets, default, .. }) if kinded[index] => End::Switch { index: args[0], on: On::Kind, targets, default: *default },
                (_, l5::End::Switch { index, keys, targets, default }) => {
                    let on = match keys {
                        l5::Keys::From(low) => On::From(*low),
                        l5::Keys::Of { keys, equal } => On::Of(keys, *equal),
                        l5::Keys::Table { keys, equal } => On::Table(keys, *equal),
                    };
                    End::Switch { index: *index, on, targets, default: *default }
                }
                (_, l5::End::Return(value)) => End::Return(*value),
                (_, l5::End::ReturnAll(value)) => End::ReturnAll(*value),
                (_, l5::End::TailCall { f: callee, args }) => End::TailCall { f: *callee, args },
                // `values` in tail position returns its arguments.
                (_, l5::End::TailPrim { prim: prim @ Prim::Intrinsic(Intrinsic::Values), args, spread }) => End::ReturnPrim { prim: *prim, args, spread: *spread },
                (_, l5::End::TailPrim { prim, args, spread }) => End::TailPrim { prim: *prim, args, spread: *spread },
                // The VM finds the handler in the guard table. The block only goes on to the body.
                (_, l5::End::Guard { body, .. }) => End::Jump(*body, &[]),
            };
            // An instruction fused into the end of the block keeps its own site.
            let end_site = if fused {
                block.sites[kept]
            } else {
                block.end_site
            };
            blocks.push(l6::BlockData { insts, end, end_site });
        }
        l6::Function { source: self, blocks, unpacked, uses, to, order, bodies, hints, owners }
    }
}

/// The fused end of a block that jumps back to a loop header. See [`End::LoopNext`].
struct Counted {
    counter: Val,
    at: usize,
    step: i8,
    compare: Compare,
    limit: l6::Limit,
    body: Block,
    exit: Block,
    branch_if: bool,
}

impl Counted {
    /// Returns the fused end of block `index`, if it ends by adding a small step to a counter and jumping back to the loop header that
    /// compares the counter. The header must do nothing else: the fused jump goes past it.
    fn find(function: &l5::Function<'_, '_>, index: usize, fusable: &[bool], compared: &[Option<(Compare, i16)>], imms: &[Option<Imm<'_>>], uses: &[u32], bodies: &[Option<Block>]) -> Option<Counted> {
        let block = &function.blocks[index];
        let l5::End::Jump(to, args) = &block.end else { return None };
        let header = &function.blocks[to.0 as usize];
        if !fusable[to.0 as usize] || header.guard != block.guard {
            return None;
        }
        let body = bodies[to.0 as usize]?;
        let (Some((l5::Inst::Prim { prim: Prim::Intrinsic(intrinsic), args: tested, .. }, before)), l5::End::Branch { then, other, .. }) = (header.insts.split_last(), &header.end) else { return None };
        for inst in before {
            let l5::Inst::Const(dst, _) = inst else { return None };
            if uses[dst.0 as usize] != 0 {
                return None;
            }
        }
        let counter = *tested.first()?;
        let (compare, limit) = match compared[to.0 as usize] {
            Some((compare, imm)) => (compare, l6::Limit::Imm(i8::try_from(imm).ok()?)),
            None => {
                let limit = *tested.get(1)?;
                match header.params.iter().position(|&param| param == limit) {
                    Some(position) => (intrinsic.compare()?, l6::Limit::Param(position)),
                    None => (intrinsic.compare()?, l6::Limit::Val(limit)),
                }
            }
        };
        let at = header.params.iter().position(|&param| param == counter)?;
        if limit == l6::Limit::Param(at) {
            return None;
        }
        let Some(l5::Inst::Prim { dst, args: added, spread: false, .. }) = block.insts.last() else { return None };
        let Some(Imm::Add(step, operand)) = imms[dst.0 as usize] else { return None };
        if added[operand] != counter || args.get(at) != Some(dst) || uses[dst.0 as usize] != 1 {
            return None;
        }
        let (exit, branch_if) = if body == *then {
            (*other, true)
        } else {
            (*then, false)
        };
        Some(Counted { counter, at, step: i8::try_from(step).ok()?, compare, limit, body, exit, branch_if })
    }
}

/// Selects the `L6` form of an `L5` instruction.
trait Selected<'t, 'gc> {
    fn selected(&'t self, site: u32, imms: &[Option<Imm<'gc>>], hinted: &[Option<Hinted<'gc>>], hint_of: &[Option<u16>], owner_of: &[Option<u16>]) -> Inst<'t, 'gc>;
}

impl<'t, 'gc> Selected<'t, 'gc> for l5::Inst<'t, 'gc> {
    /// Returns the L6 form of `inst`.
    fn selected(&'t self, site: u32, imms: &[Option<Imm<'gc>>], hinted: &[Option<Hinted<'gc>>], hint_of: &[Option<u16>], owner_of: &[Option<u16>]) -> Inst<'t, 'gc> {
        let defs = self.defs();
        let (kind, head, args) = match self {
            l5::Inst::Const(_, value) => (Kind::Single(Single::Const(*value)), None, &[][..]),
            l5::Inst::Upvalue(_, index) => (Kind::Single(Single::Upvalue(*index)), None, &[][..]),
            l5::Inst::Prim { prim: Prim::Slot(op, slot), args, .. } => (Kind::Single(Single::Slot(*op, *slot)), None, args.as_slice()),
            l5::Inst::Prim { dst, prim, args, spread } => match (imms[dst.0 as usize], hint_of[dst.0 as usize], prim) {
                // An instruction with an immediate operand reads only its first argument.
                (Some(Imm::Add(addend, operand)), _, _) => (Kind::Single(Single::AddImm(addend)), None, &args[operand..=operand]),
                (Some(Imm::Field(field)), _, _) => (Kind::Single(Single::Field(field)), None, &args[..1]),
                (Some(Imm::FieldOf(kind, field)), _, _) => (Kind::Single(Single::FieldOf(kind, field)), None, &args[..1]),
                // A hinted instruction reads its table or object, and the argument that its hint names, if any. Its hint holds the key.
                (None, Some(hint), _) => {
                    let extra = match hinted[dst.0 as usize].and_then(|hinted| hinted.extra) {
                        Some(at) => &args[at..=at],
                        None => &[][..],
                    };
                    let kind = match prim {
                        Prim::Intrinsic(Intrinsic::TableRef) => Kind::Single(Single::TableRef(hint)),
                        Prim::Intrinsic(Intrinsic::TableHas) => Kind::Single(Single::TableHas(hint)),
                        Prim::Intrinsic(Intrinsic::StructMetaRef) => Kind::Single(Single::MetaRef(hint)),
                        Prim::Intrinsic(Intrinsic::DotRef) => Kind::Single(Single::DotRef(hint, owner_of[dst.0 as usize].expect("a dot instruction has an owner"))),
                        Prim::Intrinsic(Intrinsic::DotSet) => Kind::Single(Single::DotSet(hint, owner_of[dst.0 as usize].expect("a dot instruction has an owner"))),
                        _ => Kind::Single(Single::TableSet(hint)),
                    };
                    (kind, Some(args[0]), extra)
                }
                (None, None, _) => (Kind::Single(Single::Prim { prim: *prim, spread: *spread }), None, args.as_slice()),
            },
            l5::Inst::Call { f: callee, args, .. } => (Kind::Single(Single::Call), Some(*callee), args.as_slice()),
            l5::Inst::Take { f: callee, args, .. } => (Kind::Take, Some(*callee), args.as_slice()),
            l5::Inst::Closures { codes, .. } => (Kind::Closures(codes), None, &[][..]),
            l5::Inst::Caught { winders, .. } => (Kind::Single(Single::Caught), None, winders.as_slice()),
            l5::Inst::Pin { src, .. } => (Kind::Single(Single::Pin), None, std::slice::from_ref(src)),
            l5::Inst::Store { operands } => (Kind::Store, None, operands.as_slice()),
        };
        Inst { kind, defs, head, args, site }
    }
}

/// Reads the constants of `L5` values.
trait FixnumIn {
    fn fixnum_in(self, constants: &[Option<Value<'_>>]) -> Option<i64>;
}

impl FixnumIn for Val {
    /// Returns the fixnum that this value is in `constants`, if it is a constant one.
    fn fixnum_in(self, constants: &[Option<Value<'_>>]) -> Option<i64> {
        constants[self.0 as usize].and_then(|constant| constant.as_fixnum())
    }
}

/// An immediate constant that an instruction takes in place of an argument register.
#[derive(Clone, Copy)]
enum Imm<'gc> {
    /// The addend of `(+ a k)`, and the position of `a`. `(+ k a)` and `(- a k)` are additions of `a` too.
    Add(i16, usize),
    /// The field index of `(struct-field s k)` or `(struct-fixed-field s k)`.
    Field(u16),
    /// The struct type and the field index of `(struct-ref s type k)`.
    FieldOf(Value<'gc>, u8),
}

impl Imm<'_> {
    /// Returns the position of the argument that the instruction reads.
    fn operand(self) -> usize {
        match self {
            Imm::Add(_, operand) => operand,
            Imm::Field(_) | Imm::FieldOf(..) => 0,
        }
    }
}

impl<'gc> Imm<'gc> {
    /// Returns the immediate form of `(+ left right)` or `(- left right)`, given the fixnums among the arguments.
    ///
    /// `(- a 0)` keeps its own instruction: it is `0.0` for `-0.0`, and `(+ a 0)` is not.
    fn add_immediate(intrinsic: Intrinsic, left: Option<i64>, right: Option<i64>) -> Option<Imm<'gc>> {
        let (addend, operand) = match (intrinsic, left, right) {
            (Intrinsic::Add, _, Some(addend)) => (addend, 0),
            (Intrinsic::Add, Some(addend), None) => (addend, 1),
            (Intrinsic::Sub, _, Some(subtrahend)) if subtrahend != 0 => (subtrahend.checked_neg()?, 0),
            _ => return None,
        };
        Some(Imm::Add(i16::try_from(addend).ok()?, operand))
    }
}

/// What `select` derives from the constant arguments of each instruction, indexed by the value that the instruction defines.
struct Operands<'t, 'gc> {
    /// The immediate operand of each instruction, or `None` for an instruction without one.
    imms: AVec<'t, Option<Imm<'gc>>>,
    /// The value of each value that a constant defines, and `None` for the others.
    constants: AVec<'t, Option<Value<'gc>>>,
    /// The constant operands of each `table-ref` and `table-set!` whose key is a constant. The key can be of any kind: a symbol, a number, or a string of any length.
    /// Such an instruction is emitted with a hint of where it last found its key. See `Op::TableRefHinted`. A function has room for 65,535 hints. A table instruction past that has `None` here.
    hinted: AVec<'t, Option<Hinted<'gc>>>,
}

/// The constant operands of a table or dot instruction that is emitted with a hint.
#[derive(Clone, Copy)]
struct Hinted<'gc> {
    key: Value<'gc>,
    /// The position of the one argument that the instruction reads besides its table or object, or `None` if it reads no other. It is
    /// `None` for a `table-ref` whose default is the constant `#f`, which needs no register for its default, for a `table-has?`, and for a
    /// `dot-ref`.
    extra: Option<usize>,
    /// The owner token of a dot instruction, which the code's hints hold. `None` for a table instruction.
    owner: Option<Value<'gc>>,
}

impl<'t, 'gc: 't> Operands<'t, 'gc> {
    fn of(arena: &'t Arena, function: &l5::Function<'_, 'gc>, first: usize) -> Operands<'t, 'gc> {
        let mut constants: AVec<'t, Option<Value<'gc>>> = arena.vec_of(None, function.values as usize);
        let mut imms = arena.vec_of(None, function.values as usize);
        let mut hinted = arena.vec_of(None, function.values as usize);
        let mut hints = u16::try_from(first).unwrap_or(u16::MAX);
        for inst in function.blocks.iter().flat_map(|block| &block.insts) {
            match inst {
                l5::Inst::Const(dst, value) => constants[dst.0 as usize] = Some(*value),
                l5::Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } => {
                    imms[dst.0 as usize] = match (intrinsic, args.as_slice()) {
                        (Intrinsic::Add | Intrinsic::Sub, [left, right]) => Imm::add_immediate(*intrinsic, left.fixnum_in(&constants), right.fixnum_in(&constants)),
                        (Intrinsic::StructField | Intrinsic::StructFixedField, [_, field]) => field.fixnum_in(&constants).and_then(|number| u16::try_from(number).ok()).map(Imm::Field),
                        (Intrinsic::StructRef, [_, kind, field]) => constants[kind.0 as usize].zip(field.fixnum_in(&constants).and_then(|number| u8::try_from(number).ok())).map(|(kind, field)| Imm::FieldOf(kind, field)),
                        _ => None,
                    };
                    if let (Intrinsic::TableRef | Intrinsic::TableSet, [_, key, last]) = (intrinsic, args.as_slice())
                        && let Some(key) = constants[key.0 as usize]
                        && hints < u16::MAX
                    {
                        // The default has to be `#f` itself. Another false value, such as `#nil`, is a default like any other.
                        let plain = *intrinsic == Intrinsic::TableRef && constants[last.0 as usize] == Some(Value::FALSE);
                        let extra = if plain {
                            None
                        } else {
                            Some(2)
                        };
                        hinted[dst.0 as usize] = Some(Hinted { key, extra, owner: None });
                        hints += 1;
                    }
                    if let (Intrinsic::TableHas | Intrinsic::StructMetaRef, [_, key]) = (intrinsic, args.as_slice())
                        && let Some(key) = constants[key.0 as usize]
                        && hints < u16::MAX
                    {
                        hinted[dst.0 as usize] = Some(Hinted { key, extra: None, owner: None });
                        hints += 1;
                    }
                    // `(dot-ref object name owner)` and `(dot-set! object name owner value)`. A write reads its value.
                    if let (Intrinsic::DotRef | Intrinsic::DotSet, [_, key, owner, ..]) = (intrinsic, args.as_slice())
                        && let Some(key) = constants[key.0 as usize]
                        && let Some(owner) = constants[owner.0 as usize]
                        && hints < u16::MAX
                    {
                        let extra = if *intrinsic == Intrinsic::DotSet {
                            Some(3)
                        } else {
                            None
                        };
                        hinted[dst.0 as usize] = Some(Hinted { key, extra, owner: Some(owner) });
                        hints += 1;
                    }
                }
                _ => {}
            }
        }
        Operands { imms, hinted, constants }
    }
}

/// Counts the reads of an `L5` instruction.
trait CountReads {
    fn count_reads(&self, uses: &mut [u32], imms: &[Option<Imm<'_>>], hinted: &[Option<Hinted<'_>>]);
}

impl CountReads for l5::Inst<'_, '_> {
    /// Counts in `uses` the values that `inst` reads before it defines its own. An instruction with an immediate operand reads only its first argument. A hinted table instruction does not read its key, and reads its last argument unless that is the default `#f`. The closures of a group do not read each other.
    fn count_reads(&self, uses: &mut [u32], imms: &[Option<Imm<'_>>], hinted: &[Option<Hinted<'_>>]) {
        match self {
            l5::Inst::Prim { dst, args, .. } if let Some(imm) = imms[dst.0 as usize] => uses[args[imm.operand()].0 as usize] += 1,
            l5::Inst::Prim { dst, args, .. } if let Some(hint) = hinted[dst.0 as usize] => {
                uses[args[0].0 as usize] += 1;
                if let Some(at) = hint.extra {
                    uses[args[at].0 as usize] += 1;
                }
            }
            l5::Inst::Closures { dsts, .. } => self.each_use(|value| {
                if !dsts.contains(&value) {
                    uses[value.0 as usize] += 1;
                }
            }),
            _ => self.each_use(|value| uses[value.0 as usize] += 1),
        }
    }
}

/// Finds the arguments of jumps that nothing reads.
trait UnreadArguments {
    fn unread_arguments(&self, arena: &Arena, uses: &mut [u32]);
}

impl UnreadArguments for l5::Function<'_, '_> {
    /// Removes from `uses` the reads of the jumps that pass a value to a block parameter that nothing reads. The emitted jump does not
    /// move such a value. A value that a jump passed only there is then unread too, so it gets no register.
    fn unread_arguments(&self, arena: &Arena, uses: &mut [u32]) {
        let count = self.blocks.len();
        let mut param_of = arena.vec_of(None, uses.len());
        let mut unread = arena.vec();
        for (index, block) in self.blocks.iter().enumerate() {
            for (position, &param) in block.params.iter().enumerate() {
                param_of[param.0 as usize] = Some((index, position));
                if uses[param.0 as usize] == 0 {
                    unread.push(param);
                }
            }
        }
        if unread.is_empty() {
            return;
        }
        let mut jumps = arena.vec_of(arena.vec(), count);
        for (index, block) in self.blocks.iter().enumerate() {
            if let l5::End::Jump(to, _) = block.end {
                jumps[to.0 as usize].push(index);
            }
        }
        while let Some(param) = unread.pop() {
            let Some((target, position)) = param_of[param.0 as usize] else { continue };
            for &from in jumps[target].iter() {
                let l5::End::Jump(_, args) = &self.blocks[from].end else { unreachable!("only jumps are recorded") };
                let arg = args[position];
                uses[arg.0 as usize] -= 1;
                if uses[arg.0 as usize] == 0 && param_of[arg.0 as usize].is_some() {
                    unread.push(arg);
                }
            }
        }
    }
}

/// Finds the ends of an `L5` block that fuse with its last instruction.
trait Fusing<'gc> {
    fn fused_return(&self, uses: &[u32], imms: &[Option<Imm<'_>>], hinted: &[Option<Hinted<'_>>]) -> bool;
    fn fused_test(&self, uses: &[u32], imms: &[Option<Imm<'_>>], hinted: &[Option<Hinted<'_>>]) -> bool;
    fn compared_with_constant(&self, constants: &[Option<Value<'_>>]) -> Option<(Compare, i16)>;
    fn fused_switch(&self, uses: &[u32], constants: &[Option<Value<'gc>>]) -> Option<Value<'gc>>;
    fn fused_kind_switch(&self, uses: &[u32]) -> bool;
}

impl<'gc> Fusing<'gc> for l5::BlockData<'_, 'gc> {
    /// Returns whether `block` ends by returning the result of an intrinsic that has a tail-return form, and nothing else reads that result.
    fn fused_return(&self, uses: &[u32], imms: &[Option<Imm<'_>>], hinted: &[Option<Hinted<'_>>]) -> bool {
        let (Some(l5::Inst::Prim { dst, prim, args, spread }), l5::End::Return(returned)) = (self.insts.last(), &self.end) else { return false };
        // A tail-return form stages its arguments over registers that nothing reads after it. In a guard's body, the handler can still read
        // them if the intrinsic faults.
        if self.guard.is_some() {
            return false;
        }
        let tail = match prim {
            // Bound to a value, `values` gives one value, and fails with any other number of arguments. In tail position it is a tail end of its own.
            Prim::Intrinsic(Intrinsic::Values) => false,
            // An instruction with an immediate operand or a table hint has no tail-return form. It is emitted as it is and followed by a return.
            Prim::Intrinsic(_) => !spread && imms[dst.0 as usize].is_none() && hinted[dst.0 as usize].is_none(),
            // A machine operation returns its result with `Op::TailCallMachine`, if its arguments fit in a row of registers.
            Prim::Machine(_) => !spread && args.len() <= crate::allocate::STAGE,
            Prim::Request(_) | Prim::Slot(..) | Prim::Host { .. } => false,
        };
        tail && dst == returned && uses[dst.0 as usize] == 1
    }

    /// Returns whether `block` ends by branching on the result of an intrinsic test of one or two arguments, and nothing else reads that result.
    ///
    /// A test with a table hint is not fused: the branch form of an intrinsic has no hint, and would search the table each time.
    fn fused_test(&self, uses: &[u32], imms: &[Option<Imm<'_>>], hinted: &[Option<Hinted<'_>>]) -> bool {
        let (Some(l5::Inst::Prim { dst, prim: Prim::Intrinsic(_), args, spread: false }), l5::End::Branch { test, .. }) = (self.insts.last(), &self.end) else {
            return false;
        };
        dst == test && uses[dst.0 as usize] == 1 && (1..=2).contains(&args.len()) && imms[dst.0 as usize].is_none() && hinted[dst.0 as usize].is_none()
    }

    /// Returns the comparison and the constant if the fused test of `block` compares a value with a fixnum constant that fits in 16
    /// bits, such as `(< i 100)`. The constant must be the second operand.
    fn compared_with_constant(&self, constants: &[Option<Value<'_>>]) -> Option<(Compare, i16)> {
        let Some(l5::Inst::Prim { prim: Prim::Intrinsic(intrinsic), args, spread: false, .. }) = self.insts.last() else { return None };
        let &[_, constant] = args.as_slice() else { return None };
        let compare = intrinsic.compare()?;
        let number = constants[constant.0 as usize]?.as_fixnum()?;
        Some((compare, i16::try_from(number).ok()?))
    }

    /// Returns the enum's type if `block` ends by switching on `(variant-index value type)` with a constant type, and nothing else reads the
    /// result. The switch must start its table at 0, and have fewer than 2^16 targets.
    fn fused_switch(&self, uses: &[u32], constants: &[Option<Value<'gc>>]) -> Option<Value<'gc>> {
        let (Some(l5::Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::VariantIndex), args, spread: false }), l5::End::Switch { index, keys: l5::Keys::From(0), targets, .. }) = (self.insts.last(), &self.end) else {
            return None;
        };
        let &[_, kind] = args.as_slice() else { return None };
        if dst != index || uses[dst.0 as usize] != 1 || u16::try_from(targets.len()).is_err() {
            return None;
        }
        constants[kind.0 as usize]
    }

    /// Returns whether `block` ends by switching on `(kind-index value)`, and nothing else reads the result. The switch must start
    /// its table at 0, and have fewer than 2^16 targets.
    fn fused_kind_switch(&self, uses: &[u32]) -> bool {
        let (Some(l5::Inst::Prim { dst, prim: Prim::Intrinsic(Intrinsic::KindIndex), spread: false, .. }), l5::End::Switch { index, keys: l5::Keys::From(0), targets, .. }) = (self.insts.last(), &self.end) else {
            return false;
        };
        dst == index && uses[dst.0 as usize] == 1 && u16::try_from(targets.len()).is_ok()
    }
}

/// Orders the blocks of an `L5` function.
trait Layout {
    fn layout<'t>(&self, arena: &'t Arena, to: &[usize], fusable: &[bool]) -> (AVec<'t, usize>, AVec<'t, bool>, AVec<'t, Option<Block>>);
    fn reaches_loop_header(&self, arena: &Arena, to: &[usize], placed: &[bool], start: usize, header: usize) -> bool;
    fn forwarding_targets<'t>(&self, arena: &'t Arena, uses: &[u32]) -> AVec<'t, usize>;
    fn forwarded_target(&self, uses: &[u32], index: usize) -> Option<usize>;
}

impl Layout for l5::Function<'_, '_> {
    /// Computes basic block layout order via depth-first traversal, arranging fall-through jumps along hot edges
    /// and inverting loop condition branches so that loop bodies fall through while loop exits branch away.
    ///
    /// Also returns the target that goes on with the loop for each fused test that starts a loop: the one target whose paths come back.
    fn layout<'t>(&self, arena: &'t Arena, to: &[usize], fusable: &[bool]) -> (AVec<'t, usize>, AVec<'t, bool>, AVec<'t, Option<Block>>) {
        let count = self.blocks.len();
        let (mut order, mut placed, mut inverted) = (AVec::with_capacity_in(count, arena), arena.vec_of(false, count), arena.vec_of(false, count));
        let mut bodies = arena.vec_of(None, count);
        let mut stack = ragwort_common_alloc::vec_in![arena; 0];
        while let Some(block) = stack.pop() {
            let block = to[block];
            if placed[block] {
                continue;
            }
            placed[block] = true;
            order.push(block);
            match &self.blocks[block].end {
                l5::End::Jump(next, _) => stack.push(next.0 as usize),
                l5::End::Branch { then, other, .. } => {
                    let (then, other) = (to[then.0 as usize], to[other.0 as usize]);
                    let (loops_then, loops_other) = if fusable[block] {
                        (self.reaches_loop_header(arena, to, &placed, then, block), self.reaches_loop_header(arena, to, &placed, other, block))
                    } else {
                        (false, false)
                    };
                    let invert = loops_other && !loops_then;
                    inverted[block] = invert;
                    if loops_then != loops_other {
                        let body = if loops_then {
                            then
                        } else {
                            other
                        };
                        bodies[block] = Some(Block(body as u32));
                    }
                    let branches = if invert {
                        [then, other]
                    } else {
                        [other, then]
                    };
                    stack.extend(branches);
                }
                // The body follows the block, and the handler comes later.
                l5::End::Guard { body, handler } => stack.extend([handler.0 as usize, body.0 as usize]),
                // The arms follow in order, and the default comes last.
                l5::End::Switch { targets, default, .. } => {
                    stack.push(default.0 as usize);
                    stack.extend(targets.iter().rev().map(|target| target.0 as usize));
                }
                l5::End::Return(_) | l5::End::ReturnAll(_) | l5::End::TailCall { .. } | l5::End::TailPrim { .. } => {}
            }
        }
        (order, inverted, bodies)
    }

    /// Heuristically checks (up to a small bounded depth) whether all outgoing paths from block `start` lead to
    /// an already placed block, indicating a backward loop edge, and one of them leads back to `header`. The exit of an inner loop
    /// leads to the header of the outer loop, so it is not the inner loop's body.
    fn reaches_loop_header(&self, arena: &Arena, to: &[usize], placed: &[bool], start: usize, header: usize) -> bool {
        let mut ways = ragwort_common_alloc::vec_in![arena; start];
        let mut seen = 0;
        let mut back = false;
        while let Some(block) = ways.pop() {
            let block = to[block];
            if placed[block] {
                back |= block == header;
                continue;
            }
            seen += 1;
            if seen > 64 {
                return false;
            }
            match &self.blocks[block].end {
                l5::End::Jump(next, _) => ways.push(next.0 as usize),
                l5::End::Branch { then, other, .. } => ways.extend([then.0 as usize, other.0 as usize]),
                l5::End::Guard { body, handler } => ways.extend([body.0 as usize, handler.0 as usize]),
                l5::End::Switch { targets, default, .. } => ways.extend(targets.iter().chain([default]).map(|target| target.0 as usize)),
                l5::End::Return(_) | l5::End::ReturnAll(_) | l5::End::TailCall { .. } | l5::End::TailPrim { .. } => return false,
            }
        }
        back
    }

    /// Computes the effective jump target for each basic block, bypassing intermediate blocks that contain only an unconditional jump.
    /// A constant that nothing reads does not count, and neither does an argument of a parameter that nothing reads.
    fn forwarding_targets<'t>(&self, arena: &'t Arena, uses: &[u32]) -> AVec<'t, usize> {
        (0..self.blocks.len())
            .map(|index| {
                if self.forwarded_target(uses, index).is_none() {
                    return index;
                }
                let (mut at, mut seen) = (index, ragwort_common_alloc::vec_in![arena; index]);
                while let Some(to) = self.forwarded_target(uses, at) {
                    if seen.contains(&to) {
                        return index;
                    }
                    seen.push(to);
                    at = to;
                }
                at
            })
            .collect_in(arena)
    }

    /// Returns the block that block `index` forwards to, if it only jumps there. See [`l5::Function::forwarding_targets`].
    fn forwarded_target(&self, uses: &[u32], index: usize) -> Option<usize> {
        let block = &self.blocks[index];
        if index == 0 || !block.params.is_empty() {
            return None;
        }
        let l5::End::Jump(to, _) = block.end else { return None };
        let unread_consts = block.insts.iter().all(|inst| matches!(inst, l5::Inst::Const(dst, _) if uses[dst.0 as usize] == 0));
        let unread_params = self.blocks[to.0 as usize].params.iter().all(|param| uses[param.0 as usize] == 0);
        if unread_consts && unread_params {
            return Some(to.0 as usize);
        }
        None
    }
}
