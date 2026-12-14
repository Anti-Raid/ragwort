//! What each instruction reads, writes, and where it goes next.

use ragwort_bytecode_core::Op;
use ragwort_common_core::gc::WINDOW;

use crate::Problem;
use crate::operands::stops;

/// A set of registers of the frame window, one bit for each.
pub(crate) type Registers = u64;

const _: () = assert!(WINDOW == 64, "a set of registers is one bit for each register");

/// Where an instruction goes next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Flow {
    /// Goes on with the next instruction.
    Next,
    /// Jumps by this offset from the next instruction.
    Jump(i32),
    /// Goes on with the next instruction, or jumps by this offset from it.
    Branch(i32),
    /// Jumps through one of this many entries, which follow the instruction.
    Table(usize),
    /// Jumps through the entries of the switch table that is this constant.
    TableIn(u32),
    /// Leaves the frame: a return or a tail call.
    Leaves,
    /// Never goes on: a raise or an abort.
    Stops,
}

/// How an instruction uses the values in the accumulator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Takes {
    Nothing,
    /// Reads one value.
    One,
    /// Reads every value. The values can be in registers, from the base of the call that returned them.
    All,
}

/// What an instruction leaves in the accumulator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Gives {
    Nothing,
    /// The value of an operation.
    Value,
    /// The values of a procedure called with its frame at this register. Every register from there on is the callee's during the
    /// call, and the values can come back in them.
    Call(u8),
}

/// The effects of one instruction.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Effect {
    pub(crate) reads: Registers,
    pub(crate) writes: Registers,
    pub(crate) flow: Flow,
    pub(crate) takes: Takes,
    pub(crate) gives: Gives,
    /// The register a call's frame starts at, for a call that returns to this frame.
    pub(crate) frame: Option<u8>,
    /// Whether a guard of the frame can catch a raise at the instruction.
    pub(crate) raises: bool,
    /// The registers read as spill buffers.
    pub(crate) spills: Registers,
    /// The register that a spill buffer is made in.
    pub(crate) spill: Registers,
}

impl Effect {
    fn new(reads: Registers, writes: Registers) -> Self {
        Effect { reads, writes, flow: Flow::Next, takes: Takes::Nothing, gives: Gives::Nothing, frame: None, raises: true, spills: 0, spill: 0 }
    }

    /// Marks an instruction that never raises. Its faults are fatal, so no guard sees them.
    fn quiet(self) -> Self {
        Effect { raises: false, ..self }
    }

    fn flow(self, flow: Flow) -> Self {
        Effect { flow, ..self }
    }

    fn gives(self, gives: Gives) -> Self {
        Effect { gives, ..self }
    }

    fn takes(self, takes: Takes) -> Self {
        Effect { takes, ..self }
    }

    /// Marks a call that returns to this frame, with the callee's frame at `base`.
    fn call(self, base: u8) -> Self {
        Effect { gives: Gives::Call(base), frame: Some(base), ..self }
    }
}

/// Returns register `register` as a set.
pub(crate) fn one(register: u8) -> Result<Registers, Problem> {
    if usize::from(register) >= WINDOW {
        return Err(Problem::OutsideWindow(register));
    }
    Ok(1 << register)
}

/// Returns the `count` registers from `first`.
pub(crate) fn span(first: u8, count: usize) -> Result<Registers, Problem> {
    if usize::from(first) + count > WINDOW {
        return Err(Problem::OutsideWindow(first));
    }
    if count == 0 {
        return Ok(0);
    }
    Ok((u64::MAX >> (WINDOW - count)) << first)
}

/// Returns the registers below `register`.
pub(crate) fn below(register: u8) -> Registers {
    span(0, usize::from(register).min(WINDOW)).unwrap_or(0)
}

/// Returns the effects of `op`.
pub(crate) fn effect(op: Op) -> Result<Effect, Problem> {
    let effect = match op {
        Op::Move { dst, src } => Effect::new(one(src)?, one(dst)?).quiet(),
        Op::Move2 { dst1, src1, dst2, src2 } => Effect::new(one(src1)? | one(src2)?, one(dst1)? | one(dst2)?).quiet(),
        Op::LoadConst { dst, .. } | Op::LoadWinders { dst } | Op::LoadUpvalue { dst, .. } => Effect::new(0, one(dst)?).quiet(),
        Op::NewSpill { dst, .. } => Effect { spill: one(dst)?, ..Effect::new(0, one(dst)?).quiet() },
        Op::LoadSlot { dst, .. } => Effect::new(0, one(dst)?).quiet(),
        Op::LoadSlotChecked { dst, .. } => Effect::new(0, one(dst)?),
        Op::StoreSlot { src, .. } => Effect::new(one(src)?, 0).quiet(),
        Op::StoreSlotChecked { src, .. } => Effect::new(one(src)?, 0),
        Op::Jump { offset } => Effect::new(0, 0).flow(Flow::Jump(offset)).quiet(),
        Op::JumpIfFalse { test, offset } => Effect::new(one(test)?, 0).flow(Flow::Branch(offset)).quiet(),
        Op::Switch { index, count, .. } => {
            let entries = usize::try_from(count).map_err(|_| Problem::SwitchSize)?.checked_add(1).ok_or(Problem::SwitchSize)?;
            Effect::new(one(index)?, 0).flow(Flow::Table(entries))
        }
        Op::SwitchVariant { value, count, .. } | Op::SwitchKind { value, count } => Effect::new(one(value)?, 0).flow(Flow::Table(usize::from(count) + 1)),
        Op::SwitchKeys { value, count, .. } => Effect::new(one(value)?, 0).flow(Flow::Table(usize::from(count) + 1)),
        Op::SwitchTable { value, table, .. } => Effect::new(one(value)?, 0).flow(Flow::TableIn(table)),
        Op::BranchIntrinsic1 { a, offset, .. } | Op::BranchCmpImm { a, offset, .. } => Effect::new(one(a)?, 0).flow(Flow::Branch(i32::from(offset))),
        Op::BranchIntrinsic2 { a, b, offset, .. } | Op::BranchCmp { a, b, offset, .. } => Effect::new(one(a)? | one(b)?, 0).flow(Flow::Branch(i32::from(offset))),
        Op::LoopNext { a, b, offset, .. } => Effect::new(one(a)? | one(b)?, one(a)?).flow(Flow::Branch(i32::from(offset))),
        Op::LoopNextImm { a, offset, .. } => Effect::new(one(a)?, one(a)?).flow(Flow::Branch(i32::from(offset))),
        // A call passes the procedure and its arguments, `args + 1` registers.
        Op::Call { base, args } => Effect::new(span(base, usize::from(args) + 1)?, 0).call(base),
        Op::TailCall { base, args } => Effect::new(span(base, usize::from(args) + 1)?, 0).flow(Flow::Leaves),
        Op::CallReceived { base } => Effect::new(one(base)?, 0).takes(Takes::All).call(base),
        Op::TailCallReceived { base } => Effect::new(one(base)?, 0).takes(Takes::All).flow(Flow::Leaves),
        Op::TakeValues { base, count } => Effect::new(0, span(base, usize::from(count))?).takes(Takes::All),
        Op::Return { src } => Effect::new(one(src)?, 0).flow(Flow::Leaves).quiet(),
        Op::LoadAcc { dst } => Effect::new(0, one(dst)?).takes(Takes::One),
        Op::LoadValues { dst } => Effect::new(0, one(dst)?).takes(Takes::All),
        Op::ReturnReceived => Effect::new(0, 0).takes(Takes::All).flow(Flow::Leaves),
        Op::ReturnValues { src, count } => Effect::new(span(src, usize::from(count))?, 0).flow(Flow::Leaves),
        Op::ReturnSpread { base, args } => {
            if args == 0 {
                return Err(Problem::NoList);
            }
            Effect::new(span(base, usize::from(args))?, 0).flow(Flow::Leaves)
        }
        // The registers that the closures capture are read by the caller, which knows their capture lists.
        Op::NewClosure { dst, count, .. } => Effect::new(0, span(dst, usize::from(count))?).quiet(),
        Op::Intrinsic { base, args, .. } | Op::CallMachine { base, args, .. } => Effect::new(span(base, usize::from(args))?, 0).gives(Gives::Value),
        Op::TailIntrinsic { base, args, .. } | Op::TailCallMachine { base, args, .. } => Effect::new(span(base, usize::from(args))?, 0).flow(Flow::Leaves),
        Op::ApplyIntrinsic { base, args, .. } | Op::ApplyMachine { base, args, .. } => {
            if args == 0 {
                return Err(Problem::NoList);
            }
            Effect::new(span(base, usize::from(args))?, 0).gives(Gives::Value)
        }
        Op::Machine1 { dst, a, .. } | Op::Car { dst, a } | Op::Cdr { dst, a } | Op::AddImm { dst, a, .. } => Effect::new(one(a)?, one(dst)?),
        Op::StructField { dst, a, .. } | Op::StructRef { dst, a, .. } | Op::Intrinsic1 { dst, a, .. } => Effect::new(one(a)?, one(dst)?),
        Op::Machine2 { dst, a, b, .. } | Op::Add { dst, a, b } | Op::Sub { dst, a, b } | Op::Mul { dst, a, b } => Effect::new(one(a)? | one(b)?, one(dst)?),
        Op::VectorRef { dst, a, b } | Op::Intrinsic2 { dst, a, b, .. } => Effect::new(one(a)? | one(b)?, one(dst)?),
        Op::Machine0 { dst, .. } => Effect::new(0, one(dst)?),
        Op::Intrinsic3 { dst, a, b, c, .. } => Effect::new(one(a)? | one(b)? | one(c)?, one(dst)?),
        Op::TableRefHinted { dst, table, .. } | Op::TableHasHinted { dst, table, .. } => Effect::new(one(table)?, one(dst)?),
        Op::TableRefOrHinted { dst, table, default, .. } => Effect::new(one(table)? | one(default)?, one(dst)?),
        Op::TableSetHinted { dst, table, value, .. } => Effect::new(one(table)? | one(value)?, one(dst)?),
        Op::DotRefHinted { dst, object, .. } | Op::StructMetaRefHinted { dst, object, .. } => Effect::new(one(object)?, one(dst)?),
        Op::DotSetHinted { dst, object, value, .. } => Effect::new(one(object)? | one(value)?, one(dst)?),
        Op::CallRequest { base, args, request } | Op::ApplyRequest { base, args, request } => {
            if args == 0 && matches!(op, Op::ApplyRequest { .. }) {
                return Err(Problem::NoList);
            }
            let effect = Effect::new(span(base, usize::from(args))?, 0).call(base);
            if stops(request) {
                effect.flow(Flow::Stops)
            } else {
                effect
            }
        }
        Op::TailCallRequest { base, args, .. } => Effect::new(span(base, usize::from(args))?, 0).flow(Flow::Leaves),
        // A host call can reply with a call of a procedure, which runs in a frame at `base`.
        Op::CallHost { base, args, .. } => Effect::new(span(base, usize::from(args))?, 0).call(base),
        Op::ApplyHost { base, args, .. } => {
            if args == 0 {
                return Err(Problem::NoList);
            }
            Effect::new(span(base, usize::from(args))?, 0).call(base)
        }
        Op::TailCallHost { base, args, .. } => Effect::new(span(base, usize::from(args))?, 0).flow(Flow::Leaves),
        Op::TailApplyHost { base, args, .. } => {
            if args == 0 {
                return Err(Problem::NoList);
            }
            Effect::new(span(base, usize::from(args))?, 0).flow(Flow::Leaves)
        }
        Op::TailApplyRequest { base, args, .. } => {
            if args == 0 {
                return Err(Problem::NoList);
            }
            Effect::new(span(base, usize::from(args))?, 0).flow(Flow::Leaves)
        }
        Op::LoadSpill { dst, spill, .. } => Effect { spills: one(spill)?, ..Effect::new(one(spill)?, one(dst)?).quiet() },
        Op::StoreSpill { src, spill, .. } => Effect { spills: one(spill)?, ..Effect::new(one(src)? | one(spill)?, 0).quiet() },
    };
    Ok(effect)
}
