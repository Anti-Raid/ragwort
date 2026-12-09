//! Checks the operands of an instruction that index a table of the function or of the machine.

use ragwort_types::constant::Constants;
use ragwort_types::table::Table;
use ragwort_vm_core::gc::{Mutation, Value};
use ragwort_vm_core::objects::{Bytecode, BytecodeFields};
use ragwort_vm_core::{Capture, CoreIntrinsic, Groups, IntrinsicFn, Op, Request};

use crate::Problem;
use crate::effect::{Registers, one, span};

/// What the operands of a function's instructions index.
pub(crate) struct Tables<'gc> {
    pub(crate) constants: Constants<'gc>,
    /// The number of upvalues of a closure of the function.
    pub(crate) upvalues: usize,
    /// The number of slots of the function's hints and owner tokens.
    pub(crate) hints: usize,
    /// The register of the return link.
    pub(crate) link: u8,
    /// Each register that a spill buffer is made in, with the number of its slots.
    pub(crate) spills: Vec<(u8, u32)>,
    /// The intrinsic groups of the machine, if the compiler knows them.
    pub(crate) groups: Option<Groups>,
}

/// The kind of intrinsic instruction.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Called {
    Value,
    Reply,
}

impl<'gc> Tables<'gc> {
    /// Checks the operands of `op` that index a table.
    pub(crate) fn check(&self, mc: &Mutation<'gc>, op: Op) -> Result<(), Problem> {
        match op {
            Op::LoadConst { index, .. } | Op::StructRef { kind: index, .. } | Op::SwitchVariant { kind: index, .. } => {
                self.constant(mc, index)?;
            }
            Op::SwitchKeys { count, keys, .. } => {
                if count > 0 {
                    self.constant(mc, keys.checked_add(u32::from(count) - 1).ok_or(Problem::NoConstant(keys))?)?;
                }
            }
            Op::SwitchTable { table, .. } => {
                self.entries(mc, table)?;
            }
            Op::LoadUpvalue { index, .. } => {
                if index as usize >= self.upvalues {
                    return Err(Problem::NoUpvalue(index));
                }
            }
            Op::TableRefHinted { hint, .. } | Op::TableRefOrHinted { hint, .. } | Op::TableSetHinted { hint, .. } | Op::TableHasHinted { hint, .. } | Op::StructMetaRefHinted { hint, .. } => {
                self.hint(hint)?;
            }
            Op::DotRefHinted { hint, owner, .. } | Op::DotSetHinted { hint, owner, .. } => {
                self.hint(hint)?;
                // Owner tokens are counted from the end, after the hints.
                let used = ragwort_vm_core::objects::HINT_SLOTS * (usize::from(hint) + 1) + usize::from(owner) + 1;
                if used > self.hints {
                    return Err(Problem::NoOwner(owner));
                }
            }
            Op::LoadSpill { spill, slot, .. } | Op::StoreSpill { spill, slot, .. } => self.spill(spill, slot)?,
            Op::CallCore { args, intrinsic, .. } | Op::TailCallCore { args, intrinsic, .. } => core(intrinsic, usize::from(args))?,
            Op::CallCore1 { intrinsic, .. } | Op::BranchCore1 { intrinsic, .. } => core(intrinsic, 1)?,
            Op::CallCore2 { intrinsic, .. } | Op::BranchCore2 { intrinsic, .. } => core(intrinsic, 2)?,
            Op::CallCore3 { intrinsic, .. } => core(intrinsic, 3)?,
            Op::CallRequest { args, request, .. } | Op::TailCallRequest { args, request, .. } => {
                if !request.takes(usize::from(args)) {
                    return Err(Problem::RequestCount(args));
                }
            }
            Op::Intrinsic { index, .. } | Op::TailIntrinsic { index, .. } | Op::Intrinsic1 { index, .. } | Op::Intrinsic2 { index, .. } => self.intrinsic(index, Called::Value)?,
            Op::Intrinsic3 { index, .. } | Op::ApplyIntrinsic { index, .. } => self.intrinsic(index, Called::Value)?,
            Op::CallIntrinsic { index, .. } | Op::TailCallIntrinsic { index, .. } => self.intrinsic(index, Called::Reply)?,
            _ => {}
        }
        // A call that returns to this frame needs the frame's link below the callee's frame.
        if let Op::Call { base, .. } | Op::CallReceived { base } | Op::CallRequest { base, .. } | Op::ApplyRequest { base, .. } | Op::CallIntrinsic { base, .. } = op
            && base <= self.link
        {
            return Err(Problem::CallAtLink(base));
        }
        Ok(())
    }

    /// Returns the registers that the closures made by `NewClosure { dst, count, code }` capture, and the spill registers among
    /// them. A closure of the group itself exists before any capture is read, so its register is not among them.
    pub(crate) fn captured(&self, mc: &Mutation<'gc>, dst: u8, count: u8, code: u32) -> Result<(Registers, Registers), Problem> {
        let group = span(dst, usize::from(count))?;
        let (mut read, mut spills) = (0, 0);
        for offset in 0..u32::from(count) {
            let index = code.checked_add(offset).ok_or(Problem::NoConstant(code))?;
            let made = self.constant(mc, index)?.downcast::<Bytecode>(mc).ok_or(Problem::NotCode(index))?;
            for &capture in made.captures(mc).map_or(&[][..], |captures| captures) {
                match capture {
                    Capture::Register(register) => read |= one(register)?,
                    Capture::Upvalue(upvalue) => {
                        if upvalue as usize >= self.upvalues {
                            return Err(Problem::NoUpvalue(upvalue));
                        }
                    }
                    Capture::Spill { spill, slot } => {
                        self.spill(spill, slot)?;
                        read |= one(spill)?;
                        spills |= one(spill)?;
                    }
                }
            }
        }
        Ok((read & !group, spills))
    }

    fn constant(&self, mc: &Mutation<'gc>, index: u32) -> Result<Value<'gc>, Problem> {
        self.constants.get(mc, index).ok_or(Problem::NoConstant(index))
    }

    /// Returns the number of entries of the switch whose table is constant `index`: the default, and one for each number that the
    /// table maps a key to.
    pub(crate) fn entries(&self, mc: &Mutation<'gc>, index: u32) -> Result<usize, Problem> {
        let constant = self.constant(mc, index)?;
        let table = Table::of(constant).ok_or(Problem::NotTable(index))?;
        let mut last = 0;
        for (_, entry) in table.entries(mc).map_err(|_| Problem::NotTable(index))? {
            let entry = entry.as_fixnum().and_then(|entry| usize::try_from(entry).ok()).filter(|&entry| entry > 0).ok_or(Problem::NotTable(index))?;
            last = last.max(entry);
        }
        last.checked_add(1).ok_or(Problem::SwitchSize)
    }

    fn hint(&self, hint: u16) -> Result<(), Problem> {
        let end = ragwort_vm_core::objects::HINT_SLOTS * (usize::from(hint) + 1);
        if end > self.hints {
            return Err(Problem::NoHint(hint));
        }
        Ok(())
    }

    /// Checks that each spill buffer made in register `spill` has slot `slot`. The flow pass checks that a buffer is there.
    pub(crate) fn spill(&self, spill: u8, slot: u32) -> Result<(), Problem> {
        let mut made = false;
        for &(register, slots) in &self.spills {
            if register == spill {
                made = true;
                if slot >= slots {
                    return Err(Problem::NoSpillSlot(slot));
                }
            }
        }
        if made {
            Ok(())
        } else {
            Err(Problem::NoSpill(spill))
        }
    }

    /// Checks operation `index` of the machine's groups: it exists, and it is a value or reply operation as `called` says. A wrong
    /// number of arguments is not checked: the operation raises an arity error for it.
    fn intrinsic(&self, index: u16, called: Called) -> Result<(), Problem> {
        let Some(groups) = self.groups else { return Ok(()) };
        let def = groups.at(index).ok_or(Problem::NoIntrinsic(index))?.def();
        let kind = match def.run {
            IntrinsicFn::Value(_) => Called::Value,
            IntrinsicFn::Reply(_) => Called::Reply,
        };
        if kind != called {
            if called == Called::Value {
                return Err(Problem::ReplyAsValue(index));
            }
            return Err(Problem::ValueAsReply(index));
        }
        Ok(())
    }
}

/// Checks that core intrinsic `intrinsic` takes `args` arguments. The VM refuses a wrong count only for an intrinsic of fixed arity.
/// Any other intrinsic raises an arity error for it.
fn core(intrinsic: CoreIntrinsic, args: usize) -> Result<(), Problem> {
    if intrinsic.arity().is_some_and(|arity| usize::from(arity) != args) {
        return Err(Problem::CoreCount(intrinsic));
    }
    Ok(())
}

/// Returns whether `request` never returns to the instruction after it.
pub(crate) fn stops(request: Request) -> bool {
    matches!(request, Request::Raise | Request::Abort)
}
