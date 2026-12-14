//! Checks the operands of an instruction that index a table of the function or of the machine.

use ragwort_common_types::constant::Constants;
use ragwort_common_types::table::Table;
use ragwort_common_core::gc::{Mutation, Value};
use ragwort_bytecode_core::objects::{Bytecode, BytecodeFields};
use ragwort_common_core::host::HostDef;
use ragwort_common_core::{MachineOp, Request};
use ragwort_bytecode_core::{Capture, Op};
use ragwort_common_intrinsics::Intrinsic;

use crate::Problem;
use crate::effect::{Registers, one, span};

/// What the operands of a function's instructions index.
pub(crate) struct Tables<'gc, 'h> {
    pub(crate) constants: Constants<'gc>,
    /// The number of upvalues of a closure of the function.
    pub(crate) upvalues: usize,
    /// The number of slots of the function's hints and owner tokens.
    pub(crate) hints: usize,
    /// The register of the return link.
    pub(crate) link: u8,
    /// Each register that a spill buffer is made in, with the number of its slots.
    pub(crate) spills: Vec<(u8, u32)>,
    /// The declarations of the host libraries, in order.
    pub(crate) hosts: &'h [&'h [HostDef]],
}

impl<'gc> Tables<'gc, '_> {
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
                let used = ragwort_bytecode_core::objects::HINT_SLOTS * (usize::from(hint) + 1) + usize::from(owner) + 1;
                if used > self.hints {
                    return Err(Problem::NoOwner(owner));
                }
            }
            Op::LoadSpill { spill, slot, .. } | Op::StoreSpill { spill, slot, .. } => self.spill(spill, slot)?,
            Op::Intrinsic { args, intrinsic, .. } | Op::TailIntrinsic { args, intrinsic, .. } => Self::intrinsic(intrinsic, Some(usize::from(args)))?,
            Op::Intrinsic1 { intrinsic, .. } | Op::BranchIntrinsic1 { intrinsic, .. } => Self::intrinsic(intrinsic, Some(1))?,
            Op::Intrinsic2 { intrinsic, .. } | Op::BranchIntrinsic2 { intrinsic, .. } => Self::intrinsic(intrinsic, Some(2))?,
            Op::Intrinsic3 { intrinsic, .. } => Self::intrinsic(intrinsic, Some(3))?,
            // An apply passes the elements of a list, so the VM counts its arguments.
            Op::ApplyIntrinsic { intrinsic, .. } => Self::intrinsic(intrinsic, None)?,
            Op::Machine0 { op, .. } => Self::machine(op, 0)?,
            Op::Machine1 { op, .. } => Self::machine(op, 1)?,
            Op::Machine2 { op, .. } => Self::machine(op, 2)?,
            Op::CallMachine { args, op, .. } | Op::TailCallMachine { args, op, .. } => Self::machine(op, args)?,
            Op::CallHost { args, host, .. } | Op::TailCallHost { args, host, .. } => self.host(host, Some(args))?,
            // An apply passes the elements of a list, so the VM counts its arguments.
            Op::ApplyHost { host, .. } | Op::TailApplyHost { host, .. } => self.host(host, None)?,
            Op::CallRequest { args, request, .. } | Op::TailCallRequest { args, request, .. } if !request.takes(usize::from(args)) => {
                return Err(Problem::RequestCount(args));
            }
            _ => {}
        }
        // A call that returns to this frame needs the frame's link below the callee's frame.
        if let Op::Call { base, .. } | Op::CallReceived { base } | Op::CallRequest { base, .. } | Op::ApplyRequest { base, .. } | Op::CallHost { base, .. } | Op::ApplyHost { base, .. } = op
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
        let end = ragwort_bytecode_core::objects::HINT_SLOTS * (usize::from(hint) + 1);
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

    /// Checks that intrinsic `number` exists and takes `args` arguments, when that number is known. The VM refuses an instruction
    /// that gives an intrinsic a count it does not take.
    fn intrinsic(number: u16, args: Option<usize>) -> Result<(), Problem> {
        let intrinsic = Intrinsic::from_u16(number).ok_or(Problem::NoIntrinsic(number))?;
        if let Some(args) = args
            && !intrinsic.def().takes(args)
        {
            return Err(Problem::IntrinsicCount(number));
        }
        Ok(())
    }

    /// Checks that machine operation `op` takes `args` arguments.
    /// Checks that host call `host` exists and takes `args` arguments, if that number is known.
    fn host(&self, host: u16, args: Option<u8>) -> Result<(), Problem> {
        let mut rest = usize::from(host);
        for library in self.hosts {
            if let Some(def) = library.get(rest) {
                if let Some(args) = args
                    && !def.arity.takes(usize::from(args))
                {
                    return Err(Problem::HostCount(host));
                }
                return Ok(());
            }
            rest -= library.len();
        }
        Err(Problem::NoHost(host))
    }

    fn machine(op: MachineOp, args: u8) -> Result<(), Problem> {
        if op.arity() != args {
            return Err(Problem::MachineCount(op));
        }
        Ok(())
    }
}

/// Returns whether `request` never returns to the instruction after it.
pub(crate) fn stops(request: Request) -> bool {
    matches!(request, Request::Raise | Request::Abort)
}
