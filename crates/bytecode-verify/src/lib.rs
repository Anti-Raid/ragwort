//! Checks bytecode that a compiler made, to find bugs in the compiler.
//!
//! [`verify`] checks one function. It looks for code that the VM would run wrongly, or stop with [`Fault::Malformed`]:
//!
//! - **Structure.** Every jump lands inside the code, and no path runs past the last instruction. Each entry of a switch is a jump.
//!   Every register is inside the frame window. Guard ranges and clauses lie inside the code.
//! - **Operands.** Every index names a constant, upvalue, hint, owner token, or spill slot that exists. A closure is made from code.
//!   A request, or a core intrinsic of fixed arity, gets a number of arguments that it takes. Other operations raise an arity error
//!   for a wrong count, so it is not checked. A value operation is never called as a reply operation, or the other way round.
//! - **Calls.** A call that returns to the frame starts its callee's frame past the return link, and no instruction writes the link.
//! - **Registers.** Every register an instruction reads was set on every path to it. A call unsets the registers from its base. An
//!   instruction that reads the accumulator follows one that set it, and returned values are taken once. Values that a call
//!   returned in registers are taken before anything writes those registers. A spill buffer is in its register on every path to an
//!   instruction that reads it.
//!
//! It does not check what the code means. A wrong number of values, or a wrong constant, passes.
//!
//! The compilers call it on their own output when their `verify` feature is on. The tests of the workspace turn the feature on.
//!
//! [`Fault::Malformed`]: ragwort_vm_core::Fault::Malformed

mod effect;
mod flow;
mod operands;

#[cfg(test)]
#[path = "tests/verify.rs"]
mod tests;

use std::fmt;

use ragwort_types::constant::Constants;
use ragwort_vm_core::frame::{ARGS, CLOSURE, Linkage, MAX_PARAMS, Shape};
use ragwort_vm_core::gc::{Gc, Mutation};
use ragwort_vm_core::objects::{Bytecode, BytecodeFields, GuardTableFields, HintsFields};
use ragwort_vm_core::{Capture, CoreIntrinsic, GuardRange, Groups, Op};

use crate::effect::{Effect, Flow, Registers, one, span};
use crate::operands::Tables;

/// A problem that [`verify`] found, and the instruction it found it at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rejected {
    pub pc: usize,
    pub problem: Problem,
}

/// A problem in a function's bytecode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    /// The code object has no instructions.
    NoCode,
    /// The code's constants are not a constant table.
    NoConstants,
    /// The code's clause table cannot be read.
    BadClauses,
    /// A clause starts outside the code.
    ClauseOutside(usize),
    /// A guard range or its handler lies outside the code.
    GuardOutside(usize),
    /// A guard saves its winders in an upvalue, which the VM cannot read when the guard catches.
    WindersInUpvalue(usize),
    /// A register operand lies outside the frame window.
    OutsideWindow(u8),
    /// A jump lands outside the code.
    JumpOutside,
    /// A path runs past the last instruction.
    RunsOffEnd,
    /// A switch has more entries than the code can hold.
    SwitchSize,
    /// An entry of a switch is not a jump.
    NotEntry,
    /// A spreading instruction has no register for its list.
    NoList,
    NoConstant(u32),
    /// A closure is made from a constant that is not code.
    NotCode(u32),
    /// A switch table is not a table of entry numbers.
    NotTable(u32),
    NoUpvalue(u32),
    NoHint(u16),
    NoOwner(u16),
    /// A register is read as a spill buffer where a path leaves none in it.
    NoSpill(u8),
    NoSpillSlot(u32),
    NoIntrinsic(u16),
    /// A reply operation is called as a value operation.
    ReplyAsValue(u16),
    /// A value operation is called as a reply operation.
    ValueAsReply(u16),
    /// A core intrinsic of fixed arity gets another number of arguments.
    CoreCount(CoreIntrinsic),
    /// A request gets this number of arguments, which it does not take.
    RequestCount(u8),
    /// A call that returns to the frame starts its callee's frame at or below the return link.
    CallAtLink(u8),
    /// An instruction writes the return link.
    WritesLink(u8),
    /// An instruction reads this register, which a path to it leaves unset.
    Unset(u8),
    /// An instruction reads the accumulator, which a path to it leaves unset.
    NoValue,
    /// An instruction takes returned values from registers that were written since the call.
    ValuesOverwritten,
}

impl Problem {
    /// Returns a short description of the problem.
    pub fn message(self) -> &'static str {
        match self {
            Problem::NoCode => "code has no instructions",
            Problem::NoConstants => "code has no constant table",
            Problem::BadClauses => "clause table cannot be read",
            Problem::ClauseOutside(_) => "clause starts outside the code",
            Problem::GuardOutside(_) => "guard range lies outside the code",
            Problem::WindersInUpvalue(_) => "guard saves its winders in an upvalue",
            Problem::OutsideWindow(_) => "register lies outside the frame window",
            Problem::JumpOutside => "jump lands outside the code",
            Problem::RunsOffEnd => "path runs past the last instruction",
            Problem::SwitchSize => "switch has too many entries",
            Problem::NotEntry => "switch entry is not a jump",
            Problem::NoList => "spreading instruction has no list register",
            Problem::NoConstant(_) => "constant does not exist",
            Problem::NotCode(_) => "closure made from a constant that is not code",
            Problem::NotTable(_) => "switch table is not a table of entry numbers",
            Problem::NoUpvalue(_) => "upvalue does not exist",
            Problem::NoHint(_) => "hint does not exist",
            Problem::NoOwner(_) => "owner token does not exist",
            Problem::NoSpill(_) => "spill register read where a path leaves no spill buffer in it",
            Problem::NoSpillSlot(_) => "spill slot does not exist",
            Problem::NoIntrinsic(_) => "intrinsic operation does not exist",
            Problem::ReplyAsValue(_) => "reply operation called as a value operation",
            Problem::ValueAsReply(_) => "value operation called as a reply operation",
            Problem::CoreCount(_) => "core intrinsic gets a wrong number of arguments",
            Problem::RequestCount(_) => "request gets a wrong number of arguments",
            Problem::CallAtLink(_) => "call frame starts at or below the return link",
            Problem::WritesLink(_) => "instruction writes the return link",
            Problem::Unset(_) => "register read where a path leaves it unset",
            Problem::NoValue => "accumulator read where a path leaves it unset",
            Problem::ValuesOverwritten => "returned values overwritten before they are taken",
        }
    }

    /// Returns the number that the problem is about, such as a register or a constant index.
    pub fn operand(self) -> Option<u32> {
        match self {
            Problem::ClauseOutside(index) | Problem::GuardOutside(index) | Problem::WindersInUpvalue(index) => u32::try_from(index).ok(),
            Problem::OutsideWindow(register) | Problem::NoSpill(register) | Problem::CallAtLink(register) | Problem::WritesLink(register) | Problem::Unset(register) => Some(u32::from(register)),
            Problem::RequestCount(args) => Some(u32::from(args)),
            Problem::NoConstant(index) | Problem::NotCode(index) | Problem::NotTable(index) | Problem::NoUpvalue(index) | Problem::NoSpillSlot(index) => Some(index),
            Problem::NoHint(index) | Problem::NoOwner(index) | Problem::NoIntrinsic(index) | Problem::ReplyAsValue(index) | Problem::ValueAsReply(index) => {
                Some(u32::from(index))
            }
            _ => None,
        }
    }
}

impl fmt::Display for Rejected {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "instruction {}: {}", self.pc, self.problem.message())?;
        if let Some(operand) = self.problem.operand() {
            write!(formatter, " ({operand})")?;
        }
        Ok(())
    }
}

impl std::error::Error for Rejected {}

/// Checks the bytecode of `code`. `groups` are the intrinsic groups of the machine that runs it. Without them, intrinsic
/// operations are not checked.
///
/// Call it after the code's constant table is set.
pub fn verify<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, groups: Option<Groups>) -> Result<(), Rejected> {
    let ops = code.ops(mc).ok_or(Rejected { pc: 0, problem: Problem::NoCode })?;
    let link = Linkage(mc).link_slot_of_code(code).map_err(|_| Rejected { pc: 0, problem: Problem::BadClauses })?;
    let constants = Constants::of(code.constants(mc)).ok_or(Rejected { pc: 0, problem: Problem::NoConstants })?;
    let mut spills = Vec::new();
    for &op in ops.iter() {
        if let Op::NewSpill { dst, count } = op {
            spills.push((dst, count));
        }
    }
    let tables = Tables {
        constants,
        upvalues: code.captures(mc).map_or(0, |captures| captures.len()),
        hints: code.hints(mc).map_or(0, |hints| hints.items(mc).len()),
        link,
        spills,
        groups,
    };
    let mut effects = Vec::with_capacity(ops.len());
    for (pc, &op) in ops.iter().enumerate() {
        let effect = checked(mc, &tables, ops, pc, op).map_err(|problem| Rejected { pc, problem })?;
        effects.push(effect);
    }
    let mut entries = Vec::new();
    match Linkage(mc).clauses_of(code) {
        Ok(Some(clauses)) => {
            for (index, clause) in clauses.list().iter().enumerate() {
                let pc = clause.pc as usize;
                if pc >= ops.len() {
                    return Err(Rejected { pc, problem: Problem::ClauseOutside(index) });
                }
                entries.push((pc, entered(clause.arity, link)));
            }
        }
        Ok(None) => entries.push((0, entered(code.arity(mc), link))),
        Err(_) => return Err(Rejected { pc: 0, problem: Problem::BadClauses }),
    }
    if ops.is_empty() {
        return Err(Rejected { pc: 0, problem: Problem::NoCode });
    }
    let guards = match code.guards(mc) {
        Some(table) => table.ranges(mc).map_or(&[][..], |ranges| ranges),
        None => &[],
    };
    for (index, range) in guards.iter().enumerate() {
        let pc = range.handler as usize;
        if !inside(range, ops.len()) {
            return Err(Rejected { pc, problem: Problem::GuardOutside(index) });
        }
        match range.winders {
            Some(Capture::Upvalue(_)) => return Err(Rejected { pc, problem: Problem::WindersInUpvalue(index) }),
            Some(Capture::Spill { spill, slot }) => tables.spill(spill, slot).map_err(|problem| Rejected { pc, problem })?,
            Some(Capture::Register(_)) | None => {}
        }
    }
    flow::check(&effects, &entries, guards)
}

/// Checks the bytecode of each of `codes`, as [`verify`] does.
pub fn verify_all<'gc>(mc: &Mutation<'gc>, codes: &[Gc<'gc, Bytecode>], groups: Option<Groups>) -> Result<(), Rejected> {
    for &code in codes {
        verify(mc, code, groups)?;
    }
    Ok(())
}

/// Returns the effects of instruction `op` at `pc`, after checking what it can be checked for alone.
fn checked<'gc>(mc: &Mutation<'gc>, tables: &Tables<'gc>, ops: &[Op], pc: usize, op: Op) -> Result<Effect, Problem> {
    let mut effect = effect::effect(op)?;
    tables.check(mc, op)?;
    if let Op::NewClosure { dst, count, code } = op {
        let (read, spills) = tables.captured(mc, dst, count, code)?;
        effect.reads |= read;
        effect.spills |= spills;
    }
    if let Flow::TableIn(table) = effect.flow {
        effect.flow = Flow::Table(tables.entries(mc, table)?);
    }
    if effect.writes & one(tables.link)? != 0 {
        return Err(Problem::WritesLink(tables.link));
    }
    match effect.flow {
        Flow::Jump(offset) | Flow::Branch(offset) => {
            if !flow::target(pc, offset).is_some_and(|target| target < ops.len()) {
                return Err(Problem::JumpOutside);
            }
        }
        Flow::Table(count) => {
            let end = pc.checked_add(1 + count).ok_or(Problem::SwitchSize)?;
            let entries = ops.get(pc + 1..end).ok_or(Problem::SwitchSize)?;
            for entry in entries {
                if !matches!(entry, Op::Jump { .. }) {
                    return Err(Problem::NotEntry);
                }
            }
        }
        Flow::Next | Flow::TableIn(_) | Flow::Leaves | Flow::Stops => {}
    }
    Ok(effect)
}

/// Returns the registers set when a clause of arity `arity` starts: the closure, the parameters, and the return link.
fn entered(arity: i64, link: u8) -> Registers {
    let parameters = if arity == Shape::NONE {
        0
    } else {
        Shape::of(arity).slots().min(u64::from(MAX_PARAMS)) as usize
    };
    let closure = one(CLOSURE).unwrap_or(0);
    let link = one(link).unwrap_or(0);
    closure | span(ARGS, parameters).unwrap_or(0) | link
}

/// Returns whether `range` and its handler lie inside code of `len` instructions.
fn inside(range: &GuardRange, len: usize) -> bool {
    range.start <= range.end && range.end as usize <= len && (range.handler as usize) < len
}
