use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::vector::Vectors;
use ragwort_bytecode_core::objects::{Bytecode, BytecodeFields, GuardTable, HINT_SLOTS, Hints};
use ragwort_common_core::host::{HostDef, HostFlags};
use ragwort_common_core::{ExpectedArity, MachineOp, Request};
use ragwort_bytecode_core::{Capture, GuardRange, Op};
use ragwort_common_intrinsics::Intrinsic;

use super::{Problem, Rejected, verify};

/// Makes code of `arity` from `ops` with one constant, the fixnum 1, and guard ranges `guards`, and checks it.
fn checked(ops: &[Op], arity: i64, guards: &[GuardRange]) -> Result<(), Rejected> {
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let code = code(mc, ops, arity, guards);
        verify(mc, code, HOSTS)
    })
}

fn code<'gc>(mc: &Mutation<'gc>, ops: &[Op], arity: i64, guards: &[GuardRange]) -> ragwort_common_core::gc::Gc<'gc, Bytecode> {
    let frozen = mc.frozen(Box::from(ops)).unwrap();
    let captures = mc.frozen(Box::<[Capture]>::from([])).unwrap();
    let code = Bytecode::new(mc, frozen, Value::VOID, captures, arity, None, Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).unwrap();
    let constants = Vectors::new(mc).immutable_from_slice(&[Value::fixnum(1).unwrap()]).unwrap();
    code.set_constants(mc, constants.value(mc));
    if !guards.is_empty() {
        code.set_guards(mc, Some(GuardTable::new(mc, mc.frozen(Box::from(guards)).unwrap()).unwrap()));
    }
    code
}

/// Checks code of no parameters. Its link is in register 1, so register 2 is the first that it can use.
fn plain(ops: &[Op]) -> Result<(), Rejected> {
    checked(ops, 0, &[])
}

fn at(pc: usize, problem: Problem) -> Result<(), Rejected> {
    Err(Rejected { pc, problem })
}

const ONE: Op = Op::LoadConst { dst: 2, index: 0 };

/// One library of one host call, which takes two arguments.
const HOSTS: &[&[HostDef]] = &[&[HostDef { name: "pair-up", arity: ExpectedArity::Exactly(2), flags: HostFlags::empty() }]];

#[test]
fn code_that_sets_what_it_reads_passes() {
    assert_eq!(plain(&[ONE, Op::Return { src: 2 }]), Ok(()));
    // The parameters and the closure are set when the code starts. With two parameters, the link is in register 3.
    assert_eq!(checked(&[Op::Add { dst: 4, a: 1, b: 2 }, Op::Return { src: 0 }], 2, &[]), Ok(()));
    // A call keeps the registers below its base.
    assert_eq!(plain(&[ONE, Op::LoadConst { dst: 3, index: 0 }, Op::Call { base: 3, args: 0 }, Op::Return { src: 2 }]), Ok(()));
}

#[test]
fn jumps_stay_inside_the_code() {
    assert_eq!(plain(&[Op::Jump { offset: 5 }]), at(0, Problem::JumpOutside));
    assert_eq!(plain(&[Op::Jump { offset: -2 }]), at(0, Problem::JumpOutside));
    assert_eq!(plain(&[ONE]), at(0, Problem::RunsOffEnd));
    // Each entry of a switch is a jump.
    let switch = [ONE, Op::Switch { index: 2, low: 0, count: 1 }, Op::Jump { offset: 0 }, Op::Return { src: 2 }];
    assert_eq!(plain(&switch), at(1, Problem::NotEntry));
}

#[test]
fn registers_stay_inside_the_window() {
    assert_eq!(plain(&[Op::Move { dst: 64, src: 0 }, Op::Return { src: 0 }]), at(0, Problem::OutsideWindow(64)));
    assert_eq!(plain(&[Op::ReturnValues { src: 60, count: 5 }]), at(0, Problem::OutsideWindow(60)));
}

#[test]
fn every_path_sets_what_an_instruction_reads() {
    assert_eq!(plain(&[Op::Return { src: 3 }]), at(0, Problem::Unset(3)));
    // The jump skips the instruction that sets register 3.
    let skipped = [ONE, Op::JumpIfFalse { test: 2, offset: 1 }, Op::LoadConst { dst: 3, index: 0 }, Op::Return { src: 3 }];
    assert_eq!(plain(&skipped), at(3, Problem::Unset(3)));
    // The callee's frame starts at register 3, so the call unsets it.
    let called = [ONE, Op::LoadConst { dst: 3, index: 0 }, Op::Call { base: 3, args: 0 }, Op::Return { src: 3 }];
    assert_eq!(plain(&called), at(3, Problem::Unset(3)));
    assert_eq!(plain(&[Op::LoadAcc { dst: 2 }, Op::Return { src: 2 }]), at(0, Problem::NoValue));
}

#[test]
fn returned_values_are_taken_before_their_registers_are_written() {
    let taken = [ONE, Op::Call { base: 2, args: 0 }, Op::TakeValues { base: 2, count: 2 }, Op::Return { src: 3 }];
    assert_eq!(plain(&taken), Ok(()));
    let overwritten = [ONE, Op::Call { base: 2, args: 0 }, Op::LoadConst { dst: 3, index: 0 }, Op::TakeValues { base: 2, count: 2 }, Op::Return { src: 3 }];
    assert_eq!(plain(&overwritten), at(3, Problem::ValuesOverwritten));
}

#[test]
fn calls_leave_the_link_alone() {
    // With one parameter, the link is in register 2.
    assert_eq!(checked(&[Op::Call { base: 2, args: 0 }, Op::Return { src: 0 }], 1, &[]), at(0, Problem::CallAtLink(2)));
    assert_eq!(plain(&[Op::LoadConst { dst: 1, index: 0 }, Op::Return { src: 0 }]), at(0, Problem::WritesLink(1)));
}

#[test]
fn operands_name_what_exists() {
    assert_eq!(plain(&[Op::LoadConst { dst: 2, index: 5 }, Op::Return { src: 2 }]), at(0, Problem::NoConstant(5)));
    assert_eq!(plain(&[Op::LoadUpvalue { dst: 2, index: 0 }, Op::Return { src: 2 }]), at(0, Problem::NoUpvalue(0)));
    assert_eq!(plain(&[Op::TableHasHinted { dst: 2, table: 0, hint: 0 }, Op::Return { src: 2 }]), at(0, Problem::NoHint(0)));
    assert_eq!(plain(&[Op::LoadSpill { dst: 2, spill: 3, slot: 0 }, Op::Return { src: 2 }]), at(0, Problem::NoSpill(3)));
    let spilled = [Op::NewSpill { dst: 3, count: 1 }, Op::LoadSpill { dst: 2, spill: 3, slot: 1 }, Op::Return { src: 2 }];
    assert_eq!(plain(&spilled), at(1, Problem::NoSpillSlot(1)));
    // A closure is made from code.
    assert_eq!(plain(&[Op::NewClosure { dst: 2, count: 1, code: 0 }, Op::Return { src: 2 }]), at(0, Problem::NotCode(0)));
}

#[test]
fn operations_get_arguments_that_they_take() {
    let cons = [ONE, Op::Intrinsic { base: 2, args: 1, intrinsic: Intrinsic::Cons.to_u16() }, Op::Return { src: 2 }];
    assert_eq!(plain(&cons), at(1, Problem::IntrinsicCount(Intrinsic::Cons.to_u16())));
    let escape = [ONE, Op::LoadConst { dst: 3, index: 0 }, Op::CallRequest { base: 2, args: 2, request: Request::CallCc }, Op::Return { src: 0 }];
    assert_eq!(plain(&escape), at(2, Problem::RequestCount(2)));
    let missing = [ONE, Op::Intrinsic1 { dst: 2, a: 2, intrinsic: u16::MAX }, Op::Return { src: 2 }];
    assert_eq!(plain(&missing), at(1, Problem::NoIntrinsic(u16::MAX)));
    let winders = [ONE, Op::Machine1 { dst: 2, a: 2, op: MachineOp::Winders }, Op::Return { src: 2 }];
    assert_eq!(plain(&winders), at(1, Problem::MachineCount(MachineOp::Winders)));
}

#[test]
fn host_calls_exist_and_get_arguments_that_they_take() {
    let two = Op::LoadConst { dst: 3, index: 0 };
    let call = [ONE, two, Op::CallHost { base: 2, args: 2, host: 0 }, Op::Return { src: 0 }];
    assert_eq!(plain(&call), Ok(()));
    let tail = [ONE, two, Op::TailCallHost { base: 2, args: 2, host: 0 }];
    assert_eq!(plain(&tail), Ok(()));
    let short = [ONE, Op::CallHost { base: 2, args: 1, host: 0 }, Op::Return { src: 0 }];
    assert_eq!(plain(&short), at(1, Problem::HostCount(0)));
    let missing = [ONE, two, Op::CallHost { base: 2, args: 2, host: 1 }, Op::Return { src: 0 }];
    assert_eq!(plain(&missing), at(2, Problem::NoHost(1)));
    // The VM counts the arguments of an apply.
    let applied = [ONE, Op::ApplyHost { base: 2, args: 1, host: 0 }, Op::Return { src: 0 }];
    assert_eq!(plain(&applied), Ok(()));
    let at_link = [Op::LoadConst { dst: 0, index: 0 }, Op::LoadConst { dst: 1, index: 0 }, Op::CallHost { base: 0, args: 2, host: 0 }, Op::Return { src: 2 }];
    assert!(plain(&at_link).is_err(), "a call frame at the link is refused");
}

#[test]
fn a_handler_reads_only_what_is_set_wherever_its_guard_catches() {
    // A raise at the first `car` reaches the handler before register 4 is set.
    let ops = [ONE, Op::Car { dst: 3, a: 2 }, Op::LoadConst { dst: 4, index: 0 }, Op::Car { dst: 5, a: 4 }, Op::Return { src: 5 }, Op::Return { src: 4 }];
    let guard = GuardRange { start: 1, end: 4, handler: 5, winders: None, traced: true };
    assert_eq!(checked(&ops, 0, &[guard]), at(5, Problem::Unset(4)));
    // Register 2 is set wherever the guard catches.
    let ops = [ONE, Op::Car { dst: 3, a: 2 }, Op::Return { src: 3 }, Op::Return { src: 2 }];
    let guard = GuardRange { start: 1, end: 2, handler: 3, winders: Some(Capture::Register(2)), traced: true };
    assert_eq!(checked(&ops, 0, &[guard]), Ok(()));
    let guard = GuardRange { start: 1, end: 2, handler: 3, winders: Some(Capture::Register(6)), traced: true };
    assert_eq!(checked(&ops, 0, &[guard]), at(3, Problem::Unset(6)));
    let guard = GuardRange { start: 1, end: 9, handler: 3, winders: None, traced: true };
    assert_eq!(checked(&ops, 0, &[guard]), at(3, Problem::GuardOutside(0)));
}

#[test]
fn returned_values_are_taken_once() {
    let twice = [ONE, Op::Call { base: 2, args: 0 }, Op::TakeValues { base: 2, count: 1 }, Op::LoadAcc { dst: 3 }, Op::Return { src: 3 }];
    assert_eq!(plain(&twice), at(3, Problem::NoValue));
    // A single value can be read again.
    let again = [ONE, Op::Call { base: 2, args: 0 }, Op::LoadAcc { dst: 2 }, Op::LoadAcc { dst: 3 }, Op::Return { src: 3 }];
    assert_eq!(plain(&again), Ok(()));
}

#[test]
fn a_spill_buffer_is_in_its_register_on_every_path() {
    let made = [Op::NewSpill { dst: 3, count: 1 }, Op::LoadSpill { dst: 2, spill: 3, slot: 0 }, Op::Return { src: 2 }];
    assert_eq!(plain(&made), Ok(()));
    let replaced = [Op::NewSpill { dst: 3, count: 1 }, ONE, Op::Move { dst: 3, src: 2 }, Op::LoadSpill { dst: 2, spill: 3, slot: 0 }, Op::Return { src: 2 }];
    assert_eq!(plain(&replaced), at(3, Problem::NoSpill(3)));
    // On the path that skips the instruction that makes the buffer, register 3 holds a number.
    let skipped = [ONE, Op::LoadConst { dst: 3, index: 0 }, Op::JumpIfFalse { test: 2, offset: 1 }, Op::NewSpill { dst: 3, count: 1 }, Op::LoadSpill { dst: 2, spill: 3, slot: 0 }, Op::Return { src: 2 }];
    assert_eq!(plain(&skipped), at(4, Problem::NoSpill(3)));
}

#[test]
fn a_guard_saves_its_winders_where_the_vm_reads_them() {
    let ops = [Op::NewSpill { dst: 3, count: 1 }, ONE, Op::Car { dst: 4, a: 2 }, Op::Return { src: 4 }, Op::Return { src: 2 }];
    assert_eq!(checked(&ops, 0, &[saved(Capture::Spill { spill: 3, slot: 0 })]), Ok(()));
    assert_eq!(checked(&ops, 0, &[saved(Capture::Spill { spill: 3, slot: 1 })]), at(4, Problem::NoSpillSlot(1)));
    assert_eq!(checked(&ops, 0, &[saved(Capture::Upvalue(0))]), at(4, Problem::WindersInUpvalue(0)));
}

/// Returns a guard around instruction 2, with its handler at 4, for `a_guard_saves_its_winders_where_the_vm_reads_them`.
fn saved(winders: Capture) -> GuardRange {
    GuardRange { start: 2, end: 3, handler: 4, winders: Some(winders), traced: true }
}

#[test]
fn owner_tokens_follow_the_hints() {
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let ops = [Op::DotRefHinted { dst: 2, object: 0, hint: 0, owner: 0 }, Op::Return { src: 2 }];
        let code = code(mc, &ops, 0, &[]);
        // One hint and no owner token.
        code.set_hints(mc, Some(Hints::new(mc, HINT_SLOTS, Value::FALSE).unwrap()));
        assert_eq!(verify(mc, code, HOSTS), at(0, Problem::NoOwner(0)));
        code.set_hints(mc, Some(Hints::new(mc, HINT_SLOTS + 1, Value::FALSE).unwrap()));
        assert_eq!(verify(mc, code, HOSTS), Ok(()));
    });
}
