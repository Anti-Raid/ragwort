//! Two machines on one arena, entering coroutines as the host does. These were the own-machine modes of `calc-nest` in the
//! modules-core tests, which ran the second machine inside a host call. A host call cannot make a machine now, so the tests
//! drive both machines themselves, between the runs of the first. A chain that waits for the host belongs to the run of the
//! machine it waits in, so a second machine can no longer answer or kill it, as one inside a host call could.
//!
//! The rules that the nested-runs audit set: a machine cannot enter the tasks of another machine's run that has not ended, and
//! a machine that is dropped before its run ended leaves the coroutines it was in running for good, so nothing resumes, closes
//! or kills them.

use super::*;

/// The fuel for the `dynamic-wind` exits of a coroutine that a test kills.
const CLEANUP_FUEL: u64 = 1_000;

/// Coroutine states of `coroutine-state`.
const RUNNING: i64 = 1;
const DEAD: i64 = 2;
const FAILED: i64 = 3;

/// The test code. Constant 0 is 10 and constant 1 is 5.
struct Code<'gc> {
    /// Waits for the host with `(defer 10)` and returns the answer.
    waits: Gc<'gc, Bytecode>,
    /// Waits for the host twice and returns the second answer.
    waits_twice: Gc<'gc, Bytecode>,
    /// Takes a coroutine and returns what resuming it returns.
    resumes: Gc<'gc, Bytecode>,
    /// Yields 5, then returns 5.
    yields: Gc<'gc, Bytecode>,
    /// Returns the state of the coroutine it takes.
    state: Gc<'gc, Bytecode>,
}

impl<'gc> Code<'gc> {
    fn new(mc: &Mutation<'gc>) -> Self {
        let wait = [Op::LoadConst { dst: 2, index: 0 }, Op::CallHost { base: 2, args: 1, host: DEFER }];
        let back = [Op::LoadAcc { dst: 3 }, Op::Return { src: 3 }];
        let waits = [&wait[..], &back].concat();
        let waits_twice = [&wait[..], &wait, &back].concat();
        // Register 2 holds the return link of a function of one parameter.
        let resumes = [Op::Move { dst: 3, src: 1 }, Op::CallRequest { base: 3, args: 1, request: Request::Resume }, Op::LoadAcc { dst: 4 }, Op::Return { src: 4 }];
        let yields = [
            Op::LoadConst { dst: 2, index: 1 },
            Op::CallRequest { base: 2, args: 1, request: Request::Yield },
            Op::LoadConst { dst: 2, index: 1 },
            Op::Return { src: 2 },
        ];
        let state = [Op::TailCallMachine { base: 1, args: 1, op: MachineOp::CoroutineState }];
        let funcs: [Func<'_>; 5] = [(0, &[], &waits), (0, &[], &waits_twice), (1, &[], &resumes), (0, &[], &yields), (1, &[], &state)];
        let codes = module(mc, &[fix(10), fix(5)], &funcs);
        Code { waits: codes[0], waits_twice: codes[1], resumes: codes[2], yields: codes[3], state: codes[4] }
    }

    fn coroutine(&self, mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Value<'gc> {
        Machine::make_coroutine(mc, closure(mc, code)).unwrap()
    }

    /// Returns the state of `coroutine`, read by a machine of its own.
    fn state_of(&self, mc: &Mutation<'gc>, coroutine: Value<'gc>) -> i64 {
        let mut machine = start_calc(mc, closure(mc, self.state), &[coroutine]).unwrap();
        let Ok(Outcome::Done(state)) = to_end(mc, &mut machine) else { panic!("no state") };
        state.as_fixnum().unwrap()
    }
}

/// A machine with the test host calls and nothing to run.
fn idle<'gc>(mc: &Mutation<'gc>) -> Machine {
    let mut machine = Machine::empty(mc, MIN_SEGMENT).unwrap();
    machine.set_hosts(&HOSTS);
    machine
}

/// Asserts that `machine` can neither resume, close, kill nor raise in `coroutine`.
fn refused<'gc>(mc: &Mutation<'gc>, machine: &mut Machine, coroutine: Value<'gc>) {
    assert_eq!(machine.resume_coroutine(mc, coroutine, &[]).err(), Some(Fault::NotPending));
    assert_eq!(machine.close_coroutine(mc, coroutine).err(), Some(Fault::NotPending));
    assert_eq!(machine.kill_coroutine(mc, coroutine, CLEANUP_FUEL).err(), Some(Fault::NotPending));
    assert_eq!(machine.raise_in_coroutine(mc, coroutine, fix(7)).err(), Some(Fault::NotPending));
}

/// A chain that waits for the host is the run of the machine it waits in, which has not ended: another machine cannot enter
/// either coroutine of it. Only that machine answers it, at the coroutine it entered, and both end.
#[test]
fn a_machine_cannot_enter_the_tasks_of_a_run_that_has_not_ended() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let code = Code::new(mc);
        let waiting = code.coroutine(mc, code.waits);
        let parent = code.coroutine(mc, code.resumes);
        let mut outer = idle(mc);
        let first = outer.resume_coroutine(mc, parent, &[waiting]);
        assert!(matches!(settled(mc, &mut outer, first), Ok(Outcome::Yielded(_))));
        assert!(outer.host_yielded());
        let mut inner = idle(mc);
        for coroutine in [parent, waiting] {
            refused(mc, &mut inner, coroutine);
            assert_eq!(code.state_of(mc, coroutine), RUNNING);
        }
        assert_eq!(outer.resume_coroutine(mc, waiting, &[fix(7)]).err(), Some(Fault::NotPending));
        let first = outer.resume_coroutine(mc, parent, &[fix(7)]);
        assert_eq!(settled(mc, &mut outer, first), Ok(Outcome::Done(fix(7))));
        assert_eq!((code.state_of(mc, parent), code.state_of(mc, waiting)), (DEAD, DEAD));
    });
}

/// A suspended coroutine can be entered by any machine: resumed, closed, killed or raised in.
#[test]
fn a_machine_enters_the_suspended_coroutines_of_another() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let code = Code::new(mc);
        let mut first_machine = idle(mc);
        let mut second_machine = idle(mc);
        let resumed = code.coroutine(mc, code.yields);
        let closed = code.coroutine(mc, code.yields);
        let killed = code.coroutine(mc, code.yields);
        let raised = code.coroutine(mc, code.yields);
        for coroutine in [resumed, closed, killed, raised] {
            let first = first_machine.resume_coroutine(mc, coroutine, &[]);
            assert!(matches!(settled(mc, &mut first_machine, first), Ok(Outcome::Yielded(_))));
            assert!(!first_machine.host_yielded());
        }
        let first = second_machine.resume_coroutine(mc, resumed, &[]);
        assert_eq!(settled(mc, &mut second_machine, first), Ok(Outcome::Done(fix(5))));
        let first = second_machine.close_coroutine(mc, closed);
        assert_eq!(settled(mc, &mut second_machine, first), Ok(Outcome::Done(Value::VOID)));
        let first = second_machine.kill_coroutine(mc, killed, CLEANUP_FUEL);
        assert!(matches!(settled(mc, &mut second_machine, first), Ok(Outcome::Raised(_))));
        let first = second_machine.raise_in_coroutine(mc, raised, fix(7));
        assert_eq!(settled(mc, &mut second_machine, first), Ok(Outcome::Raised(fix(7))));
        let mut states = Vec::new();
        for coroutine in [resumed, closed, killed, raised] {
            states.push(code.state_of(mc, coroutine));
        }
        assert_eq!(states, [DEAD, DEAD, FAILED, FAILED]);
        for coroutine in [resumed, closed] {
            assert_eq!(first_machine.resume_coroutine(mc, coroutine, &[]).err(), Some(Fault::NotPending));
        }
    });
}

/// A machine that is dropped before its run ended leaves the coroutines it was in running for good: when it ran out of fuel,
/// and when it waits for the host. Its cleanup was skipped, so no machine can enter them again.
#[test]
fn a_machine_dropped_unfinished_leaves_its_coroutines_running() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let code = Code::new(mc);
        let mut outer = idle(mc);
        let starved = code.coroutine(mc, code.yields);
        let mut inner = idle(mc);
        inner.set_fuel(0);
        let first = inner.resume_coroutine(mc, starved, &[]);
        assert_eq!(settled(mc, &mut inner, first), Err(Fault::OutOfFuel));
        drop(inner);
        let waiting = code.coroutine(mc, code.waits_twice);
        let parent = code.coroutine(mc, code.resumes);
        let mut inner = idle(mc);
        let first = inner.resume_coroutine(mc, parent, &[waiting]);
        assert!(matches!(settled(mc, &mut inner, first), Ok(Outcome::Yielded(_))));
        assert!(inner.host_yielded());
        drop(inner);
        for coroutine in [starved, parent, waiting] {
            assert_eq!(code.state_of(mc, coroutine), RUNNING);
            refused(mc, &mut outer, coroutine);
        }
    });
}

/// The machine that a chain waits in kills it: every coroutine of the chain fails.
#[test]
fn a_waiting_chain_is_killed_by_its_machine() {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let code = Code::new(mc);
        let mut outer = idle(mc);
        let waiting = code.coroutine(mc, code.waits_twice);
        let parent = code.coroutine(mc, code.resumes);
        let first = outer.resume_coroutine(mc, parent, &[waiting]);
        assert!(matches!(settled(mc, &mut outer, first), Ok(Outcome::Yielded(_))));
        refused(mc, &mut idle(mc), parent);
        let first = outer.kill_coroutine(mc, parent, CLEANUP_FUEL);
        let Ok(Outcome::Raised(raised)) = settled(mc, &mut outer, first) else { panic!("not killed") };
        assert_eq!(fault(mc, raised), Fault::Cancelled);
        assert_eq!((code.state_of(mc, parent), code.state_of(mc, waiting)), (FAILED, FAILED));
        assert_eq!(outer.resume_coroutine(mc, parent, &[fix(2)]).err(), Some(Fault::NotPending));
    });
}
