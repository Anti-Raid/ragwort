//! Checks that each instruction reads only registers that every path to it set.
//!
//! The pass follows the jumps of a function from its entries, and from each guard's handler. A register is set at an instruction
//! if it is set on every path there. A call that returns to the frame unsets the registers from its base, because they were the
//! callee's.

use ragwort_bytecode_core::{Capture, GuardRange};

use crate::effect::{Effect, Flow, Gives, Registers, Takes, below, one};
use crate::{Problem, Rejected};

/// What is known at one instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct State {
    /// The registers set on every path here.
    set: Registers,
    /// Whether an instruction left a value in the accumulator on every path here, which nothing took since.
    acc: bool,
    returned: Returned,
    /// The registers that hold a spill buffer on every path here.
    spills: Registers,
}

/// Where the values that the last call returned can be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Returned {
    /// None of them are in registers.
    Nowhere,
    /// They can be in the registers from this one, and none of those was written since.
    From(u8),
    /// A register that can hold one of them was written.
    Overwritten,
}

impl State {
    fn meet(self, other: State) -> State {
        let returned = match (self.returned, other.returned) {
            (Returned::Overwritten, _) | (_, Returned::Overwritten) => Returned::Overwritten,
            (Returned::From(first), Returned::From(second)) => Returned::From(first.min(second)),
            (Returned::From(first), Returned::Nowhere) | (Returned::Nowhere, Returned::From(first)) => Returned::From(first),
            (Returned::Nowhere, Returned::Nowhere) => Returned::Nowhere,
        };
        State { set: self.set & other.set, acc: self.acc && other.acc, returned, spills: self.spills & other.spills }
    }

    /// Returns the state after `effect`.
    fn after(mut self, effect: &Effect) -> State {
        if effect.takes != Takes::Nothing {
            self.returned = Returned::Nowhere;
        }
        // Taking every value leaves none in the accumulator.
        if effect.takes == Takes::All {
            self.acc = false;
        }
        if let Returned::From(base) = self.returned
            && effect.writes & !below(base) != 0
        {
            self.returned = Returned::Overwritten;
        }
        self.set |= effect.writes;
        self.spills = (self.spills & !effect.writes) | effect.spill;
        match effect.gives {
            Gives::Nothing => {}
            Gives::Value => {
                self.acc = true;
                self.returned = Returned::Nowhere;
            }
            Gives::Call(base) => {
                self.set &= below(base);
                self.spills &= below(base);
                self.acc = true;
                self.returned = Returned::From(base);
            }
        }
        self
    }

    /// Checks that `effect` reads only what is set here.
    fn admits(self, effect: &Effect) -> Result<(), Problem> {
        let unset = effect.reads & !self.set;
        if unset != 0 {
            return Err(Problem::Unset(unset.trailing_zeros() as u8));
        }
        if effect.takes != Takes::Nothing && !self.acc {
            return Err(Problem::NoValue);
        }
        if effect.takes == Takes::All && self.returned == Returned::Overwritten {
            return Err(Problem::ValuesOverwritten);
        }
        let missing = effect.spills & !self.spills;
        if missing != 0 {
            return Err(Problem::NoSpill(missing.trailing_zeros() as u8));
        }
        Ok(())
    }
}

/// The states of a function's instructions while the pass runs.
struct States {
    at: Vec<Option<State>>,
    /// The instructions whose state changed and whose successors have not seen it yet.
    work: Vec<usize>,
}

impl States {
    /// Meets `state` into the state at `pc`.
    fn reach(&mut self, pc: usize, state: State) {
        let Some(slot) = self.at.get_mut(pc) else { return };
        let met = match *slot {
            Some(old) => old.meet(state),
            None => state,
        };
        if *slot != Some(met) {
            *slot = Some(met);
            self.work.push(pc);
        }
    }

    /// Returns the state that a handler starts in: what is set wherever a raise in `range` can be caught. That is at each
    /// instruction in it that can raise, without the registers that a call there gave to its callee. The raised value is in the
    /// accumulator. Returns `None` if no such instruction is reached.
    fn caught(&self, effects: &[Effect], range: &GuardRange) -> Option<State> {
        let mut caught: Option<State> = None;
        for (state, effect) in self.at.iter().zip(effects).take(range.end as usize).skip(range.start as usize) {
            let Some(state) = *state else { continue };
            if !effect.raises {
                continue;
            }
            let mut kept = Registers::MAX;
            if let Some(base) = effect.frame {
                kept = below(base);
            }
            let here = State { set: state.set & kept, acc: true, returned: Returned::Nowhere, spills: state.spills & kept };
            caught = match caught {
                Some(other) => Some(other.meet(here)),
                None => Some(here),
            };
        }
        caught
    }
}

/// Checks the registers that the instructions of a function read. `entries` holds the first instruction of each clause, with the
/// registers set there.
pub(crate) fn check(effects: &[Effect], entries: &[(usize, Registers)], guards: &[GuardRange]) -> Result<(), Rejected> {
    let mut states = States { at: vec![None; effects.len()], work: Vec::new() };
    for &(pc, set) in entries {
        states.reach(pc, State { set, acc: false, returned: Returned::Nowhere, spills: 0 });
    }
    let mut next = Vec::new();
    loop {
        while let Some(pc) = states.work.pop() {
            let Some(state) = states.at[pc] else { continue };
            let effect = &effects[pc];
            let out = state.after(effect);
            next.clear();
            successors(pc, effect.flow, &mut next);
            for &successor in &next {
                states.reach(successor, out);
            }
        }
        for range in guards {
            if let Some(state) = states.caught(effects, range) {
                states.reach(range.handler as usize, state);
            }
        }
        if states.work.is_empty() {
            break;
        }
    }
    for (pc, effect) in effects.iter().enumerate() {
        let Some(state) = states.at[pc] else { continue };
        state.admits(effect).map_err(|problem| Rejected { pc, problem })?;
        let falls = matches!(effect.flow, Flow::Next | Flow::Branch(_));
        if falls && pc + 1 == effects.len() {
            return Err(Rejected { pc, problem: Problem::RunsOffEnd });
        }
    }
    // The VM reads a guard's saved winders when the guard catches.
    for range in guards {
        let Some(state) = states.caught(effects, range) else { continue };
        let pc = range.handler as usize;
        let (read, spill) = match range.winders {
            Some(Capture::Register(register)) => (one(register).map_err(|problem| Rejected { pc, problem })?, 0),
            Some(Capture::Spill { spill, .. }) => {
                let spill = one(spill).map_err(|problem| Rejected { pc, problem })?;
                (spill, spill)
            }
            Some(Capture::Upvalue(_)) | None => (0, 0),
        };
        let unset = read & !state.set;
        if unset != 0 {
            return Err(Rejected { pc, problem: Problem::Unset(unset.trailing_zeros() as u8) });
        }
        if spill & !state.spills != 0 {
            return Err(Rejected { pc, problem: Problem::NoSpill(spill.trailing_zeros() as u8) });
        }
    }
    Ok(())
}

/// Pushes the instructions that can run after the one at `pc` onto `out`.
pub(crate) fn successors(pc: usize, flow: Flow, out: &mut Vec<usize>) {
    match flow {
        Flow::Next => out.push(pc + 1),
        Flow::Jump(offset) => out.extend(target(pc, offset)),
        Flow::Branch(offset) => {
            out.push(pc + 1);
            out.extend(target(pc, offset));
        }
        Flow::Table(count) => out.extend(pc + 1..pc + 1 + count),
        Flow::TableIn(_) | Flow::Leaves | Flow::Stops => {}
    }
}

/// Returns the instruction that a jump at `pc` by `offset` lands on, if it is not before the first.
pub(crate) fn target(pc: usize, offset: i32) -> Option<usize> {
    let landed = i64::try_from(pc).ok()? + 1 + i64::from(offset);
    usize::try_from(landed).ok()
}
