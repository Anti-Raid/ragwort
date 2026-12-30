//! Runs of arithmetic that can stay in Wasm's `f64`s.
//!
//! ```text
//! (+ (* 2.0 (* x y)) z)
//! ```
//!
//! If `x`, `y` and `z` are flonums, the code computes this without making a flonum for either product. If one of them is not, or a result does not
//! fit in a word, the code of each instruction runs as it would without the run. Arithmetic has no effects, so it can start again.

use crate::passes::l5::{BlockData, Inst, Val};
use crate::passes::{Prim, SlotOp};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_wasm_inline::FloatOp;

use super::function::Values;

/// The most `f64` locals of a run, and the most instructions it can span, which bounds the search for the next run.
const MAX_FLOATS: u32 = 16;
const MAX_SPAN: usize = 64;

/// The largest exact integer up to which each one is an `f64`.
const EXACT_INTEGERS: u64 = 1 << f64::MANTISSA_DIGITS;

#[derive(Clone, Copy)]
pub(super) enum Operand {
    /// The `f64` local with this number.
    Local(u32),
    Constant(f64),
}

pub(super) enum Step {
    /// Reads a module variable, which must hold a flonum, into an `f64` local.
    Load { slot: u32, to: u32 },
    Compute { op: FloatOp, operands: [Operand; 2], to: u32 },
}

/// The instructions of a block from one arithmetic operation to another.
pub(super) struct FloatRun {
    /// The position after its last instruction.
    pub end: usize,
    /// The values from before the run, which must be flonums. Value `i` goes into `f64` local `i` of `inputs`.
    pub inputs: Vec<(Val, u32)>,
    pub steps: Vec<Step>,
    /// The results that code after the run reads.
    pub outputs: Vec<(Val, u32)>,
    /// The positions of the constants and loads that code after the run reads.
    pub others: Vec<usize>,
    /// The comparison that ends the run, if the block branches on it.
    pub test: Option<(FloatOp, [Operand; 2])>,
    pub floats: u32,
}

/// What a value of the run is, and how often the run reads it.
struct Known {
    value: Val,
    local: u32,
    reads: u32,
    computed: bool,
}

struct Search<'s, 'gc> {
    mc: &'s Mutation<'gc>,
    values: &'s Values<'gc>,
    /// The variable of each load so far.
    loads: Vec<(Val, u32)>,
    /// The constants that the run reads, once for each read.
    constants: Vec<Val>,
    known: Vec<Known>,
    /// Whether an operation takes the result of another one, or a flonum constant. Without that there is nothing to gain.
    gains: bool,
    run: FloatRun,
}

impl FloatRun {
    /// Finds the run of `data` that starts at `start` and ends before `end`. `test` is the value that the end of the block branches on, if nothing else reads it.
    pub(super) fn of<'gc>(mc: &Mutation<'gc>, values: &Values<'gc>, data: &BlockData<'_, 'gc>, start: usize, end: usize, test: Option<Val>) -> Option<FloatRun> {
        Operation::of(&data.insts[start])?;
        let run = FloatRun { end: start, inputs: Vec::new(), steps: Vec::new(), outputs: Vec::new(), others: Vec::new(), test: None, floats: 0 };
        let mut search = Search { mc, values, loads: Vec::new(), constants: Vec::new(), known: Vec::new(), gains: false, run };
        for at in start..end.min(start + MAX_SPAN) {
            let inst = &data.insts[at];
            match inst {
                Inst::Const(..) => continue,
                // A variable without a value holds no flonum, so the code of the instruction reports it.
                Inst::Prim { dst, prim: Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), .. } => {
                    search.loads.push((*dst, *slot));
                    continue;
                }
                _ => {}
            }
            let Some(operation) = Operation::of(inst) else { break };
            let fits = !operation.op.is_comparison() || (test == Some(operation.dst) && at + 1 == data.insts.len());
            if !fits || !search.add(&operation) {
                break;
            }
            search.run.end = at + 1;
        }
        if !search.gains {
            return None;
        }
        Some(search.finish(data, start))
    }
}

/// An operation on two numbers that `f64`s have too.
struct Operation {
    op: FloatOp,
    dst: Val,
    args: [Val; 2],
}

impl Operation {
    fn of(inst: &Inst<'_, '_>) -> Option<Operation> {
        let Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } = inst else { return None };
        let &[first, second] = args.as_slice() else { return None };
        let op = match intrinsic {
            Intrinsic::Add => FloatOp::Add,
            Intrinsic::Sub => FloatOp::Sub,
            Intrinsic::Mul => FloatOp::Mul,
            Intrinsic::Div => FloatOp::Div,
            Intrinsic::NumEq => FloatOp::Eq,
            Intrinsic::Lt => FloatOp::Lt,
            Intrinsic::Gt => FloatOp::Gt,
            Intrinsic::Le => FloatOp::Le,
            Intrinsic::Ge => FloatOp::Ge,
            _ => return None,
        };
        Some(Operation { op, dst: *dst, args: [first, second] })
    }
}

impl<'gc> Search<'_, 'gc> {
    /// Adds an operation. Returns `false`, having changed nothing, if the run must end before it.
    fn add(&mut self, operation: &Operation) -> bool {
        let &Operation { op, dst, args } = operation;
        // An operation needs at most two inputs and a result.
        if self.run.floats + 3 > MAX_FLOATS {
            return false;
        }
        let constants = args.map(|value| self.values.constant(value));
        let mut operands = [Operand::Constant(0.0); 2];
        let mut gains = false;
        for (operand, constant) in operands.iter_mut().zip(constants) {
            let Some(constant) = constant else { continue };
            let Some((number, inexact)) = self.number(op, constant) else { return false };
            *operand = Operand::Constant(number);
            gains |= inexact;
        }
        // A number that meets an exact integer is most often one too, such as the counter of a loop. It must not keep the run from its flonums. Two exact integers
        // have an exact result.
        for (constant, other) in [(constants[0], args[1]), (constants[1], args[0])] {
            if constant.is_some_and(|value| value.as_fixnum().is_some()) && !self.known.iter().any(|known| known.value == other) {
                return false;
            }
        }
        self.gains |= gains;
        for ((operand, constant), value) in operands.iter_mut().zip(constants).zip(args) {
            if constant.is_some() {
                self.constants.push(value);
            } else {
                *operand = Operand::Local(self.read(value));
            }
        }
        if op.is_comparison() {
            self.run.test = Some((op, operands));
            return true;
        }
        let to = self.define(dst, true);
        self.run.steps.push(Step::Compute { op, operands, to });
        true
    }

    /// Returns the constant operand `value` of `op` as an `f64`, and whether it is a flonum. Returns `None` if the operation follows other rules than `f64`s.
    fn number(&self, op: FloatOp, value: Value<'gc>) -> Option<(f64, bool)> {
        if let Some(number) = value.as_flonum(self.mc) {
            return if number.is_finite() { Some((number, true)) } else { None };
        }
        let integer = value.as_fixnum()?;
        // A product with exact 0 is exact, and a division by it is an error.
        if integer.unsigned_abs() > EXACT_INTEGERS || (integer == 0 && matches!(op, FloatOp::Mul | FloatOp::Div)) {
            return None;
        }
        Some((integer as f64, false))
    }

    /// Returns the `f64` local of `value`, for an operand.
    fn read(&mut self, value: Val) -> u32 {
        for known in &mut self.known {
            if known.value == value {
                known.reads += 1;
                self.gains |= known.computed;
                return known.local;
            }
        }
        let load = self.loads.iter().find(|(loaded, _)| *loaded == value).copied();
        let local = self.define(value, false);
        if let Some(known) = self.known.last_mut() {
            known.reads = 1;
        }
        match load {
            Some((_, slot)) => self.run.steps.push(Step::Load { slot, to: local }),
            None => self.run.inputs.push((value, local)),
        }
        local
    }

    fn define(&mut self, value: Val, computed: bool) -> u32 {
        let local = self.run.floats;
        self.run.floats += 1;
        self.known.push(Known { value, local, reads: 0, computed });
        local
    }

    /// Finds what the code after the run reads.
    fn finish(mut self, data: &BlockData<'_, 'gc>, start: usize) -> FloatRun {
        for known in &self.known {
            if known.computed && known.reads < self.values.reads(known.value) {
                self.run.outputs.push((known.value, known.local));
            }
        }
        for at in start..self.run.end {
            let (value, inside) = match &data.insts[at] {
                Inst::Const(dst, _) => (*dst, self.constants.iter().filter(|constant| *constant == dst).count() as u32),
                Inst::Prim { dst, prim: Prim::Slot(..), .. } => (*dst, self.known.iter().find(|known| known.value == *dst).map_or(0, |known| known.reads)),
                _ => continue,
            };
            // Any other one can share its local with a result.
            if inside < self.values.reads(value) {
                self.run.others.push(at);
            }
        }
        self.run
    }
}
