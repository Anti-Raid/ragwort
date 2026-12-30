//! Runs of arithmetic that can stay in Wasm's `f64`s.
//!
//! ```text
//! (+ (* 2.0 (* x y)) z)
//! ```
//!
//! If `x`, `y` and `z` are flonums, the code computes this without making a flonum for either product. An exact integer among them is converted where the result is
//! a flonum all the same. If one of them is something else, or a result does not fit in a word, the code of each instruction runs as it would without the run. Arithmetic has no effects, so it can start again.
//!
//! A result that another run reads can stay unpacked until then, also across branches and in the variables of a loop. See [`Lazy`].

use crate::passes::l5::{BlockData, End, Function, Inst, Val};
use crate::passes::{CompileError, Prim, SlotOp};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_wasm_inline::FloatOp;

use super::flow::{Flow, Stop, UNREACHED};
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
    /// An operation with one operand takes the first.
    Compute { op: FloatOp, operands: [Operand; 2], to: u32 },
}

/// Which exact integers an input of a run can be besides a flonum, in this order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Integers {
    None,
    /// All but 0, whose products are exact.
    NonZero,
    Any,
}

/// A value from before the run, and the `f64` local that it goes into.
pub(super) struct Input {
    pub value: Val,
    pub local: u32,
    pub integers: Integers,
}

/// A result that code after the run reads.
pub(super) struct Output {
    pub value: Val,
    pub local: u32,
    /// Whether the value is the exact integer that equals the `f64`.
    pub exact: bool,
}

/// The instructions of a block from one arithmetic operation to another.
pub(super) struct FloatRun {
    /// The position after its last instruction.
    pub end: usize,
    pub inputs: Vec<Input>,
    /// The inputs of which one must be a flonum, as the result of two exact integers is exact.
    pub pairs: Vec<(Val, Val)>,
    pub steps: Vec<Step>,
    pub outputs: Vec<Output>,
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
    source: Source,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    /// The input with this position.
    Input(usize),
    Variable,
    Computed,
    /// An exact integer that equals the `f64`.
    Exact,
}

struct Search<'s, 'gc> {
    mc: &'s Mutation<'gc>,
    values: &'s Values<'gc>,
    lazy: &'s Lazy,
    /// The variable of each load so far.
    loads: Vec<(Val, u32)>,
    /// The constants that the run reads, once for each read.
    constants: Vec<Val>,
    known: Vec<Known>,
    /// Whether an operation takes the result of another one, or what may be a flonum. Without that there is nothing to gain.
    gains: bool,
    run: FloatRun,
}

impl FloatRun {
    /// Finds the run of `data` that starts at `start` and ends before `end`. `test` is the value that the end of the block branches on, if nothing else reads it.
    pub(super) fn of<'gc>(mc: &Mutation<'gc>, values: &Values<'gc>, lazy: &Lazy, data: &BlockData<'_, 'gc>, start: usize, end: usize, test: Option<Val>) -> Option<FloatRun> {
        Operation::of(&data.insts[start])?;
        let run = FloatRun { end: start, inputs: Vec::new(), pairs: Vec::new(), steps: Vec::new(), outputs: Vec::new(), others: Vec::new(), test: None, floats: 0 };
        let mut search = Search { mc, values, lazy, loads: Vec::new(), constants: Vec::new(), known: Vec::new(), gains: false, run };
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

/// An operation on numbers that `f64`s have too.
struct Operation<'a> {
    op: FloatOp,
    dst: Val,
    args: &'a [Val],
}

impl<'a> Operation<'a> {
    fn of(inst: &'a Inst<'_, '_>) -> Option<Operation<'a>> {
        let Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } = inst else { return None };
        let args = args.as_slice();
        let op = match intrinsic {
            Intrinsic::Add => FloatOp::Add,
            Intrinsic::Sub if args.len() == 1 => FloatOp::Negate,
            Intrinsic::Sub => FloatOp::Sub,
            Intrinsic::Mul => FloatOp::Mul,
            Intrinsic::Div => FloatOp::Div,
            Intrinsic::NumEq => FloatOp::Eq,
            Intrinsic::Lt => FloatOp::Lt,
            Intrinsic::Gt => FloatOp::Gt,
            Intrinsic::Le => FloatOp::Le,
            Intrinsic::Ge => FloatOp::Ge,
            Intrinsic::Max => FloatOp::Max,
            Intrinsic::Min => FloatOp::Min,
            Intrinsic::Abs => FloatOp::Abs,
            Intrinsic::Sqrt => FloatOp::Sqrt,
            Intrinsic::Floor => FloatOp::Floor,
            Intrinsic::Ceiling => FloatOp::Ceiling,
            Intrinsic::Truncate => FloatOp::Truncate,
            Intrinsic::Round => FloatOp::Round,
            Intrinsic::Inexact => FloatOp::Inexact,
            Intrinsic::Exact => FloatOp::Exact,
            _ => return None,
        };
        if args.len() != op.operands() {
            return None;
        }
        Some(Operation { op, dst: *dst, args })
    }
}

impl<'gc> Search<'_, 'gc> {
    /// Adds an operation. Returns `false`, having changed nothing, if the run must end before it.
    fn add(&mut self, operation: &Operation<'_>) -> bool {
        let &Operation { op, dst, args } = operation;
        // An operation needs at most two inputs and a result.
        if self.run.floats + 3 > MAX_FLOATS {
            return false;
        }
        let mut operands = [Operand::Constant(0.0); 2];
        let mut constants = [None; 2];
        let mut gains = false;
        for (at, value) in args.iter().enumerate() {
            if self.find(*value).is_some_and(|known| known.source == Source::Exact) {
                return false;
            }
            let Some(constant) = self.values.constant(*value) else { continue };
            let Some((number, inexact)) = self.number(op, constant) else { return false };
            // The compiler computes an operation on constants itself.
            if args.len() == 1 {
                return false;
            }
            operands[at] = Operand::Constant(number);
            constants[at] = Some(inexact);
            gains |= inexact;
        }
        if let &[first, second] = args {
            // A number that meets an exact integer is most often one too, such as the counter of a loop. It must not keep the run from its flonums. Two exact integers
            // have an exact result.
            for (constant, other) in [(constants[0], second), (constants[1], first)] {
                if constant == Some(false) && !self.lazy.is_floaty(other) && !self.is_flonum(other) {
                    return false;
                }
            }
        }
        // Without a reader, an exact integer has no local.
        if op == FloatOp::Exact && self.values.reads(dst) == 0 {
            return false;
        }
        self.gains |= gains || args.iter().any(|&value| self.lazy.is_floaty(value));
        for (at, value) in args.iter().enumerate() {
            if constants[at].is_some() {
                self.constants.push(*value);
            } else {
                operands[at] = Operand::Local(self.read(*value));
            }
        }
        self.restrict(op, args, constants);
        let source = match op {
            FloatOp::Exact => Source::Exact,
            _ => Source::Computed,
        };
        if let (FloatOp::Inexact | FloatOp::Exact, Operand::Local(local)) = (op, operands[0]) {
            self.known.push(Known { value: dst, local, reads: 0, source });
            return true;
        }
        if op.is_comparison() {
            self.run.test = Some((op, operands));
            return true;
        }
        let to = self.define(dst, source);
        self.run.steps.push(Step::Compute { op, operands, to });
        true
    }

    fn find(&self, value: Val) -> Option<&Known> {
        self.known.iter().find(|known| known.value == value)
    }

    /// Notes which of the inputs in `args` can be exact integers in `op`. `constants` tells for each constant whether it is a flonum.
    fn restrict(&mut self, op: FloatOp, args: &[Val], constants: [Option<bool>; 2]) {
        let mut integers = Integers::Any;
        if matches!(op, FloatOp::Mul | FloatOp::Div) {
            integers = Integers::NonZero;
        }
        let &[first, second] = args else {
            if op != FloatOp::Inexact {
                integers = Integers::None;
            }
            return self.limit(args[0], integers);
        };
        if first == second || constants.contains(&Some(false)) {
            integers = Integers::None;
        }
        self.limit(first, integers);
        self.limit(second, integers);
        if constants == [None; 2] && !self.is_flonum(first) && !self.is_flonum(second) {
            self.run.pairs.push((first, second));
        }
    }

    fn limit(&mut self, value: Val, mut integers: Integers) {
        // The code is shorter for a value that must be a flonum.
        if self.lazy.is_floaty(value) {
            integers = Integers::None;
        }
        if let Some(Source::Input(at)) = self.find(value).map(|known| known.source) {
            let input = &mut self.run.inputs[at];
            input.integers = input.integers.min(integers);
        }
    }

    /// Returns whether the run goes on only if `value`, which it has read or computed, is a flonum.
    fn is_flonum(&self, value: Val) -> bool {
        match self.find(value).map(|known| known.source) {
            Some(Source::Input(at)) => self.run.inputs[at].integers == Integers::None,
            Some(Source::Variable | Source::Computed) => true,
            Some(Source::Exact) | None => false,
        }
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
                self.gains |= known.source == Source::Computed;
                return known.local;
            }
        }
        let load = self.loads.iter().find(|(loaded, _)| *loaded == value).copied();
        let source = match load {
            Some(_) => Source::Variable,
            None => Source::Input(self.run.inputs.len()),
        };
        let local = self.define(value, source);
        if let Some(known) = self.known.last_mut() {
            known.reads = 1;
        }
        match load {
            Some((_, slot)) => self.run.steps.push(Step::Load { slot, to: local }),
            None => self.run.inputs.push(Input { value, local, integers: Integers::Any }),
        }
        local
    }

    fn define(&mut self, value: Val, source: Source) -> u32 {
        let local = self.run.floats;
        self.run.floats += 1;
        self.known.push(Known { value, local, reads: 0, source });
        local
    }

    /// Finds what the code after the run reads.
    fn finish(mut self, data: &BlockData<'_, 'gc>, start: usize) -> FloatRun {
        for known in &self.known {
            let made = matches!(known.source, Source::Computed | Source::Exact);
            if made && known.reads < self.values.reads(known.value) {
                self.run.outputs.push(Output { value: known.value, local: known.local, exact: known.source == Source::Exact });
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

/// A value that has no [`f64` local of its own](Lazy).
const NONE: u32 = u32::MAX;

/// The most values of a region that have one, and the most rounds in which the facts below pass through its loops. With fewer there is only more packing.
const MAX_LAZY: u32 = 32;
const MAX_ROUNDS: usize = 8;

/// The work of looking at one instruction or argument in one round.
const LOOK_WORK: u64 = 16;

/// The values of a function that can stay unpacked from one run to the next.
///
/// Such a value has an `f64` local besides the local of its word. While the word is [`Value::BROKEN`], the number is only in the `f64` local. The emitter packs
/// it before anything but a run reads the word: see `Emitter::settle`. A region passes words to other ones, so the word of a value can be missing only in the
/// region that defines it.
pub(super) struct Lazy {
    /// The number of each value's `f64` local, or [`NONE`].
    of: Vec<u32>,
    /// The head of the region that defines each value, for those with a local.
    region: Vec<u32>,
    /// The most locals that one region needs.
    pub count: u32,
    /// Whether each value may be a flonum, as far as the function tells: it comes from a flonum constant.
    floaty: Vec<bool>,
}

impl Lazy {
    /// Without any, for a function whose values are not known yet.
    pub(super) fn none() -> Lazy {
        Lazy { of: Vec::new(), region: Vec::new(), count: 0, floaty: Vec::new() }
    }

    /// Returns the number of `value`'s local in the region with this head.
    pub(super) fn get(&self, value: Val, head: u32) -> Option<u32> {
        let float = *self.of.get(value.0 as usize)?;
        if float == NONE || self.region[value.0 as usize] != head {
            return None;
        }
        Some(float)
    }

    fn is_floaty(&self, value: Val) -> bool {
        self.floaty.get(value.0 as usize).copied().unwrap_or(false)
    }

    /// Finds the values that a run computes and that a run reads, directly or through the parameters of blocks.
    pub(super) fn of<'gc>(mc: &Mutation<'gc>, function: &Function<'_, 'gc>, flow: &Flow, values: &Values<'gc>) -> Result<Lazy, CompileError> {
        let count = function.values as usize;
        let mut floaty = vec![false; count];
        let mut operations = Vec::new();
        // The parameters of blocks with their arguments, but for the edges to another region, which pass words.
        let mut passes = Vec::new();
        for data in function.blocks.iter() {
            mc.spend_work(data.insts.len() as u64 + 1)?;
            for inst in data.insts.iter() {
                if let Inst::Const(dst, value) = inst {
                    floaty[dst.0 as usize] = value.as_flonum(mc).is_some();
                }
                if let Some(operation) = Operation::of(inst).filter(|operation| !operation.op.is_comparison() && operation.op != FloatOp::Exact) {
                    operations.push(operation);
                }
            }
        }
        if operations.is_empty() {
            return Ok(Lazy::none());
        }
        for &node in &flow.order {
            let info = flow.nodes[node as usize];
            let (Stop::End, End::Jump(to, args)) = (info.stop, &function.blocks[info.block as usize].end) else { continue };
            let target = flow.entry_node[to.0 as usize];
            if flow.is_head[target as usize] && target != flow.region[node as usize] {
                continue;
            }
            for (&param, &arg) in flow.node_params(function, target).iter().zip(args.iter()) {
                passes.push((param, arg));
            }
        }
        for _ in 0..MAX_ROUNDS {
            mc.spend_work(LOOK_WORK * (operations.len() + passes.len()) as u64)?;
            let mut changed = false;
            for Operation { op, dst, args } in &operations {
                let found = *op == FloatOp::Inexact || args.iter().any(|value| floaty[value.0 as usize]);
                changed |= found && !std::mem::replace(&mut floaty[dst.0 as usize], found);
            }
            changed |= Lazy::pass(&mut floaty, &passes, false);
            if !changed {
                break;
            }
        }
        let mut lazy = Lazy { of: vec![NONE; count], region: vec![UNREACHED; count], count: 0, floaty };
        let (mut computed, mut wanted) = (vec![false; count], vec![false; count]);
        // A dominator comes before what it dominates, so each value has its region before a run reads it.
        for &node in &flow.order {
            let head = flow.region[node as usize];
            for param in flow.node_params(function, node) {
                lazy.region[param.0 as usize] = head;
            }
            let info = flow.nodes[node as usize];
            let data = &function.blocks[info.block as usize];
            mc.spend_work(LOOK_WORK * (info.end - info.start) as u64)?;
            let test = values.lone_test(flow, info.stop, &data.end);
            let mut at = info.start;
            while at < info.end {
                let Some(run) = FloatRun::of(mc, values, &lazy, data, at, info.end, test) else {
                    at += 1;
                    continue;
                };
                for input in &run.inputs {
                    let value = input.value.0 as usize;
                    wanted[value] |= lazy.region[value] == head;
                }
                for output in run.outputs.iter().filter(|output| !output.exact) {
                    let value = output.value.0 as usize;
                    lazy.region[value] = head;
                    computed[value] = true;
                }
                at = run.end;
            }
        }
        for _ in 0..MAX_ROUNDS {
            mc.spend_work(2 * LOOK_WORK * passes.len() as u64)?;
            let found = Lazy::pass(&mut computed, &passes, false);
            if !Lazy::pass(&mut wanted, &passes, true) && !found {
                break;
            }
        }
        let mut used = vec![0; flow.nodes.len()];
        for value in 0..count {
            if !computed[value] || !wanted[value] {
                continue;
            }
            let used = &mut used[lazy.region[value] as usize];
            if *used < MAX_LAZY {
                lazy.of[value] = *used;
                *used += 1;
                lazy.count = lazy.count.max(*used);
            }
        }
        Ok(lazy)
    }

    /// Passes `facts` from the arguments to the parameters, or `back` from the parameters to the arguments. Returns whether that found any.
    fn pass(facts: &mut [bool], passes: &[(Val, Val)], back: bool) -> bool {
        let mut changed = false;
        for &(param, arg) in passes {
            let (mut from, mut to) = (arg, param);
            if back {
                (from, to) = (param, arg);
            }
            if facts[from.0 as usize] && !facts[to.0 as usize] {
                facts[to.0 as usize] = true;
                changed = true;
            }
        }
        changed
    }
}
