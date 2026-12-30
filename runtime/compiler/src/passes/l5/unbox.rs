//! Keeps numbers out of their tagged form where the function only computes with them.
//!
//! [`Facts`] finds the values that are numbers and the operations whose results are sure to be a fixnum or a flonum. Those operations work on
//! unboxed values (see [`Rep`]), and so do the parameters of blocks between them, such as the variables of a loop.
//!
//! The collector, a captured continuation and a frame in a record know only tagged values. So every value that is live across a call, into the
//! handler of a guard, or at a call that bytecode waits for stays tagged. The code generator boxes the other ones itself where a function pauses
//! or goes on in another Wasm function.

use super::facts::{Assumed, Facts, Known};
use super::pack::Set;
use super::*;
use crate::front::Request;

/// The largest functions that the pass takes, in blocks and in instructions.
const MAX_BLOCKS: usize = 512;
const MAX_INSTS: usize = 2048;

/// The work of a visit to one instruction, parameter or argument.
const VISIT_WORK: u64 = 16;

/// How often it is passed on along jumps that a value is used or made unboxed.
const ROUNDS: usize = 4;

impl<'a, 'gc> Program<'a, 'gc> {
    /// Gives numbers unboxed representations, after it copied loops that do arithmetic on values of unknown kinds.
    pub fn unbox(&mut self, mc: &Mutation<'gc>, arena: &'a Arena) -> Result<(), CompileError> {
        for function in &mut self.functions {
            mc.spend_work(function.blocks.len() as u64 * VISIT_WORK)?;
            if function.takes_none || !function.is_small() {
                continue;
            }
            let pass = function.pass_work();
            mc.spend_work(pass)?;
            if !function.has_arithmetic() {
                continue;
            }
            function.copy_loops(mc, arena)?;
            function.unbox(mc, arena)?;
        }
        #[cfg(debug_assertions)]
        self.check();
        Ok(())
    }
}

impl<'a, 'gc> Function<'a, 'gc> {
    pub(super) fn is_small(&self) -> bool {
        let mut insts = 0;
        for block in &self.blocks {
            insts += block.insts.len();
        }
        self.blocks.len() <= MAX_BLOCKS && insts <= MAX_INSTS
    }

    /// Returns the work of one pass over every block, instruction, parameter and argument of the function, and one liveness set for each block.
    pub(super) fn pass_work(&self) -> u64 {
        let mut size = self.blocks.len();
        for block in &self.blocks {
            size += block.params.len();
            for inst in &block.insts {
                size += 1;
                inst.each_use(|_| size += 1);
            }
            block.end.each_use(|_| size += 1);
        }
        let words = (self.values as usize).div_ceil(64) * self.blocks.len();
        (size as u64).saturating_mul(VISIT_WORK).saturating_add(words as u64)
    }

    /// Returns whether the function has an operation that could be done on unboxed values.
    fn has_arithmetic(&self) -> bool {
        for block in &self.blocks {
            for inst in &block.insts {
                if let Inst::Prim { prim: Prim::Intrinsic(intrinsic), spread: false, .. } = inst
                    && Facts::is_arithmetic(*intrinsic)
                {
                    return true;
                }
            }
        }
        false
    }

    fn unbox(&mut self, mc: &Mutation<'gc>, arena: &'a Arena) -> Result<(), CompileError> {
        let pass = self.pass_work();
        let Some(flow) = Flow::of(self) else { return Ok(()) };
        let facts = Facts::of(mc, self, &flow, &Assumed::default(), pass)?.unwrap_or_else(|| Facts::none(self));
        mc.spend_work(pass.saturating_mul(ROUNDS as u64 + 4))?;
        let mut choice = Choice { ops: std::vec::Vec::with_capacity(self.blocks.len()), reps: vec![Rep::Tagged; self.values as usize] };
        let mut any = false;
        for (index, block) in self.blocks.iter().enumerate() {
            let mut ops = std::vec::Vec::with_capacity(block.insts.len());
            for inst in &block.insts {
                let op = facts.unboxed(index, inst);
                // A copy of a loop has unboxed values already.
                any |= op.is_some() || matches!(inst, Inst::TestFlonum { .. } | Inst::UnboxF64 { .. } | Inst::UnboxI64 { .. });
                ops.push(op);
            }
            choice.ops.push(ops);
        }
        if !any {
            return Ok(());
        }
        let tagged = self.tagged(mc, &flow, &choice, pass)?;
        choice.choose(self, &facts, &tagged);
        if choice.reps.iter().any(|&rep| rep != Rep::Tagged) {
            self.rewrite(mc, arena, &facts, choice);
        }
        Ok(())
    }

    /// Returns the values that have to stay tagged.
    fn tagged(&self, mc: &Mutation<'_>, flow: &Flow, choice: &Choice, pass: u64) -> Result<Set, CompileError> {
        let values = self.values as usize;
        let set_bytes = values.div_ceil(64).saturating_mul(8);
        if !mc.fits(set_bytes.saturating_mul(self.blocks.len())) {
            return Err(CompileError::TooLarge);
        }
        let mut into = vec![Set::new(values); self.blocks.len()];
        let mut tagged = Set::new(values);
        let mut changed = true;
        while changed {
            mc.spend_work(pass)?;
            changed = false;
            for block in (0..self.blocks.len()).rev() {
                let live = self.live_into(block, &into, None);
                changed |= into[block].join(&live);
            }
        }
        tagged.add(self.this);
        for &value in self.params.iter().chain(&self.rest) {
            tagged.add(value);
        }
        for wait in &self.waits {
            tagged.add(wait.result);
            for &(value, _) in &wait.registers {
                tagged.add(value);
            }
        }
        let elsewhere = choice.used_elsewhere(self);
        for (index, block) in self.blocks.iter().enumerate() {
            // Each call adds a whole set.
            let calls = block.insts.iter().filter(|inst| inst.is_call()).count();
            mc.spend_work((calls * values.div_ceil(64)) as u64)?;
            self.live_into(index, &into, Some(&mut tagged));
            for inst in &block.insts {
                match inst {
                    Inst::Pin { dst: first, src: second } | Inst::Store { operands: [first, second] } => {
                        tagged.add(*first);
                        tagged.add(*second);
                    }
                    Inst::Caught { winders: Some(winders), .. } => _ = tagged.add(*winders),
                    _ => {}
                }
            }
            let preds = &flow.preds[index];
            if matches!(block.insts.first(), Some(Inst::Caught { .. })) || preds.iter().any(|&pred| self.blocks[pred].guard != block.guard) {
                tagged.join(&into[index]);
            } else if flow.headers[index] || preds.len() > 1 {
                // This block can start a Wasm function, which takes its values tagged. That is worth it only for a value that is used unboxed later.
                for value in into[index].values() {
                    if !elsewhere.has(value) {
                        tagged.add(value);
                    }
                }
            }
        }
        // These never go into a record: a copy of a loop has no calls, and nothing else uses them.
        for inst in self.blocks.iter().flat_map(|block| block.insts.iter()) {
            if let Inst::UnboxI64 { dst, .. } | Inst::UnboxF64 { dst, .. } = inst {
                tagged.remove(*dst);
            }
        }
        Ok(tagged)
    }

    /// Returns the values that are live into `block`, without its parameters. Those that are live across a call in it are added to `tagged`.
    fn live_into(&self, block: usize, into: &[Set], mut tagged: Option<&mut Set>) -> Set {
        let data = &self.blocks[block];
        let mut live = Set::new(self.values as usize);
        for to in data.end.successors() {
            live.join(&into[to.0 as usize]);
        }
        if let Some(guard) = data.guard {
            live.join(&into[self.guards[guard as usize].handler.0 as usize]);
        }
        data.end.each_use(|value| _ = live.add(value));
        for inst in data.insts.iter().rev() {
            for &value in inst.defs() {
                live.remove(value);
            }
            if let Some(tagged) = &mut tagged
                && inst.is_call()
            {
                tagged.join(&live);
            }
            inst.each_use(|value| _ = live.add(value));
        }
        for &param in &data.params {
            live.remove(param);
        }
        live
    }

    /// Gives every value the representation of `choice`, with conversions where an operation or a block takes another one.
    fn rewrite(&mut self, mc: &Mutation<'gc>, arena: &'a Arena, facts: &Facts, choice: Choice) {
        let mut constants = HashMap::default();
        let mut sources = HashMap::default();
        for inst in self.blocks.iter().flat_map(|block| block.insts.iter()) {
            match inst {
                Inst::Const(dst, value) => _ = constants.insert(*dst, *value),
                Inst::UnboxI64 { dst, src } | Inst::UnboxF64 { dst, src } => _ = sources.insert(*dst, *src),
                _ => {}
            }
        }
        let mut params = std::vec::Vec::with_capacity(self.blocks.len());
        for block in &self.blocks {
            params.push(block.params.iter().map(|param| choice.reps[param.0 as usize]).collect::<std::vec::Vec<_>>());
        }
        let mut writer = Writer { mc, arena, facts, constants, sources, reps: choice.reps, insts: arena.vec(), sites: std::vec::Vec::new(), site: 0, converted: HashMap::default() };
        for (block, ops) in self.blocks.iter_mut().zip(choice.ops) {
            let insts = std::mem::replace(&mut block.insts, arena.vec());
            let sites = std::mem::take(&mut block.sites);
            writer.converted.clear();
            for ((at, inst), op) in insts.into_iter().enumerate().zip(ops) {
                writer.site = sites.get(at).copied().unwrap_or(0);
                writer.inst(inst, op);
            }
            writer.site = block.end_site;
            match &mut block.end {
                End::Jump(to, args) => {
                    for (arg, &rep) in args.iter_mut().zip(&params[to.0 as usize]) {
                        *arg = writer.convert(*arg, rep);
                    }
                }
                End::Branch { test, .. } if writer.reps[test.0 as usize] == Rep::Bool => {}
                end => end.each_use_mut(|value| *value = writer.convert(*value, Rep::Tagged)),
            }
            block.insts = std::mem::replace(&mut writer.insts, arena.vec());
            block.sites = std::mem::take(&mut writer.sites);
        }
        self.values = writer.reps.len() as u32;
        self.reps = writer.reps;
    }
}

impl Inst<'_, '_> {
    /// Returns whether other code can run before the instruction is done, so that its frame goes into a record.
    pub fn is_call(&self) -> bool {
        matches!(
            self,
            Inst::Call { .. }
                | Inst::Take { .. }
                | Inst::Prim {
                    prim: Prim::Host { .. }
                        | Prim::Request(
                            Request::Apply
                                | Request::WithMark
                                | Request::CallCc
                                | Request::CallEc
                                | Request::Receive
                                | Request::Collect
                                | Request::Resume
                                | Request::ResumeList
                                | Request::ResumeError
                                | Request::Close
                                | Request::Reset
                                | Request::Finally
                                | Request::Yield
                                | Request::YieldTo
                        ),
                    ..
                }
        )
    }
}

/// How each operation is done, and what each value is.
struct Choice {
    /// The operation on unboxed values for each instruction of each block.
    ops: std::vec::Vec<std::vec::Vec<Option<UnboxedOp>>>,
    reps: std::vec::Vec<Rep>,
}

impl Choice {
    /// Returns the values that an operation on unboxed values uses in another block than the one that makes them.
    fn used_elsewhere(&self, function: &Function<'_, '_>) -> Set {
        let mut used = Set::new(function.values as usize);
        let mut maker = vec![usize::MAX; function.values as usize];
        for (index, (block, ops)) in function.blocks.iter().zip(&self.ops).enumerate() {
            for &param in &block.params {
                maker[param.0 as usize] = index;
            }
            // Blocks come after those that dominate them, so a value's maker is known before its uses.
            for (inst, op) in block.insts.iter().zip(ops) {
                if op.is_some() {
                    inst.each_use(|value| {
                        if maker[value.0 as usize] != index {
                            used.add(value);
                        }
                    });
                }
                for &value in inst.defs() {
                    maker[value.0 as usize] = index;
                }
            }
        }
        used
    }

    /// Chooses the representations. The values in `tagged` stay tagged, and the instructions that make them stay as they are.
    fn choose(&mut self, function: &Function<'_, '_>, facts: &Facts, tagged: &Set) {
        let mut wanted = Set::new(function.values as usize);
        for (block, ops) in function.blocks.iter().zip(&mut self.ops) {
            for (inst, op) in block.insts.iter().zip(ops) {
                match inst {
                    Inst::UnboxI64 { dst, .. } => self.reps[dst.0 as usize] = Rep::I64,
                    Inst::UnboxF64 { dst, .. } => self.reps[dst.0 as usize] = Rep::F64,
                    Inst::TestFlonum { dst, .. } => self.reps[dst.0 as usize] = Rep::Bool,
                    Inst::Prim { dst, args, .. } => {
                        let Some(kept) = *op else { continue };
                        // Only a comparison on unboxed values gives an unboxed boolean.
                        let of_tagged = kept == UnboxedOp::BoolNot && self.reps[args[0].0 as usize] != Rep::Bool;
                        if tagged.has(*dst) || of_tagged {
                            *op = None;
                            continue;
                        }
                        self.reps[dst.0 as usize] = kept.dst_rep();
                        wanted.add(*dst);
                        for &arg in args {
                            wanted.add(arg);
                        }
                    }
                    _ => {}
                }
            }
        }
        // A parameter is unboxed if an operation on unboxed values uses it or makes one of its arguments, also through other parameters.
        for _ in 0..ROUNDS {
            let mut grew = false;
            for block in &function.blocks {
                let End::Jump(to, args) = &block.end else { continue };
                for (&arg, &param) in args.iter().zip(&function.blocks[to.0 as usize].params) {
                    if wanted.has(param) {
                        grew |= wanted.add(arg);
                    } else if self.reps[arg.0 as usize] != Rep::Tagged {
                        grew |= wanted.add(param);
                    }
                }
            }
            if !grew {
                break;
            }
        }
        for &param in function.blocks.iter().flat_map(|block| block.params.iter()) {
            if tagged.has(param) || !wanted.has(param) {
                continue;
            }
            self.reps[param.0 as usize] = match facts.known(param) {
                Known::Fixnum(..) => Rep::I64,
                Known::Flonum => Rep::F64,
                Known::Unseen | Known::Bool | Known::Unknown => Rep::Tagged,
            };
        }
    }
}

/// Writes the instructions of the blocks anew.
struct Writer<'w, 'a, 'gc> {
    mc: &'w Mutation<'gc>,
    arena: &'a Arena,
    facts: &'w Facts,
    constants: HashMap<Val, Value<'gc>>,
    /// The tagged values that the function unboxed before this pass, by their unboxed values.
    sources: HashMap<Val, Val>,
    /// The representation of every value, the new ones included.
    reps: std::vec::Vec<Rep>,
    /// The instructions of the block so far, with their sites.
    insts: Vec<'a, Inst<'a, 'gc>>,
    sites: std::vec::Vec<u32>,
    /// The site of the instruction at hand.
    site: u32,
    /// The conversions that the block has done already.
    converted: HashMap<(Val, Rep), Val>,
}

impl<'a, 'gc> Writer<'_, 'a, 'gc> {
    fn push(&mut self, inst: Inst<'a, 'gc>) {
        self.insts.push(inst);
        self.sites.push(self.site);
    }

    fn value(&mut self, rep: Rep) -> Val {
        self.reps.push(rep);
        Val(self.reps.len() as u32 - 1)
    }

    /// Adds `inst`, done as `op` if that is given, after the conversions that it needs.
    fn inst(&mut self, mut inst: Inst<'a, 'gc>, op: Option<UnboxedOp>) {
        if let (Inst::Prim { dst, args, .. }, Some(op)) = (&mut inst, op) {
            for arg in args.iter_mut() {
                *arg = self.convert(*arg, op.arg_rep());
            }
            let args = std::mem::replace(args, self.arena.vec());
            self.push(Inst::Unboxed { dst: *dst, op, args });
            return;
        }
        inst.each_use_mut(|value| *value = self.convert(*value, Rep::Tagged));
        let calls = inst.is_call();
        self.push(inst);
        if calls {
            // An unboxed value cannot live across the call.
            self.converted.retain(|&(_, rep), _| rep == Rep::Tagged);
        }
    }

    /// Returns a value of representation `rep` that is the same number or boolean as `value`.
    fn convert(&mut self, value: Val, rep: Rep) -> Val {
        let from = self.reps[value.0 as usize];
        if from == rep {
            return value;
        }
        if rep == Rep::Tagged
            && let Some(&source) = self.sources.get(&value)
        {
            return source;
        }
        if let Some(&done) = self.converted.get(&(value, rep)) {
            return done;
        }
        let dst = self.value(rep);
        self.converted.insert((value, rep), dst);
        let constant = self.constants.get(&value).copied();
        let inst = match (from, rep) {
            (Rep::I64, Rep::Tagged) => Inst::BoxI64 { dst, src: value },
            (Rep::F64, Rep::Tagged) => Inst::BoxF64 { dst, src: value },
            (Rep::Bool, Rep::Tagged) => Inst::BoxBool { dst, src: value },
            (Rep::Tagged, Rep::I64) => match constant.and_then(|constant| constant.as_fixnum()) {
                Some(number) => Inst::ConstI64(dst, number),
                None => Inst::UnboxI64 { dst, src: value },
            },
            (Rep::Tagged, Rep::F64) => {
                if let Some(number) = constant.and_then(|constant| constant.as_flonum(self.mc)) {
                    Inst::ConstF64(dst, number)
                } else if let Some(number) = constant.and_then(|constant| constant.as_fixnum()) {
                    Inst::ConstF64(dst, number as f64)
                } else if matches!(self.facts.known(value), Known::Fixnum(..)) {
                    let fixnum = self.convert(value, Rep::I64);
                    Inst::Unboxed { dst, op: UnboxedOp::I64ToF64, args: self.args(fixnum) }
                } else {
                    Inst::UnboxF64 { dst, src: value }
                }
            }
            (Rep::I64, Rep::F64) => Inst::Unboxed { dst, op: UnboxedOp::I64ToF64, args: self.args(value) },
            // The analysis found that the program never gets here, so any number will do.
            (Rep::F64 | Rep::Bool, Rep::I64) => Inst::ConstI64(dst, 0),
            (Rep::Bool, Rep::F64) => Inst::ConstF64(dst, 0.0),
            // Only comparisons make unboxed booleans, and nothing converts to one.
            (from, rep) => unreachable!("{from:?} to {rep:?}"),
        };
        self.push(inst);
        dst
    }

    fn args(&self, only: Val) -> Vec<'a, Val> {
        let mut args = self.arena.vec();
        args.push(only);
        args
    }
}
