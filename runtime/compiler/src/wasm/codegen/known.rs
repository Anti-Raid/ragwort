//! The callees that a call site knows: values that can only be the closure that the code makes for one function of the
//! program. A call of such a value runs the first of the function's clauses that takes the count of arguments, as
//! `gcc_call_target` would, so the clause is picked at compile time. If the clause takes them as parameters, the call goes
//! to its entry directly, and a call of a **native** clause is a plain Wasm `call` (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18).
//!
//! A value is known when it is made by `Inst::Closures`, when it is the closure `this` of a function or of one of its
//! clauses, or when it is an upvalue that every closure that runs the function captures from a known value of the same
//! function. The clauses of a `case-lambda` share its closure, so each gets the upvalues that the closure captures.
//! Upvalues are found by a fixed point over the program, from "never captured" down to "unknown".
//!
//! The value of a module variable is known too if the form that defines it, this one or an earlier one in the same Wasm module, stores a closure that it
//! makes, and no code assigns the variable afterwards. A call still reads the variable, for the closure that the callee takes as `this`, and because the variable may
//! not be defined yet.

use std::collections::{HashMap, HashSet};

use crate::passes::CompileError;
use crate::passes::l5::{Captured, End, Function, Inst, Program, Val};
use crate::passes::{Prim, SlotOp};
use crate::front::Request;
use ragwort_common_types::gc::Mutation;
use ragwort_wasm_layout::PARAMS_MAX;

use super::flow::Flow;

/// The units of compile work that each sweep pays for each instruction.
const SWEEP_WORK: u64 = 16;

/// The most calls that a call of a native function can lead to, with the call itself. Native code cannot pause, so this limits how long a program runs past its fuel.
const NATIVE_CALLS: u32 = 64;

/// What the closures of a function capture at one upvalue.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fact {
    /// No closure captures it yet.
    Unseen,
    /// Every closure captures the closure of this function.
    Is(u32),
    Unknown,
}

impl Fact {
    fn meet(self, other: Fact) -> Fact {
        match (self, other) {
            (Fact::Unseen, fact) | (fact, Fact::Unseen) => fact,
            (Fact::Is(one), Fact::Is(other)) if one == other => Fact::Is(one),
            _ => Fact::Unknown,
        }
    }
}

/// How a function takes its arguments, as the arity word of its closure or clause says.
#[derive(Clone, Copy, Debug)]
struct Takes {
    required: usize,
    positional: usize,
    rest: bool,
}

impl Takes {
    fn of(function: &Function<'_, '_>) -> Takes {
        let positional = function.params.len();
        Takes { required: positional.saturating_sub(function.optional as usize), positional, rest: function.rest.is_some() }
    }

    /// Returns whether a call with `count` arguments fits, as the runtime's `Takes::fits` does.
    fn fits(self, count: usize) -> bool {
        count >= self.required && (self.rest || count <= self.positional)
    }

    /// Returns whether the function's last parameter takes some arguments as a list.
    fn listed(self) -> bool {
        self.rest || self.positional > PARAMS_MAX as usize
    }
}

/// The code of a function of an earlier form in the same Wasm module. Both functions are counted from the module's first own one.
#[derive(Clone, Copy, Debug)]
pub(super) struct Code {
    pub entry: u32,
    /// The native variant.
    pub native: Option<u32>,
    /// The most calls that a call of the native variant can lead to, with the call itself.
    pub calls: u32,
    /// Whether the native variant has a table slot, where other Wasm modules find it.
    pub shared: bool,
}

/// The procedure that an earlier form stores in a module variable: the clauses that a call can run, in order.
#[derive(Clone)]
pub(super) struct Defined {
    clauses: Vec<(Takes, Code)>,
    /// Whether the code is in another Wasm module.
    elsewhere: bool,
}

impl Defined {
    /// Makes this what the next Wasm module knows of the procedure. Returns whether it can use it: a procedure with one clause, whose native variant is shared.
    pub(super) fn leave(&mut self) -> bool {
        self.elsewhere = true;
        matches!(self.clauses.as_slice(), [(_, code)] if code.shared)
    }
}

/// The function that a call runs directly.
#[derive(Clone, Copy, Debug)]
pub(super) enum Callee {
    /// A function of this form.
    Own(u32),
    /// One of an earlier form.
    Earlier(Code),
    /// A native function in another Wasm module. A call of it can lead to this many calls.
    Elsewhere(u32),
}

pub(super) struct Known {
    /// For each function, the function whose closure each known value of it is, by value.
    values: Vec<HashMap<u32, u32>>,
    /// For each function, the functions of its clauses in order: itself and then [`Function::more`], or none if it takes no
    /// call. A closure of the function runs the first one that fits a call.
    clauses: Vec<Vec<u32>>,
    takes: Vec<Takes>,
    /// Whether each function is native: its code makes no continuation call, so it runs to its return or raise. [`Known::decide`] sets it.
    native: Vec<bool>,
    /// Whether nothing but its calls and its flow can keep each function from being native.
    candidates: Vec<bool>,
    /// For each native function, the most calls that a call of it can lead to, with the call itself.
    calls: Vec<u32>,
    /// For each function, the variable that each value was read from, if an earlier form defines it as a procedure.
    read: Vec<HashMap<u32, u32>>,
    /// The procedures in those variables.
    earlier: HashMap<u32, Defined>,
    /// The function of this form that it stores in each variable.
    stored: HashMap<u32, u32>,
}

impl Known {
    /// Finds the known values of `program`. No code assigns the module variables `fixed` after their definition, and `defined` holds the procedures that earlier
    /// forms of the Wasm module store in such variables. Each sweep of the fixed point charges compile work for each instruction.
    pub(super) fn of(mc: &Mutation<'_>, program: &Program<'_, '_>, fixed: &HashSet<u32>, defined: &HashMap<u32, Defined>) -> Result<Known, CompileError> {
        let functions = program.functions.as_slice();
        let count = functions.len();
        let clauses: Vec<Vec<u32>> = (0..count as u32)
            .zip(functions)
            .map(|(index, function)| if function.takes_none { Vec::new() } else { std::iter::once(index).chain(function.more.iter().copied()).collect() })
            .collect();
        let owners = owners(functions);
        let takes: Vec<Takes> = functions.iter().map(Takes::of).collect();
        let mut insts = 0u64;
        for function in functions {
            for block in function.blocks.iter() {
                insts += block.insts.len() as u64;
            }
        }
        let sweep = insts.saturating_add(count as u64).saturating_mul(SWEEP_WORK);
        mc.spend_work(sweep)?;
        // An earlier form can be compiled before it is known which variables are assigned, so all are noted.
        let stored = stored(functions);
        let own: HashMap<u32, u32> = stored.iter().filter(|(slot, _)| fixed.contains(slot)).map(|(&slot, &function)| (slot, function)).collect();
        let mut read = Vec::with_capacity(count);
        let mut earlier = HashMap::new();
        for function in functions {
            let mut slots = HashMap::new();
            for (dst, slot) in reads_of(function) {
                if fixed.contains(&slot)
                    && let Some(procedure) = defined.get(&slot)
                {
                    slots.insert(dst.0, slot);
                    earlier.entry(slot).or_insert_with(|| procedure.clone());
                }
            }
            read.push(slots);
        }
        let mut upvalues: Vec<Vec<Fact>> = functions.iter().map(|function| vec![Fact::Unseen; function.upvalues as usize]).collect();
        loop {
            mc.spend_work(sweep)?;
            let mut changed = false;
            for (index, function) in functions.iter().enumerate() {
                let values = values_of(function, owners[index], &upvalues[index], &own);
                for block in function.blocks.iter() {
                    for inst in block.insts.iter() {
                        let Inst::Closures { codes, .. } = inst else { continue };
                        for made in codes.iter() {
                            // The clauses of a `case-lambda` share its closure, so each reads these captures as its upvalues.
                            let more = functions.get(made.function as usize).map_or(&[][..], |made| made.more.as_slice());
                            for (position, captured) in made.captures.iter().enumerate() {
                                let fact = match captured {
                                    Captured::Val(value) => values.get(&value.0).map_or(Fact::Unknown, |&known| Fact::Is(known)),
                                    Captured::Upvalue(upvalue) => upvalues[index].get(*upvalue as usize).copied().unwrap_or(Fact::Unknown),
                                };
                                for &runs in std::iter::once(&made.function).chain(more) {
                                    let Some(slot) = upvalues.get_mut(runs as usize).and_then(|facts| facts.get_mut(position)) else { continue };
                                    let met = slot.meet(fact);
                                    if met != *slot {
                                        *slot = met;
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let values = functions.iter().enumerate().map(|(index, function)| values_of(function, owners[index], &upvalues[index], &own)).collect();
        let candidates = functions
            .iter()
            .enumerate()
            .map(|(index, function)| index + 1 != count && !takes[index].listed() && may_be_native(function))
            .collect();
        Ok(Known { values, clauses, takes, native: vec![false; count], candidates, calls: vec![0; count], read, earlier, stored })
    }

    /// Decides which functions of `program` are native, callees before their callers, and returns the flows that it needed for that. A function is native if it
    /// calls only native functions, at most [`NATIVE_CALLS`] in all, and its flow is one region with no loop. A function in a cycle of calls is not, as one of its
    /// callees is still undecided.
    pub(super) fn decide(&mut self, mc: &Mutation<'_>, program: &Program<'_, '_>) -> Result<Vec<Option<Flow>>, CompileError> {
        let mut flows: Vec<Option<Flow>> = program.functions.iter().map(|_| None).collect();
        for index in self.callees_first(mc, program)? {
            let function = &program.functions[index];
            let Some(calls) = self.calls_of(index, function) else { continue };
            let flow = Flow::of(mc, function, |inst| self.native_call(index, inst).is_some())?;
            self.native[index] = flow.is_single();
            self.calls[index] = calls;
            flows[index] = Some(flow);
        }
        Ok(flows)
    }

    /// Returns the candidates, each after the candidates that it calls, except in a cycle. Charges compile work for each instruction.
    fn callees_first(&self, mc: &Mutation<'_>, program: &Program<'_, '_>) -> Result<Vec<usize>, CompileError> {
        let mut callees: Vec<Vec<usize>> = vec![Vec::new(); self.candidates.len()];
        for (index, function) in program.functions.iter().enumerate().filter(|(index, _)| self.candidates[*index]) {
            for block in function.blocks.iter() {
                mc.spend_work(block.insts.len() as u64 + 1)?;
            }
            for (f, count) in calls_in(function) {
                if let Some((Callee::Own(callee), _)) = self.direct(index, f, count)
                    && self.candidates[callee as usize]
                {
                    callees[index].push(callee as usize);
                }
            }
        }
        let mut order = Vec::new();
        let mut seen = vec![false; callees.len()];
        let mut open: Vec<(usize, usize)> = Vec::new();
        for start in (0..callees.len()).filter(|&index| self.candidates[index]) {
            if seen[start] {
                continue;
            }
            seen[start] = true;
            open.push((start, 0));
            while let Some((index, next)) = open.pop() {
                let Some(&callee) = callees[index].get(next) else {
                    order.push(index);
                    continue;
                };
                open.push((index, next + 1));
                if !seen[callee] {
                    seen[callee] = true;
                    open.push((callee, 0));
                }
            }
        }
        Ok(order)
    }

    /// Returns the most calls that a call of `function`, which is function `index`, can lead to, with the call itself. `None` if it makes a call that is not native,
    /// or more than [`NATIVE_CALLS`].
    fn calls_of(&self, index: usize, function: &Function<'_, '_>) -> Option<u32> {
        let mut calls = 1;
        for (f, count) in calls_in(function) {
            calls += match self.native_callee(index, f, count)? {
                (Callee::Own(callee), _) => self.calls[callee as usize],
                (Callee::Earlier(code), _) => code.calls,
                (Callee::Elsewhere(calls), _) => calls,
            };
            if calls > NATIVE_CALLS {
                return None;
            }
        }
        Some(calls)
    }

    /// Returns whether function `index` is native.
    pub(super) fn is_native(&self, index: usize) -> bool {
        self.native[index]
    }

    /// Returns the most calls that a call of native function `index` can lead to, with the call itself.
    pub(super) fn native_calls(&self, index: usize) -> u32 {
        self.calls[index]
    }

    /// Returns the function whose closure `value` of function `index` is, if that is known.
    pub(super) fn closure(&self, index: usize, value: Val) -> Option<u32> {
        self.values[index].get(&value.0).copied()
    }

    /// Returns the function that a call of `f` with `count` arguments in function `index` runs directly, with the count of
    /// its positional parameters: the clause that the call picks, if that clause takes the arguments as parameters. `None`
    /// if the call goes through [`crate::wasm::Convention::call_procedure`].
    pub(super) fn direct(&self, index: usize, f: Val, count: usize) -> Option<(Callee, usize)> {
        let (takes, callee) = if let Some(&procedure) = self.values[index].get(&f.0) {
            let clause = *self.clauses[procedure as usize].iter().find(|&&clause| self.takes[clause as usize].fits(count))?;
            (self.takes[clause as usize], Callee::Own(clause))
        } else {
            let defined = self.earlier.get(self.read[index].get(&f.0)?)?;
            if defined.elsewhere {
                return None;
            }
            let &(takes, code) = defined.clauses.iter().find(|(takes, _)| takes.fits(count))?;
            (takes, Callee::Earlier(code))
        };
        if takes.listed() {
            return None;
        }
        Some((callee, takes.positional))
    }

    /// Returns the procedures that this form stores in module variables. `code` holds the code of each function.
    pub(super) fn defined(&self, code: &[Code]) -> Vec<(u32, Defined)> {
        let mut found = Vec::with_capacity(self.stored.len());
        for (&slot, &function) in &self.stored {
            let mut clauses = Vec::new();
            for &clause in &self.clauses[function as usize] {
                clauses.push((self.takes[clause as usize], code[clause as usize]));
            }
            found.push((slot, Defined { clauses, elsewhere: false }));
        }
        found
    }

    /// Returns the native function that `inst`, a call in function `index`, runs with a plain Wasm `call`, with the count of
    /// its positional parameters.
    pub(super) fn native_call(&self, index: usize, inst: &Inst<'_, '_>) -> Option<(Callee, usize)> {
        let (Inst::Call { f, args, .. } | Inst::Take { f, args, .. }) = inst else { return None };
        self.native_callee(index, *f, args.len())
    }

    /// Returns what [`Known::direct`] does, if that function is native. It can also be in another Wasm module.
    pub(super) fn native_callee(&self, index: usize, f: Val, count: usize) -> Option<(Callee, usize)> {
        if let Some(defined) = self.read[index].get(&f.0).and_then(|slot| self.earlier.get(slot))
            && defined.elsewhere
        {
            let (takes, code) = defined.clauses.iter().find(|(takes, _)| takes.fits(count))?;
            return Some((Callee::Elsewhere(code.calls), takes.positional));
        }
        let (callee, positional) = self.direct(index, f, count)?;
        let native = match callee {
            Callee::Own(function) => self.native[function as usize],
            Callee::Earlier(code) => code.native.is_some(),
            Callee::Elsewhere(_) => true,
        };
        if native {
            Some((callee, positional))
        } else {
            None
        }
    }
}

/// Returns, for each function, the function whose closure its `this` is: its own, or for a clause, that of the one function
/// whose clauses it is in. `None` for the program's body, and for a clause that is in several functions' clauses or whose
/// closure the code also makes on its own.
fn owners(functions: &[Function<'_, '_>]) -> Vec<Option<u32>> {
    let count = functions.len();
    let mut owners: Vec<Option<u32>> = (0..count as u32).map(Some).collect();
    let mut clause = vec![false; count];
    for (index, function) in (0..count as u32).zip(functions) {
        for &more in function.more.iter() {
            let Some(owner) = owners.get_mut(more as usize) else { continue };
            *owner = if clause[more as usize] { None } else { Some(index) };
            clause[more as usize] = true;
        }
    }
    for function in functions {
        for block in function.blocks.iter() {
            for inst in block.insts.iter() {
                let Inst::Closures { codes, .. } = inst else { continue };
                for made in codes.iter() {
                    if clause.get(made.function as usize).copied().unwrap_or(false) {
                        owners[made.function as usize] = None;
                    }
                }
            }
        }
    }
    if let Some(root) = owners.last_mut() {
        *root = None;
    }
    owners
}

/// Returns the values that `function` reads from module variables, each with its variable.
fn reads_of(function: &Function<'_, '_>) -> Vec<(Val, u32)> {
    let mut reads = Vec::new();
    for inst in function.blocks.iter().flat_map(|block| block.insts.iter()) {
        if let Inst::Prim { dst, prim: Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), .. } = inst {
            reads.push((*dst, *slot));
        }
    }
    reads
}

/// Returns the function whose closure the program stores in each variable, if it stores to the variable in one place only.
fn stored(functions: &[Function<'_, '_>]) -> HashMap<u32, u32> {
    let mut stored: HashMap<u32, Option<u32>> = HashMap::new();
    for function in functions {
        let mut made = HashMap::new();
        for inst in function.blocks.iter().flat_map(|block| block.insts.iter()) {
            match inst {
                Inst::Closures { dsts, codes } => {
                    for (dst, code) in dsts.iter().zip(codes.iter()) {
                        made.insert(dst.0, code.function);
                    }
                }
                Inst::Prim { prim: Prim::Slot(SlotOp::Store | SlotOp::StoreChecked, slot), args, .. } => {
                    let value = args.first().and_then(|value| made.get(&value.0)).copied();
                    stored.entry(*slot).and_modify(|first| *first = None).or_insert(value);
                }
                _ => {}
            }
        }
    }
    stored.into_iter().filter_map(|(slot, function)| Some((slot, function?))).collect()
}

/// Returns the known values of a function whose `this` is the closure of `owner`: that closure, the closures it makes,
/// its known upvalues, and what it reads from the module variables `own`, which hold closures of this form.
fn values_of(function: &Function<'_, '_>, owner: Option<u32>, upvalues: &[Fact], own: &HashMap<u32, u32>) -> HashMap<u32, u32> {
    let mut values = HashMap::new();
    if let Some(owner) = owner {
        values.insert(function.this.0, owner);
    }
    for block in function.blocks.iter() {
        for inst in block.insts.iter() {
            match inst {
                Inst::Closures { dsts, codes } => {
                    for (dst, made) in dsts.iter().zip(codes.iter()) {
                        values.insert(dst.0, made.function);
                    }
                }
                Inst::Upvalue(dst, upvalue) => {
                    if let Some(&Fact::Is(known)) = upvalues.get(*upvalue as usize) {
                        values.insert(dst.0, known);
                    }
                }
                Inst::Prim { dst, prim: Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), .. } => {
                    if let Some(&function) = own.get(slot) {
                        values.insert(dst.0, function);
                    }
                }
                _ => {}
            }
        }
    }
    values
}

/// Returns the procedure and the number of arguments of each call in `function`.
fn calls_in(function: &Function<'_, '_>) -> Vec<(Val, usize)> {
    let mut calls = Vec::new();
    for block in function.blocks.iter() {
        for inst in block.insts.iter() {
            if let Inst::Call { f, args, .. } | Inst::Take { f, args, .. } = inst {
                calls.push((*f, args.len()));
            }
        }
        if let End::TailCall { f, args } = &block.end {
            calls.push((*f, args.len()));
        }
    }
    calls
}

/// Returns whether `function`'s code makes no continuation call if its calls are native: it has no guard and no request but `raise`, and its blocks
/// end only in jumps, branches, switches, calls, returns and raises.
fn may_be_native(function: &Function<'_, '_>) -> bool {
    if !function.guards.is_empty() {
        return false;
    }
    function.blocks.iter().all(|block| {
        let insts = block.insts.iter().all(|inst| {
            (!inst.is_call() || matches!(inst, Inst::Call { .. } | Inst::Take { .. }))
                && !matches!(inst, Inst::Caught { .. })
                && !matches!(inst, Inst::Prim { prim: Prim::Request(request), .. } if *request != Request::Raise)
        });
        let end = matches!(
            block.end,
            End::Jump(..)
                | End::Branch { .. }
                | End::Switch { .. }
                | End::Return(_)
                | End::ReturnAll(_)
                | End::ReturnValues { .. }
                | End::TailCall { .. }
                | End::TailPrim { prim: Prim::Request(Request::Raise), .. }
        );
        insts && end
    })
}
