//! The callees that a call site knows: values that can only be the closure that the code makes for one function of the
//! program. A call of such a value runs the first of the function's clauses that takes the count of arguments, as
//! `gcc_call_target` would, so the clause is picked at compile time. If the clause takes them as parameters, the call goes
//! to its entry directly, and a call of a **native** clause is a plain Wasm `call` (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18).
//!
//! A value is known when it is made by `Inst::Closures`, when it is the closure `this` of a function or of one of its
//! clauses, or when it is an upvalue that every closure that runs the function captures from a known value of the same
//! function. The clauses of a `case-lambda` share its closure, so each gets the upvalues that the closure captures.
//! Upvalues are found by a fixed point over the program, from "never captured" down to "unknown".

use std::collections::HashMap;

use crate::passes::CompileError;
use crate::passes::l5::{Captured, End, Function, Inst, Program, Val};
use crate::passes::Prim;
use crate::front::Request;
use ragwort_common_types::gc::Mutation;
use ragwort_wasm_layout::PARAMS_MAX;

use super::flow::{Flow, is_call_inst};

/// The units of compile work that each sweep pays for each instruction.
const SWEEP_WORK: u64 = 16;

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

pub(super) struct Known {
    /// For each function, the function whose closure each known value of it is, by value.
    values: Vec<HashMap<u32, u32>>,
    /// For each function, the functions of its clauses in order: itself and then [`Function::more`], or none if it takes no
    /// call. A closure of the function runs the first one that fits a call.
    clauses: Vec<Vec<u32>>,
    takes: Vec<Takes>,
    /// Whether each function is native: its code makes no continuation call, so it runs to its return or raise.
    native: Vec<bool>,
}

impl Known {
    /// Finds the known values of `program`. Each sweep of the fixed point charges compile work for each instruction.
    pub(super) fn of(mc: &Mutation<'_>, program: &Program<'_, '_>) -> Result<Known, CompileError> {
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
        let mut upvalues: Vec<Vec<Fact>> = functions.iter().map(|function| vec![Fact::Unseen; function.upvalues as usize]).collect();
        loop {
            mc.spend_work(sweep)?;
            let mut changed = false;
            for (index, function) in functions.iter().enumerate() {
                let values = values_of(function, owners[index], &upvalues[index]);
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
        let values = functions.iter().enumerate().map(|(index, function)| values_of(function, owners[index], &upvalues[index])).collect();
        let native = functions
            .iter()
            .enumerate()
            .map(|(index, function)| index + 1 != count && !takes[index].listed() && may_be_native(function))
            .collect();
        Ok(Known { values, clauses, takes, native })
    }

    /// Keeps function `index` native only if `flow`, its flow, is one region with no loop: then its work is bounded.
    pub(super) fn confirm(&mut self, index: usize, flow: &Flow) {
        if self.native[index] && !flow.is_single() {
            self.native[index] = false;
        }
    }

    /// Returns whether function `index` may be native, before [`Known::confirm`] checks its flow.
    pub(super) fn may_be_native(&self, index: usize) -> bool {
        self.native[index]
    }

    /// Returns the function whose closure `value` of function `index` is, if that is known.
    pub(super) fn closure(&self, index: usize, value: Val) -> Option<u32> {
        self.values[index].get(&value.0).copied()
    }

    /// Returns the function that a call of `f` with `count` arguments in function `index` runs directly, with the count of
    /// its positional parameters: the clause that the call picks, if that clause takes the arguments as parameters. `None`
    /// if the call goes through [`crate::wasm::Convention::call_procedure`].
    pub(super) fn direct(&self, index: usize, f: Val, count: usize) -> Option<(u32, usize)> {
        let procedure = *self.values[index].get(&f.0)?;
        let clause = *self.clauses[procedure as usize].iter().find(|&&clause| self.takes[clause as usize].fits(count))?;
        let takes = self.takes[clause as usize];
        (!takes.listed()).then_some((clause, takes.positional))
    }

    /// Returns the native function that `inst`, a call in function `index`, runs with a plain Wasm `call`, with the count of
    /// its positional parameters.
    pub(super) fn native_call(&self, index: usize, inst: &Inst<'_, '_>) -> Option<(u32, usize)> {
        let (Inst::Call { f, args, .. } | Inst::Take { f, args, .. }) = inst else { return None };
        let (callee, positional) = self.direct(index, *f, args.len())?;
        self.native[callee as usize].then_some((callee, positional))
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

/// Returns the known values of a function whose `this` is the closure of `owner`: that closure, the closures it makes, and
/// its known upvalues.
fn values_of(function: &Function<'_, '_>, owner: Option<u32>, upvalues: &[Fact]) -> HashMap<u32, u32> {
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
                _ => {}
            }
        }
    }
    values
}

/// Returns whether `function`'s code makes no continuation call: no call, guard, or request but `raise`, and its blocks
/// end only in jumps, branches, switches, returns and raises.
fn may_be_native(function: &Function<'_, '_>) -> bool {
    if !function.guards.is_empty() {
        return false;
    }
    function.blocks.iter().all(|block| {
        let insts = block.insts.iter().all(|inst| {
            !is_call_inst(inst)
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
                | End::TailPrim { prim: Prim::Request(Request::Raise), .. }
        );
        insts && end
    })
}
