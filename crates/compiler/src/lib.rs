//! A Chez-style micropass compiler: the [`Compiler`] back end, which compiles the `L0` form of each top-level form into
//! `ragwort_vm` [`Bytecode`](ragwort_vm_core::objects::Bytecode). The front crate, `ragwort-front`, makes `L0` from the [`Core`]
//! forms of a front end.
//!
//! Each pass either optimizes code within an intermediate representation or simplifies the grammar by
//! eliminating forms:
//! 1. `copy`: Copies `L0` into the compiler's own table, `L1`.
//! 2. `letrec`: Implements Waddell–Sarkar–Dybvig `letrec` / `letrec*` fixing (`L1 -> L2`), transforming
//!    `Letrec` blocks into flat, sequential `Let` bindings of values and `Fix` groups (strongly connected
//!    components of unassigned mutually recursive lambdas) to prevent deep nesting of definitions.
//! 3. `cp0`: A source-level optimizer (`L2 -> L2`) performing copy and constant propagation, pure intrinsic
//!    constant folding, beta-reduction, local procedure inlining, conditional branch simplification, and dead-binding elimination.
//! 4. `assign`: Performs assignment conversion (`L2 -> L3`) in two phases around `contify`. The first phase lowers
//!    `L2` to `L3` and keeps each `Set`. The second phase, which runs after contification, moves a mutated variable
//!    into an explicit heap box (`MakeBox`, `Unbox`, `SetBox`) only if it cannot stay in a frame register, for
//!    example because a closure captures it. Every other mutated variable stays in its register.
//! 5. `contify`: Contification pass (`L3 -> L3`), converting local functions whose calls all return to the same
//!    point (including self-recursive loops) into in-frame control-flow joins (`L3::Join` / `L3::Jump`).
//! 6. `closure`: Closure conversion (`L3 -> L4`), resolving lexical variable references into [`ir::VarRef::Local`]
//!    versus [`ir::VarRef::Upvalue`] and computing each closure's upvalue capture table.
//! 7. `l5`: Lowers each function into a control flow graph of basic blocks in SSA form (`L4 -> L5`). Debug builds
//!    verify SSA and block invariants across all compiled functions.
//! 8. `select`: Chooses the VM instruction of every operation and the order of the blocks (`L5 -> L6`). It gives
//!    constant operands to the instructions that take them, numbers the table hints, and fuses a test into the
//!    branch on its result and an intrinsic into the return of its result.
//! 9. `allocate`: Assigns a frame register or a spill slot to every value of an `L6` function.
//! 10. `emit`: Writes the bytecode of an allocated `L6` function (`L6 -> Closure`): staged call arguments, parallel
//!     moves, jump offsets, constants and the position table.
//!
//! Four optimizations run between these passes without changing the representation: `locals` replaces local
//! structs with their fields and `letrec::prune` removes the bindings left unused, both on `L2` after `cp0`,
//! `merge` replaces redundant reads and calls with earlier values on `L5` before `select`, and `licm` then moves
//! code that gives the same value in every round of a loop to before the loop.
//!
//! Each IR is represented as a flat arena table of nodes. Every pass processes expressions
//! iteratively using its own explicit work stack, preventing machine call stack exhaustion regardless of expression
//! nesting or inlining depth. In debug builds, invariant assertions validate the IR tables produced by each pass.

mod allocate;
mod assign;
mod cases;
mod closure;
mod contify;
mod cp0;
mod emit;
mod escapes;
pub mod ir;
mod l5;
mod l6;
mod letrec;
mod licm;
mod locals;
mod merge;
mod select;
mod split;
mod template;
mod types;

#[cfg(test)]
#[path = "tests/compile.rs"]
mod tests;

use ragwort_alloc::Arena;
use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_vm_core::objects::Module;

// The front crate's forms and module system, under the names the passes use.
pub(crate) use ragwort_front::{CompileError, Prim, SlotOp, Var, hash, module};
use ragwort_front::{Backend, Compiled, Core, Lowered, Made};

/// The compiler: a [`Backend`] that compiles `L0` to bytecode through the passes above.
pub struct Compiler;

impl Backend for Compiler {
    fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        module: Option<Gc<'gc, Module>>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        let arena = Arena::new();
        let (mut l5, mut snapshots) = to_l5(mc, &arena, form, names, unit)?;
        // Neither pass changes the jumps of a function, so they share its flow.
        for function in &mut l5.functions {
            if let Some(flow) = l5::Flow::of(function) {
                merge::merge(mc, function, &flow);
                licm::hoist(function, &flow);
            }
        }
        #[cfg(debug_assertions)]
        l5::check(&l5);
        let emitted = emit::emit(mc, module, &l5, names, &mut snapshots)?;
        #[cfg(any(test, feature = "verify"))]
        verified(mc, &emitted.codes, unit)?;
        let mut templates = Vec::with_capacity(snapshots.len());
        for snapshot in snapshots {
            templates.push(Made { slot: snapshot.slot, inline: snapshot.inline, whole: snapshot.whole });
        }
        Ok(Compiled { thunk: emitted.thunk, stored: emitted.stored, templates })
    }
}

/// Checks the code of every function that a compile made. A problem is a bug of the compiler. See `ragwort_bytecode_verify`.
#[cfg(any(test, feature = "verify"))]
fn verified<'gc>(mc: &Mutation<'gc>, codes: &[Gc<'gc, ragwort_vm_core::objects::Bytecode>], unit: Option<&module::Unit<'_, 'gc>>) -> Result<(), CompileError> {
    let groups = unit.map(module::Unit::groups);
    ragwort_bytecode_verify::verify_all(mc, codes, groups).map_err(|rejected| CompileError::Unverified {
        pc: u32::try_from(rejected.pc).unwrap_or(u32::MAX),
        problem: rejected.problem.message(),
        operand: rejected.problem.operand(),
    })
}

/// Compiles AST expression `core` in the context of `module` through the micropass pipeline into a
/// zero-argument [`Closure`](ragwort_vm_core::objects::Closure) ready for execution by `ragwort_vm::Machine::new`.
pub fn compile<'gc>(mc: &Mutation<'gc>, module: Option<Gc<'gc, Module>>, core: &Core<'gc>) -> Result<Value<'gc>, CompileError> {
    ragwort_front::compile(mc, module, core, &Compiler)
}

/// Lowers `core` with the front crate and runs the passes up to `L5`, for the tests of the passes.
#[cfg(test)]
fn core_to_l5<'a, 'gc>(mc: &Mutation<'gc>, arena: &'a Arena, core: &Core<'gc>, names: &mut ir::Origins<'gc>) -> Result<l5::Program<'a, 'gc>, CompileError> {
    ragwort_front::ir::l0::scope(|mut tree| {
        let (root, supply, imports) = ragwort_front::lower_form(mc, &mut tree, core, names, None, None)?;
        to_l5(mc, arena, Lowered { tree, root, supply, imports }, names, None).map(|(program, _)| program)
    })
}

/// Transforms the lowered form `form` through the copying, fixing, optimization, assignment conversion, and closure conversion
/// passes to produce an L5 SSA program. Also returns the templates of the procedures that the form stores in the variables of
/// [`Unit::templates`](module::Unit::templates), made from their finished `L2` code.
fn to_l5<'a, 'gc>(
    mc: &Mutation<'gc>,
    arena: &'a Arena,
    form: Lowered<'_, 'gc>,
    names: &mut ir::Origins<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
) -> Result<(l5::Program<'a, 'gc>, Vec<template::Snapshot<'gc>>), CompileError> {
    let Lowered { tree, root, supply, mut imports } = form;
    // Each intermediate IR table is deallocated as soon as the subsequent pass completes.
    ir::l1::scope_sized(tree.sizes(), |mut l1| {
        let root = ir::l1::copy(&tree, root, &mut l1)?;
        drop(tree);
        ir::l2::scope_sized(l1.sizes(), move |mut src| {
            let (root, mut supply) = letrec::fix_letrec(mc, &l1, root, &mut src, supply);
            split::split(&mut src, root, &mut supply, names);
            drop(l1);
            #[cfg(debug_assertions)]
            src.check(root);
            ir::l2::scope_sized(src.sizes(), move |mut l2| {
                let (root, mut supply) = cp0::optimize(mc, &mut src, root, &mut l2, supply, names, unit, &mut imports);
                drop(src);
                escapes::run(&mut l2, root, &mut supply);
                locals::replace(mc, &mut l2, root, &mut supply);
                letrec::prune(mc, &mut l2, root);
                types::refine(&mut l2, root);
                #[cfg(debug_assertions)]
                l2.check(root);
                let mut snapshots = Vec::new();
                if let Some(unit) = unit {
                    for &slot in unit.templates() {
                        if let Some(fun) = template::stored(&l2, root, slot)
                            && let Some(snapshot) = template::snapshot(mc, &l2, fun, slot, names, unit)
                        {
                            snapshots.push(snapshot);
                        }
                    }
                }
                ir::l3::scope_sized(l2.sizes(), move |mut l3| {
                    let (root, assigned) = assign::lower(&mut l3, &l2, root);
                    drop(l2);
                    #[cfg(debug_assertions)]
                    l3.check(root);
                    contify::contify(&mut l3, root);
                    #[cfg(debug_assertions)]
                    l3.check(root);
                    assign::convert(&mut l3, root, &assigned, &mut supply);
                    #[cfg(debug_assertions)]
                    l3.check(root);
                    ir::l4::scope_sized(l3.sizes(), move |mut l4| {
                        let root = closure::closure_convert(&mut l4, &l3, root);
                        drop(l3);
                        cases::find(mc, &mut l4, root);
                        #[cfg(debug_assertions)]
                        l4.check(root);
                        Ok((l5::lower(arena, mc, &l4, root)?, snapshots))
                    })
                })
            })
        })
    })
}
