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
//! Optional optimizations run between these passes without changing the representation (see [`Passes`]), in this order:
//! - on `L2`, before `cp0`: `split` splits local `case-lambda` procedures into one procedure per clause.
//! - on `L2`, after `cp0`: `escapes` turns escape-only continuations into local jumps, `locals` replaces local structs
//!   and boxes with their fields, `letrec::prune` removes the bindings left unused, and `types` removes the tests that the kinds of
//!   values decide. `template` then makes the templates of the procedures a module stores.
//! - on `L4`: `cases` turns a chain of tests of one variable into one jump.
//! - on `L5`, before `select`: `merge` replaces redundant reads and calls with earlier values, and `licm` then moves code
//!   that gives the same value in every round of a loop to before the loop.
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
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Compiler {
    pub options: CompilerOptions,
}

impl Compiler {
    /// The compiler with the default options.
    pub const DEFAULT: Compiler = Compiler { options: CompilerOptions::DEFAULT };
}

/// The settings of a [`Compiler`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompilerOptions {
    /// The optional passes that run.
    pub passes: Passes,
    /// The optional parts of cp0 that run. With none, cp0 still copies the code and drops what is plainly dead.
    pub cp0: Cp0Passes,
    /// Aborts every inlining trial and turns off [`Cp0Passes::WRAPPERS`]. The code must be the same as without `INLINE` and
    /// `WRAPPERS`; a difference means that an abort left a change behind.
    pub abort_trials: bool,
}

impl CompilerOptions {
    pub const DEFAULT: CompilerOptions = CompilerOptions { passes: Passes::all(), cp0: Cp0Passes::all(), abort_trials: false };
}

impl Default for CompilerOptions {
    fn default() -> Self {
        CompilerOptions::DEFAULT
    }
}

bitflags::bitflags! {
    /// A set of the optional passes. A pass that is not in the set is not run. Every set gives code that runs the same.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct Passes: u16 {
        /// `cp0`, the optimizer that runs first. Without it, [`Cp0Passes`] does nothing.
        const CP0 = 1;
        /// `escapes`: turns escape-only continuations into local jumps.
        const ESCAPES = 1 << 1;
        /// `locals`: replaces local structs and boxes with their fields.
        const LOCALS = 1 << 2;
        /// `prune`: removes bindings that nothing uses.
        const PRUNE = 1 << 3;
        /// `types`: recovers the kinds of values and removes the tests they decide.
        const TYPES = 1 << 4;
        /// `contify`: turns local procedures whose calls all return to one place into jumps.
        const CONTIFY = 1 << 5;
        /// `cases`: turns a chain of tests of one variable into one jump.
        const CASES = 1 << 6;
        /// `merge`: reuses earlier reads and calls.
        const MERGE = 1 << 7;
        /// `licm`: moves code that gives the same value in every round of a loop to before the loop.
        const LICM = 1 << 8;
        /// `split`: splits a local `case-lambda` procedure into one procedure per clause when every call picks a clause. It runs
        /// before cp0.
        const SPLIT = 1 << 9;
    }
}

bitflags::bitflags! {
    /// A set of the parts of cp0, the optimizer that runs first. Every set gives code that runs the same.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct Cp0Passes: u8 {
        /// Inlines calls of known procedures, imported, own or local, by trials.
        const INLINE = 1;
        /// Turns a call of a procedure that only wraps one operation, such as `car`, into that operation, without a trial.
        const WRAPPERS = 1 << 1;
        /// Runs an intrinsic call whose arguments are all constants at compile time, and joins the constant parts of an
        /// interpolated string.
        const FOLD = 1 << 2;
        /// Picks the branch of an `if` or a `switch` whose test is known, and learns facts from tests.
        const BRANCHES = 1 << 3;
        /// Replaces a variable bound to a constant or to another variable with that value.
        const PROPAGATE = 1 << 4;
        /// Inlines a `lambda` in call position, and a procedure that is called once and used nowhere else. Neither needs a trial.
        /// It costs no compile time: without it, the later passes compile more closures.
        const BETA = 1 << 5;
        /// Rewrites an intrinsic call by the shapes of its arguments, such as `(car (cons a b))` to `a` and `(pair? (cons a b))`
        /// to `#t`, by the rules of the intrinsics.
        const REWRITE = 1 << 6;
        /// Learns what variables hold, such as the parts of a pair or struct built in place, and uses it and the facts of tests
        /// in intrinsic calls, such as a field read of a known struct.
        const FACTS = 1 << 7;
    }
}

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
        let (mut l5, mut snapshots) = self.lower_to_l5(mc, &arena, form, names, unit)?;
        Self::admit_bytes(mc, arena.used(), arena.used())?;
        // Neither pass changes the jumps of a function, so they share its flow.
        let passes = self.options.passes;
        if passes.intersects(Passes::MERGE | Passes::LICM) {
            for function in &mut l5.functions {
                if let Some(flow) = l5::Flow::of(function) {
                    if passes.contains(Passes::MERGE) {
                        function.merge(mc, &flow);
                    }
                    if passes.contains(Passes::LICM) {
                        function.hoist(&flow);
                    }
                }
            }
        }
        #[cfg(debug_assertions)]
        l5.check();
        let emitted = l5.emit(mc, module, names, &mut snapshots)?;
        #[cfg(any(test, feature = "verify"))]
        Self::verified(mc, &emitted.codes, unit)?;
        let mut templates = Vec::with_capacity(snapshots.len());
        for snapshot in snapshots {
            templates.push(Made { slot: snapshot.slot, inline: snapshot.inline, whole: snapshot.whole });
        }
        Ok(Compiled { thunk: emitted.thunk, stored: emitted.stored, templates })
    }
}

/// The units of work that one entry of a table costs the passes that read it. See [`Mutation::spend_work`].
const ENTRY_WORK: u64 = 2048;
/// The units of work that one byte of the back end's data costs.
const BYTE_WORK: u64 = 16;

impl Compiler {
    /// Applies the limits of a compile to a table of `sizes` that takes `bytes`, before the next passes read it. The passes
    /// themselves cannot fail, so the limits are applied between them.
    ///
    /// The next pass builds a table of about the same size while this one is alive, so twice the bytes must fit in what is
    /// left of the arena's budget.
    fn admit(mc: &Mutation<'_>, bytes: usize, sizes: ragwort_front::ir::Sizes) -> Result<(), CompileError> {
        if !mc.fits(bytes.saturating_mul(2)) {
            return Err(CompileError::TooLarge);
        }
        let entries = sizes.nodes.saturating_add(sizes.functions);
        mc.spend_work((entries as u64).saturating_mul(ENTRY_WORK))?;
        Ok(())
    }

    /// Applies the limits of a compile to the back end's data: `held` bytes in all, of which `new` bytes were not counted as
    /// work before. See [`Compiler::admit`].
    pub(crate) fn admit_bytes(mc: &Mutation<'_>, held: usize, new: usize) -> Result<(), CompileError> {
        if !mc.fits(held) {
            return Err(CompileError::TooLarge);
        }
        mc.spend_work((new as u64).saturating_mul(BYTE_WORK))?;
        Ok(())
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
    pub fn compile_core<'gc>(&self, mc: &Mutation<'gc>, module: Option<Gc<'gc, Module>>, core: &Core<'gc>) -> Result<Value<'gc>, CompileError> {
        ragwort_front::compile(mc, module, core, self)
    }

    /// Lowers `core` with the front crate and runs the passes up to `L5`, for the tests of the passes.
    #[cfg(test)]
    fn core_to_l5<'a, 'gc>(mc: &Mutation<'gc>, arena: &'a Arena, core: &Core<'gc>, names: &mut ir::Origins<'gc>) -> Result<l5::Program<'a, 'gc>, CompileError> {
        ragwort_front::ir::l0::scope(|mut tree| {
            let (root, supply, imports) = ragwort_front::lower_form(mc, &mut tree, core, names, None, None)?;
            Compiler::DEFAULT.lower_to_l5(mc, arena, Lowered { tree, root, supply, imports }, names, None).map(|(program, _)| program)
        })
    }

    /// Transforms the lowered form `form` through the copying, fixing, optimization, assignment conversion, and closure conversion
    /// passes to produce an L5 SSA program. Also returns the templates of the procedures that the form stores in the variables of
    /// [`Unit::templates`](module::Unit::templates), made from their finished `L2` code.
    fn lower_to_l5<'a, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        arena: &'a Arena,
        form: Lowered<'_, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<(l5::Program<'a, 'gc>, Vec<template::Snapshot<'gc>>), CompileError> {
        let Lowered { tree, root, supply, mut imports } = form;
        Self::admit(mc, tree.bytes(), tree.sizes())?;
        // Each intermediate IR table is deallocated as soon as the subsequent pass completes.
        ir::l1::scope_sized(tree.sizes(), |mut l1| {
            let root = l1.copy(&tree, root)?;
            drop(tree);
            ir::l2::scope_sized(l1.sizes(), move |mut src| {
                let (root, mut supply) = src.fix_letrec(mc, &l1, root, supply);
                if self.options.passes.contains(Passes::SPLIT) {
                    src.split(root, &mut supply, names);
                }
                drop(l1);
                #[cfg(debug_assertions)]
                src.check(root);
                Self::admit(mc, src.bytes(), src.sizes())?;
                if !self.options.passes.contains(Passes::CP0) {
                    return self.after_cp0(mc, arena, src, root, supply, names, unit);
                }
                ir::l2::scope_sized(src.sizes(), move |mut l2| {
                    let (root, supply) = cp0::Cp0::optimize(mc, &mut src, root, &mut l2, supply, names, unit, &mut imports, self.options);
                    drop(src);
                    self.after_cp0(mc, arena, l2, root, supply, names, unit)
                })
            })
        })
    }

    /// Runs the passes of [`Compiler::lower_to_l5`] that come after cp0 on `l2`.
    #[allow(clippy::too_many_arguments)]
    fn after_cp0<'a, 'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        arena: &'a Arena,
        mut l2: ir::l2::L2<'id, 'gc>,
        root: ir::l2::Id<'id>,
        mut supply: ir::Supply,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<(l5::Program<'a, 'gc>, Vec<template::Snapshot<'gc>>), CompileError> {
        let passes = self.options.passes;
        Self::admit(mc, l2.bytes(), l2.sizes())?;
        if passes.contains(Passes::ESCAPES) {
            l2.convert_escapes(root, &mut supply);
        }
        if passes.contains(Passes::LOCALS) {
            l2.replace_structs(mc, root, &mut supply);
        }
        if passes.contains(Passes::PRUNE) {
            l2.prune(mc, root);
        }
        if passes.contains(Passes::TYPES) {
            l2.refine_types(root);
        }
        #[cfg(debug_assertions)]
        l2.check(root);
        let mut snapshots = Vec::new();
        if let Some(unit) = unit {
            for &slot in unit.templates() {
                if let Some(fun) = l2.stored(root, slot)
                    && let Some(snapshot) = template::Snapshot::make(mc, &l2, fun, slot, names, unit)
                {
                    snapshots.push(snapshot);
                }
            }
        }
        Self::admit(mc, l2.bytes(), l2.sizes())?;
        ir::l3::scope_sized(l2.sizes(), move |mut l3| {
            let (root, assigned) = l3.lower(&l2, root);
            drop(l2);
            #[cfg(debug_assertions)]
            l3.check(root);
            Self::admit(mc, l3.bytes(), l3.sizes())?;
            if passes.contains(Passes::CONTIFY) {
                l3.contify(root);
                #[cfg(debug_assertions)]
                l3.check(root);
            }
            l3.box_assigned(root, &assigned, &mut supply);
            #[cfg(debug_assertions)]
            l3.check(root);
            Self::admit(mc, l3.bytes(), l3.sizes())?;
            ir::l4::scope_sized(l3.sizes(), move |mut l4| {
                let root = l4.closure_convert(&l3, root);
                drop(l3);
                Self::admit(mc, l4.bytes(), l4.sizes())?;
                if passes.contains(Passes::CASES) {
                    l4.find_cases(mc, root);
                }
                #[cfg(debug_assertions)]
                l4.check(root);
                Ok((l5::Program::lower(arena, mc, &l4, root)?, snapshots))
            })
        })
    }
}
