//! The passes of the micropass compiler: from the `L0` form of a top-level form to the `L5`
//! control flow graphs of its functions. See [`Pipeline`]. The code generator then
//! emits wasm from `L5`.

mod assign;
mod cases;
mod closure;
mod contify;
mod cp0;
mod escapes;
pub(crate) mod fields;
pub mod ir;
pub mod l5;
mod letrec;
mod licm;
mod locals;
mod merge;
mod split;
pub mod template;
mod types;

#[cfg(test)]
#[path = "tests/sizes.rs"]
mod tests;

use ragwort_common_alloc::Arena;
use ragwort_common_types::gc::Mutation;

// The forms and the module system of `front`, under the names the passes use.
pub(crate) use crate::front::{CompileError, Prim, SlotOp, Var, hash, module};
use crate::RuntimeAccess;
#[cfg(test)]
use crate::front::Core;
use crate::front::Lowered;
use ragwort_wasm_layout::KINDS;

/// The settings of a compiler.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompilerOptions {
    /// The optional passes that run.
    pub passes: Passes,
    /// The optional parts of cp0 that run. With none, cp0 still copies the code and drops what is plainly dead.
    pub cp0: Cp0Passes,
    /// Aborts every inlining trial and turns off [`Cp0Passes::WRAPPERS`]. The code must be the same as without `INLINE` and
    /// `WRAPPERS`; a difference means that an abort left a change behind.
    pub abort_trials: bool,
    /// The most template nodes that cp0 may expand in one module for calls of the module's own procedures. Every try counts,
    /// also one that aborts, since those cost compile time too. A call whose template no longer fits compiles as a plain call.
    /// The calls are counted in compile order, which is the same for the same source. `None` sets no limit, and `Some(0)` turns
    /// such inlining off, as clearing [`Cp0Passes::OWN`] does.
    pub own_inline_limit: Option<u32>,
    /// Keeps the calls of procedures with loops in code that runs only once. On a tier that compiles hot procedures later, a loop inlined there would never
    /// run as compiled code, since nothing enters that code again.
    pub call_loops: bool,
}

impl CompilerOptions {
    pub const DEFAULT: CompilerOptions = CompilerOptions { passes: Passes::all(), cp0: Cp0Passes::all(), abort_trials: false, own_inline_limit: None, call_loops: false };

    /// Returns whether calls of a module's own procedures may be inlined. If not, a loader need not wait for a form's callees.
    pub fn inlines_own(&self) -> bool {
        self.passes.contains(Passes::CP0) && self.cp0.contains(Cp0Passes::INLINE | Cp0Passes::OWN) && self.own_inline_limit != Some(0)
    }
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
        /// `locals`: replaces local boxes and tables with their fields.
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
    pub struct Cp0Passes: u16 {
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
        /// Learns what variables hold, such as the parts of a pair or table built in place, and uses it and the facts of tests
        /// in intrinsic calls, such as a read of a known table.
        const FACTS = 1 << 7;
        /// Lets [`Cp0Passes::INLINE`] inline calls of the module's own procedures. Without it, a loader need not wait for a
        /// form's callees before compiling it, which saves compile time on large modules.
        const OWN = 1 << 8;
        /// Keeps the templates of the exported procedures, so that modules that import them can inline their calls. A template takes
        /// memory for as long as its module lives. Without it, calls inside the module and the procedures of table types are still inlined.
        const EXPORT = 1 << 9;
    }
}

/// The units of work that one entry of a table costs the passes that read it. See [`Mutation::spend_work`].
const ENTRY_WORK: u64 = 2048;
/// The units of work that one byte of the back end's data costs.
const BYTE_WORK: u64 = 16;

/// The passes with their options.
#[derive(Clone, Copy)]
pub struct Pipeline<'b> {
    /// The runtime, which cp0 asks for the constants of the procedures it inlines.
    pub runtime: &'b dyn RuntimeAccess,
    pub options: CompilerOptions,
}

/// What a back end makes of the closure-converted code of a form, where the passes that all back ends share end.
pub trait FromL4<'gc> {
    type Output;

    fn lower<'id>(self, mc: &Mutation<'gc>, l4: &ir::l4::L4<'id, 'gc>, root: ir::l4::Id<'id>) -> Result<Self::Output, CompileError>;
}

/// Makes the SSA program of the wasm code generator, in `arena`.
struct ToL5<'a> {
    arena: &'a Arena,
}

impl<'a, 'gc: 'a> FromL4<'gc> for ToL5<'a> {
    type Output = l5::Program<'a, 'gc>;

    fn lower<'id>(self, mc: &Mutation<'gc>, l4: &ir::l4::L4<'id, 'gc>, root: ir::l4::Id<'id>) -> Result<Self::Output, CompileError> {
        l5::Program::lower(self.arena, mc, l4, root)
    }
}

impl Pipeline<'_> {
    /// Applies the limits of a compile to a table of `sizes` that takes `bytes`, before the next passes read it. The passes
    /// themselves cannot fail, so the limits are applied between them.
    ///
    /// The next pass builds a table of about the same size while this one is alive, so twice the bytes must fit in what is
    /// left of the arena's budget.
    pub fn admit(mc: &Mutation<'_>, bytes: usize, sizes: crate::front::ir::Sizes) -> Result<(), CompileError> {
        if !mc.fits(bytes.saturating_mul(2)) {
            return Err(CompileError::TooLarge);
        }
        let entries = sizes.nodes.saturating_add(sizes.functions);
        mc.spend_work((entries as u64).saturating_mul(ENTRY_WORK))?;
        Ok(())
    }

    /// Applies the limits of a compile to the back end's data: `held` bytes in all, of which `new` bytes were not counted as
    /// work before. See [`Pipeline::admit`].
    pub fn admit_bytes(mc: &Mutation<'_>, held: usize, new: usize) -> Result<(), CompileError> {
        if !mc.fits(held) {
            return Err(CompileError::TooLarge);
        }
        mc.spend_work((new as u64).saturating_mul(BYTE_WORK))?;
        Ok(())
    }

    /// Lowers `core` and runs the passes up to `L5`, for the tests of the passes and of the code generator.
    #[cfg(test)]
    pub fn core_to_l5<'a, 'gc>(&self, mc: &Mutation<'gc>, arena: &'a Arena, core: &Core<'gc>, names: &mut ir::Origins<'gc>) -> Result<l5::Program<'a, 'gc>, CompileError> {
        crate::front::ir::l0::scope(|mut tree| {
            let (root, supply, imports) = crate::front::lower_form(mc, &mut tree, core, names, None, None)?;
            self.lower_to_l5(mc, arena, Lowered { tree, root, supply, imports }, names, None).map(|(program, _)| program)
        })
    }

    /// Transforms the lowered form `form` through the copying, fixing, optimization, assignment conversion, and closure conversion
    /// passes to produce an L5 SSA program. Also returns the templates of the procedures that the form stores in the variables of
    /// [`Unit::templates`](module::Unit::templates), made from their finished `L2` code.
    pub fn lower_to_l5<'a, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        arena: &'a Arena,
        form: Lowered<'_, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<(l5::Program<'a, 'gc>, Vec<template::Snapshot<'gc>>), CompileError> {
        self.lower(mc, ToL5 { arena }, form, names, unit)
    }

    /// Runs the passes up to `L4` on `form` and gives the result to `back`. Also returns the templates, as [`Pipeline::lower_to_l5`] does.
    pub fn lower<'gc, B: FromL4<'gc>>(
        &self,
        mc: &Mutation<'gc>,
        back: B,
        form: Lowered<'_, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<(B::Output, Vec<template::Snapshot<'gc>>), CompileError> {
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
                    return self.after_cp0(mc, back, src, root, supply, names, unit);
                }
                ir::l2::scope_sized(src.sizes(), move |mut l2| {
                    let (root, supply) = cp0::Cp0::optimize(mc, self.runtime, &mut src, root, &mut l2, supply, names, unit, &mut imports, self.options);
                    drop(src);
                    self.after_cp0(mc, back, l2, root, supply, names, unit)
                })
            })
        })
    }

    /// Runs the passes of [`Pipeline::lower`] that come after cp0 on `l2`.
    #[allow(clippy::too_many_arguments)]
    fn after_cp0<'id, 'gc, B: FromL4<'gc>>(
        &self,
        mc: &Mutation<'gc>,
        back: B,
        mut l2: ir::l2::L2<'id, 'gc>,
        root: ir::l2::Id<'id>,
        mut supply: ir::Supply,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<(B::Output, Vec<template::Snapshot<'gc>>), CompileError> {
        let passes = self.options.passes;
        Self::admit(mc, l2.bytes(), l2.sizes())?;
        if passes.contains(Passes::ESCAPES) {
            l2.convert_escapes(root, &mut supply);
        }
        if passes.contains(Passes::LOCALS) {
            l2.replace_locals(mc, root, &mut supply);
        }
        if passes.contains(Passes::PRUNE) {
            l2.prune(mc, root);
        }
        if passes.contains(Passes::TYPES) {
            l2.refine_types(root, &KINDS);
        }
        #[cfg(debug_assertions)]
        l2.check(root);
        let mut snapshots = Vec::new();
        if let Some(unit) = unit
            && let Some(slot) = unit.template()
            && let Some(fun) = l2.stored(root, slot)
            && let Some(snapshot) = template::Snapshot::make(mc, &l2, fun, slot, names, unit)
        {
            snapshots.push(snapshot);
        }
        Self::admit(mc, l2.bytes(), l2.sizes())?;
        ir::l3::scope_sized(l2.sizes(), move |mut l3| {
            let (root, assigned) = l3.lower(mc, &l2, root);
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
                Ok((back.lower(mc, &l4, root)?, snapshots))
            })
        })
    }

    /// Runs the optional passes on `L5`, `merge` and then `licm`, on every function of `l5`.
    pub fn optimize_l5(&self, l5: &mut l5::Program<'_, '_>) {
        // Neither pass changes the jumps of a function, so they share its flow.
        let passes = self.options.passes;
        if passes.intersects(Passes::MERGE | Passes::LICM) {
            for function in &mut l5.functions {
                if let Some(flow) = l5::Flow::of(function) {
                    if passes.contains(Passes::MERGE) {
                        function.merge(&flow);
                        function.reuse_fields(&flow);
                    }
                    if passes.contains(Passes::LICM) {
                        function.hoist(&flow);
                    }
                }
            }
        }
        #[cfg(debug_assertions)]
        l5.check();
    }
}
