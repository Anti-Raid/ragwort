//! A Chez-style micropass compiler: the [`Compiler`] back end, which compiles the `L0` form of each top-level form into
//! `ragwort_bytecode_vm` [`Bytecode`](ragwort_bytecode_core::objects::Bytecode). The front crate, `ragwort-common-front`, makes `L0` from the [`Core`]
//! forms of a front end. The passes up to `L5` are in `ragwort-common-compiler`, which other back ends share.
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
mod backend;
mod emit;
mod l6;
mod pool;
mod select;

#[cfg(test)]
#[path = "tests/compile.rs"]
mod tests;

use ragwort_common_alloc::Arena;
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_core::Runner;
use ragwort_common_core::objects::Module;
use ragwort_bytecode_core::objects::{BytecodeFields, Closure, ClosureFields, Vm};
use ragwort_common_core::kind::Kind;

// The shared passes and the front crate's forms, under the paths the passes of this crate use.
use ragwort_common_compiler::{CompileError, Pipeline, Prim, SlotOp, hash, ir, l5, module, template};
pub use ragwort_common_compiler::{CompilerOptions, Cp0Passes, Passes};
use ragwort_common_front::{BackendCompile, Compiled, Core, Lowered, Made};

use emit::Emit;

/// The compiler: a [`Backend`](ragwort_common_front::Backend) that compiles `L0` to bytecode through the passes above.
#[derive(Clone, Copy, Debug)]
pub struct Compiler {
    pub options: CompilerOptions,
    /// The host libraries of the machines that run code while it compiles, such as the bodies of modules in a bundle.
    hosts: &'static [ragwort_bytecode_vm::HostLib],
}

impl Compiler {
    /// The compiler with the default options.
    pub const DEFAULT: Compiler = Compiler { options: CompilerOptions::DEFAULT, hosts: &[] };

    /// Returns the compiler whose machines run the host calls of `hosts`. Code that it runs while it compiles can call them.
    pub const fn with_hosts(self, hosts: &'static [ragwort_bytecode_vm::HostLib]) -> Compiler {
        Compiler { hosts, ..self }
    }
}

impl Default for Compiler {
    fn default() -> Self {
        Compiler::DEFAULT
    }
}

impl BackendCompile for Compiler {
    fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        module: Option<Gc<'gc, Module>>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        let arena = Arena::new();
        let pipeline = Pipeline { backend: self, options: self.options };
        let (mut l5, mut snapshots) = pipeline.lower_to_l5(mc, &arena, form, names, unit)?;
        Pipeline::admit_bytes(mc, arena.used(), arena.used())?;
        pipeline.optimize_l5(mc, &mut l5);
        let emitted = l5.emit(mc, module, names, &mut snapshots)?;
        #[cfg(any(test, feature = "verify"))]
        Self::verified(mc, &emitted.codes, unit.map_or(&[], module::Unit::hosts))?;
        let mut templates = Vec::with_capacity(snapshots.len());
        for snapshot in snapshots {
            templates.push(Made { slot: snapshot.slot, inline: snapshot.inline, whole: snapshot.whole });
        }
        Ok(Compiled { thunk: emitted.thunk, stored: emitted.stored, templates })
    }

    fn runner(&self, segment: usize, fuel: u64) -> Box<dyn Runner> {
        Box::new(ragwort_bytecode_vm::MachineRunner::new(segment, fuel).with_hosts(self.hosts))
    }

    fn is_transformer<'gc>(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        value.downcast::<Closure>(mc).is_some()
    }

    fn template_pool<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>> {
        Some(procedure.downcast::<Closure>(mc)?.code(mc)?.constants(mc))
    }

    fn image_types(&self) -> ragwort_common_front::image::Types {
        Compiler::image_types()
    }

    fn object_kinds(&self) -> &'static [Kind] {
        &ragwort_bytecode_core::kind::BYTECODE_KINDS
    }
}

impl Compiler {
    /// Returns the bytecode back end's own object types, which its images hold.
    pub fn image_types() -> ragwort_common_front::image::Types {
        ragwort_common_front::image::Types { descs: Vm::descs().to_vec(), kinds: Vm::kinds(), shape: ragwort_bytecode_core::image::SHAPE }
    }

    /// Checks the code of every function that a compile made. A problem is a bug of the compiler. See `ragwort_bytecode_verify`.
    #[cfg(any(test, feature = "verify"))]
    fn verified<'gc>(mc: &Mutation<'gc>, codes: &[Gc<'gc, ragwort_bytecode_core::objects::Bytecode>], hosts: &[&[ragwort_common_core::host::HostDef]]) -> Result<(), CompileError> {
        ragwort_bytecode_verify::verify_all(mc, codes, hosts).map_err(|rejected| CompileError::Unverified {
            pc: u32::try_from(rejected.pc).unwrap_or(u32::MAX),
            problem: rejected.problem.message(),
            operand: rejected.problem.operand(),
        })
    }

    /// Compiles AST expression `core` in the context of `module` through the micropass pipeline into a
    /// zero-argument [`Closure`] ready for execution by `ragwort_bytecode_vm::Machine::new`.
    pub fn compile_core<'gc>(&self, mc: &Mutation<'gc>, module: Option<Gc<'gc, Module>>, core: &Core<'gc>) -> Result<Value<'gc>, CompileError> {
        ragwort_common_front::compile(mc, module, core, self)
    }

    /// Lowers `core` with the front crate and runs the passes up to `L5`, for the tests of the passes.
    #[cfg(test)]
    fn core_to_l5<'a, 'gc>(mc: &Mutation<'gc>, arena: &'a Arena, core: &Core<'gc>, names: &mut ir::Origins<'gc>) -> Result<l5::Program<'a, 'gc>, CompileError> {
        Pipeline { backend: &Compiler::DEFAULT, options: CompilerOptions::DEFAULT }.core_to_l5(mc, arena, core, names)
    }
}
