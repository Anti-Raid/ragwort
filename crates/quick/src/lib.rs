//! The quick compiler: a [`Backend`] that writes bytecode straight from `L0`, in one walk of each form.
//!
//! It is a second back end beside `ragwort-compiler`, with nothing in common but the front crate and the VM. It does not optimize,
//! so it compiles fast and stays small enough to check by reading. It serves the REPL, and it gives a second answer for any program
//! whose result looks wrong.
//!
//! - `analyze` finds the boxed variables, the joins and the captures of each closure.
//! - `emit` writes the bytecode.
//!
//! What it does differently from the full compiler:
//!
//! - Every variable that `set!` assigns lives in a box.
//! - A lambda is code of the function around it only when all its calls go where its binding form goes. Every other lambda is a
//!   closure.
//! - Branches test a value with `jump-if-false`. No test is fused into a branch, and no table read has a hint.

mod analyze;
mod emit;

#[cfg(test)]
#[path = "tests/quick.rs"]
mod tests;

use ragwort_front::auxopts::AuxOpts;
use ragwort_front::ir::Origins;
use ragwort_front::module::Unit;
use ragwort_front::{Backend, CompileError, Compiled, Core, Lowered};
use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_vm_core::objects::Module;

/// The quick compiler.
pub struct Quick;

impl Backend for Quick {
    /// Only the wrappers of imports are expanded, so that a call of `car` is one instruction.
    fn auxopts(&self) -> AuxOpts {
        AuxOpts { wrappers: true, ..AuxOpts::NONE }
    }

    fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        module: Option<Gc<'gc, Module>>,
        form: Lowered<'id, 'gc>,
        names: &mut Origins<'gc>,
        unit: Option<&Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        let analysis = analyze::analyze(&form.tree, form.root)?;
        let emitted = emit::emit(mc, module, &form.tree, form.root, &analysis, names)?;
        #[cfg(any(test, feature = "verify"))]
        verified(mc, &emitted.codes, unit)?;
        #[cfg(not(any(test, feature = "verify")))]
        let _ = unit;
        Ok(Compiled { thunk: emitted.thunk, stored: emitted.stored })
    }
}

/// Checks the code of every function that a compile made. A problem is a bug of the compiler. See `ragwort_bytecode_verify`.
#[cfg(any(test, feature = "verify"))]
fn verified<'gc>(mc: &Mutation<'gc>, codes: &[Gc<'gc, ragwort_vm_core::objects::Bytecode>], unit: Option<&Unit<'_, 'gc>>) -> Result<(), CompileError> {
    let groups = unit.map(Unit::groups);
    ragwort_bytecode_verify::verify_all(mc, codes, groups).map_err(|rejected| CompileError::Unverified {
        pc: u32::try_from(rejected.pc).unwrap_or(u32::MAX),
        problem: rejected.problem.message(),
        operand: rejected.problem.operand(),
    })
}

/// Compiles `core` in the context of `module` into a procedure of no parameters.
pub fn compile<'gc>(mc: &Mutation<'gc>, module: Option<Gc<'gc, Module>>, core: &Core<'gc>) -> Result<Value<'gc>, CompileError> {
    ragwort_front::compile(mc, module, core, &Quick)
}
