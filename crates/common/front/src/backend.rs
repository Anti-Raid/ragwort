//! The trait that a back end implements: [`BackendCompile`] is what shared code calls while it compiles.

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::{Common, Module};
use ragwort_common_core::Runner;

use crate::{CompileError, Compiled, Lowered, ir, module};

/// What shared code calls in a back end while it compiles. Front ends, the expander and library builds hold it as `dyn`.
pub trait BackendCompile {
    /// Compiles `form` with lowering metadata `names`, owning `module`, and optional module context `unit`.
    fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        module: Option<Gc<'gc, Module>>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError>;

    /// Makes a runner for code that runs at compile time: macro transformers and the thunks of library builds. Its machines have
    /// stack segments of at least `segment` slots and start with `fuel` units of fuel.
    fn runner(&self, segment: usize, fuel: u64) -> Box<dyn Runner>;

    /// Returns whether `value`, which code compiled by this back end made at compile time, is a procedure that the expander may
    /// call as a macro transformer.
    fn is_transformer<'gc>(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> bool;

    /// Returns the constant pool of `procedure`, a procedure that code compiled by this back end stored in a module variable.
    /// The [`Constant::Pooled`](crate::template::Constant::Pooled) entries of its template index it. Returns `None` if it has
    /// none.
    fn template_pool<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>>;


    /// Returns the kinds of the back end's object types from [`Common::BASE`] up, which the compiler gives the constants of
    /// code. See [`Kind::of_in`]. The default knows only the [`Common`] types.
    fn object_kinds(&self) -> &'static [Kind] {
        &COMMON_KINDS
    }

    /// Returns whether modules compiled by this back end run outside the compiling arena, so importing their variables
    /// reads them dynamically via `module-ref` rather than quoting live values from the compiling arena.
    fn imports_by_slot(&self) -> bool {
        false
    }
}

/// The kinds of the [`Common`] object types, from [`Common::BASE`] up.
static COMMON_KINDS: [Kind; (Common::END - Common::BASE) as usize] = Kind::object_table();
