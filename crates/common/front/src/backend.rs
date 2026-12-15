//! The traits that a back end implements. [`BackendCompile`] is what shared code calls while it compiles, and [`Backend`] adds
//! what hosts use: the back end's values and the control of its coroutines.

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::{Common, Module};
use ragwort_common_core::host::HostCx;
use ragwort_common_core::{Fault, Runner};

use crate::{CompileError, Compiled, Lowered, image, ir, module};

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

    /// Returns the back end's own object types, which its images hold. See [`image::Types`].
    fn image_types(&self) -> image::Types;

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

/// What hosts use of a back end besides compiling: its values, and the control of the coroutines that they run.
///
/// A trait with generic associated types cannot be `dyn`, so the part that shared code calls is the supertrait
/// [`BackendCompile`].
pub trait Backend: BackendCompile + Sized + 'static {
    /// A value. It stays valid until the step that it was read in ends, because nothing moves inside a step.
    type Value<'gc>: Copy;
    /// A value kept across steps and collections.
    type Handle: 'static;
    /// What the host holds while it drives the back end inside a step.
    type Session<'s, 'gc>
    where
        'gc: 's;
    /// What a host call runs with. Its values and handles are the back end's, so a host that drives coroutines can keep what
    /// a host call returned or kept, and resume with it.
    type Cx<'s, 'gc>: HostCx<'gc, Value = Self::Value<'gc>, Handle = Self::Handle>
    where
        'gc: 's;

    /// Returns a handle that keeps `value` across steps.
    fn handle<'gc>(session: &mut Self::Session<'_, 'gc>, value: Self::Value<'gc>) -> Result<Self::Handle, Fault>;

    /// Returns the value that `handle` keeps.
    fn value<'gc>(session: &mut Self::Session<'_, 'gc>, handle: &Self::Handle) -> Result<Self::Value<'gc>, Fault>;

    /// Makes a coroutine that calls `body` when it is first resumed.
    fn make_coroutine<'gc>(session: &mut Self::Session<'_, 'gc>, body: Self::Value<'gc>) -> Result<Self::Value<'gc>, Fault>;

    /// Resumes `coroutine` with `values`: the values of its yield, or of the host call that it waits in.
    fn resume<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>, values: &[Self::Value<'gc>]) -> Result<Ran<'gc, Self>, Fault>;

    /// Raises `raised` in `coroutine`, at its yield or at the host call that it waits in.
    fn raise_in<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>, raised: Self::Value<'gc>) -> Result<Ran<'gc, Self>, Fault>;

    /// Goes on with a run that paused.
    fn run<'gc>(session: &mut Self::Session<'_, 'gc>) -> Result<Ran<'gc, Self>, Fault>;

    /// Closes `coroutine`: runs the `after` thunks of its `dynamic-wind`s and ends it.
    fn close<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>) -> Result<Ran<'gc, Self>, Fault>;

    /// Ends `coroutine` at once. Its `after` thunks run on `fuel` and cannot wait.
    fn kill<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>, fuel: u64) -> Result<Ran<'gc, Self>, Fault>;

    /// Returns the fuel left for runs.
    fn fuel(session: &Self::Session<'_, '_>) -> u64;

    /// Sets the fuel left for runs.
    fn set_fuel(session: &mut Self::Session<'_, '_>, fuel: u64);
}

/// How a run that the host started or went on with ended.
pub enum Ran<'gc, B: Backend> {
    /// The coroutine returned this value. If it returned several values, this is the first. If it returned none, this is void.
    Done(B::Value<'gc>),
    /// The coroutine raised this value, and no guard caught it.
    Raised(B::Value<'gc>),
    /// The coroutine yielded the values in this list. `host` is `true` if a host call yielded and waits for the host, and `false`
    /// if the coroutine yielded with `co/yield`.
    Yielded { values: B::Value<'gc>, host: bool },
    /// A collection step is due. [`Backend::run`] goes on.
    Paused,
}
