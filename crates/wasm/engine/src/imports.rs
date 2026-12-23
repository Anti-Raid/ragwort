//! What a host gives an instance of the runtime: the functions that the runtime and its compiled code import.

use crate::engine::Engine;

/// The import module of the typed host-call imports. Each one's name is its host call's.
pub const HOST_MODULE: &str = "ragwort.host";

/// The most arguments of a host call that has a typed import. One with more, or whose arity is not exact, goes through
/// `ragwort.host_call` only.
pub const MAX_FLAT_HOST: u32 = 8;

/// A host call that compiled code imports by name, as `ragwort.host` / `<name>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedImport {
    pub name: String,
    /// The number of its `i64` parameters, [`MAX_FLAT_HOST`] or fewer.
    pub arity: u32,
}

/// The imports of an instance of the runtime on the engine `E`. An engine defines them when it instantiates the runtime
/// ([`Engine::instantiate`]) and knows nothing else of the host.
///
/// The methods take `&self`, since the code that they run can call the host again.
///
/// A host function that panics leaves the runtime inside a run. So an engine passes the panic on to the host's outermost call, and
/// afterwards refuses every call into the runtime, as after a trap ([`Access::trapped`](crate::Access::trapped)).
pub trait Imports<E: Engine> {
    /// Returns the host calls that have a typed import. The list is the same for as long as the instance lives.
    fn typed(&self) -> &[TypedImport];

    /// Runs `ragwort.host` / `<name>` for the import at `position` of [`Imports::typed`], and returns its results: the status
    /// and a word. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    fn typed_call(&self, runtime: &mut E::Cx<'_>, position: usize, args: &[u64]) -> (i32, i64);

    /// Runs `ragwort.host_call(index, base, count) -> status`. See the same section.
    fn host_call(&self, runtime: &mut E::Cx<'_>, index: i32, base: i32, count: i32) -> i32;

    /// Runs `ragwort.host_object(op, handle, exchange) -> answer` on the runtime's `memory`. See
    /// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
    fn host_object(&self, memory: &mut [u8], op: i32, handle: i64, exchange: i32) -> i64;

    /// Runs `ragwort.host_code(op, a, b, exchange) -> status`. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
    fn host_code(&self, runtime: &mut E::Cx<'_>, op: u32, a: u64, b: u64, exchange: u32) -> i32;
}
