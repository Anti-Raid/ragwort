//! What a host gives an instance of the runtime: the functions that the runtime and its compiled code import.

use crate::engine::Engine;

/// The import module of the typed host-call imports. Each one's name is its host call's.
pub const HOST_MODULE: &str = "ragwort.host";

/// The most arguments of a host call that has a typed import. One with more, or whose arity is not exact, goes through
/// `ragwort.host_call` only.
pub const MAX_FLAT_HOST: u32 = 8;

/// The functions that every instance of the runtime on the engine `E` imports. An engine defines them when it instantiates the runtime
/// ([`Engine::instantiate`]). The host defines the imports of its host calls itself, with [`Engine::define`].
///
/// The methods take `&self`, since the code that they run can call the host again.
///
/// A host function that panics leaves the runtime inside a run. So an engine passes the panic on to the host's outermost call, and
/// afterwards refuses every call into the runtime, as after a trap ([`Access::trapped`](crate::Access::trapped)).
///
/// A function here can also call into the runtime and get a trap from that. The engine then ends the host's outermost call with a trap,
/// whatever the function returns, so no code goes on in a runtime that stopped part way.
pub trait HostCallbacks<E: Engine> {
    /// Runs the import that [`Engine::define`] defined with `number` on its arguments, and returns the status and the word that compiled code
    /// gets. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    fn host_import(&self, runtime: &mut E::Cx<'_>, number: u32, args: &[u64]) -> (i32, i64);

    /// Runs `ragwort.host_call(index, base, count) -> status`. See the same section.
    fn host_call(&self, runtime: &mut E::Cx<'_>, index: i32, base: i32, count: i32) -> i32;

    /// Runs `ragwort.host_link(program, module) -> slot`. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
    fn host_link(&self, runtime: &mut E::Cx<'_>, program: u64, module: u64) -> i32;
}
