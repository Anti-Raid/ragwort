# Project Guidelines

## Comments & Documentation
- Write concise, direct Rust comments and doc comments in plain technical English.
- Explain **why** and non-obvious invariants—never restate what the code already says.
- Avoid verbose, circular, or stilted phrasing (e.g., *"the X that Y has, as Z does"*, *"what the operation names"*).
- Prefer one short sentence over a multi-sentence paragraph whenever possible.

## Codebase Invariants
- `unsafe` is allowed in code that only runs inside the wasm runtime asset: `runtime/wasm/gc`, and `#[cfg(target_arch = "wasm32")]` code in the crates compiled into it. The wasm sandbox contains its bugs; still use it deliberately, with a `// SAFETY:` comment.
- Keep `unsafe_code = "forbid"` everywhere else (host-side code runs natively, with no sandbox), except `runtime/common/gc-region` (`src/wasm.rs` and the cast in `src/boxed.rs`), and `load_precompiled_runtime` and `load_precompiled_code` (`host/rust/engine`, `host/rust/wasmtime`; only with the `precompile` feature), and the one call of `load_precompiled_runtime` in `plugins/typed-ragwort/optimizer/src/cache.rs`.
- Avoid `unwrap()` (forbidden by workspace clippy lints).

## Reader & Sandboxing
- Keep the reader strictly LL(1) and context-free. That is, features like add datum labels (`#n=` / `#n#`) or any cyclic/DAG syntax that can cause exponential blowups on untrusted input should not be added.
- Treat all script source and runtime data as untrusted:
  - Charge arena memory budgets and fuel for any potentially large allocation, loop, or O(n) intrinsic/operation (strings, tables, equality, syntax-case, etc.). Cleanup fuels (`Machine::unwind`) is allowed. Cleanups should skip old guards.
  - Never allow untrusted scripts to panic the host process.
