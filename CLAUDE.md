# Project Guidelines

## Comments & Documentation
- Write concise, direct Rust comments and doc comments in plain technical English.
- Explain **why** and non-obvious invariants—never restate what the code already says.
- Avoid verbose, circular, or stilted phrasing (e.g., *"the X that Y has, as Z does"*, *"what the operation names"*).
- Prefer one short sentence over a multi-sentence paragraph whenever possible.

## Codebase Invariants
- Keep `unsafe_code = "forbid"` everywhere outside `crates/gc-region` (`src/mmap.rs`, `src/guarded.rs`, `src/shared.rs`, `src/wasm.rs`, and the cast in `src/boxed.rs`), `crates/wasm/memory` (`src/raw.rs`, the wasmtime `LinearMemory` and host-trampoline bridge), and `crates/wasm/gc` (`src/abi.rs`, edition-2024 `#[unsafe(no_mangle)]` export shims only, no `unsafe` blocks).
- Keep `size_of::<Op>() == 8` in `crates/vm-core/src/op.rs`.
- Avoid `unwrap()` (forbidden by workspace clippy lints).

## Reader & Sandboxing
- Keep the reader strictly LL(1) and context-free. That is, features like add datum labels (`#n=` / `#n#`) or any cyclic/DAG syntax that can cause exponential blowups on untrusted input should not be added.
- Treat all script source and runtime data as untrusted:
  - Charge arena memory budgets and fuel for any potentially large allocation, loop, or O(n) intrinsic/operation (strings, tables, equality, syntax-case, etc.). Cleanup fuels (`Machine::unwind`) is allowed. Cleanups should skip old guards.
  - Never allow untrusted scripts to panic the host process.
