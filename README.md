# Ragwort

A (fairly) simple GC'd scheme-like language for defining Discord bots etc. in AntiRaid. Replaces luau/luwu and is *way* easier to parse (for use in the website etc.) and generate code for. May be potentially faster too (and is probably more secure too compared to Luau/Luwu).

## Source files

A source file ends in ``.rg``.

A Scheme file starts with the forms of the language (``define``, ``lambda``, ``if``, ``match``, ``guard``, ...) and with no procedure. It requires the libraries that it uses: ``(require scheme/number)`` for arithmetic, ``scheme/list``, ``scheme/string``, ``scheme/vector``, ``scheme/bytevector``, ``scheme/table``, ``scheme/error``, ``scheme/cont`` (continuations and marks), ``scheme/dynamic-wind``, ``scheme/coro`` (coroutines), ``scheme/syntax``, and ``scheme/core`` (``equal?``, ``not``, ``values``, symbols, ...). ``(require scheme)`` gives them all, and ``(require [scheme/number scheme/list])`` requires a group.

## Memory Safety

ragwort's heap is a 64MB region of 64-bit words (or another power of two if built with ``RAGWORT_REGION_MB`` set, such as ``RAGWORT_REGION_MB=128``), and every reference into it is an index, so the GC and everything built on it are safe Rust. The only unsafe code is in ``runtime/common/gc-region``, which maps the region and gives free pages back to the system, and in the export and import declarations of the wasm runtime (``runtime/wasm/gc/src/abi.rs``), which the wasm engine sandboxes. A bug in the GC or a corrupted object gives wrong results or a panic, never memory corruption in the host.

## GC

See ``runtime/common/types/src/gc`` for ragwort's GC. Internally uses a incremental tristate mark-sweep gc with generations (because scheme code tends to be full of short-lived allocations so most objects will likely fall into young generation), and evacuates fragmented pages.

## Stack

ragwort uses a segmented stack model to model its stack frames. This enables for fast ``call/cc`` by splitting the segmented stack (record `(segment, start, end)` in continuation and GC `(end top)` internally when continuation ends).

## Dependencies

- `syn`
- `memmap2` (gc region)
- `libc` (gc region)

## (Key/Highlighted) Deviations from Scheme

TODO: Fully document the std lib

- `string->utf8` returns an immutable bytevector