# Compiled Modules, Codegen & Debugging

Part of the [Ragwort Internal / Compiled-Code ABI](README.md).

This page documents the structure of compiled Scheme Wasm modules emitted by `ragwort_compiler::wasm`, how they manage constants, regions, native leaf calls, GC spilling, multi-form batching, shared out-of-line helpers, source tracebacks/blame, and weak-root form garbage collection.

---

## 1. Module Structure, Imports & Program Vectors

`ragwort_compiler::wasm` translates a compiled Scheme form into a Wasm module plus a list of runtime constants (`Compiled`). Inside `ragwort_wasm_gc.wasm`, `gch_load_module` runs the code generator directly and charges compile work (per CFG block/edge, liveness bitset word, emitted byte, and constant) to the arena's work counter (failing with `CompileError::OutOfFuel` or `CompileError::TooLarge`).

### Imports & Exports

A compiled module exports **no memory or table of its own**. It imports:
- `memory` (from `ragwort_wasm_gc.wasm`), `env.table` (`funcref` table), `env.table_base` (immutable `i32` global);
- `gc_*` and `gcc_*` runtime exports it uses (control, stack, root window, alloc window, sites, debug, closures, error inspection, etc.);
- `gci_<name>` **only** for the intrinsics it actually calls (so calls are direct static imports with no dispatch table);
- `ragwort.host_call` and typed `ragwort.host/<name>` imports for any fixed-arity (`<= 8`) host functions it invokes.

It exports a single initialization function `init(root: i32) -> i32` (or `init0(root)`, `init1(root)`, ... in a multi-form module):
- Returns `1` on success (after verifying the layout stamp, caching runtime addresses in module globals, allocating hint cells with `gc_hint_cells`, registering the form with `gcc_add_sites`, and registering guards with `gcc_add_guard`).
- Returns `0` on layout stamp mismatch.
- Returns `2` on out-of-memory (for hint cells or form registration).
- Returns `3` if host root slot `root` does not hold a vector long enough for the form's items.

*(In a multi-form module, the first form emits one shared setup function that checks the layout stamp and caches runtime addresses; every `init<k>` calls it first.)*

### The Program Vector & Constants

Each compiled form owns one **program vector** stored in its dedicated host root slot `r`:

| Item index | Constant name | Contents |
| --- | --- | --- |
| `0` | `program.module` | The **module vector** holding the module's top-level variables (`UNDEFINED` until initialized). Shared across all forms in the same Scheme module. |
| `1 + i` | `program.constants + i` | Constant `i` from `Compiled.constants`. |

- Each region function that reads the program vector reloads it from root slot `r` on entry (so it always finds it even after moving GCs), then reads module variables and constants via plain unchecked memory loads at fixed offsets (safe because `init` validated the vector length once — **a host must never overwrite root slot `r` while the form is live**).
- Constants that fit directly in a 64-bit `Value` (immediates) are embedded as Wasm `i64.const` instructions and don't take a program-vector slot.
- Because `gch_load_module` compiles inside the same arena where the code runs, heap constants are stored **directly as live object references** by `gch_program` (no serialization/deserialization):
  - Shared objects across forms (table types, uninterned symbols, syntax scopes) preserve `eq?` identity.
  - Mutable quoted constants are shared across runs.
  - Two compiler-generated constants also live here: `WasmClauses` tables for `case-lambda`, and the form's **sites vector** for tracebacks.
- **Cross-library variables:** If a required library's exported variable is never mutated with `set!`, its value is captured directly as a constant at compile time. If it *can* be mutated, the required library's module vector is stored as a constant and read via `module-ref` so mutations remain visible.

---

## 2. Regions, Pause Points & Native Calls

### Splitting Procedures Into Regions

The shared compiler produces a control-flow graph (CFG) per procedure. `ragwort_compiler::wasm` splits each CFG into **regions**:
- one region for the procedure's entry block, plus
- one region for each block targeted by a loop back-edge or reachable from multiple parent regions.

Inside each region, the CFG is acyclic (possibly with a single loop around its head), so it compiles cleanly to structured Wasm (`block`, `loop`, `if`, `br_table`) with no interpreter/dispatch loop. Transitions between regions are Wasm `return_call`s passing live values as parameters.

In `env.table`, a form populates `table_size` contiguous slots starting at its `table_base`:
- `0 ..< functions`: entry functions of each procedure (type `calls[params]`), including the form's top-level body at slot `root` (0 args).
- From `functions` on: one resume function per region (type `resume`), which reloads the region's parameters from its continuation record (starting at slot `record.header_slots = 3`).

### Pause Points

Every region charges `work_per_fuel` (**1,024** work units) at its entry, and every looping region also charges at its loop header. If the remaining work would drop below `Window.pause_at`, it saves the region's parameters in a continuation record, sets `STATUS_PAUSED`, and returns `ERROR_SENTINEL` to the host. (See [Calling Convention §5](calling-convention-and-control.md#5-pauses--the-support-functions).)

### Known Callees & Native Leaf Calls

When the compiler statically knows the exact closure being called (e.g., local `Inst::Closures`, self-recursion, an upvalue known to always capture a specific closure, or a [top-level procedure](#calls-between-top-level-procedures)):
1. It picks the matching clause statically (matching `gcc_call_target`). If that clause takes fixed positional parameters (`<= params_max`, no rest list), it emits a direct `return_call` passing the closure as `this` (and `Value::UNSUPPLIED` for omitted optionals).
2. **Native variants:** A function or clause qualifies as **native** if it is a single loop-free region containing no guards, no control requests other than `raise`, and no calls but those of known native functions. A call of it can lead to at most 64 calls, with itself, so a function that is recursive or calls too much is not native. If a known call site calls it in non-tail position, or if it takes exactly `<= params_max` arguments, the module emits a **native variant** (same Wasm signature). A known call site invokes it with a plain Wasm `call`:
   - Charges its bounded work at entry (clamping to `0` without pausing — the caller's next charge pauses instead).
   - Returns its value directly, or returns `VALUES` with results pushed above the caller's saved stack values.
   - To raise: returns `ERROR_SENTINEL`. If the last-error word is `i32::MAX` (`NATIVE_RAISE`), the caller raises `Window.value` in its own guard; otherwise the caller passes the status to `gcc_raise_fault`. A caller that is native itself returns `ERROR_SENTINEL` in turn.
   - A native function that ends in a call makes it with a plain Wasm `call` too, and returns what it returns.
3. **One body:** the entry of a function with a native variant is a small function that calls the variant and returns the value into the top record, or raises there.
4. **Calls of unknown procedures** find the variant through the table index of the closure's function or clause. The variants of functions and clauses that take exactly `<= params_max` arguments have slots of their own at the end of the form's slots in `env.table`. In the sites vector, the item of such a slot is the number of its function, a fixnum. From these, `gcc_add_sites` fills the list at `Window.natives`. A bytecode function that is compiled later gets its item when the code is installed, so its existing closures use the variant too. See [Dynamic Call Dispatch](calling-convention-and-control.md#dynamic-call-dispatch).

#### Calls Between Top-Level Procedures

`(define (f x) ...)` stores a closure in a module variable. A call `(f 1)` in the same module goes straight to the code of `f` if all of this holds:

- No code of the module assigns `f` with `set!`.
- The form that defines `f` is already compiled, into the same Wasm module. Forms compile callees first, so this only fails for some calls between procedures that call each other, and in modules with more than one Wasm module of code.
- The clause that takes the arguments has no rest list.

The caller still reads the variable. It passes the closure on as `this`, and a call that runs before the definition raises `unbound`. Code that `Auto` compiles from bytecode calls through the closure, as for an unknown procedure.

A large module has several Wasm modules of code. A call of `f` from a later one is still a native call if `f` has one clause, a native variant and no optional parameters. The caller reads the table index of the variant from the list at `Window.natives`, by the function index in the closure, and makes a `call_indirect`. It checks nothing: `f` has a value, so its form has run and its variants are in the list.

---

## 3. Spilling Live Values Across GC

Because a non-moving GC can run during any allocating runtime call — and the GC cannot inspect Wasm local variables — compiled code **spills live heap values onto the active stack below `Window.sp`** around calls that may collect:

1. Check segment space (calling `gc_stack_grow` if needed; failure raises).
2. Store all live non-constant values at `sp`, raise `Window.sp` past them.
3. Make the call.
4. Re-read `Window.sp` (the segment may have grown) and lower it by the spilled count. Because nothing moves during a run, Wasm locals stay valid and do **not** need to be reloaded!

*(Constants never need spilling: immediates aren't heap objects, and heap constants are already rooted in the program vector.)*

A call that can switch or capture saves every live value too, in its continuation record, and its resume function reloads them. So the code of a function would grow with its calls *times* its live values. Where a function holds more than **32** values, the compiler therefore moves up to 16 of them at a time into a **hidden vector** (`passes/l5/pack.rs`) and reads them from it where they are used, so only the vector is live at the calls between. These vectors are never changed after they are made, so a continuation that is entered again still finds the right values. They keep all of their values alive for as long as one of them is needed.

**Where spills happen (only on paths that can actually collect):**
- `gci_<name>` (and spread intrinsics `gcc_stack_spread` + `gci_<name>`): live values go right below the arguments with one combined space check.
- Slow paths of inline allocations (`gc_cons`, `gc_make_box`, `gcc_make_winder`, `gcc_make_closure`, `gci_vector`, `gci_make-typed-table`) and inline table ops (`gc_table_get_hinted`, `gc_table_set_hinted`). Fast paths spill nothing.
- `gcc_make_case_closure`, `gcc_running`, `gc_make_coroutine`, `gcc_make_tagged_coroutine`, `gcc_copy_resumption`, `gcc_own_resumption`, `gc_error_irritants`.
- Native leaf calls (whose bodies may call allocating exports).
- Loops building argument lists with `gc_cons`.
- `gcc_values_list` (values being listed sit on top; live values after it sit in the record below).

Continuation calls need no extra spill (their continuation record already holds live values), and non-collecting exports (`gc_stack_grow`, `gcc_capture`, `gcc_set_mark`, `gcc_call_target`, pure reads) need no spill.

---

## 4. Multi-Form Batching (`Builder` & Open Modules)

Compiling a separate Wasm module for every top-level Scheme expression would slow down loading. Instead, `codegen::Builder` packs multiple forms into a single Wasm module in one pass (with no post-linking):

- Each form's functions, region types, globals, and `env.table` slots are appended sequentially with their final indices; shared imports are emitted once.
- Because Wasm requires imported functions to precede defined functions, `Builder` reserves **96 function index slots** (or more if the first form alone needs more) for `gci_<name>` imports as forms arrive. At `finish`, any unused slots are filled with tiny empty dummy functions that nothing calls.
- Each form still keeps its own program vector, hint cells, and `init<k>(root)` export. A single-form module simply exports `init(root)`.

Inside `gch_load_module`, forms accumulate into an **open module** that flushes and starts a fresh module whenever any of these four limits is hit:
1. Compile-time code (`define-for-syntax`, macro transformer) must execute immediately.
2. Accumulated module code exceeds **256 KiB** (keeping off-arena memory small; finished code becomes a bytevector in the arena).
3. The next form would push unique intrinsic imports past **96**.
4. All forms in the module have been compiled, right before linking begins.

A program value in the runtime is an immutable vector `[mark, code_or_cell, constants, table_size, root, slots, cells, init]`. For batched forms, `code_or_cell` is a shared mutable **code cell** `[bytes, table_size, link]`, where `link` records the host's link ID via `gch_program_linked` so subsequent forms reuse the same instantiated Wasm module.

---

## 5. Shared Out-of-Line Module Helpers

Cold or bulky code paths are factored into shared Wasm helper functions emitted once per module (keyed by arity/intrinsic count, up to 32 passed values; sites with > 32 values emit inline). This keeps hot Wasm functions small and fast to compile:

| Helper | Called when | Parameters (all `i64`) |
| --- | --- | --- |
| **Raise** | Raising outside a guard in a non-native function | `program_vec`, `site_item` (`-1` for none), `status` (`i64::MIN` to read last-error word) |
| **Guarded raise** | Raising in the body of a guard. Writes the guard's record first, so the raise lands in the guard | the values that the handler reads, then those of **Raise**, then the guard's catch function as a relative index |
| **Intrinsic call** | Inline op (`+`, `-`, `*`, `vector-ref`, etc.) hits slow path | live values to spill, then intrinsic args |
| **Allocation** | Inline bump alloc for `Pair` or `WasmClosure` has no room | live values to spill, then `gc_cons` / `gcc_make_closure` args |
| **Pause** | Fuel charge drops below `Window.pause_at` | live region values to save, then relative resume index |
| **Clause** | Dynamic callee isn't a `WasmClosure` (one helper for each number of arguments) | `procedure` (returns the table index of the clause, or `0` -> `gcc_call_target`) |
| **Call** | Dynamic callee isn't an exact-arity `WasmClosure`, and in non-tail position no clause was found. Makes most calls with [optional and rest parameters](calling-convention-and-control.md#dynamic-call-dispatch) | `procedure`, then arguments |
| **Host tail call** | Host function replied `HOST_TAIL_CALL` | `procedure` |
| **Write barrier** | Stored value is a heap object | `owner`, `slot_word_offset`, `value` |
| **Table read** | Fast inline shaped-table read misses | `table`, `key`, `cell_addr` (returns `BROKEN` if runtime fallback needed) |
| **Table write** | Inline `table-set!` with a constant key misses | `table`, `key`, `value`, `cell_addr` (returns `BROKEN` if runtime fallback needed) |
| **Table write call** | Table write helper returned `BROKEN` | live values to spill, `table`, `key`, `value`, `cell_addr` |
| **View check** | A write that may have added a key ran while another table is [checked already](layout-barriers-and-inline.md#b-constant-key-writes-hint-cells) | the `owner` and `shape` of the view (returns the shape, or `-1` if it is not right any more) |
| **Flonum op** | Arithmetic/comparison (`+`, `-`, `*`, `/`, `=`, `<`, `>`, `<=`, `>=`) on inline flonums / mixed fixnum+flonum | two operands (returns `BROKEN` for boxed/NaN/Inf/edge cases -> intrinsic) |
| **Pack flonum** | An unboxed `f64` needs its flonum word | the bits of the double (returns `BROKEN` if the word cannot hold it -> `gc_flonum`) |
| **Unpack flonum** | An `f64` is read from a special double or a flonum that is an object | the flonum (returns the bits of its double) |
| **Keyed read / write** | Dynamic-key `table-ref` / `table-has?` / `table-set!` | `table`, `key`, and `default` or `value` (returns `BROKEN` -> intrinsic) |
| **Type test** | `table-of-type?` | `table`, `type` (returns `BROKEN` -> intrinsic) |
| **Variant number** | `variant-index` with a constant enum | `table`, `enum` (returns `BROKEN` -> intrinsic) |
| **Table / string length** | `table-length` or `string-length` | `table` or `string` (returns `BROKEN` -> intrinsic) |
| **Meta table** | `table-meta` | `table` (returns `BROKEN` -> intrinsic) |
| **Set meta table** | `table-set-meta!` | `table`, `meta` (returns `BROKEN` -> intrinsic) |
| **Same value** | `equal?` or `eqv?` | two values (returns `BROKEN` -> intrinsic) |
| **Same string** | `string=?` | two strings (returns `BROKEN` -> intrinsic) |
| **Character** | `string-ref` (by index or cursor) | `string`, `index_or_cursor` (returns `BROKEN` -> intrinsic) |
| **Cursor after** | `string-cursor-after` | `cursor`, `char` (returns `BROKEN` -> intrinsic) |

*(Operations that always call the runtime, like `string-append`, spill inline instead of paying the ~3 ns extra helper call.)*

---

## 6. Source Places, Tracebacks, Blame & `debug-info`

### Site Entries & Sites Vector

A **site entry** is an immutable vector in the program vector containing 4 items per inlined level (innermost first, enclosing function last):
1. Procedure name (symbol, `#f` if anonymous, `#<void>` for top-level form),
2. Source (syntax source object or filename string),
3. Byte offset in syntax source (or 1-based line number for filename string),
4. Encoded arity (`-1` if inlined at this site, else `(count << 1) | has_rest`).

Each form builds a **sites vector** constant with one slot per `env.table` slot the form occupies (definition site at procedure entry slots, call site at resume slots, function number at the slots of native variants, `#f` elsewhere) and registers it in `init` via:
```text
gcc_add_sites(table_base + first_slot, len, root_slot, sites_item, hint_cells_addr)
```

### Raise Sites, Traces & Blame

- **Raise sites:** Since a raising frame hasn't pushed a record for itself, compiled code calls `gcc_raise_site(program_vec, item)` right before raising (after reading the last-error word!). Native callees report their raise site first, then their caller reports the call site. After a tail call, a native caller reports `gcc_raise_site(#f, 0)`, a tail-call gap.
- **Call traces:** On an error object's first raise (unless the catching guard set bit 31 `#:no-traceback`), the runtime captures up to **64 frames**: pending raise sites, then each record down `Window.frame` (inserting `(#f "(...tail calls...)" #f)` where `record.tail` is set), continuing across resumed coroutines.
  - Non-error raised values only capture a trace if they escape their coroutine or run (returned as `trace` in `(#f raised trace)`).
  - Re-raising guards (bit 30) call `gcc_caught_trace()` on entry and pass it to `gcc_raise_again(val, trace)`.
- **Blame:** Failed intrinsics, refused calls (`gcc_call_target`), `gcc_car`, `gcc_cdr`, `gcc_box_get`, `gcc_box_set`, and `gc_table_get_hinted` stash the failing operation name and arguments until the next `gcc_raise_fault`, populating `gcc_error_who` and `gc_error_irritants`. Spread calls blame the unpacked arguments (not the list). Scheme library helpers like `(wrong-type 'cadr x)` blame their first symbol argument.
- **`debug-info` & `debug-traceback`:** Compiled code pushes arguments and calls `gcc_debug(kind, count, site)` (`kind` bit 0 = `debug-traceback`, bit 1 = tail position; `site` = `#f` in tail position). Level 0 is the request (`"[native]"`, line `-1`); level 1 is `site` (or a tail-call gap). Inspecting a suspended coroutine starts at its top record. Option `f` is refused with `out-of-range`.

---

## 7. Weak-Root Form Garbage Collection

Compiled code itself is garbage-collected per **form**:

1. Before `init` finishes, host root slot `r` strongly roots the form's program vector.
2. Once `init` calls `gcc_add_sites(...)`, root slot `r` becomes **weak** — it no longer keeps the form alive on its own.
3. A form stays alive as long as **any** reachable object references one of its `env.table` slots:
   - a live `WasmClosure` (by `func_idx`) or `WasmCaseClosure` (by `table_base`), or
   - a live continuation or suspended coroutine containing a record whose `resume` index falls inside the form's slot range.
4. During a **full moving collection** (never while compiled code is running or loading), if a form is unreachable, the runtime:
   - writes **`0`** into root slot `r` (signaling the host that this form is dead), and
   - frees its hint cells, guards, and sites metadata.
5. **Host contract:** Immediately after `init` returns (before any call that may move objects), the loader must allocate the form's body closure (`gcc_make_closure(table_base + root, 0, 0)`) so the form isn't immediately collected.
