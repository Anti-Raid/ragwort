# Loading, Running & Coroutines

Part of the [Ragwort Host ABI](README.md).

This page explains how to compile Scheme source into runnable modules, run procedures and coroutines, implement the `ragwort.host_link` import that links compiled code, reclaim dead modules, and format values and error tracebacks.

---

## 1. Loading Scheme Source (`gch_load_module`)

The runtime embeds Ragwort's entire parser, macro expander, and Wasm code generator, so your host does not need a separate compiler.

```text
gch_load_module(name: u64, sources: u64, libraries: u64, implicit: u64) -> u64
```

### Arguments

- **`name`**: A Ragwort string naming the module.
- **`sources`**: Either:
  - a single Ragwort string (treated as a single file named `name`), or
  - a proper list of `(file-name . source-text)` pairs of strings (read in order as one module whose definitions are shared across all files; each `file-name` appears in error locations and warnings).
- **`libraries`**: A Ragwort table mapping library name strings to loaded `Module` objects (used to resolve `(require ...)`), or `#f` for none. Requiring an unregistered name fails the load.
- **`implicit`**: A proper list of `Module` objects whose exports are automatically visible without `require` (such as a standard prelude), or `()` / `#f` for none.

*(If the source uses `(rg/host ...)` calls, register your host functions once beforehand with `gch_set_hosts`; see [Host Functions & Externals](host-functions-and-externals.md).)*

### Return Value

Like Lua's `load`, **`gch_load_module` compiles and links the module, but does NOT execute its top-level expressions yet.** Instead, it returns:

- **Success:** `(#t . #(module procedure warnings))`
  - `module`: the new `Module` object.
  - `procedure`: a zero-argument closure that runs the module's top-level forms in source order and returns the value of the last form (or `#<void>` if empty).
  - `warnings`: a list of warning strings formatted as `file:line:column: warning: message` (warnings never fail a load).
- **Syntax / compile error in the source:** `(#nil . error)`
  - `error` is a Ragwort error object of kind `syntax`.
  - Its message describes the problem (e.g., `undefined identifier`).
  - Its irritants are `(file-name line column start-byte end-byte)` (1-based line and column, 0-based byte offsets in that file), or just `(file-name)` when no specific span applies.
- **Runtime error (`ERROR_SENTINEL`):**
  - `ERR_TYPE`: invalid argument types.
  - `ERR_INVALID_ARG`: an unknown bit is set in the compiler options record.
  - `ERR_OUT_OF_WORK`: work budget ran out during compilation.
  - `ERR_OUT_OF_MEMORY`: arena limit reached or source/form too large to compile. *(After an `ERR_OUT_OF_MEMORY`, the next load or run automatically begins with a full collection to reclaim what the failed load allocated.)*

### Running the Loaded Module & Reading Its Exports

1. Call `procedure` **once** with `gch_run_in_coroutine`. Calling it a second time would re-run the module's top-level forms against the same module variables.
2. Wait until `procedure` returns normally before inserting `module` into your `libraries` table for future loads (especially if you ran it on a coroutine that might yield partway through).
3. To read an exported variable from a loaded module, call:
   ```text
   gch_module_get(module: u64, name: u64) -> u64
   ```
   - `name` is a Ragwort string.
   - Returns `(#t . current-value)` (reflecting any `set!` mutations since load), or `#f` if no runtime value is exported under that name (for example, macros, compile-time bindings, or not-yet-defined variables). Charges 1 work unit per byte of `name`.

### A Module of Table Types (`gch_type_module`)

```text
gch_type_module(name: u64, count: u32, constructors: u32) -> u64
```

Makes a module of [table types](values-stack-and-memory.md#table-types) that your host made with `gch_table_type` or `gch_enum_type`. Push the types, then call it with the module's name (a string), the number of types, and `1` if scripts should get constructors. It pops the types and returns the module.

For a type called `message` with the fields `id` and `content`, the module provides what `(define-table-type message (id content))` would define: the constructor `message`, the test `message?` and the type `message-type`. Scripts can also use it in `match`:

```scheme
(require bot/events)

(match event
  [(message id content) (display content)])
```

- After an enum, push all its variants in the order in which you added them. The module then provides what an `enum` form would define: for `Event` with the variants `Event:Message` and `Event:Ready`, the enum `Event`, the test `Event?`, and the bindings of each variant.
- With `constructors = 0`, scripts can read and match tables of the types, but there is no `(message 7 "hello")`: `message` is the type itself. Use it for data that only your host makes, such as events. This prevents mistakes, not misuse, since a script can still call `make-typed-table` with the type.
- The module is ready for use: there is no procedure to run. Put it into your `libraries` table under the name that scripts should `require`, or into the `implicit` list.
- `name` only appears in reports. The key in `libraries` decides what scripts write.
- Make the module once and use it for every load.
- **Errors:** `ERR_TYPE` if a slot holds no table type or an enum and its variants aren't together, `ERR_DUPLICATE` if two types have the same name, and the limits of a load (`ERR_OUT_OF_WORK`, `ERR_OUT_OF_MEMORY`).

### Compiler Options

Before calling `gch_load_module`, you can tune compile-time vs. run-time speed by writing directly to the 16-byte `compiler_options` record at `gch_compiler_options_addr()` (four little-endian `u32` words; offsets and bitmasks are in `layout.json`). Settings persist until overwritten or reset by `gch_init`.

| Offset | Field | Default | Meaning |
| --- | --- | --- | --- |
| `+0` | `passes` | all bits set | Bitmask of optional compiler passes (`passes.cp0`, `passes.escapes`, ..., `passes.split`). |
| `+4` | `cp0` | all bits set | Bitmask of optimizer/inliner sub-features (`cp0.inline`, ..., `cp0.facts`, `cp0.own`). `cp0.own` enables inlining functions defined inside the same module. `cp0.export` lets other modules inline the functions that a module exports. It costs some memory for each exported function. Clear it to save that memory: calls from other modules then become real calls, while struct constructors and accessors are still inlined. Load the Scheme libraries with it set, or every `+` and `car` in a script becomes a real call. |
| `+8` | `flags` | `0` | Diagnostic flags (`compiler_options.abort_trials` makes `cp0` abort every trial inline). `compiler_options.lite` makes loads compile for `ragwort-lite`, the *experimental* small bytecode VM inside the runtime. It starts faster and runs slower. Both tiers have the whole language, and their code can call each other, so each load can use the setting that suits it. `compiler_options.auto`, only together with `lite`, lets the runtime compile the functions of the load later. See [Compiling What Runs Often](#compiling-what-runs-often-gch_hot_code). `compiler_options.no_unsafe` compiles the safe version of each `(rg/unsafe fast safe)`. Set it for the libraries too. |
| `+12` | `own_inline_limit` | `0xFFFF_FFFF` (`no_limit`) | Budget (roughly 1 unit per AST operation/variable/constant) for inlining a module's own procedures. Set to `0` (or clear `cp0.own`) for faster single-pass compilation of large modules without waiting for all forms to be read first. |

Setting any unrecognized bit makes `gch_load_module` fail with `ERR_INVALID_ARG`.

---

## 2. Running Procedures and Coroutines

Four high-level exports let your host run compiled Scheme code without manually calling compiled Wasm entry points yourself:

| Export | What it does |
| --- | --- |
| `gch_run_in_coroutine(co, count) -> i32` | Calls a procedure in the coroutine `co`. The top `count` stack slots are its arguments, and the slot below them holds the procedure. `co` is either the main coroutine, where code **cannot yield**, or one that is new, ended or reset. |
| `gch_resume_coroutine(co, count) -> i32` | Resumes the suspended or waiting coroutine `co` (`CORO_SUSPENDED` / `CORO_WAITING`) with the top `count` stack slots, or starts a new one (`CORO_NEW`) with them as its arguments. Runs it until it yields, finishes, or raises. |
| `gch_resume_coroutine_error(co, err) -> i32` | Resumes `co` by raising `err` at the point where it yielded (so its exception guards can catch it). An unstarted coroutine fails immediately without running its body. |
| `gch_run_close(co, renew) -> i32` | Closes `co` (`renew == #f`) or resets it to a new entry procedure (`renew` is a procedure), running any `dynamic-wind` `after` thunks and `co/finally` finalizers first. Fails with `ERR_TYPE` on the main coroutine or a currently running coroutine. |

To create a coroutine from the host, call `gc_make_coroutine(entry_proc, initial_slots) -> u64` (`0` uses the default 32 slots; minimum is 8).

### Arguments and Results Are on the Stack

This works like Lua's `lua_pcall`: push what goes in, call, and read what comes out in the same place. To call `(handler "hello" 3)`:

```text
before the call          after gch_run_in_coroutine(co, 2)
  ...                      ...
  handler                  first result      <- same slot as `handler`
  "hello"                  second result
  3                      sp
sp
```

1. Push the procedure and then its arguments onto the [current stack](values-stack-and-memory.md#3-the-current-stack-temporary-host-values).
2. Call the export. It always takes them off the stack, also if it fails.
3. The returned `i32` says how the run ended (`run_status.*` in `layout.json`). The results are the top slots of the stack, and `Window.count` is their number.
4. Read the results you need, and pop them by lowering `Window.sp`.

| Returned status | Value | What is on the stack |
| --- | --- | --- |
| `run_status.returned` | `0` | The code returned normally with these 0 or more values. |
| `run_status.raised` | `1` | Two slots: a value `raised` that nothing caught, then its `trace`. Pass both to `gch_render_error` or `gch_traceback` to show the calls that led to it (`trace` is `#f` if `raised` is an error object, which carries its own trace). |
| `run_status.yielded` | `2` | The values that the coroutine yielded with Scheme's `co/yield` (or a host call that replied `HOST_CO_YIELD`). |
| `run_status.host_yielded` | `3` | The values that a host call yielded directly to the host with `HOST_YIELD`, in this coroutine or in one that it resumed. |
| negative | `-ERR_*` | Nothing. The run failed: `ERR_TYPE` (no coroutine, or no procedure), `ERR_BUSY` (`gch_run_in_coroutine` on a coroutine that is running or suspended), `ERR_OUT_OF_BOUNDS` (fewer values on the stack than `count` says), `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY`. |

`gch_resume_coroutine_error` and `gch_run_close` take nothing from the stack, but they leave their results there in the same way.

After a fatal failure (such as `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY`), the coroutine is marked dead (`CORO_DEAD`), and `gch_run_in_coroutine` can use it again.

### Coroutine States & `gch_main_coroutine()`

You can read a coroutine's state directly from its `wasm_coroutine.state` field (see [Optional Direct-Memory Fast Paths](optional-fast-paths.md#2-direct-memory-reads)) using the `coroutine_state.*` constants from `layout.json`:

| Constant | Value | Meaning |
| --- | --- | --- |
| `CORO_NEW` | `0` | Created, never started. |
| `CORO_RUNNING` | `1` | Currently executing (or waiting on a child coroutine it resumed). |
| `CORO_SUSPENDED` | `2` | Paused at `co/yield` (can be resumed by host or Scheme). |
| `CORO_DEAD` | `3` | Returned normally, was closed, or was unwound after a fatal error. |
| `CORO_FAILED` | `4` | Exited due to an uncaught exception. |
| `CORO_CLOSING` | `5` | Currently running `dynamic-wind` `after` thunks during close/reset. |
| `CORO_WAITING` | `6` | Parked waiting for the host after a `HOST_YIELD`. Only the **outermost** waiting coroutine can be resumed (by the host, not by Scheme's `co/resume`). A coroutine is also in this state while a script handles an effect that it performed (`scheme/effect`). The host cannot resume it then: only the script's handler can. |

`gch_main_coroutine()` returns a persistent handle representing the main stack (even while another coroutine is running). It is the same object every time, so you can keep it in a root slot.

`gch_run_in_coroutine` takes any coroutine, so a host API with a "target coroutine" parameter can pass it on as it is. If the coroutine is suspended, the call fails with `ERR_BUSY` and the suspended work stays as it was. To give that work up, call `gch_run_close(co, #f)` first.

---

## 3. Implementing `ragwort.host_link`

A Wasm module cannot compile or instantiate other Wasm modules on its own. So `ragwort_wasm_gc.wasm` imports one function from your host:

```text
ragwort.host_link(program: i64, module: i64) -> i32
```

While `gch_load_module` compiles your script, it calls this import once for each top-level form. You instantiate the Wasm code (if you have not done so yet) and return **the table slot of the form's main function**. If something goes wrong, return a negative status, such as `-ERR_OUT_OF_MEMORY`, or `-ERR_TOO_MANY_MODULES` if your engine limits how many modules you can link.

That is all your host has to do. **The runtime runs the code itself**: it calls compiled functions through a shared function table, pauses them now and then so the GC can keep up, and gives you the finished result from `gch_run_*` / `gch_resume_*`.

### The Function Table

A Wasm **function table** is a numbered list of functions that modules can share. The runtime exports its own table as `__indirect_function_table`. Compiled Scheme code goes into that same table, so the runtime can find and call it.

The runtime's own functions sit in the first slots. **Everything you add goes at the end:** when a module needs slots, grow the table by that many and use the new ones, or reuse a range that a dead module gave back. There is nothing else to set up.

Don't remember the size of the table from one load to the next. **The runtime grows the table too**, for functions that it runs as bytecode, and those slots belong to it.

### Linking a Form

To reduce Wasm compilation overhead, `gch_load_module` batches multiple top-level forms into a single Wasm module (up to 256 KiB of code or 96 intrinsics per module). When `ragwort.host_link` is called with `(program, module)`:

1. **Fetch metadata (and Wasm bytes, if not yet linked):**
   Call `gch_program_code(program) -> i32`, which writes a header of `program_code.bytes` (16 bytes: four little-endian `u32`s) into the scratch buffer, followed by the Wasm module bytes (only if the module has not been linked yet):
   - `program_code.table_size`: number of `env.table` slots the whole module needs.
   - `program_code.root`: offset (from the module's `table_base`) of this form's entry function.
   - `program_code.init`: `k` for `init<k>`, or `program_code.none` (`0xFFFF_FFFF`) if the export is simply named `init`.
   - `program_code.link`: your host's link ID if this shared module was already instantiated for an earlier form, or `program_code.none` if this is the first form in the module.
2. **Create and root the form's program vector:**
   Call `gch_program(program, module) -> u64` and store the returned vector in a fresh, dedicated host root slot `r` (grow root slots first if needed).
3. **Instantiate the Wasm module (if `link == program_code.none`):**
   - Compile the Wasm bytes from `scratch[program_code.bytes .. total_len]`.
   - Allocate `table_size` free slots in `env.table` at some `table_base` (see [The Function Table](#the-function-table)).
   - Instantiate the module, providing:
     - `env.table` and `env.table_base`,
     - `ragwort_wasm_gc.wasm`'s `memory` and whatever `gc_*` / `gcc_*` / `gci_*` exports the module imports (you can simply pass all runtime exports through by name),
     - `ragwort.host_call` and any typed `ragwort.host/<name>` imports for your declared host functions.
   - Assign a fresh numeric `link_id` (never `program_code.none`, never reused from a dead module), store `(instance, table_base, table_size)` under `link_id`, and tell the runtime via `gch_program_linked(program, link_id)`.
   - *(If `link != program_code.none`, look up the existing `(instance, table_base)` for that `link` ID instead.)*
4. **Initialize the form and return its slot:**
   - Call the instance's `init(r)` (or `init<k>(r)`) export.
     - `1` = success;
     - `0` = layout stamp mismatch;
     - `2` = out of memory (for hint cells or form registration);
     - `3` = invalid program vector in root slot `r`.
   - **Right after that**, return `table_base + root`. Don't call any other runtime export in between!
     *(Once `init` finishes, root slot `r` becomes weak, so nothing keeps the form alive until the runtime gets your answer.)*

### Compiling What Runs Often (`gch_hot_code`)

```text
gch_hot_code() -> u64
gch_install_code(hot: u64) -> i32
```

Bytecode starts fast and runs slower. These two exports let a script start as bytecode and go on as compiled code where that pays off. *This is experimental.*

1. **Load the script with the flags `compiler_options.lite` and `compiler_options.auto`.** From then on, the runtime counts what runs. Code that was loaded with `lite` alone stays bytecode, and so do its functions when a script with `auto` calls them.
2. **Call `gch_hot_code()` now and then**, for example after each event. It returns `#f` as long as nothing new ran often. Otherwise it compiles those functions and the ones that they call, and returns a value.
3. **Pass that value to `gch_install_code(hot)`.** This calls your `ragwort.host_link` for each new Wasm module, just as a load does. Keep `hot` in a root slot if other calls come in between.

*(In Rust: `Tier::Auto` in the `CompilerOptions`, `Host::hot_code()` and `Host::install_code(&hot)`.)*

**To compile on another thread**, get the Wasm bytes before you install. `hot` is a vector with one item for each module. Each item is a vector too, and its item 0 is a program value for `gch_program_code`. Compile those bytes on the other thread, let scripts run meanwhile, and call `gch_install_code(hot)` when the machine code is ready. Your `ragwort.host_link` gets the same bytes then, so it can look the finished module up. *(In Rust: `Host::hot_modules(&hot)`, and `Engine::prepare_code(&bytes)` on the other thread.)*

Good to know:

- One call returns at most 16 modules. If more functions are hot, the next call returns the rest.
- `gch_hot_code` returns each function only once. If you never install `hot`, its functions stay in bytecode.
- Every closure stays the same object with the same captured variables. Only its next call runs the compiled code.
- **A call that waits goes on in compiled code once something returns into it.** So a coroutine that loops forever switches the next time it is resumed, even if its loop is at the top level of the script. In rare cases a waiting call has to finish as bytecode.
- Top-level code without a loop runs only once and is never compiled.
- Functions are compiled in groups that depend only on the source, never on what a tenant runs. Tenants that run the same script therefore get the same Wasm bytes, and a cache of compiled modules helps all of them.
- Compiling uses fuel. If `gch_hot_code` runs out of it, nothing is lost: give the runtime more fuel and call it again. It starts over, so give it enough for the whole compile.
- A function that is too large to compile, whose compiled code would be very large for its size, or for which there is no memory, stays in bytecode.

---

## 4. Freeing Dead Modules

Over time — for instance, if users reload scripts repeatedly — old compiled forms become unreachable (no live closures, continuations, or suspended coroutines reference them).

- Once a form's `init` succeeds, its program-vector root slot becomes **weak**.
- Whenever a full, moving GC determines that nothing can ever run that form again, the runtime frees its internal metadata (guards, debug sites, table hint cells) and **writes `0` into its root slot** (a live program vector is never `0`).
- Your host can periodically scan the root slots of its linked modules:
  - Once **all** forms belonging to a linked Wasm module have `0` in their root slots, that entire Wasm module is dead.
  - You can reclaim its root slots, return its `env.table` slot range to your free list, and drop the Wasm module instance.
  - Whether dropping the instance frees its machine code depends on your engine. In Wasmtime, an instance lives as long as its store, so the code is only freed when the whole store is dropped. See [Freeing Machine Code on Wasmtime](#freeing-machine-code-on-wasmtime).

Reclaiming dead modules is completely optional — if you never scan for `0`, everything still works; you simply keep the old table slots and root slots allocated.

### Freeing Machine Code on Wasmtime

If your engine only frees code together with its whole store, you can move the runtime to a **new instance** and leave the dead modules behind. This works because everything the runtime knows lives in its linear memory: copy the memory, and you have copied the runtime.

*(Using the Rust `ragwort` crate? It does all of this for you: `Host::dead_code()` tells you how much code is dead, and `Runtime::compact()` frees it.)*

**Do this now and then if scripts are reloaded often**, for example whenever 100 modules are dead. Dead modules take up memory in the engine, and Wasmtime allows 10,000 instances for each store by default. The Rust crate fails with `Fault::TooManyModules` at that limit, and loads work again after `Runtime::compact()`.

Do this only while no Scheme code is running:

1. **Find out what you can skip** by calling `gch_unused_memory()` (see below).
2. **Create the new instance** from the same `ragwort_wasm_gc.wasm`. Grow its memory to the size of the old one and copy the bytes over. Do **not** call `gch_init` — that would start over with an empty heap!
3. **Set up its own function table and your host imports.** The new instance brings a fresh table with only the runtime's functions in it. Grow it to the size of the old table.
4. **Link every module that is still alive** at the **same** table slots as before. Call `init` again for each form whose root slot is not `0`, passing that same root slot.
5. **Call `gch_fill_table()`.** The runtime puts its bytecode functions back into their slots. This has to come after the linking, since a bytecode function that was compiled later gets a function of the linked modules.
6. **Switch over** to the new instance and drop the old one. Limits that your engine keeps for each instance, such as Wasmtime's fuel or epoch deadline, have to be set on the new one too.

All your root slots, `Value`s, and cached addresses stay valid in the new instance. If any step fails, just drop the new instance and keep using the old one — nothing in it has changed.

#### Skipping Unused Memory (`gch_unused_memory`)

```text
gch_unused_memory() -> u32
```

At startup, the runtime reserves about 130 MB for its heap, but a small program only ever touches a few MB of it. Copying the rest is a waste: on some systems (such as macOS), merely *reading* untouched memory makes it take up real RAM.

This export returns the address of the 16-byte `unused_memory` record, which describes two byte ranges that have never been written:

| Range | What it is |
| --- | --- |
| `heap` up to `heap_end` | The part of the heap that was never used |
| `records` up to `records_end` | The GC's bookkeeping for that part |

Both ranges contain only zeros, and so does the new instance's memory, so you can leave them out of the copy. The answer is only valid until the next call that allocates, so ask right before you copy.

---

## 5. Printing Values and Formatting Errors

### Printing Values (`gch_print`)

```text
gch_print(value: u64, mode: u32) -> u64
```

Formats any Ragwort value into a newly allocated Ragwort string:
- `print_mode.write` (`0`): machine-readable Scheme `write` syntax (strings quoted, cycles labeled with `#0=` / `#0#`).
- `print_mode.display` (`1`): human-readable Scheme `display` syntax.

Non-readable objects format as `#table((k . v) ...)`, `#(struct:name value ...)` for a table of a type, `#<procedure name>`, `#<procedure>`, `#<continuation>`, or `#<coroutine>`. Charges 1 work unit per output byte and caps memory so huge shared DAGs fail cleanly with `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY`.

### Rendering Uncaught Errors (`gch_render_error` & `gch_traceback`)

When a `gch_run_*` / `gch_resume_*` call returns `run_status.raised`, with `raised` and `trace` on the stack:

- **`gch_render_error(raised, trace, max_bytes) -> u64`** returns a formatted Ragwort string ready to show to a user:
  - `error: <displayed error>` (for error objects) or `uncaught: <written value>` (for any other raised value), truncated to `max_bytes`,
  - followed by the traceback, innermost call first: `  in name (file:line)` (with `[inlined]` for inlined procedures), `  at file:line` for top-level forms, and `  (...tail calls...)` where tail calls replaced stack frames.
  - Charges 1 work unit per output byte.
- **`gch_traceback(raised, trace) -> u64`** returns the structured call trace as a Scheme list of `(name file line)` triples (at most 64 entries), with `(#f "(...tail calls...)" #f)` for tail-call gaps.

### Constructing Error Objects from the Host (`gch_make_error_object`)

```text
gch_make_error_object(kind: u32, message: u64, irritants: u64, calls: u64) -> u64
```

Creates a Ragwort error object without raising it (useful when translating a host error to pass to `HOST_RAISE` or `gch_resume_coroutine_error`):

- `kind`: a `fault_kind.<name>` integer from `layout.json` (e.g., `fault_kind.error`). Fatal engine kinds (`malformed`, `out-of-memory`, `finished`, `out-of-fuel`, `cancelled`) are rejected with `ERR_OUT_OF_BOUNDS`.
- `message`: a Ragwort string, or `#<void>` to use the fault kind's default message.
- `irritants`: a proper list of values associated with the error (or `()`).
- `calls`: a proper list of `(name file line)` host stack frames (innermost first) to prepend to the traceback, or `()`. Each frame has `name` (symbol or `#f`, <= 4,096 bytes), `file` (string or `#f`, <= 4,096 bytes), and `line` (1-based fixnum or `#f`). When this error object is first raised inside Scheme, Ragwort appends the Scheme frames after your host frames (up to 64 total).
