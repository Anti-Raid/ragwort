# Compiled programs and loading

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

### 4.18 Compiled programs

The code generator (`ragwort_compiler::wasm`) turns a program of the shared compiler into one Wasm module and the list of its constants (`Compiled`). It compiles arithmetic, comparisons, intrinsics (including spread intrinsics), branches, loops, switches, module variables, constants, closures, optional parameters, `case-lambda`, upvalues, calls, tail calls, rest arguments, `> PARAMS_MAX` parameters, `apply`, multi-value returns (`values` including spread `values`, `Take`, `ReturnAll`, `receive`, `collect`), guards and `raise`, `with-mark`, `call/cc` / `call/ec`, `dynamic-wind`, coroutines (`make-coroutine`, `co/resume`, `co/resume-error`, `co/yield`, `co/close`, `co/reset`, `co/finally`, `co/running`, `coroutine-state`), host calls (typed `ragwort.host/<name>` for fixed arity `<= 8`, and `ragwort.host_call` + `gc_stack_spread` for variadic, `> 8`, and spread host calls), and all machine operations. It also compiles `debug-info` and `debug-traceback` (4.21).

**Known callees and native calls.** A value is known to be a closure of one function of the program when the code made it with `Inst::Closures`, when it is a function's own closure, or when it is an upvalue that every closure of the function captures from such a value. A call of a known value picks the clause that `gc_call_target` would: the first of the function and its `case-lambda` clauses that takes the count of arguments. If that clause takes them as parameters, with no rest list and no more than `params_max` of them, the call is a `return_call` of the clause's entry with the closure as `this`, and `Value::UNSUPPLIED` for omitted optional parameters. Otherwise, as when no clause takes the count, the call goes through the paths of 4.16. A function or clause is **native** when its code is one region with no loop that makes no continuation call: no call, guard, or request but `raise`. When some call runs it natively, its module also holds a native variant of it, of the same type, in no table slot. A non-tail call that picks a native clause is a plain `call` of that variant, and the caller goes on in place:

- the variant charges its work at its start without pausing, down to `0`, so the caller's next charge pauses. It has no loop or call, so its work is bounded;
- it returns its value, or `VALUES` with the values on top of the stack (4.15), which the caller checks as a resume function would. They are above the values that the caller kept around the call, so the caller takes both off, or moves the returned ones down if it returns them on;
- to raise, it returns `ERROR_SENTINEL`: the last-error word `i32::MAX` (`NATIVE_RAISE`) raises the value at `Window.value`, and any other word is a status that the caller passes to `gc_raise_fault`. The caller raises in its own guard.

**Inside the runtime.** Only `gc_load_module` (4.20) runs the code generator, inside the runtime. Each form it compiles is a **program value**: an immutable vector `[mark, module bytes, constants, table_size, root, slots, cells, init]`. `init` is `-1` for a module of one form, whose export is `init`, and `k` for form `k` of a module of several, whose export is `init<k>`. The host links the code that `gc_program_code` gives, and the runtime makes the program vector (`gc_program`), which do the steps below.

**Compile work.** The code generator charges the compiling arena's work meter, as the bytecode compiler does: each pass over the blocks and edges of a function, liveness for each word of its sets, each byte that it emits, and each constant. A compile past the allowance fails with `CompileError::OutOfFuel`, and one whose tables do not fit in memory with `CompileError::TooLarge`.

**Imports and exports.** A compiled module imports what 4.15 lists, plus `gc_make_case_closure`, `gc_closure_set`, `gc_root_window`, `gc_set_winders`, `gc_running`, `gc_make_coroutine`, `gc_error_irritants`, `gc_stack_spread`, `gc_host_spread`, `gc_raise_site`, `gc_add_sites`, `gc_debug`, `gc_error_who`, `gc_error_traceback`, `gc_caught_trace`, `ragwort.host_call`, typed `ragwort.host/<name>` imports for fixed-arity (`<= 8`) host calls, and `gc_i_<name>` for each intrinsic that it calls (plus `gc_cons`, `gc_make_box`, `gc_make_winder`, `gc_make_closure`, `gc_alloc_window` via `ragwort-wasm-inline`, and `gc_coroutine_resume_error`, `gc_coroutine_close`, `gc_coroutine_finally`, `gc_coroutine_host_resume`, `gc_coroutine_host_resume_error`, `gc_coroutine_host_yield` via `Control`). It exports one function, `init(root: i32) -> i32`, and no memory or table of its own. A linked module (below) exports one `init<k>` for each form `k` instead.

**Program vector.** A program's constants and its module variables live in one vector, the **program vector**, which a host root slot (4.11) of the form's own holds as long as something can run the form (4.23):

| Item | Contents |
| --- | --- |
| `program.module` (0) | The **module vector**: the value of module variable `k` at item `k`. A variable not yet defined holds `UNDEFINED`. Programs of one module share it. |
| `program.constants` (1) onwards | Constant `i` of `Compiled.constants` at item `program.constants + i`. |

Each region function reads the program vector from its root slot when it starts, so it sees the vector wherever the last collection moved it. A constant that fits in a value word is an immediate in the code and needs no item. It then reads items with plain loads at fixed offsets from the vector's header: no type or bounds check at each read. `init` checks once that the program vector is a vector long enough for every item the code reads, so a host must not replace the vector in the root slot afterwards.

**Constants.** `Compiled.constants` lists the objects that the code quotes, each once. Code runs in the arena that compiled it, so a constant is the quoted object itself:

- `gc_program` stores the constants' value words in the program vector. No object is encoded or rebuilt, whatever its kind.
- Two forms that quote the same object (a struct type, an uninterned symbol, a syntax scope) share it, and `eq?` holds between them.
- A mutable constant is shared by every run of the code.
- Two constants are the code generator's own: the clause table of a `case-lambda` (`WasmClauses`, 4.16) and the sites vector (4.21).

**Inline operations.** Besides `+`, `-`, the comparisons, `eq?`, `car`, `cdr`, `not` and `null?`, the code does these with no runtime call in the common case, and calls `gc_i_<name>` otherwise:

- `*` on two fixnums that each fit in 32 bits, whose product is a fixnum. Any other operands, and a product past the fixnums, take the call, which makes a bignum or faults.
- `vector-ref`, `vector-set!` and `vector-length` on a vector and a fixnum index inside it. `vector-set!` takes only a mutable vector and applies the write barrier (4.5).
- Type predicates that test only the kind (`pair?`, `vector?`, `string?`, `symbol?`, `procedure?`, `table?` and the like), and `fixnum?`. They read no memory.

**Inline table reads.** A `table-ref` whose key is a constant reads through a hint cell of its own (4.12). A form asks for all of its cells in `init` with `gc_hint_cells(cells)`, where `cells` is the last item of the program value, and `gc_add_sites` ties them to the form (4.23). An absent key gives the read's default; any fault raises as from an intrinsic.

**Library imports.** A program reads an assigned variable of a library it requires with `module-ref` on the library's module vector, a constant, so the read sees every later store to it. The host registers each library by name first, in the libraries table that it passes to `gc_load_module` (4.20). A variable that the library never assigns comes in as a constant at compile time and needs no registration. A load whose library is not registered fails.

**Functions and the table.** The shared compiler gives each procedure a control-flow graph. The code generator splits each graph into **regions**: the entry block's, and one for each block that a back edge reaches or whose predecessors lie in different regions. Within a region the graph is a loop around acyclic code, so it compiles to structured Wasm (`block`, `loop`, `if`, `br_table`), with no dispatch loop. An edge to another region is a `return_call` of that region's function, with the target's parameters and the values live into it. The module fills `table_size` table slots from its `table_base`:

| Slots | Contents |
| --- | --- |
| `0 ..< functions` | Each procedure's entry, type `calls[params]` (4.15, 4.16). A closure of procedure `f` names slot `f`. The program's body is slot `root`, a procedure of no arguments. |
| `functions ..< table_size` | A resume function for each region, type `resume`. Its record holds the region function's parameters from slot `record.header_slots`. |

**Pause points.** Each region charges its work when it starts, and a region with a loop charges at every iteration, at the loop's head. A charge that would leave less than `Window.pause_at` pauses as in 4.15: it writes a record of the region's parameters, whose resume function reloads them and goes on in the region. So a loop never runs a slice past its allowance, and its values move with the segment at a collection between runs. Running out of the whole allowance or of memory stays fatal.

**Fuel.** Each charge is one unit of fuel, `PER_FUEL` (1024) units of work, as the VM charges one for a call or a jump. A charge never fails on its own: it pauses. So a host that set `pause_at` to `0` for the allowance's last slice treats a pause there as the allowance's end, unless `Window.pause_at` is `pause_now`. It calls `gc_unwind_run` and fails the run with `OutOfFuel`.

**Collections during a run.** A collection during a run (4.2) does not see Wasm locals. So before a call that may collect, compiled code stores the values that are live after the call at `sp` and raises `Window.sp` past them. After the call it lowers `Window.sp` by as many slots, reading it again, as the call may have moved the segment. Nothing moves during a run, so the locals stay valid and are not read back. If the segment has no room, the code calls `gc_stack_grow` first; if that fails, it raises as a failed call would. Values that come from constants need no slot: they are immediates, or items of the program vector, which a root holds.

The code stores values only where a call may collect, and only on that call's path:

- `gc_i_<name>`, including a spread intrinsic call (`gc_stack_spread`, then `gc_i_<name>`): the values go just below the arguments, with one check for room.
- The slow paths of inline allocations (`gc_cons`, `gc_make_box`, `gc_make_winder`, `gc_make_closure`, and `gc_i_vector` and `gc_i_make-struct`) and of inline table reads and writes (`gc_table_get_hinted`, `gc_table_set_hinted`). The fast paths store nothing.
- `gc_make_case_closure`, `gc_running`, `gc_make_coroutine` and `gc_error_irritants`.
- Each call of a native function, whose own calls may collect.
- The conses that build a list of arguments: the procedure and the values not yet in the list are kept around all of them.
- `gc_values_list`: the values it lists are on the stack, and those live after it are in the record below them.

A call stop stores nothing more: its record already holds the values live after it, and the host keeps the arguments of a host call (4.17). Exports that never collect, such as `gc_stack_grow`, `gc_capture`, `gc_set_mark`, `gc_call_target` and the reads, need nothing.

Inline allocations bump the allocation window without asking the collector, so they can use up the allocation allowance before any call collects. An allocating export that finds the allowance used (`should_collect`) therefore sets `Window.pause_at` to `pause_now` (`u64::MAX >> 1`). The next charge then pauses, and the host calls `gc_maybe_collect`. That sets a `pause_at` of `pause_now` back to `0`, and the host sets the next slice with `gc_set_pause`, as after every pause.

The loader keeps what it holds between its export calls as any host does: the program vector in a root slot, and each value that it makes and still needs after a later allocating call on the current stack (4.4).

**Loading** (`Loaded` in `ragwort-compiler`'s tests does each step with wasmtime; inside the runtime, `gc_load_module` (4.20) does them with the host's `ragwort.host_code` import):

1. Instantiate the module against the runtime's `gc` exports, the shared table and its own `env.table_base`, with `table_size` free slots from there. Keep the support module's instance (4.15).
2. Make the module vector, `gc_make_vector(slots, UNDEFINED)` or a shared one, and store the values of variables that are already defined. `Compiled.slots` is one more than the highest variable that the code uses.
3. Make the program vector, `gc_make_vector(program.constants + constants, #<void>)`, store it in a root slot `r` (4.11) that no other form uses, and store the module vector at `program.module`.
4. Store constant `i` at `program.constants + i`.
5. Call the module's `init(r)`. It returns `0` when the runtime's layout stamp differs from the one the module was compiled against, `2` when the runtime had no memory for the form's cells or for the form, `3` when root slot `r` holds no vector long enough for the code's items, and `1` after it has read the runtime's addresses and registered its sites (4.21) and its guards. The stamp check and the reads of the runtime's addresses are in one setup function per module, which the first form writes and every form's `init` calls first.
6. Make a closure of the body, `gc_make_closure(table_base + root, 0, 0)`, before any call that may move objects (4.1), since nothing else keeps the form (4.23). Enter it with `enter_0(table_base + root, closure)`, and drive the run as 4.15 says. A closure that the run returns is entered with its field `wasm_closure.func_idx` (4.14) and `enter_n`.

**One module per file.** The forms of a file can share one module, so the engine compiles a file once, not once per form. A `codegen::Builder` takes the forms in order and writes each with its final indices: its functions, region types, globals and table slots come after those of the forms before it, and the imports are written once. The builder learns which intrinsics a module calls only as the forms arrive, and Wasm numbers imports before a module's own functions. So it keeps 96 function numbers for them, or as many as the first form needs if that is more, and `finish` gives the numbers that no import took to empty functions, which nothing calls. Nothing is linked afterwards and no Wasm is read back. Each form keeps its own functions, globals, program vector and cells. For form `k`, `Linked.forms[k]` gives its `slots`, `cells`, `table_size`, `root`, counted from the module's table base, and its `init<k>` export. Inside the runtime, the back end of a load adds each form to the builder of its open module (4.20). The module is instantiated once with `Linked.table_size` slots, then steps 2 to 5 run for each form with its own `init<k>`. The forms still compile one at a time through the shared passes and the code generator, and each still gets its own program vector and `init` call at load. A single form compiled alone is a builder with one form, exported as `init`.

### 4.19 Compiled code inside an export

An export of the runtime holds the runtime while it runs, so compiled code that it ran could not call the runtime's exports. An export that runs compiled procedures, such as an expander that runs macro transformers, releases the runtime first: it keeps only the arena, in a mutation that it holds open, and asks the host to run each procedure through an import:

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host_code` | `(op: i32, a: i64, b: i64, exchange: i32) -> i32` | Does operation `op` (below) with `a` and `b`. Code that it runs, it runs until the code ends or yields. The host writes the value that the code returned, raised or yielded to the little-endian `u64` at address `exchange`, and returns `host_code.returned` (`0`), `host_code.raised` (`1`), `host_code.yielded` (`2`), or `host_code.host_yielded` (`3`) if a host call in it yielded to the host (4.9). A run can be inside another one, when a host call starts it (4.9). A failure returns a status negated: `ERR_OUT_OF_WORK` once the allowance is spent, and `ERR_INVALID_ARG` if `op` is unknown. |

| `op` | What the host does |
| --- | --- |
| `host_code.resume` (0) | Resumes the coroutine `a`, new or suspended, with the items of the list `b`: `enter_resume(a, VALUES, b)`. |
| `host_code.call` (1) | Calls the procedure `a` with the items of the list `b` on the running stack: `enter_apply(a, b)`. |
| `host_code.link` (2) | Links the form `a` of a load with the module `b` (4.20), and gives the closure of the form's body as the returned value. Runs no code of the form. |
| `host_code.close` (3) | Closes the coroutine `a`, or resets it to the procedure `b` unless that is `#f`: `enter_close(a, b)`. |
| `host_code.resume_error` (4) | Resumes the coroutine `a` by raising `b` inside it: `enter_raise_in(a, b)`. |

The host goes on with `continue_run` after each pause (4.15). If the code returned or yielded `VALUES`, the host writes `VALUES`, leaves the values where they are, from `sp` up, and calls no export before it returns. The runtime reads them there.

To call a procedure from inside its mutation, the runtime makes a coroutine of it and asks for operation `0`. It takes the first value that the procedure returned, or `#<void>` if there is none. A procedure that yields there makes the call fail with `ERR_INVALID_ARG`. At a pause, the host calls `gc_maybe_collect` first: the collector's work that is due (a minor collection, a slice of a major cycle, or a full collection once the budget is due). It moves nothing here, keeps the stacks and the roots, and clears a pause that an allocation asked for. It collects only when the export runs the code from outside its mutation, as the `gc_run_*` exports below do; in a nested mutation it does nothing. The exports that the host calls meanwhile, and those that the procedure calls, run nested in the export's mutation. A nested mutation never collects, so the values that the export holds stay where they are. What needs the arena alone (`gc_collect`, `gc_collect_minor`, `gc_collect_slice`, `gc_collect_evacuating`, `gc_trim`, `gc_init`, `gc_reset`) fails with `ERR_BUSY` until the export returns. The host must not hold anything across the call that the nested exports could need: on wasmtime, the import gets the store from its caller, and links and calls code through it as the host does outside.

`gc_call` (5.14) is such an export. It is for hosts and tests: an expander inside the runtime runs its transformers the same way.

**Running code from the host.** Four exports run code through operations `1`, `0`, `4` and `3`, for a host that calls no compiled code itself:

- `gc_run_procedure(procedure, arguments)` calls `procedure` with the items of the list `arguments` on the running stack, the main one if no compiled code runs. Such code cannot yield. A value that is no procedure, or one that does not take that many arguments, raises.
- `gc_run_coroutine(co, values)` resumes `co` with the items of the list `values`, or starts a new one with them as its arguments. It runs `co` until it yields or ends. A coroutine that cannot be resumed raises, as in `co/resume`. So does one that waits for the host inside another one that waits: the host resumes the outermost.
- `gc_run_coroutine_error(co, error)` resumes `co` by raising `error` where it yielded, so its guards see it, and runs it until it yields or ends. A new coroutine fails with `error` and runs none of its code. A coroutine that cannot be resumed raises, as in `co/resume-error` (4.17).
- `gc_run_close(co, renew)` closes `co`, or resets it to the procedure `renew` unless that is `#f` (4.17). The `after` thunks of a suspended coroutine run first. If one raises, `co` is closed or reset all the same.

Each returns a list that starts with how the code ended: `(#t value ...)` with the values that it returned, `(#nil value ...)` with the values that it yielded, `(#none value ...)` with those that a host call in it yielded to the host (4.9), or `(#f raised trace)` with the value that it raised and nothing caught. `trace` holds the calls that led to the raise, for `gc_render_error` and `gch_traceback`. It is `#f` if `raised` is an error object, which holds its own (4.21). They run from outside a mutation, so the code collects as at the top level. They fail with `ERR_TYPE` for a wrong argument, which for `gc_run_close` includes the main coroutine and one that is running, and otherwise with the status of the run. After a run that failed, such as one out of work, the coroutine is dead, and can be reset.

`gc_main_coroutine()` returns the coroutine that stands for the main program, so a host can take "which coroutine to run on" as one argument: for that coroutine it calls `gc_run_procedure(procedure, arguments)`, and for any other one `gc_run_close(co, procedure)` and then `gc_run_coroutine(co, arguments)`. That ends what a suspended coroutine was doing, so a host that wants to keep it reads `wasm_coroutine.state` first: `coroutine_state.suspended` or `coroutine_state.waiting` says that the coroutine can go on.

### 4.20 Loading source inside the runtime (`gc_load_module`)

The runtime holds the reader, the expander, the front end and the code generator, so a host can load a module from source with
no compiler of its own. `gc_load_module(name, sources, libraries, implicit)` takes:

- `name`: a string, the module's name.
- `sources`: the module's text. A string is its one file, which takes the module's name. A list of `(file-name . text)` pairs of
  strings is its files, read in that order, as one module whose definitions every file sees. Each file's name names it in
  syntax spans, warnings and errors.
- `libraries`: a table from library name strings to `Module` objects, which the module's `require`s resolve against, or `#f` for
  none. A `require` of a name that is not in the table fails the load.
- `implicit`: a list of `Module` objects whose exports the module sees without requiring them, as a language's prelude, or `()` or
  `#f` for none.

Calls of host functions in the source, `(rg/host name arg ...)` and `(rg/host/apply name arg ... list)`, compile by the declarations that the host gave with `gc_set_hosts` (4.9); a runtime given
none knows no host call.

**Compiler options.** `gc_load_module` compiles with the options in the record at `gc_compiler_options_addr()`, as it is when
the load starts. The host writes the record in place before a load, the same way from Rust or JS; it stays as written until the
next write or `gc_init`, which writes the defaults. Every setting gives code that runs the same; the settings trade compile time
for speed. The record holds four little-endian `u32` words, at the offsets of the `compiler_options.*` facts:

- `passes`: the optional passes of the compiler that run, one bit each, named by the `passes.*` facts (`passes.cp0`,
  `passes.escapes`, ... `passes.split`). The default is every bit.
- `cp0`: the parts of `cp0`, the inliner and folder, that run, named by the `cp0.*` facts (`cp0.inline`, ... `cp0.facts`,
  `cp0.own`). `cp0.own` lets it inline calls of procedures that the module itself defines, which copies their code into the
  caller. The default is every bit.
- `flags`: `compiler_options.abort_trials` makes `cp0` give up every inlining it tries, a check of the compiler. The default is 0.
- `own_inline_limit`: how much code of the module's own procedures one load may inline, in the compiler's size measure of a
  procedure: about one unit per operation, variable or constant of its body, so `(lambda (x) (+ x 1))` measures a few units.
  Each call that the compiler tries to inline counts its procedure's size, also one that it then gives up as too big, since
  that took compile time too. Once a procedure no longer fits in what is left, its calls compile as plain calls. Calls are taken
  in compile order, so the same source always inlines the same calls. `compiler_options.no_limit` (`0xFFFF_FFFF`) is the
  default and sets no limit.

With own inlining on (the default), a form that calls the module's procedures waits until every form is read, and the forms
then compile callees first, so a procedure defined after its caller is inlined too. That costs compile time on large modules.
With it off (`own_inline_limit` 0, or `cp0.own`, `cp0.inline` or `passes.cp0` clear), each form compiles as soon as it is read,
in source order. The forms run in source order either way, and a call that runs before its procedure's definition fails the
same way. A bit that names no option makes the load fail with `ERR_INVALID_ARG`. The bits and offsets are part of the ABI, and
the layout stamp (4.6) covers them.

It reads, expands and compiles the module into the runtime's own arena, then has the host link its top-level forms through
`ragwort.host_code` (4.19). So the host must define that import. It runs no form: it returns a procedure that does (below), as Lua's
`load` returns a chunk. The two parts follow different rules:

- **Reading, expanding and compiling** run with the runtime released, as 4.19 says: the runtime is busy, and nothing collects. The
  expander runs macro transformers and `for-syntax` code as compiled code in that state.
- **Linking the forms** happens from outside that mutation. The exports that the host calls run as at the top level,
  so they collect when room runs short (4.2). The module and the forms stay in a frame that a root of the runtime holds
  until the load returns. The host keeps what it holds itself, such as the `libraries` table, on the current stack or in a root slot as at
  any export call.

Memory that the load keeps outside the arena's pages, such as the text of the source, the syntax tree and the compiler's tables, is
charged to the arena's budget. So is the open module's code (below), until it is written into the arena. A runtime built for wasm also limits those charges to a fifth of the Rust heap that its memory has
room for (`RAGWORT_WASM_HEAP_MB`, 64 MiB unless the build sets it), since a compile uses a few times the charged bytes besides. So a
source too large to read or compile fails with `ERR_OUT_OF_MEMORY` before the heap runs out, and never traps.

It returns:

- `(#t . #(module procedure warnings))` when the source compiled: `module` is the new `Module` object, `procedure` runs its forms, and
  `warnings` is the list of the compile's warnings as strings, each `file:line:column: warning: message` (the warnings never fail a
  load);
- `(#nil . error)` when the source did not read, expand or compile. `error` is an error object of kind `syntax`.
  Its message says what is wrong, such as `undefined identifier`, and its irritants are the name of the file it is in, then the
  line and the column, both from 1, where the wrong part starts, then the byte offsets where the wrong part starts and ends in
  the module's source. An error that has no place, such as one of the compiler, has the
  name alone; one of the whole module, with no file of its own, is placed in the first file.

It fails with `ERR_TYPE` if `name` is not a string, `sources` is neither a string nor a proper list of pairs of strings, `libraries`
is not a table or `#f`, or `implicit` is not a proper list of `Module`s or `#f`; with `ERR_OUT_OF_WORK` when the allowance runs out
while reading, expanding or compiling, or when the host cancels a run of compile-time code at a pause (4.3); and with `ERR_OUT_OF_MEMORY` when the arena does or a form is
too large to compile.

After `ERR_OUT_OF_MEMORY` the next run or load starts with a full collection (4.1). It frees what the failed load made, and the
runtime loads again as before.

**Running the forms.** `procedure` takes no arguments. It runs the forms in order, and returns what the last one returned, or `#<void>`
if there are none. The host calls it as any procedure, on the main coroutine or on another one (4.19), where a form may yield and the
forms go on when the host resumes the coroutine. A raise that nothing catches ends the call; the forms before it have run. `module` is
only complete once the procedure returned, so the host puts it into the `libraries` table of later loads then, not while a form has
yielded. Call the procedure once: a second call runs the forms again, on the same variables.

The procedure is a closure of the support function `RunForms` with one upvalue, the list of the forms as closures. Before each form
it writes a **form record** (`record.form_slots`), whose resume is `NextForm`: the forms still to run at `record.form_rest`, the
winders of the caller at `record.form_winders`, and its delimiter at `record.form_delimiter`. A return into the record drops the form's values, unless it was the last form, and
runs the next. The record is a delimiter (4.15), so a continuation that a form captures ends with that form: called in a later form, it
runs the rest of the first form, and the load then goes on after the form that called it. Marks end with the form too.

**Reading a module's variables.** `gc_module_get(module, name)` reads the variable that `module` provides as `name`, a string, as
it is now, so it shows the `set!`s that ran since. It returns `(#t . value)`, or `#f` if the module provides no value of that name:
no such export, a macro, a compile-time variable, a struct name exported for `match` only, or a variable not defined yet. An export
that the module passes on reads the variable of the module that defines it. It charges a unit of work for each byte of the name.

**Modules of a load.** The forms that a load compiles share one module, the **open module**, written as one module per file is
(4.18), so the engine compiles a load in a few modules, not one per form. The open module is finished, and the next form starts a
new one, at four points:

- when code in it must run before the load ends: compile-time code, such as a transformer or a `define-for-syntax` value, runs as
  soon as it is compiled, so it finishes the module that it is in;
- when its code grows past 256 KiB, so the code that a load holds outside the arena stays small; finished code is a
  bytevector in the arena;
- when the next form would take it past the 96 intrinsics that a module has room for (4.18);
- when the forms are compiled, before the host links the first of them.

So a load whose forms run no code while they compile, however many there are, makes one module per 256 KiB of code, unless they call more than 96 intrinsics. Each form keeps its
own program vector, its own `init<k>` and its own place in the order of the forms: only the module is shared.

A form of an open module holds its module's **code cell** where a program value of a module of its own holds the bytes: a mutable
vector `[bytes, table_size, link]`, the same for every form of the module. `bytes` is `#f` until the module is finished and
`table_size` is the funcref-table slots of the whole module. `link` is `#f` until the host links the module, then the number that
the host gave it. The runtime and the host keep these values as they are; nothing else reads them.

The host links a form of a load for the `ragwort.host_code` operation `host_code.link` (4.19) in these steps:

1. `gc_program_code(program)` copies the form's code to the scratch buffer after a header of `program_code.bytes` bytes: four
   little-endian `u32` words, at the offsets `program_code.table_size` (the slots of the whole module), `program_code.root` (the
   form's body, from the module's table base), `program_code.init` (the form's `k`, or `program_code.none` for `init`) and
   `program_code.link` (the module's link number, or `program_code.none` before it is linked). A linked module's code is not copied.
2. `gc_program(program, module)` makes the form's program vector, which the host stores in a root slot that no other form uses.
3. If the module is not linked, the host compiles the code, instantiates it at a free range of the table, gives the module a link
   number of its own (never `program_code.none`, and never one that a dead module had) and records it with `gc_program_linked(program, link)`. Otherwise it takes
   the instance that it keeps for that number.
4. It calls the form's `init<k>` export, or `init`, with the program vector's root slot, and makes the closure of the form's body, `gc_make_closure(base + root, 0, 0)`, where `base` is the module's table base.

### 4.21 Source places: tracebacks, blame and `debug-info`

Compiled code says where it is in its source with **site entries**: immutable vectors in its program vector, four items per level
of one place, innermost first. Each level is the procedure's name (a symbol, `#f` if anonymous, `#<void>` for a top-level form), its
source (a syntax source, or a file name string), the byte offset in that source (a line for a file name string), and its arity:
`-1` for a procedure that the compiler inlined there, else `count << 1 | rest`. The last level is the function that holds the place.
The places follow the bytecode back end's position tables, so both give the same lines.

**Sites vector.** Each form has a sites vector, a constant with one item per funcref-table slot that the form fills: the entry of a
function's definition at its entry slot, the entry of a call at the resume slot of the call's continuation, and `#f` at the other
slots. The form's `init` registers it with `gc_add_sites(table_base + first_slot, slots, r, item, cells)`, so the runtime finds the entry of
any record from its resume index.

**Raise sites.** A frame that raises has no record of its own, so before a raise compiled code gives its place with
`gc_raise_site(program, item)`, after reading the last-error word, as every export call clears it: the site entry is item `item` of
its program vector `program`. The compiler makes a site entry only for a place where code raises or makes a debug request, a function's
definition and a call's continuation, and places with the same levels share one entry. A native callee (4.15) gives its place,
then its caller gives the place of the call; the runtime keeps them in that order for the next raise. A raise outside a guard, in a function that is not native, tail-calls a helper that the module's first form writes, with
the program vector, the item of its site entry (`-1` for none) and the status (`i64::MIN` to read the last-error word): the helper
reads the status, gives the site, raises and returns into the landing record, so each site holds a call, not that sequence.

**Helpers.** Work that seldom runs is in functions that all forms of a module share, so a site holds a call and not the code. The
compiler adds a helper to the module when a form first needs it, one for each number of values that its sites pass, and for an intrinsic call one for each intrinsic too. Its parameters
and its result are `i64`s. A site that would pass more than 32 values does the work in place.

| Helper | A site calls it when | Parameters |
|---|---|---|
| Intrinsic call | an operation that compiled code does inline, such as an addition, needs the runtime | the live values to keep, the arguments |
| Allocation | there is no room to allocate a pair or a closure inline | the live values to keep, then the parameters of `gc_cons` or `gc_make_closure` |
| Pause | the work left is used up (4.15) | the live values to save in the record, then the resume function's index from the table base |
| Call | the procedure is no closure that takes exactly these arguments | the procedure, the arguments |
| Host call's call | a host call answered `HOST_TAIL_CALL` (4.9) | the procedure |
| Write barrier | the stored value is an object (4.7) | the object that it is stored in, the slot's word offset from its header, the value |
| Table read | the read at the site does not find the value (4.12) | the table, the key, the address of the cell |
| Table write | the program sets a constant key of a table (4.12) | the table, the key, the value, the address of the cell |
| Table write's call | the table write helper returned `BROKEN` | the live values to keep, the table, the key, the value, the address of the cell |
| Flonum operation | the operands of `+`, `-`, `*`, `=`, `<`, `>`, `<=` or `>=` are not both fixnums or the result is none, and for every `/` of two numbers | the two operands |
| Keyed read, keyed write | the program reads, asks for or sets a key of a table that is not constant (4.12) | the table, the key, and the default or the value |
| Table length, string length | the program asks for one (4.12, 4.22) | the table or the string |
| Character | the program calls `string-ref` (4.22) | the string, the index or the cursor |
| Cursor after | the program calls `string-cursor-after` (4.22) | the cursor, the character |

A helper that keeps live values stores them at `Window.sp`, makes its runtime call, takes them off again and returns the result. The
site itself reads only records and tables with a shape. The table read helper covers the other rules of 4.12 and returns `BROKEN`
if they do not answer either. The site then calls `gc_table_get_hinted` through a helper that keeps its live values.

A flonum helper computes with flonums that are in the value word itself, and with a fixnum beside one. It gives the results of the
runtime: a product with exact `0` is exact, and an integer is compared exactly. It returns `BROKEN` for everything else, such as a boxed
flonum, an infinity or a NaN as an operand or a result, and the site then calls the intrinsic. The helpers after it in the table answer
`BROKEN` in the same way.

An operation that always calls the runtime, such as `string-append`, stores its values in place, as the extra call would cost it
about 3 ns.

**Call traces.** When an error object is raised for the first time, the runtime records its trace unless the guard that catches it
opts out (bit 31 of `gc_add_guard`'s `winders_slot`). The trace is the raise sites, then the entry of each call record from
`Window.frame` down, with a gap where a record has `record.tail`, then those of the programs that resumed the running coroutine, at
most 64 calls. `gc_error_traceback` gives it as `error-object-traceback` does: a list of `(name file line)`, with
`(#f "(...tail calls...)" #f)` for a gap. A frame that a native call ran has no record, so it shows only through the raise sites of a
raise that left it.

Any other raised value, such as a symbol or a list, has no room for a trace. The raise holds it instead, and only if the value leaves its
coroutine or the run, so catching such a value in the coroutine that raised it records nothing. If the run ends with that raise, the host gets the
trace beside the value (4.19), and `gch_traceback(raised, trace)` gives its calls in the form of `gc_error_traceback`. For a value that crosses
several coroutines, the trace starts with the calls of the first one.

A guard that has no clause for a value raises it again, and `call-with-exception-handler` always does. The calls of the first raise go
along. Bit 30 of `gc_add_guard`'s `winders_slot` asks for them, whatever the raised value is. The handler then calls `gc_caught_trace` before
anything else, keeps the result, and passes it to `gc_raise_again`. The compiler sets the bit only for a handler that can raise the value again
in this way: a guard with an `else` clause records nothing. If a clause calls `(raise e)` itself, that is a new raise with a new trace.

A host can make an error object with calls of its own: the `calls` argument of `gc_make_error_object` (5.16), in the form that
`error-object-traceback` returns. Each is `(name file line)`: a symbol or `#f`, a string or `#f`, and a line from 1 or `#f`, with
names of at most 4,096 bytes. A host gives its own calls this way, innermost first, for an error that crosses from its language
into the program. The error object shows them at once, and its first raise records the program's calls after them, still with
at most 64 in all. A line without a file is not shown.

**Blame.** An intrinsic that fails keeps its number and arguments, and a refused call its procedure and count, until the raise that
compiled code makes next; the error object then names them, as the bytecode back end's does. `gc_error_who` and
`gc_error_irritants` read them as `error-object-who` and `error-object-irritants` do. `gc_car` and `gc_cdr`, the slow paths of compiled code's
inline `car` and `cdr`, keep their blame the same way: a `car` of a value that is no pair raises an error that names `car` and
the value. A spread intrinsic call keeps the elements of its last argument as irritants, not the list: `gc_stack_spread` puts them on the stack in its place, and the intrinsic blames the arguments it got. An
intrinsic that runs for its first argument, such as `wrong-type`, is blamed on that argument when it is a symbol, or a pair
whose head is one: `(wrong-type 'cadr x)` raises an error that names `cadr` with `x` as its irritant. Library procedures
written in Scheme raise their argument faults this way.

**`debug-info` and `debug-traceback`.** Compiled code calls `gc_debug(kind, count, site)` with the request's arguments below `sp`,
as for an intrinsic. `kind` has bit 0 for `debug-traceback` and bit 1 for a request in tail position. The requests take a
fixed number of arguments: `debug/info` and `debug/traceback` in `scheme/debug` have one `case-lambda` clause for each count. `site`
is the request's entry, or `#f` for a tail request. It returns the value, or `VALUES` with the values on the stack (4.15). Level 0 of
the running program is the request itself (`"[native]"`, line `-1`); level 1 is the frame that made it at `site`, or a gap when a
tail request replaced that frame. The levels go on through the call records as a trace does, and stay in the program that the request names: the running one, or a
suspended coroutine, whose level 0 is its top record. The `f` option is refused (`out-of-range`).

### 4.23 Freeing programs

A program that nothing can run any more is garbage like any other value, for example the old version of a script that was loaded again.
The unit is the **form**. The runtime knows a form from the call of `gc_add_sites` in its `init` until it drops the form.

**What keeps a form.** After that call, the root slot of the form's program vector is **weak**: it keeps nothing alive. A form lives as long as one of
these is reachable without it:

- a procedure of the form, that is a `WasmClosure` whose `func_idx`, or a `WasmCaseClosure` whose `table_base`, is one of its table slots;
- a suspended coroutine or a continuation with a record that returns into one of its functions.

While the form lives, its program vector does too, with its constants and its module. Two forms that only keep each other are both garbage.

**When forms are dropped.** Only a full collection that can move objects (4.1) drops forms, so none is dropped while compiled code runs or a load is under
way. For each form that it drops, the runtime

- sets the root slot to `0`. A program vector never has these bits, so a host that reads `0` there knows that the form is gone;
- frees its hint cells (4.12) and forgets its guards and its sites.

**What a host does.** It needs a root slot for each form, and keeps the slot to itself as long as it does not read `0`. A linked module is dead once the slots of all its forms
read `0`. The host can then give its table slots to another module, and drop the module's instance if the engine can free it. The runtime
does not need the host to do any of this: a host that never looks loses only the table slots and the root slots.

**Moving to a new instance.** Some engines free the code of an instance only together with everything that it is linked to. Wasmtime is one: an instance lives
as long as its store. A host on such an engine can move the runtime to a new instance and leave the dead modules behind. All of the runtime's state is in its linear memory.
While no compiled code runs and no export is under way, the host

1. instantiates the same runtime module again, grows the memory of the new instance to the size of the old one and copies all of it. It does not
   call `gc_init`, which would start over. It can leave out what `gch_unused_memory()` names, as described below;
2. gives the new instance an empty function table and the host's imports, and links the support module at the slots that it had, as at the start (4.15);
3. links each module that is not dead at the table slots that it had, and calls the `init` of each form whose root slot is not `0`, with that root slot. The
   runtime replaces what it knew of the form, and frees the form's old hint cells;
4. uses the new instance from here on, and drops the old one.

The old instance is not changed, so a host that fails on the way goes on with it. Root slots, value words and addresses are the same in the new instance.

A host that calls `init` itself makes a closure of the form's body before its next call that may move objects. Until then nothing keeps the form.

**Memory that was never used.** The runtime reserves about 130 MB for the arena at the start and writes only a few of them in a small program. The rest is all 0, but on
some systems just reading it takes real memory. `gch_unused_memory()` returns the address of the record `unused_memory`, four `u32`s: the bytes from `heap` up to
`heap_end`, and from `records` up to `records_end`, were never written. The new instance has zeros there already, so the host copies everything else. The record
holds until the next call that allocates, so the host asks right before it copies.
