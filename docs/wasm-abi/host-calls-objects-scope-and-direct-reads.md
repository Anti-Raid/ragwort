# Host calls, externals, the scope and direct reads

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

### 4.5 Externals

An external is a token that the host gives to a program. It holds a kind of 15 bits and a number, a `u32`, and only the host knows what they mean. Both are in its header (4.6), so an external is one word. A program can pass it around, store it and hand it back, but cannot make one. Two externals with the same kind and number are `equal?` and the same key of a table. `(external-kind x)` gives a program the kind.

The number is one of two things:

- **Plain data**, such as an id. The runtime keeps nothing else for it, and the host needs to do nothing when it is collected.
- **An index** in a list that the host keeps, if the kind has the bit `external.indexed` (bit 14, the highest). Then the runtime tells the host which indexes are still in use.

**Marks.** The runtime keeps one bit for each index. `gc_external_marks()` gives the address of the record `external_marks`, whose address stays the same until `gc_init` or `gc_reset`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Byte address of the bits. The bit of index `n` is bit `n % 8` of the byte at `base + n / 8`. |
| `+4` | `len` | `u32` | Number of indexes that have a bit. |
| `+8` | `cycles` | `u32` | Counts the collections that have marked, minor and full ones. It wraps around. |

A full collection clears the bits when it starts to mark, and sets the bit of each index that a live external names. A minor collection does the same only for the externals made since the last collection of either kind. So the index of an external that dies young is free after the next minor collection, and that of an older one after the next full collection. Whoever makes an external sets the bit of its index: `gc_make_external` does it, and so does a host that writes the external in memory (4.7). So a host finds its free indexes like this, with no call:

1. If `cycles` is what it was the last time, nothing is new.
2. If the marking flag at `gc_marking_addr()` is not `0`, a full collection is marking, and a bit that is not set says nothing yet. Try again later.
3. Otherwise each index that the host uses and whose bit is not set is free. The host drops what it kept there and may use the index again.

A new runtime has no bits. `gc_grow_external_marks(len)` makes room for at least `len` indexes, and at least twice as many as before. It moves the bits, so read `base` again after it. The bits count against the arena's budget, twice, since the runtime keeps a copy for its minor collections.

**What an external keeps alive.** The runtime sees only the token, not the data behind it. `gch_charge(bytes, against_heap)` tells it how many bytes that is, and with negative `bytes` that the host has dropped them:

- Reported bytes make the next minor collection come sooner, as the arena's own data does. Those that the host has not given back after it make the next full collection come sooner. With `against_heap` `0` they do nothing else, and the call cannot run out of memory.
- With `against_heap` `1` they also count against the arena's limit. If they do not fit, the runtime runs a full collection and the call fails with `ERR_OUT_OF_MEMORY`. The host then drops what that collection freed, gives those bytes back and calls again.

The host gives bytes back with the same `against_heap`. A host that makes many externals should report a few bytes for each, also if there is little behind them. Otherwise a program that makes them in a loop starts few collections, and the host's list grows. The reports can be gathered: `ragwort` counts 128 bytes for each and reports every 8 KB.

### 4.9 Host calls

A script calls a function of the host with `(rg/host name arg ...)`, where `name` is a fixed symbol. A name that the host did not declare is a compile error, `no host function named <name>`, and so is a number of arguments that the function does not take. Host calls have names of their own: a primitive of the same name, which `rg/intr` finds, does not get in the way. In Rust, `ragwort::host::HostFunctions::define` adds such a function.

`(rg/host/apply name arg ... list)` calls it with the elements of `list` as the last arguments: `(rg/host/apply log "a" '("b" "c"))` does the same as `(rg/host log "a" "b" "c")`. How long the list is shows only when the call runs. Compiled code pushes the arguments and calls `gc_host_spread`, which puts the elements in the place of the list and checks their number against the declaration. A wrong number raises `arity`, as in `send: wrong number of arguments (expected 2, got 3)`, and a last argument that is not a proper list raises `improper-list`. So the host never gets a call with a number of arguments that it did not declare.

Compiled code calls a host call through imports that the host defines:

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host` / `<name>` | `(a1: i64, .., an: i64) -> (i32, i64)` | Runs the host call `<name>` on its `n` arguments, given as parameters. Only for a host call of fixed arity `n`, at most `MAX_FLAT_HOST = 8`. Returns a status and the word of the reply below. |
| `ragwort.host_call` | `(index: i32, base: i32, count: i32) -> i32` | Runs host call `index` on the `count` arguments in slots `base..base + count` of the running segment, where slot `n` is at `Window.base + n * 8`. They must be the top slots: `base + count` slots are in use below `Window.sp`. Returns a status. For any host call; compiled code uses it for an optional or rest arity, for more than 8 arguments, and for a spread call. |

A typed import takes no stores and no `Window` reads: the reply comes back as results. For `HOST_FAULT` the word is `0`. With `HOST_VALUE`, the host may leave `Window.sp` higher than it was: the code that goes on with the value sets it to its own record. The host refuses to link a module that imports a `ragwort.host` name it has no host call of that fixed arity for (`EngineError::UnknownHost`).

For `ragwort.host_call`, compiled code

stores the arguments and raises `Window.sp` as for an intrinsic (4.8). The host reads them in memory and writes the reply there, with no export call: on success it writes its reply to slot `base` and sets `Window.sp` past it. If slot `base` does not fit the segment, which only happens without arguments, the host calls `gc_stack_grow` before the call runs, while the arguments are below `sp`, since growing may collect. So compiled code reads `Window` again after the call. Host calls are numbered across the host's libraries in order, as the compiler numbers them (`ragwort_compiler::front::Callable`):

| Status | Name | The word, in slot `base` |
| --- | --- | --- |
| `0` | `HOST_VALUE` | The value of the call. |
| `1` | `HOST_RAISE` | A value to raise at the call. |
| `2` | `HOST_TAIL_CALL` | A procedure to call in place of the host call, as a tail call. Its arguments are on the stack: see below. |
| `3` | `HOST_YIELD` | None. The call yields the values on the stack to the host: see below. |
| `4` | `HOST_CO_YIELD` | None. The call yields the values on the stack to whoever resumed the coroutine, as `co/yield` does. |
| `-1` | `HOST_FAULT` | Unchanged, and `sp` too. The host writes `-(kind + 2)` to the last-error word for `gc_raise_fault`, where `kind` is a `fault_kind.*` number. |

**`HOST_TAIL_CALL`.** The host leaves the procedure and then its arguments on the stack, sets `Window.sp` past them, and writes the number of arguments to `Window.count`. The procedure goes into slot `base`. For a typed import that is the slot at `Window.sp` as compiled code left it, and the procedure is also the word that the import returns. For `(handler "hello" 3)`:

| Slot | Holds |
| --- | --- |
| `base` | `handler` |
| `base + 1` | `"hello"` |
| `base + 2` | `3` |

and `Window.count` is `2`. A closure of exactly that many parameters, up to `params_max`, gets the arguments straight from the slots. Any other procedure gets them in a list, as with `receive` (4.15). A host must not leave anything else above `base`: a script can loop through such calls, and what stays would fill the stack.

**`HOST_YIELD` and `HOST_CO_YIELD`.** The host leaves the values on the stack from slot `base` on, sets `Window.sp` past them, and writes their number to `Window.count`. There can be any number of them, also none. For `(rg/host fetch-user "ann")` whose host function yields the ticket `7`, slot `base` holds `7` and `Window.count` is `1`. Compiled code then calls `gc_coroutine_host_yield(status)`, which takes them. The coroutine waits, and what it is resumed with is the result of the host call; resuming it with an error raises that error at the call. The two differ in who gets the values:

| | `HOST_CO_YIELD` | `HOST_YIELD` |
| --- | --- | --- |
| Gets the values | whoever resumed the coroutine, a script or the host | the host that resumed the outermost coroutine |
| Waits | the coroutine | the coroutine, and each one that waits for it, up to the one that the host resumed |
| The host reads | `host_code.yielded`, if it resumed the coroutine | `host_code.host_yielded` |
| Goes on with | `co/resume`, or a resume by the host | a resume of the outermost coroutine by the host |

If a host call resumed a coroutine on the way, that host call is the host here (below). Both raise `no-coroutine` on the main coroutine, and `not-pending` if a coroutine that would wait is closing.

**Faults.** `HOST_FAULT` raises an error object that does not say where it comes from. So a host uses it only to end the run, with `out-of-memory`, `out-of-fuel` or `malformed`, which no guard catches. For any other fault it calls `gch_host_fault(index, kind)`, which makes an error object that names the host call, as in `send: wrong type of argument`, and answers with `HOST_RAISE`.

**Work.** The Rust host spends one unit of work for each host call, so that a loop of host calls runs out of fuel. It does so by lowering the counter at `gc_work_addr()`.

A host call reads immediates from their bits, and flat strings, pairs, vectors and the other objects of 4.14 in memory by the layout constants (4.6). It makes its values with the exports below. It may spend work through the counter at `gc_work_addr()`. An allocation during the call may collect (4.2), but nothing moves while compiled code runs, and the host keeps the arguments of a typed import and every value that it makes or reads on the current stack (4.4), so they stay valid until it returns.

**Host calls in source the runtime loads.** Source that the runtime compiles itself (`gc_load_module`, 4.20) names host calls like any other code, so the runtime must know them. The host gives their declarations once, with `gc_set_hosts(decls)`, after `gc_init` and before the first load: `decls` is a vector with one vector per library, in the order the host numbers them, and each library holds one vector of `host_decl.items` (5) items per host call:

| Item | Holds |
| --- | --- |
| 0 | the name, a string; a script cannot call a name of more than 4,096 characters |
| 1 | how the arity is given: `host_arity.exactly`, `range`, `at_least`, `even` or `one_of` |
| 2, 3 | the two numbers of that arity: the count; the least and the most; the least; nothing; or the bit set of counts and the least of the open end, `-1` for none |
| 4 | the flags: `host_flag.discard` lets the compiler drop a call whose result is unused, and `host_flag.reorder` lets it change the order of calls that have this flag |

The runtime keeps the declarations for the life of the instance and refuses a second call, a name that repeats an earlier one, and more than 65,536 host calls, each with `ERR_INVALID_ARG`; a malformed entry fails with `ERR_TYPE`. After a refused name, `gc_host_clash()` returns the position of its host call, counted over the entries of every library in order. Code it compiles then imports `ragwort.host` / `<name>` and calls `ragwort.host_call` by the same numbers as code the host compiled. A host gives the declarations once, right after it starts the runtime.

**Running code from a host call.** A host call may load source and run code on any coroutine that is not running, as a C function in Lua may resume another thread. It uses the exports that a host uses outside a run (4.19, 4.20):

1. It keeps the values that it still needs on the current stack (4.4) or in root slots.
2. It resumes a coroutine with `gc_run_coroutine(co, values)`. For a procedure, it makes one with `gc_make_coroutine(procedure, 0)`, or resets one with `gc_run_close(co, procedure)`. The run's entry record goes above the host's values, and the frames go on the segment of `co`. A capture stops at the start record of `co` (4.15), so no continuation holds the host call or its values.
3. The export asks for the run through `ragwort.host_code`, inside the run that called the host. The inner run sets a pause point of its own, so the host reads `Window.pause_at` before it and writes the same number back after it. Both runs share one allowance (4.3).
4. The export returns how the run ended, and the host call goes on. A coroutine that yielded with `co/yield` stays suspended, and any later host call or script can resume it. One that a host yield left waiting can be resumed by any later host call, or by the host outside a run.

For example, the host call gets `(#t 3)` if the code returned `3`, `(#nil 1 2)` if it yielded `1` and `2`, `(#none 7)` if a host call in it yielded `7` to the host, and `(#f x)` if it raised `x`.

The rules:

- The coroutine that called the host is running, and so is every coroutine that waits for that one, the main one included. The host refuses to run anything on them. `HOST_TAIL_CALL` calls a procedure on the running coroutine.
- Some code runs on the stack of the coroutine that called the host, below the host call: compile-time code of a load, and the finalizers of a coroutine that the host call closes. A yield there raises `no-coroutine`, since the host call could not wait with the coroutine.
- A run that ends for its allowance or for memory ends inside the host call. The host unwinds it (`gc_unwind_run` ends the innermost run only), and its host call then returns `HOST_FAULT`, which ends the outer run too.
- Each level holds a native frame of the host and of the engine, and an overflow of the native stack is a trap, so a host needs a limit on how deep these runs nest. `ragwort::host` allows 16 and fails with `out-of-range` past that.
- The host calls of an inner run use the same host state as the host call that waits for it, so a host must be able to lend that state while a call runs.

### 4.10 Host objects

Tables, vectors and strings whose data the host keeps are gone. A host copies the data that programs read into tables with a shape (`gch_shape_from_scratch` and `gch_shaped_table`, 5.9), vectors and strings. It leaves large or changing data on its side, behind an external (4.5) that its host functions take (4.9).

### 4.11 Host root slots

The host keeps values from one run to the next in root slots: a table of `u64` values outside the arena that the host reads and writes in memory, with no export call. `gc_root_window()` gives the address of a `RootWindow`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Byte address of slot `0`. Slot `n` is the little-endian `u64` at `base + n * 8`. |
| `+4` | `len` | `u32` | Number of slots. |

`gc_init(limit, roots)` starts with `roots` slots. `gc_grow_roots(len)` grows them to at least `len`, and at least twice as many as before; the new slots hold `()`. It moves the slots, so read `base` and `len` again after it. The window's own address stays until `gc_init` or `gc_reset`. The slots cost 8 bytes each of the arena's budget, so growing fails cleanly with `-ERR_OUT_OF_MEMORY`. It spends one unit of work per old slot.

A store into a slot needs no write barrier: every collection scans every slot, minor collections and the atomic phase of a major one alike, and an evacuation fixes them to where their values moved. So a value stored in a slot, at any time between export calls, lives until it is overwritten, and a slot read after a collection holds the value's new bits.

The root slot of a form's program vector is the exception. Once the form's `init` has registered it, the slot is weak, and a collection sets it to `0` when nothing can run the form any more (4.23).

### 4.13 Host scope

The host scope, a table of slots of its own, is gone. The host keeps the values that it holds on the current stack (4.4).

### 4.14 Host direct reads

A host reads some objects in memory. Where the table names an export, the read gives the same answer without a call, and a host may use either. The other reads have no export. An address or a value that a host read stays valid until its next call that may move objects (4.1). After that it may be stale, and the host must not use it. A value that a host reads this way is a value it holds, and it keeps it on the current stack as one an export returned (4.4).

Names are facts, objects and records of the layout JSON (4.6). An object reference `bits` is of the object type `L` when `bits & (tag_mask | type_mask << type_shift) == L.number << type_shift | object_tag`. Its header is the `u64` at `heap_base + ((bits >> index_shift) & index_mask) * 8`. The header holds the type number in `header & type_mask` and, if the type has items, their count in `header >> length_shift`. Some types keep fields in the header too (4.6). Field `f` is the word at `header + L.fields.f.offset`, and item `i` at `header + L.items.offset + 8 * i`.

Every read checks that the header's type number is `L.number` and that each word it reads is in memory. Memory that fails a check is broken: `ragwort` fails with the fault `malformed`, and never reads past the end.

| Read | How | Export |
| --- | --- | --- |
| Kind of a value | From its bits, by the rules below | None |
| Type of an object | The type number in the reference, `(bits >> type_shift) & type_mask`, against the `number` of a layout, such as `box.number`, `struct.number` or `wasm_closure.number` | None |
| Shape test | Of layout `shape` | None |
| Closure | Fields `wasm_closure.func_idx` and `wasm_closure.arity` (4.16) of a `wasm_closure`; the item count is the number of upvalues, and item `i` is upvalue `i`. A `wasm_case_closure` holds its upvalues the same way | None |
| External | Header fields `external.kind` and `external.number` (4.5) | None |
| Coroutine's state | Field `wasm_coroutine.state` of a `wasm_coroutine` (4.4) | None |
| Root slot | The word at `base + 8 * index`, with `base` from the `RootWindow` (4.11) | None |
| Inline flonum | From its bits, by the `flonum.*` facts below. Making one from an `f64` needs no export either | `gc_as_flonum`, `gc_flonum` |
| Boxed flonum | Field `boxed_flonum.value` is the `f64`'s bits | `gc_as_flonum` |
| Pair | Fields `pair.head` and `pair.tail` | `gc_car`, `gc_cdr` |
| Length of a list | Header field `pair.length` of its first pair, or 0 if the pairs do not end in `()` | None |
| Vector | `vector` or `immutable_vector`: the item count is the length; item `i` below it | `gc_vector_len`, `gc_vector_ref` |
| Inline string | Tag `inline_string_tag`; the byte count in the 4 bits at `inline_string.len_shift`; the bytes from `inline_string.bytes_shift`, little-endian | `gc_string_len`, `gc_string_byte_len`, `gc_string_to_scratch` |
| Flat string | Field `flat_string.chars`: the character count in its low `flat_string.chars_bits` bits, and the unused bytes of the last item in the 3 bits at `flat_string.unused_shift`. The bytes are the items, `8 * count - unused` of them | The same |
| Counted view | An `extern_string` whose field `extern_string.hash` has its low `extern_string.counted_bits` bits not `0`: they are the character count plus one. Field `extern_string.range` is `start << 32 \| len`, `len` in bytes | `gc_string_len`, `gc_string_byte_len` |
| Table value | The read of 4.12, through cells of the host's own from `gc_hint_cells`. A miss calls `gc_table_get_hinted`, which fills the cell | `gc_table_get` |

**Kinds.** The kind of a value is a number of the `kind.*` facts. The first rule that fits gives it:

1. `bits & fixnum_mask == 0`: `kind_of_class.fixnum`.
2. `bits & flonum_mask == flonum_mask`: `kind_of_class.flonum`.
3. The tag `bits & tag_mask` is `object_tag`: `kind_of_type.<n>`, where `n` is the type number, or `kind_types` if that is less.
4. The tag is `inline_string_tag` or `cursor_tag`: `kind_of_class.inline_string` or `kind_of_class.cursor`.
5. `bits & char_bit` is not `0`: `kind_of_class.char`.
6. Otherwise: `kind_of_constant.<n>`, where `n` is `bits >> constant_shift`, or `kind_constants` if that is less.

**Inline flonums.** A value is an inline flonum when `bits & flonum_mask == flonum_mask`. Below, `r` is `flonum.rotate`, `base` is `flonum.special_base`, `step` is `flonum.special_step`, `last` is `step * (flonum.specials - 1)`, and subtraction wraps.

- Reading: if `bits - base` is at most `last`, the double is the special one `n = (bits - base) / step`, whose `f64` bits are `flonum.special.<n>`. Otherwise its `f64` bits are `rotr(bits & !flonum_mask | (2 - (bits >> 63)), r)`.
- Making: a double whose `f64` bits `d` have `(d >> (64 - r)) & 3 == 2 - ((d >> (63 - r)) & 1)` is the word `w = rotl(d, r) | flonum_mask`, unless `w - base` is at most `last`; those doubles are boxed. The special double `flonum.special.<n>` is the word `base + n * step`. Every other double is boxed, by `gc_flonum`.

**Short strings.** A string of at most 7 bytes of UTF-8 is always an inline string, so a host makes one without an export: the bytes, little-endian, shifted left by `inline_string.bytes_shift`, with the byte count shifted left by `inline_string.len_shift` and `inline_string_tag` in the bits below. The unused bytes are zero. Longer strings come from `gc_string_from_scratch`, or several at once from `gch_strings_from_scratch` (5.4): the arena holds each text of up to 512 bytes once, as a flat string, so the runtime looks for it first. A longer text is kept outside the arena.

The text of a view without a host handle is outside the arena, out of the host's reach: `gc_string_to_scratch` copies it. Writes, allocations, and hash-table lookups stay exports, but for the allocations of 4.7.
