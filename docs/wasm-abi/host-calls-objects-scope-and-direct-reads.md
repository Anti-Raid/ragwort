# Host calls, host objects, the scope and direct reads

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

### 4.5 Externals

An external is a token that the host gives to a program. It holds a kind, a `u32`, and a number, a `u64`, and only the host knows what they mean. A program can pass it around, store it and hand it back, but cannot make one. Two externals with the same kind and number are `equal?` and the same key of a table. `(external-kind x)` gives a program the kind.

The number is one of two things:

- **Plain data**, such as an id. The runtime keeps nothing else for it, and the host needs to do nothing when it is collected.
- **An index** in a list that the host keeps, if the kind has the bit `external.indexed` (bit 31). Then the runtime tells the host which indexes are still in use.

**Marks.** The runtime keeps one bit for each index. `gc_external_marks()` gives the address of the record `external_marks`, whose address stays the same until `gc_init` or `gc_reset`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Byte address of the bits. The bit of index `n` is bit `n % 8` of the byte at `base + n / 8`. |
| `+4` | `len` | `u32` | Number of indexes that have a bit. |
| `+8` | `cycles` | `u32` | Counts the full collections that have marked. It wraps around. |

A full collection clears the bits when it starts to mark, and sets the bit of each index that a live external names. Whoever makes an external sets the bit of its index: `gc_make_external` does it, and so does a host that writes the external in memory (4.7). So a host finds its free indexes like this, with no call:

1. If `cycles` is what it was the last time, nothing is new.
2. If the marking flag at `gc_marking_addr()` is not `0`, a collection is marking, and a bit that is not set says nothing yet. Try again later.
3. Otherwise each index that the host uses and whose bit is not set is free. The host drops what it kept there and may use the index again.

A new runtime has no bits. `gc_grow_external_marks(len)` makes room for at least `len` indexes, and at least twice as many as before. It moves the bits, so read `base` again after it. The bits count against the arena's budget.

**What an external keeps alive.** The runtime sees only the token, not the data behind it. `gch_charge(bytes, against_heap)` tells it how many bytes that is, and with negative `bytes` that the host has dropped them:

- Reported bytes make the next full collection come sooner, as the arena's own data does. With `against_heap` `0` they do nothing else, and the call cannot run out of memory.
- With `against_heap` `1` they also count against the arena's limit. If they do not fit, the runtime runs a full collection and the call fails with `ERR_OUT_OF_MEMORY`. The host then drops what that collection freed, gives those bytes back and calls again.

The host gives bytes back with the same `against_heap`. A host that makes many externals should report a few bytes for each, also if there is little behind them. Otherwise a program that makes them in a loop starts no full collection, and the host's list grows. The reports can be gathered: `ragwort` counts 128 bytes for each and reports every 8 KB.

`gc_dead_handle` is not for externals. It gives back the handles of host tables, vectors and strings (4.10).

### 4.9 Host calls

A script calls a function of the host with `(rg/host name arg ...)`, where `name` is a fixed symbol. A name that the host did not declare is a compile error, `no host function named <name>`, and so is a number of arguments that the function does not take. Host calls have names of their own: a primitive of the same name, which `rg/intr` finds, does not get in the way. In Rust, `ragwort::host::HostFunction` is such a function.

Compiled code calls a host call through imports that the host defines:

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host` / `<name>` | `(a1: i64, .., an: i64) -> (i32, i64)` | Runs the host call `<name>` on its `n` arguments, given as parameters. Only for a host call of fixed arity `n`, at most `MAX_FLAT_HOST = 8`. Returns a status and the word of the reply below. |
| `ragwort.host_call` | `(index: i32, base: i32, count: i32) -> i32` | Runs host call `index` on the `count` arguments in slots `base..base + count` of the running segment, where slot `n` is at `Window.base + n * 8`. They must be the top slots: `base + count` slots are in use below `Window.sp`. Returns a status. For any host call; compiled code uses it for an optional or rest arity, for more than 8 arguments, and for a spread call. |

A typed import takes no stores and no `Window` reads: the reply comes back as results. For `HOST_FAULT` the word is `0`. The host refuses to link a module that imports a `ragwort.host` name it has no host call of that fixed arity for (`EngineError::UnknownHost`).

For `ragwort.host_call`, compiled code

stores the arguments and raises `Window.sp` as for an intrinsic (4.8). The host reads them in memory and writes the reply there, with no export call: on success it writes its reply to slot `base` and sets `Window.sp` past it. If slot `base` does not fit the segment, which only happens without arguments, the host calls `gc_stack_grow` before the call runs, while the arguments are below `sp`, since growing may collect. So compiled code reads `Window` again after the call. Host calls are numbered across the host's libraries in order, as the compiler numbers them (`ragwort_common_front::Callable`):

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

A host call reads immediates from their bits, and flat strings, pairs, vectors and the other objects of 4.14 in memory by the layout constants (4.6). It makes its values with the exports below. It may spend work through the counter at `gc_work_addr()`. An allocation during the call may collect (4.2), but nothing moves inside a step, and the host keeps the arguments of a typed import and every value that it makes or reads on the current stack (4.4), so they stay valid until it returns.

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

A table or vector that the host keeps is an external table or vector of the arena, made by `gc_make_host_table(handle, shape, writable, bytes, limit)` or `gc_make_host_vector(handle, len, writable, bytes, limit)`. `handle` is the host's number for the object, `shape` a shape for position reads or `#f`, `writable` whether programs may change it, `len` the vector's length, which is read once, `bytes` what the arena counts for it, and `limit` its cache limit, `u32::MAX` for none. The runtime takes the handle: it reports it through `gc_dead_handle` when the table or vector is collected, or at once if making it fails, so the host never frees it itself.

The table and vector exports (`gc_table_len`, `gc_table_get`, `gc_table_has`, `gc_table_set`, `gc_table_delete`, `gc_table_keys`, `gc_vector_len`, `gc_vector_ref`, `gc_vector_set`) and the intrinsics work on them as on the VM's external tables. Nothing is copied when the object is made. The runtime caches each value it reads: the host sees a key, position or index once, until a program writes it or the cache limit pushes it out. Past `limit` plain values, each new one pushes out the oldest; `0` caches none. A miss is not cached. `has` and `len` ask the host each time. The key listing is cached until the next write. A set stores the written value in the cache, a delete drops it, and a clear drops everything. A nested table or vector is always cached and does not count against the limit, so later reads give the same object. A miss asks the host through one import:

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host_object` | `(op: i32, handle: i64, exchange: i32) -> i64` | Runs operation `op` of the host object `handle`, with the exchange record at address `exchange`. Returns the answer, or a status code negated. |

The operations, the item tags and the word offsets below are `ragwort_wasm_layout::host_object`. The layout JSON gives the first two as `host_object.*`, and the exchange record as the records `host_object_exchange` and `host_object_item` (4.6). The exchange record is 14 little-endian `u64` words. Words `0..4` are the key item, `4..8` the value item and `8..12` the result item. A key or value item is `[tag, bits, text address, text length]`; its text stays where the runtime keeps it, and the host reads it there. Words `12` and `13` are the address and capacity of the buffer that the host writes the result's text to. A result item is `[tag, bits, extra, text length]`.

| Tag | Kind | Bits |
| --- | --- | --- |
| `0` | void | — |
| `1` | none | — |
| `2` | boolean | `0` or `1` |
| `3` | char | Unicode scalar value |
| `4` | integer | `i64` |
| `5` | real | `f64` bits |
| `6` | string | — (text) |
| `7` | symbol | — (name in text) |
| `8` | host table | the host's handle of a new table. `extra` is `bytes << 1 \| writable`, and word 3 is `limit << 32`. Result only. |
| `9` | host vector | as for a table, with the length in the low half of word 3. Result only. |

| `op` | Name | Items read | Answer |
| --- | --- | --- | --- |
| `0` | `TABLE_LEN` | — | Number of entries. |
| `1` | `TABLE_HAS` | key | `1` or `0`. |
| `2` | `TABLE_GET` | key | `1` with the result item, or `0` if absent. |
| `3` | `TABLE_SET` | key, value | `0`, or `1` if the host refuses the value. `-ERR_IMMUTABLE` for a read-only table. |
| `4` | `TABLE_DELETE` | key | `1` if removed, `0` if absent. `-ERR_IMMUTABLE` for a read-only table. |
| `5` | `TABLE_KEYS` | — | The number of keys. The result's text lists them, each as `tag`, `bits` and text length as words, then its text padded to a word. |
| `6` | `TABLE_GET_AT` | key (bits: position) | As `TABLE_GET` for position `position` of the table's shape, or `2` if the host reads by key only. |
| `7` | `TABLE_CLEAR` | — | `0`. `-ERR_IMMUTABLE` for a read-only table. |
| `8` | `VECTOR_GET` | key (bits: index) | `1` with the result item. `-ERR_OUT_OF_BOUNDS` past the end. |
| `9` | `VECTOR_SET` | key (bits: index), value | `0`, or `1` if the host refuses the value. `-ERR_IMMUTABLE` for a read-only vector. |
| `10` | `TAKE_TEXT` | — | Writes the text of the last result to the buffer, which the runtime grew to its length. |
| `11` | `STRING_TEXT` | — | Writes the text of the host string `handle` to the buffer, which the runtime made as long as the string. Answers the bytes written. `-ERR_INVALID_ARG` if the text does not fit. |

The result buffer holds 256 bytes. When the result's text is longer, the host keeps it, and the runtime grows the buffer and asks again with `TAKE_TEXT`. An unknown handle answers `-ERR_TYPE`. A key or written value that is not a boolean, a char, an integer, a real, a string or a symbol never reaches the host: a read answers absent and a write fails with `ERR_TYPE`, as does a value the host refuses.

The import runs inside the export's mutation. The export asks for room (4.2) before the access and never after it. If making the result still runs out of memory, the runtime collects and asks once more, so the host may see a read twice. It never sees a set, a delete or a clear twice: an export that runs out of memory after one of those fails with `ERR_OUT_OF_MEMORY`. Making a result spends the length of its text in work, and the arena counts the cache. A failed question fails the export with its status. The host must answer without calling back into the runtime.

In `ragwort::host`, an `ExternalTable` or `ExternalVector` is such an object. `Host::make_external_table` makes no table with a shape, so it answers `TABLE_GET_AT` with `2`. `Host::make_external_string` makes a host string.

**Host strings.** `gc_make_host_string(handle, bytes, chars)` makes a string of the host's text `handle`, which has `bytes` UTF-8 bytes and `chars` characters, without reading it. The arena counts `bytes` for it, and the runtime takes the handle as for a table. The length, the byte length, `eq?`, storing it and passing it on read no text, and neither does a substring of an ASCII text that is long enough to share it. The first operation that needs the characters, such as `equal?`, a search, hashing it as a table key, interning it or printing it, reads the whole text once with `STRING_TEXT` and keeps it. The read checks that the host wrote exactly `bytes` bytes of UTF-8 with `chars` characters. Otherwise it fails with `ERR_INVALID_ARG`, as does every later operation that reads the text. The string keeps its lengths, and what an operation keeps of it, such as its hash, is that of text of the same lengths. The export that read the text pays its length in work when it ends. `gc_string_host_text(s)` gives the handle of the host's text that `s` is a part of and leaves the part's byte range in the area at `gc_host_text_addr()`: the start, a `u32`, at `HOST_TEXT_START` (`+0`) and the length, a `u32`, at `HOST_TEXT_LEN` (`+4`). So the host reads its own text with one export call and no read into the runtime. The string also holds the handle in a field, so a host may find it with no export call (4.14).

### 4.11 Host root slots

The host keeps values across steps in root slots: a table of `u64` values outside the arena that the host reads and writes in memory, with no export call. `gc_root_window()` gives the address of a `RootWindow`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Byte address of slot `0`. Slot `n` is the little-endian `u64` at `base + n * 8`. |
| `+4` | `len` | `u32` | Number of slots. |

`gc_init(limit, roots)` starts with `roots` slots. `gc_grow_roots(len)` grows them to at least `len`, and at least twice as many as before; the new slots hold `()`. It moves the slots, so read `base` and `len` again after it. The window's own address stays until `gc_init` or `gc_reset`. The slots cost 8 bytes each of the arena's budget, so growing fails cleanly with `-ERR_OUT_OF_MEMORY`. It spends one unit of work per old slot.

A store into a slot needs no write barrier: every collection scans every slot, minor collections and the atomic phase of a major one alike, and an evacuation fixes them to where their values moved. So a value stored in a slot, at any time between export calls, lives until it is overwritten, and a slot read after a collection holds the value's new bits.

### 4.13 Host scope

The host scope, a table of slots of its own, is gone. The host keeps the values that it holds inside a step on the current stack (4.4).

### 4.14 Host direct reads

A host reads some objects in memory. Where the table names an export, the read gives the same answer without a call, and a host may use either. The other reads have no export. Inside a step nothing moves (4.1), so an address read in a step stays valid until the step ends; a value from another step may be stale, and the host must not read it. A value that a host reads this way is a value it holds, and it keeps it on the current stack as one an export returned (4.4).

Names are facts, objects and records of the layout JSON (4.6). An object reference `bits` is of the object type `L` when `bits & (tag_mask | type_mask << type_shift) == L.number << type_shift | object_tag`. Its header is the `u64` at `heap_base + ((bits >> index_shift) & index_mask) * 8`. The header holds the type number in `header & type_mask` and the item count in `header >> length_shift`. Field `f` is the word at `header + L.fields.f.offset`, and item `i` at `header + L.items.offset + 8 * i`.

Every read checks that the header's type number is `L.number` and that each word it reads is in memory. Memory that fails a check is broken: `ragwort` fails with the fault `malformed`, and never reads past the end.

| Read | How | Export |
| --- | --- | --- |
| Kind of a value | From its bits, by the rules below | None |
| Type of an object | The type number in the reference, `(bits >> type_shift) & type_mask`, against the `number` of a layout, such as `box.number`, `struct.number` or `wasm_closure.number` | None |
| Shape test | Of layout `shape` | None |
| Closure | Fields `wasm_closure.func_idx` and `wasm_closure.arity` (4.16) of a `wasm_closure`; the item count is the number of upvalues, and item `i` is upvalue `i`. A `wasm_case_closure` holds its upvalues the same way | None |
| External | Fields `external.kind` and `external.number` (4.5) | None |
| Coroutine's state | Field `wasm_coroutine.state` of a `wasm_coroutine` (4.4) | None |
| Root slot | The word at `base + 8 * index`, with `base` from the `RootWindow` (4.11) | None |
| Inline flonum | From its bits, by the `flonum.*` facts below. Making one from an `f64` needs no export either | `gc_as_flonum`, `gc_flonum` |
| Boxed flonum | Field `boxed_flonum.value` is the `f64`'s bits | `gc_as_flonum` |
| Pair | Fields `pair.head` and `pair.tail` | `gc_car`, `gc_cdr` |
| Vector | `vector` or `immutable_vector`: the item count is the length; item `i` below it | `gc_vector_len`, `gc_vector_ref` |
| Inline string | Tag `inline_string_tag`; the byte count in the 4 bits at `inline_string.len_shift`; the bytes from `inline_string.bytes_shift`, little-endian | `gc_string_len`, `gc_string_byte_len`, `gc_string_to_scratch` |
| Flat string | Field `flat_string.chars`: the character count in its low `flat_string.chars_bits` bits, and the unused bytes of the last item in the 3 bits at `flat_string.unused_shift`. The bytes are the items, `8 * count - unused` of them | The same |
| Counted view | An `extern_string` whose field `extern_string.hash` has its low `extern_string.counted_bits` bits not `0`: they are the character count plus one. Field `extern_string.range` is `start << 32 \| len`, `len` in bytes | `gc_string_len`, `gc_string_byte_len` |
| Host's text | An `extern_string` whose field `extern_string.host` is not `0`: it is the handle of `gc_make_host_string`, and the part is `start..start + len` of field `extern_string.range`. Anything else has no host text | `gc_string_host_text` |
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

**Short strings.** A string of at most 7 bytes of UTF-8 is always an inline string, so a host makes one without an export: the bytes, little-endian, shifted left by `inline_string.bytes_shift`, with the byte count shifted left by `inline_string.len_shift` and `inline_string_tag` in the bits below. The unused bytes are zero. Longer strings come from `gc_string_from_scratch` (5.4): the arena holds each text of up to 512 bytes once, as a flat string, so the runtime looks for it first. A longer text is kept outside the arena.

The text of a view without a host handle is outside the arena, out of the host's reach: `gc_string_to_scratch` copies it. Writes, allocations, and hash-table lookups stay exports, but for the allocations of 4.7.
