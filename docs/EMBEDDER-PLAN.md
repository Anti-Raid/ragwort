# Embedder Plan

How Ragwort gets a high-level embedding API, in nine steps. Each step below says what it is for, what exists today, what will be built, what is still open, and how to tell that it is done.

The plan was agreed on 2026-11-28. It merges the embedding work with the five points of the earlier improvement plan (benchmarks, cancellation, bytecode verification, the engine facade, hot reload).

It was revised on 2026-12-06, after host functions became intrinsic groups. `HostDef`, `host!`, `rg/host` and the host tables of modules are gone. The changes to the VM come first now: see "Order of work".

It was revised again on 2026-12-14, when host calls replaced intrinsic groups. Intrinsic groups, `derive(Group)` and embedder intrinsics are gone. An embedder declares host calls with `#[host_call]` and groups them with `#[derive(HostLibrary)]`. A host call is generic over its context, so it runs on the bytecode VM and on wasm. The `ragwort` crate takes them with `hosts!` and `Ragwort::with_hosts`. Call-then replies are dropped: `Reply::CallThen`, `Reply::TryCallThen`, `Machine::pending_call` and `Machine::answer` no longer exist, so step 5a and item 2 of step 4c describe removed code. The crate names in the tables below are the names from before the crates moved to `crates/common`, `crates/bytecode` and `crates/wasm`. The crates that are compiled into the wasm runtime are now in `runtime/`.

On 2026-12-21 the bytecode VM was deleted, and wasm is the only back end. Steps and tables below that name the VM, images or `crates/bytecode` describe removed code.

On 2026-12-23 the old host crate was deleted, with `#[host_call]`, `HostLibrary`, `HostCx` and cancel tokens. The new API will be built on `ragwort::host`.

## Decisions already made

- (Replaced on 2026-12-14 by host calls.) **The host API is fixed.** A program's host functions are the operations of an intrinsic group. A group is declared with `#[derive(Group)]` on an enum of its operations: plain Rust `fn`s and a static table. A `PrebuiltModule` lists the tables of its groups (`PrebuiltModule::intrinsics`). Host functions are not closures made at run time.
- (Replaced on 2026-12-14 by host calls.) **Host functions and the standard intrinsics are one mechanism.** An embedder's group is called as a standard group is: through one table of function pointers, with the same cost and the same treatment by the compiler.
- **State arrives as an argument.** A host function gets its state as an external reference, made with `ExternalRefs::make` and read with `ExternalRef::data::<T>`.
- **A task is a coroutine.** A runtime has one machine. A task that waits yields, and the machine is free for the next task.
- **Waiting inside a script's own coroutine behaves as in Roblox.** The wait suspends that coroutine. Its resumer gets control back at once, and the scheduler resumes the coroutine later.
- **Scheduling is cooperative.** A task runs until it waits, finishes, or runs out of fuel. No other task runs in between, so the code between two waits runs as one piece, as it does in `mlua_scheduler` and in Roblox. Tasks share the tables of their modules, and a program can rely on this when it changes them.
- **A host function suspends its caller with a reply.** It returns a yield, as it returns a value. No wrapper is needed for a function that waits.
- **No async runtime is chosen for embedders.** The base API hands the embedder a request. An optional driver uses `std::future` only. The command line is an embedder like any other, and it chooses tokio.
- **Libraries can be built at compile time.** A build script builds a set of libraries and saves it. The program includes the saved set and starts without compiling them. Building a set when the process starts stays possible.
- **There is one mechanism for prebuilt libraries.** `ragwort-prebuilt-scheme` becomes a prebuilt set that holds only Scheme's libraries. It stops being one image that an arena loads whole.
- **Host functions that are registered when the process starts are a crate of their own, later, and only if a program needs them.** The VM gets no support for them. The crate sits on the embedder API. See "Registration at run time" under step 5a. A pool of groups inside the VM was built and measured on 2026-12-06, and taken out again: it is kept in `~/rgy/late-groups`. (User, 2026-12-06.)
- **Standard libraries are crates of their own.** Each is a folder under `crates/std` that holds one `PrebuiltModule`. The `task` library is the first. A program chooses which of them its set holds.
- **Procedures made of Rust closures are dropped.** The prototype is kept outside the tree (`host.rs`). It returns only if a program must register host functions at run time.
- **The scheduler is a crate of its own, `ragwort-scheduler`, above the `ragwort` crate.** The `ragwort` crate has no queue, no timers and no loop of turns. It runs one task when the embedder resumes it, as mluau resumes a thread. The scheduler crate is built on that, as `mlua_scheduler` is built on mluau. An embedder that wants another scheduler writes one on the same interface. (User, 2026-12-06.)
- **The scheduler may depend on tokio.** It is a separate crate that an embedder can replace, so the `ragwort` crate and the libraries stay free of tokio. (User, 2026-12-06.)
- **The changes to the VM come first.** The steps that change the VM are built before the `ragwort` crate's API, which sits on top of them. See "Order of work".

## How a step is run

Every step follows the same routine.

1. Read the code that the step touches, and check the facts listed under "Today". Correct the step if a fact is wrong.
2. Settle the questions listed under "Open" with the owner, before writing code.
3. Build, with tests in `#[path]` modules.
4. Measure. A step that touches the VM compares instruction counts before and after.
5. Run the checks: the tests of the touched crates, then clippy, the docs and the full check.

## Summary

| Step | What | Crates |
|---|---|---|
| 0 | Errors of a host function that runs for what its first argument names | `vm-core`, `vm-state`, `scheme/printer` |
| 1 | Benchmarks with saved baselines | `bench/`, `cli` |
| 2 | Cancelling a running program | `vm` |
| 3 | Conversions between Rust and arena values | `ragwort` |
| 4 | The `Runtime` type and its tasks | `ragwort`, `front`, `cli` |
| 4a | A host function replies with a yield, and the host resumes a coroutine | `vm-core`, `vm` |
| 4b | Arenas that share the code of Scheme's libraries | `scheme/prebuilt`, `ragwort`, `cli` |
| 4c | Host functions that use the runtime: nested steps, host calls between steps, runtime handles | `gc-region`, `types`, `vm-core`, `vm`, `ragwort` |
| 5 | The `hosts!` macro | `ragwort`, `vm-core` |
| 5a | Replies that call a procedure and go on | `vm-core`, `vm` |
| 6 | The scheduler: the queue, timers, requests, the `task` library and the async driver | `scheduler`, `cli` |
| 7 | Bytecode verification | `vm`, `front` |
| 8 | Hot reload | `modules-core`, `compiler`, `ragwort` |

## Order of work

The steps that change the VM come first. The `ragwort` crate's API is built on them afterwards.

1. **The VM.** Steps 4a, 5a, 0, 2 and 7, in that order. All five are built. Step 4a comes first, because the waiting functions of every later step reply with a yield. Step 4a was built on 2026-12-06.
2. **The API.** Steps 3, 4, 4b, 4c, 5 and 6. They build on each other. A first version of steps 3 and 5 was built and dropped on 2026-12-10; each step lists what was decided for the next one.
3. **Hot reload.** Step 8, when it is needed.

Step 1 can be built at any point. Until it exists, a step measures with the examples of the crates it touches, such as `intrinsic_bench` of `ragwort-bytecode-vm`.

---

## Step 0: errors of a host function that runs for a procedure

**Goal.** A host function can run on behalf of a procedure that it gets as its first argument. An error that it returns should then name that procedure, not the host function.

**Today.** The error names the host function and lists the procedure as an argument. A prototype that called Rust closures through one host function named `call` reported:

```text
error: call: wrong type of argument: #<procedure double> "hi"
```

The wanted message is `double: wrong type of argument: "hi"`.

**Build.**

- An intrinsic operation gets a trait flag that says "this operation runs for the procedure in its first argument". `#[derive(Group)]` sets it like any other flag.
- `report::Operation` gets a variant for "the operation is a procedure, and it is the first of the values". `report::origin` uses it for a flagged operation.
- The values listed with the error are the procedure, then the arguments the call passed. A parameter that the call left out is not listed. The elements of a rest list are listed one by one.
- `report::decode` reports a wrong number of arguments as it does for a direct call: the procedure, what it takes, and the number given.
- The printer shows the procedure's name in front of the message when the error is displayed. `error-object-who` returns that name.

**Open.** Nothing in the tree uses the flag yet. The step is tested with a group that exists only in the tests. Its user is the crate for registration at run time (see step 5a), whose one operation runs for the entry in its first argument.

**Built (2026-12-06).** `Traits::FOR_FIRST`, for value and reply operations. `Operation::First` in a condition: the first value names the operation and is not listed. The first argument is a procedure, a symbol, or a pair whose first element is a symbol. The pair is for a host that keeps something with the name, such as the number of a function: `'(send-message . 17)`. A procedure without a name gives a message without a name. A first argument that is neither is reported as today: the error names the operation and lists every argument. `report::subject` gives the name and the listed values, and the printer, `error-object-who` and `error-object-irritants` use it. `Operation::name` now returns an `Option`. Only the paths that report an error changed, so a call costs what it did.

**Done when.** A test shows the wanted message for a named procedure, for an anonymous one, for a wrong number of arguments, and for a procedure with a rest parameter. The instruction count of a plain intrinsic call does not change.

---

## Step 1: benchmarks with saved baselines

**Goal.** One command runs every benchmark, checks each result, and says what changed since a saved baseline. Later steps use it to show that the VM did not get slower.

**Today.** Measurements are made by hand with scratch scripts. Eight benchmarks were ported from another language's suite on 2026-11-28 and checked against its results: `fib`, `loops`, `closures`, `coroutines`, `strings`, `tables`, `methods` and `callbacks`. They are not in the repository yet.

**Build.**

- A `bench/` folder with one `.rg` file for each benchmark. Each file states its expected result in its first line.
- Two more benchmarks: `structs` (construction, predicates, `match`) and `bot_event` (reading the fields of a table with a shape, matching a command, building a reply).
- A runner, as a small program of its own under `bench/`. It is not a subcommand of the `ragwort` command, which stays small. It runs each file several times, fails on a wrong result, and reports the time and the instruction count. It writes a baseline file and compares against one.
- A check that fails when a benchmark's instruction count rises by more than a set share.
- Comparisons with other languages stay outside the repository.

**Open.**

- How instructions are counted on each system. On the Mac, `/usr/bin/time -l` reports them. On a Linux machine, `perf stat` or `valgrind` would, and neither is a dependency of the workspace.
- Counts for x86-64 without an x86 machine: QEMU's user mode runs the x86-64 Linux build, and its `libinsn` plugin counts every instruction. This works in the arm64 Linux VM. It gives counts only, not cycles. Rosetta's counts are not usable.

**Done when.** The runner is the way that steps 2 to 8 report their cost, and the baseline of the day is saved.

---

## Step 2: cancelling a running program

**Goal.** The embedder can stop a program from another thread, for example when a timeout passes or the process shuts down. The check costs nothing in the instruction loop.

**Today.**

- A machine has one amount of fuel. Calls and backward jumps spend it.
- A run returns `Outcome::Paused` only when a collection step is due. There is no slice of fixed length.
- Running out of fuel is fatal: the machine is finished. It is not a pause.
- The fatal faults are `Malformed`, `OutOfMemory`, `Finished` and `OutOfFuel`. A program cannot catch them.

**Build.**

- A slice length for a machine. A run that has spent one slice returns `Outcome::Paused` and can go on. `Fuel` already has the two parts that this needs (`run` and `rest`).
- A slice is 16,384 units of fuel unless the embedder sets another length. A cancel then lands within about a quarter of a millisecond, and the cost of the pauses is too small for the benchmarks to show. The step checks both numbers.
- `CancelToken`: a shared flag that any thread can set. It uses only the standard library.
- The flag is read where a run starts and where it pauses, never inside the instruction loop. A set flag ends the machine with a new fatal fault, `Fault::Cancelled`.
- Intrinsics that spend fuel for long work, such as a search in a long string, pause at the same boundary.
- A cancelled program runs no more of its code. Its `dynamic-wind` exits run only if the host asks for it, with `Machine::unwind` and a budget of fuel for them, as after the fuel has run out. `task/cancel` is the way for a program to end a task and run its exits.

**Open.** Nothing so far.

**Done when.** A test cancels an endless loop from a second thread and the machine ends within one slice. The benchmarks of step 1 show no change for calls and loops.

**Built (2026-12-06).** `Machine::set_slice`, with `SLICE` (16,384) as the default: a run starts with one slice as its fuel for the inner loop, and the rest waits. `CancelToken` (`vm/src/cancel.rs`): a shared flag, with `cancel`, `is_cancelled` and `reset`. `Machine::set_cancel_token`. A run that starts while the flag is set fails with the fatal `Fault::Cancelled` (`cancelled`), also a run that would answer a wait or enter a coroutine. The flag stays set until `reset`. `Machine::unwind` runs the exits of the cancelled tasks, although the flag is set.

- The instruction loop did not change. A slice costs one return from a run and one entry.
- Measured: a loop benchmark of 5.3 G instructions takes 1,220 slices and 0.02% more instructions. A slice takes about 120 microseconds in that loop, so a cancel lands within that time.
- A host's resume of a coroutine and its yield back cost 12 instructions more, for the check of the flag and the slice.

---

## Step 3: conversions between Rust and arena values

**Goal.** A host function says what Rust types it takes and returns. Code that unpacks arguments by hand goes away.

**Before the step.** A value operation reads its arguments through `Operands`, and a reply operation through `HostArgs`, one value at a time. Each checks the kinds itself. The static `Value` enum and the typed handles of `ragwort::static_types` exist, and convert in both directions inside a step.

**Build.**

- `FromValue` and `IntoValue` in the `ragwort` crate, used inside a step.
- Implementations for booleans, integers, floats, strings, lists as `Vec<T>`, and the static `Value` and its handles.
- `Option<T>` is for a value that may be `#nil`: `#nil` is `None`, and any other value converts as a `T`. It does not mean an argument that the call left out.
- `MultiValue` is zero or more values. As the last parameter of a host function it takes every argument that is left, so a function with arguments that a call may leave out takes them this way. As a result it returns several values. It borrows the arguments where they are, and copies nothing.
- An implementation for a reference to the Rust data of an external reference. This is how a host function receives its state.
- Nothing is copied where a borrow will do.
  - A string argument is a `&str` that points into the arena, for the length of the call. A flat string is borrowed as it is. A rope is flattened once, and the flat string is borrowed. The rope keeps its flat copy, so a later read does not flatten it again.
  - A host function that does not need one piece of text takes a `Rope` instead, and nothing is flattened. `Rope` is a new handle in `ragwort-static-types`, and the static `Value` gets a `Rope` variant: a string that is a rope converts to it, and a flat string converts to `Value::String` as before. A `Rope` gives its length, its pieces in order as `&str`, and its flat string on request.
  - Code that takes any string matches both variants. A helper on `Value` covers the two for code that does not care which it got.
  - The bytes of a bytevector are borrowed in the same way.
  - A Rust value that is returned to a program is handed over, not copied, where the arena can hold it as external text or external bytes.
  - A host function that waits cannot keep a borrow, because its call ends before the wait does. It takes an owned copy or a handle.
- Every integer type of Rust is accepted, signed and unsigned. A number that does not fit the type is an error that names the argument.
- Only an exact integer is accepted where an integer is expected. An inexact number is an error that names the argument, even when its value is whole, such as `2.0`. The language keeps the two apart: `(equal? 2 2.0)` is false, and only `=` calls them equal. A program that has an inexact number and means an integer writes `(number->integer x)`, which drops the fraction and gives an exact integer. The error of a rejected argument says so. This holds for the integer types of Rust and for the `AnyInteger` handle.
- An `AnyInteger` handle holds an exact integer of any size, so a host function can take and return one that fits no type of Rust. It is a new handle in `ragwort-static-types`.
  - It converts in both directions with `FromValue` and `IntoValue`. It takes any exact integer, a small one too, so a function that takes an `AnyInteger` can be called with `5`.
  - It gives the number as a type of Rust if it fits, and as digits otherwise. It is made from any integer type of Rust and from digits.
  - It is not a variant of the static `Value`. `Value` keeps `Integer(i64)` for a number that fits, and a larger one is still a `Value::Number`, as today.
- A table converts in two ways. As a `Table` it is the program's own table, with nothing copied. As a `HashMap` its entries are converted one by one into a new map.
- An error type that names the argument's position and the kind that was expected. It becomes `Fault::WrongType` or `Fault::OutOfRange` with those details.
- The implementations for Rust's own types are written inside the crate, with `macro_rules!` where they repeat.
- There is no derive for an embedder's own types in this step. `#[derive(FromValue, IntoValue)]` comes once a library can declare struct types: a Rust struct then becomes a Ragwort `struct`, not a table. (User, 2026-12-10.)

**Built (2026-12-10).** The VM change: `Fault::WrongArgument(Argument)` and `Fault::ArgumentOutOfRange(Argument)` carry `Argument { position, expected, element }`, with the kinds `wrong-type` and `out-of-range`. `Fault::describe` names the argument, so a program sees `send-message: wrong type of argument 2 (expected a string): 5`. `Fault` grew from 2 to 4 bytes; `Result<Control, Fault>`, `Result<Value, Fault>` and `Exit` kept their sizes. The per-op benchmarks took 3-4.6% fewer instructions, coroutine ping and generator 1.2% more, strings 1.3% more. A 3-byte version cost fib 4.6% and was dropped.

**Built, then dropped (2026-12-10).** A first `ragwort::convert` module (`FromValue`, `IntoValue`, `Param` with holders, external vectors for returned `Vec`s, `&[T]` and then `VecRef<T>` parameters) was built and removed on the user's request; a copy is in `~/rgy/callpath-2026-12-10/before/crates__ragwort__src__convert.rs.dropped`. Reading text moved to `ragwort-static-types`: `String::text` borrows a long flat string, copies a short one into a `TextBuffer` and flattens a long rope once; `String::pieces` reads a rope without flattening it; plus `to_text`, `len`, `byte_len`, `is_rope` and `flatten`. There is no `Rope` handle yet: a rope can turn into a forward to an equal flat string when it is interned, so a handle that must hold a rope could find none.

**Decided for the next version (user, 2026-12-10).**

- Host functions are associated functions in `#[ragwort::group(name = "…")] impl`, with no `self`: groups have no state, and a host's state reaches a function as an external value. Options are `#[ragwort(name = "…", pure)]`. Arguments are a tuple, such as `(channel, text): (A, B)`, read through a `FromArgs` trait; the result is any `IntoValue`.
- Host types implement a `UserData` trait (`const NAME`), with a blanket `IntoValue` for every `T: UserData`, as mlua does. `#[derive(UserData)] #[ragwort(name = "…")]` is sugar for the trait. Parameters are `UserDataRef<T>` and `UserDataRefMut<T>` over a `RefCell<T>`; a second mutable borrow is a fault.
- `Vec<T>` is a vector and only a vector, `List<T>` a list and only a list, and `ByteVector` a bytevector; `Vec<u8>` is a vector like any other. A vector parameter that borrows is `VecRef<T>`, never `&[T]`. Proposed and not yet decided: `Vec<T>` is always a copied plain vector, and a host-only `typed-vector` kind (`TypedVec<T>`) is the zero-copy path, with type-checked stores and fuel passed to `ExternalVector::set`.
- `FromValue` and `IntoValue` are to be refined before they are built again.
- Strings have no ropes (user, 2026-12-15). Concatenation copies, and every string is one run of bytes, so `pieces`, `is_rope` and `flatten` are gone and the rope items above no longer apply. A rope type, if wanted, is a library type of its own.
- No `Rope` handle and no `Value::Rope` (user, 2026-12-11). A rope is a `RagwortString` like any other string, and `ragwort-static-types` already reads one without flattening it: `pieces`, `is_rope`, `flatten`. A host function that wants no flattening takes a `RagwortString` and reads its pieces. This replaces the `Rope` items of the build list above.
- Names (user, 2026-12-11): the traits that convert an arena value inside a step are `FromGcValue` and `IntoGcValue`. They are the raw, internal level. `FromValue` and `IntoValue` are the public level, as in mlua (user, 2026-12-11): they convert the static `Value`, have no lifetimes, and take `&Ragwort`. A blanket implementation makes every `FromValue` type a `FromGcValue` by way of `Value`, so it works as a parameter of a host function and in `Module::get`. Where this plan says `FromValue`/`IntoValue` for a conversion inside a step, read the `Gc` names.
- Every host function gets `&Ragwort` as its first parameter (step 4c), as an mlua callback gets `&Lua`.

**Decided for later (user, 2026-12-11).** Built after `FromValue` and `IntoValue`.

- **Serde.** `rg.to_value(&data)` and `rg.from_value::<T>(handle)`. The deserializer can lend `&str`s out of the arena for the length of a step.
- The first version converts in one step, with no rooting. A large structure is measured: the length of the step, peak memory, and what a collection would have freed.
- If those numbers call for it, a conversion is split across steps with a **local root stack** in `types`' root table: a push when a container opens, a truncate when it closes. The half-built tree survives the collector between steps, and the serializer reads it back from its slots after each step, because objects move. Serde nests strictly and never awaits, so the stack stays last in, first out. The stack is internal: embedders never see a local handle. Other conversions that run across steps can use it too.

**Done when.** Each conversion has a test in both directions, and a wrong argument produces a message that names its position.

---

## Step 4: the `Runtime` type and its tasks

**Goal.** One type owns what an embedder needs to run programs: the arena, the libraries, loading, and running a task. It has no queue and no timers: step 6's scheduler adds them. The command line is rewritten on top of the two, which shows that they are enough.

**Today.**

- The command line does all of this itself, in 743 lines (`cli/src/program.rs`).
- `Bundle` builds a set of libraries once. An arena loads a library when its code first requires it (`Shelf`, `Requires`).
- Scheme's own libraries come from the image of `ragwort-prebuilt-scheme`.
- A coroutine can be resumed by any resumer. `co/resume-error` raises at its yield. `co/close` runs its `dynamic-wind` exits.
- A suspended coroutine takes about 145 bytes. A machine's stack takes at least 9.2 KB.

**Build.**

The embedder's program looks like this, without a scheduler.

```rust
// Once for the process.
let libraries = Rc::new(Libraries::build(&[&SCHEME, &discord::LIBRARY], 64 << 20)?);

// Once for each program, such as one guild's bot.
let mut runtime = Runtime::new(libraries.clone(), Limits { heap: 8 << 20 })?;
let module = runtime.load("bot", source)?;
let handler = runtime.export(&module, "on-message")?;

// A task is a coroutine. Making one runs nothing.
let task = runtime.task(&handler)?;
match runtime.resume(&task, &[message])? {
    Resumed::Yielded(values) => { /* it waits: resume it later, or `resume_error` it */ }
    Resumed::Finished(values) => { /* it returned */ }
    Resumed::Raised(report) => { /* an error that nothing caught, with its trace */ }
}
```

With the scheduler of step 6, it looks like this.

```rust
let mut scheduler = Scheduler::new(runtime, Discord { client });
scheduler.spawn(&handler, &[message])?;
scheduler.run().await?;
```

- **Prebuilt sets of libraries.** This part comes first, because a runtime starts from a set.
  - `Bundle::build` does two things today: it compiles and runs each library into an image, and it turns the images into what arenas load. The two halves are split.
  - The first half gives a value that is saved as bytes: each library's name and image, and which objects of earlier images it refers to. A build script runs this half and writes the bytes to a file.
  - The second half takes the bytes and the same list of `PrebuiltModule` statics, and gives a `Bundle`. It compiles nothing. It needs the statics for the intrinsic groups. An image names each operation by its group's name and its own, and it loads only for machines whose first groups are the ones it was saved for.
  - An arena still loads a library only when its code first requires it, and arenas of one thread still share the code of a library.
  - A set is saved whole. A program's own libraries refer to objects of Scheme's libraries, so they are built in one set with them, by one build script.
  - A helper for build scripts writes the file, and a helper for programs includes it.
  - A set that was loaded from bytes is not closed. Step 5 adds libraries to it at run time, so the loader can give every object of an image by its place.
  - An embedder's libraries and their host functions live in a crate of their own, which the program's build script depends on. A build script cannot depend on its own crate. That crate is compiled twice, once for the build script. A way to build a set from the declarations of the host functions alone would avoid that. It is designed only if the build time becomes a problem.
  - `ragwort-prebuilt-scheme` is rebuilt on this: its build script saves a set of Scheme's libraries, and it gives a `Bundle`. A program with libraries of its own does not use the crate, because its own set holds Scheme's libraries too.
- **Runtime.** It owns the arena, the shelf and one machine. `load` compiles a module whose requires resolve through the libraries.
  - `eval` returns the value of a piece of source at once. It fails with an error if the source waits. A REPL, a test and a loader of settings use it. Source that may wait is run as a task.
  - The top level of a module may not wait. A required module runs while the module that requires it is compiled, and a compile cannot stop halfway. `eval` follows the same rule.
- **Tasks.** A task is a coroutine. `task` makes one from a procedure. `resume` runs it with some values until it yields, returns or raises, and `resume_error` raises a value at its yield. Both use step 4a's resume from the host. The task's own coroutines run inside it: a yield of one of them goes to its resumer, not to the embedder.
  - `resume` runs collection steps as it needs them. It returns only when the task stops.
  - A task that runs out of fuel is stopped with an error. It does not come back as paused.
  - The runtime then ends the task with `Machine::unwind` and a second, small budget of fuel: the cleanup fuel, which the embedder sets with the limits. The `dynamic-wind` exits of the task and of the coroutines that it was running get to run, and the other tasks go on afterwards. If the cleanup fuel runs out too, the runtime reports that, and the embedder should give the arena up: a task was stopped halfway, and its exits did not all run.
  - This does not undo a change that the task had half made to a shared table. A program protects such a change with `dynamic-wind`.
  - Only `dynamic-wind` exits run in the cleanup. The guards that the task had set up do not see the stop. Inside an exit, a new guard works as usual. (User, 2026-12-06.)
  - An exit is code of the program, so it can leave the cleanup, for example through a continuation. The runtime takes any result of the cleanup other than "raised, every task ended" as a failed cleanup, and stops the program as it does when the cleanup fuel runs out.
  - `close` ends a task that waits, and runs its `dynamic-wind` exits.
- **Turns.** A task gives the others a turn only where it waits. A task that must run long without a request of its own calls `task/wait` to let the others go on. A task that never waits holds the machine until its fuel is gone.
- **Host state.** A host function can reach state of the embedder that is not one of its arguments. A function such as `task/wait` or a logger has no object to take its state from.
  - The arena holds one value for each Rust type that the embedder sets, and a host function reads the value of a type through the step that it already has. The VM's loops do not change.
  - The state is plain Rust data. The collector does not look inside it, so it holds no value of the arena. A value of the arena that host functions share goes in a root slot instead.
  - The embedder sets the state between steps, through the runtime. A host function gets a shared reference, and changes the state through a `Cell` or a `RefCell` inside it.
  - The scheduler of step 6 keeps its queue and its timers this way. The `ragwort` crate knows nothing of them.
- **A yield as a reply.** Step 4a builds it in the VM. It goes to the coroutine's resumer, as `co/yield` does. A host function that waits for the embedder uses the host yield below.
- **Coroutines that have ended are used again.** A task whose coroutine has ended gives the coroutine back, and the next task takes it with `co/reset`, as `mlua_scheduler` does with its pool of threads. The step measures the time and the memory of starting a task with and without this first. It is kept only if the numbers show a gain.
- **Limits.** A memory limit for the arena, fuel for each task, the cancel token of step 2, and the number of idle coroutines that keep their stack segment (see step 4a: it trades about 1 KB a place for the cost of compacting a waiting task and copying it back).
- **The shortest wait.** Every wait and delay is raised to at least a shortest time, so a task cannot wake in a tight loop. It is 0.05 seconds unless the embedder sets another, as `mlua_scheduler` has it. The embedder sets it with the limits. The scheduler applies it, so every library that waits gets it.
- **Host yields.** A host function that waits replies with a host yield (`Reply::HostYield`). The yield goes to the embedder through every coroutine of the task, and none of them sees it: the task waits as a whole, and `resume` goes on at the call. Step 4a builds it in the VM. The deferred reply (`Reply::Defer`) is gone.
- **The command line.** It keeps folders, the REPL and images, and uses the runtime and the scheduler for the rest.

**Built (2026-12-10): the base version.** The crate moved to `crates/embedding/ragwort`. The runtime is `Ragwort`, not `Runtime`: a reference-counted handle over the arena, the libraries (`impl Into<Rc<Libraries>>`), the groups, the limits and one reused machine. Every method takes `&self`; a call while code runs fails with `Error::Busy`.

- `ModuleBuilder` describes a module: files, modules it may require by name, implicit modules and libraries, extra intrinsic groups, the printer. There is no registry of modules: a module is given to each builder that requires it.
- `ModuleBuilder::run(&ragwort)` compiles the module and runs its top level with one budget of fuel. It returns the module and the value of the last form. A `Module` exists only once its top level has run (user): there is no `Module::run`, and a failed top level leaves no module. There is no `eval` (user): the builder covers it.
- A `Module` holds its runtime weakly (user): it never keeps the arena alive. `Module::ragwort` returns `None` once the runtime is gone.
- A run out of fuel runs its `dynamic-wind` exits with the cleanup fuel. A failed cleanup poisons the runtime, and so does running out of memory anywhere, in a compile or a run (user): every later call fails with `Error::Poisoned`.
- Renamed (user, 2026-12-10): `Library` -> `PrebuiltModule`, `Libraries` -> `Bundle`, `LibraryFile` -> `ModuleFile`, `BuildError` -> `BundleError`, `scheme::LIBRARIES` -> `scheme::MODULES`, module paths `libraries` -> `bundle`. The prose of this plan still says "library" for a prebuilt module. Embedders build a bundle with `Ragwort::build_bundle(_with)`; `ModuleBuilder::allow` and `implicit_prebuilt` replace `libraries` and `implicit_library`. `ModuleBuilder::allow` and the allow-list of `Bundle::resolver` were dropped later (user, 2026-12-11): a weak boundary, since a bundle holds only what the embedder built into it.
- Root yields dropped (user, 2026-12-10), as in Lua: the machine's first task never yields. A `co/yield` there, or a host function's yield in any coroutine of a run of the first task, raises `no-coroutine` ("yield outside a coroutine") at the call, where a guard can catch it. `Machine::resume` and `Machine::raise` are gone; code that yields to the host runs in a coroutine that the host enters (`resume_coroutine`, `Machine::make_coroutine`). `Error::Waited` is gone: a top-level yield is an `Error::Raised`, and the machine stays.
- `ModuleBuilder::require` keeps a list; a `require` scans it from the end, so a later module of a name replaces an earlier one (user). A `HashMap` built per builder was measured and dropped: ~650 instructions per given module against ~115 for the scan (`examples/require_bench`; 100 given modules add 1.4% to a small compile).
- Macros: the transformers of one load share `MACRO_FUEL` (2^26). A transformer that loops fails with "macro transformer ran out of fuel" (`ExpandErrorKind::MacroOutOfFuel`, 1.25 s in a debug build). It is not tied to `Limits` yet.
- Not built yet: calls, tasks, host state.
- Built (2026-12-12): `Module::get::<T>(name)` reads what the module provides as `name`, through `FromValue`. It reads the variable as it is now. A name that is not provided, a macro, a compile-time variable and a struct name provided for `match` only fail with `Error::NotProvided`; a module whose runtime is gone fails with `Error::Dropped`.
- Built (2026-12-12): `Ragwort::cancel_token` and `set_cancel_token`, with `CancelToken` exported. A cancelled run ends with `Error::Cancelled` after its `dynamic-wind` exits ran with the cleanup fuel, as a run out of fuel does: a machine that is dropped in the middle of a run leaves its coroutines running for good. A call that starts while the flag is set fails at once, before its compile.

**Open.**

- The names of the public types, apart from `Ragwort`.

**Done when.** The command line's tests pass on the runtime, and `program.rs` is a fraction of its size. A test resumes tasks that yield from host functions, from their own coroutines and from errors, in any order. A test saves a set with a library that has a host function and requires a library of Scheme, loads it from the bytes, and runs a program on it. The memory of an empty runtime and of each waiting task is measured and written down, and so is the start time from a prebuilt set.

---

## Step 4a: a host function replies with a yield, and the host resumes a coroutine

**Goal.** A host function that waits suspends only its own coroutine. The machine goes on with other work, and no call leaves it. The requests and the `task` library of step 6 are built on this.

**Today.**

- A reply operation replies with a value, a call (`Reply::Call`), a raise or a deferral (`Reply::Defer`).
- A deferral leaves the whole machine with `Outcome::Deferred`. The host answers with `Machine::reply` or `Machine::raise`.
- `co/yield` parks the yielding coroutine: its frames stay on the stack, and a resume continues in them. A deferral parks its task the same way.

**Build.**

- A new reply, a yield with values. The coroutine that made the call is suspended, and its resumer gets the values of the yield.
- The values that the coroutine is resumed with are the value of the call. An error that is raised into it with `co/resume-error` is raised at the call.
- The coroutine parks, as it does for `co/yield`.
- Outside any coroutine that can yield, the reply is an error. The machine's root task cannot yield to a resumer. It yields to the host only through `co/yield`, as today.

- **The host resumes a coroutine.** A machine resumes a coroutine with values, or raises a value at its yield, and runs it until it yields, returns or raises. The coroutine's yield goes to the host, as the yield of a machine's first task does. Step 4's `resume` is built on this.
  - Today the host can only resume a machine's first task: `Machine::resume` after `Outcome::Yielded`. `Machine::raise` works only after a deferral.
  - A first version can restart the machine on a small procedure that calls `co/resume`. The step measures it against a resume made by the machine itself, and keeps the simpler one if the gap is small.

**Open.** Nothing so far.

**Done when.** Tests cover a yield with no value, with one and with several, a resume with values, a raise into the coroutine at the call, a yield in tail position, and the error outside a coroutine. A benchmark measures a call that yields and is resumed, beside `co/yield`. Tests resume a coroutine from the host with values and with a raise.

**Built (2026-12-06), the yield.** `Reply::Yield(list)` and `Fault::NoCoroutine` (`no-coroutine`). Zero values or one value switch to the resumer in the inner loop, as `co/yield` does. More values go through the outer loop. Tests are in `modules-core/src/tests/intrinsics.rs`. `modules-core/examples/yield_bench` counts a resume and a yield, per round: 1,705 instructions with `co/yield`, 1,599 with a host function that yields. A reply call that returns a value costs about 182.

**Built (2026-12-06), the host's resume.** `Machine::empty` makes a machine that runs nothing. `Machine::resume_coroutine`, `raise_in_coroutine` and `close_coroutine` enter a coroutine from a root task with no frames. A yield to that root task ends the run with `Outcome::Yielded`, and the machine is finished until the host enters the next coroutine. `Machine::returned` gives all the values after `Outcome::Done`. The root task is used again after a yield or a return. A resume from the host and a yield back cost 2,430 instructions. A restart on a procedure that calls `co/resume` costs 4,630, so the machine's own resume is kept.

**Built (2026-12-07), the host yield. `Reply::Defer` removed.** `Reply::HostYield(list)` hands its values to the host from any coroutine. The run ends with `Outcome::Yielded`.

- The host entered a coroutine with `resume_coroutine`. That coroutine and the coroutines down to the one that made the call wait as a chain. Their links stay, so no resumer sees the yield. The machine is finished and runs other coroutines in between.
- The host enters the chain again at its first coroutine: `resume_coroutine` gives the call its values, `raise_in_coroutine` raises at the call, and `close_coroutine` ends the coroutines innermost first and runs their `dynamic-wind` exits. A value that an exit raises is dropped there, so the others still end. One coroutine that waits by itself is closed as a suspended one is.
- Every coroutine of the chain is marked as waiting (`co/status` gives `waiting`), and keeps its state: running or being closed, never pending. So `co/resume`, `co/resume-error`, `co/close` and `co/reset` refuse each of them, and the host enters the chain only at the first one.
- A `dynamic-wind` exit can wait too. It runs while its coroutine is being closed, by another coroutine or by the host. The host's `close_coroutine` then ends with `Outcome::Yielded`: `resume_coroutine` goes on with the exit, and a second close ends the coroutine without the rest of that exit. A task's cleanup can so send a message when the task is cancelled.
- The cleanup that `Machine::unwind` runs after a stop does not wait: the call fails there with `not-pending`. That cleanup has a fuel budget of its own, and its result is the fault that stopped the run.
- In a run of the machine's first task (`Machine::start`, `restart`) there is no coroutine to leave behind. The machine waits as a whole, as after the first task's `co/yield`, and `Machine::resume` or `Machine::raise` answers the call. (Changed 2026-12-10: the call fails with `no-coroutine` instead. See step 4.) This is what `Reply::Defer` did, without the payload of Rust data: `Reply::Defer`, `Outcome::Deferred` and `Machine::reply` are removed.
- `Reply::Yield` is unchanged: it yields to the resumer. The host yield is kept apart from it, so it can be taken out again.
- Every coroutine of a waiting chain joins the idle list and is compacted as a suspended coroutine is. One more coroutine in a chain costs 152 bytes while it waits, not a stack segment of 1 KB.
- `Machine::kill_coroutine(co, fuel)` is the hard stop after a close whose exits went on waiting. It ends `co` and the coroutines that wait below it, innermost first. Their exits run on `fuel` and cannot wait, no guard sees the stop, and the run ends with `Outcome::Raised` and a cancelled condition. A scheduler closes a task, gives its cleanup a grace period, and then kills it.
- A host yield leaves the stack where it is. The coroutine stays linked to the root task, and a resume or a raise for the same coroutine goes on in place: 1,396 instructions for a resume and a yield, against 2,265 before. Any other use of the machine first takes the chain off the stack (`Machine::settle_waiting`), which costs about 3% more than before for that case. While a coroutine waits in place, its frames are roots of the collector, and no other machine can enter it.
- `Machine::host_yielded()` tells whether the last run ended with a host function's yield. Such a run and a run whose coroutine yielded by itself both end with `Outcome::Yielded`, and the coroutine's state does not tell them apart until the machine has run something else.
- Measured with several waiting tasks that the host resumes in turn: inside the idle limit a round costs about 2,340 instructions, and past it about 3,950, because each round compacts one coroutine and copies another back. A coroutine that waits two deep takes two places. So the number of idle coroutines (`Machine::set_idle_coroutines`, 4 by default, about 1 KB for each place in use) is a limit that the embedder sets, with the heap size.
- `co/try-resume` is no longer a request of the VM. It is a procedure of `scheme/coro` over `guard`, which costs nothing until a value is raised. Its guard record, the `TRIED` mark of parked tasks and their special cases are gone.

**Built (2026-12-06), cleanup after the fuel ran out.** Before, a run that ended with `Fault::OutOfFuel` left its tasks as they were for good: none of their `dynamic-wind` exits ran, and a machine that went on with other coroutines left them frozen. `Machine::unwind(fuel)` ends them with a budget of fuel of its own. It takes the task that ran and the tasks that wait for it, innermost first. Each one's frames and guards are dropped, its exits run, and it ends as failed. The run ends with `Outcome::Raised` and an out-of-fuel condition. If the budget runs out, the call fails with `OutOfFuel` again, and another call goes on with the exits that have not started. Step 2's cancel can use the same call.

---

## Step 4b: arenas that share the code of Scheme's libraries

**Goal.** Many arenas in one process share the code of Scheme's libraries, and each arena holds only its own objects. This is the largest cost of memory for a program with an arena for each guild.

**Today.** Measured on 2026-12-04 with `tenant_bench` in `ragwort-prebuilt-scheme`. The figures come from Linux with 4 KB system pages: 500 arenas, each running one small bot. Each figure is the resident memory of one arena after 2,000 events and a trim.

- `ragwort_prebuilt_scheme::load` loads the whole image of Scheme's libraries into an arena. The command line uses it (`cli/src/program.rs`).
- That copies the code of the libraries into each arena, outside the collector's pages. It costs about 414 KB of malloc memory for each arena. Such an arena holds 651 KB in all, with 16 KB pages.
- An arena that starts from a `Bundle` and a shelf shares the code. It holds 360 KB with 16 KB pages. It holds 289 KB with 4 KB pages, which are now the default.
- Two fixes for Linux are in already. The region asks for no transparent huge pages: without that, the same arena held 909 KB. The collector's pages are 4 KB, and the `pages-16k` feature of `ragwort-common-types` makes them 16 KB.
- About 204 KB of the 289 KB is live. That is the objects of the libraries that the bot loaded, its module, and its data.

**Build.**

- Step 4 turns `ragwort-prebuilt-scheme` into a prebuilt set that gives a `Bundle`. Its `load`, which loads one whole image, is then removed.
- The runtime starts each arena from the set. So every program on the runtime shares the code.
- `tenant_bench` moves onto the runtime. It keeps both of its figures: memory for each arena after loading, and after events.
- Images that a program saves with `compile -o` stay as they are. Each holds one program for one arena.

**Open.**

- Whether the objects of the libraries can be shared too. They are most of the 178 KB that an arena holds live after loading. Sharing them needs copy-on-write pages, and those conflict with the hash seed that each arena has. Nothing of this is started.

**Done when.** `ragwort_prebuilt_scheme::load` is gone. On the runtime, `tenant_bench` holds no more memory for each arena than its `--shared` mode does today: 289 KB on Linux after events and a trim.

---

## Step 4c: host functions that use the runtime

**Goal.** Every host function gets `&Ragwort` and works with handles, as an mlua callback works with `&Lua`. A host function that allocates a lot is collected while it runs. Static safety stays where it is: the collector still needs `&mut Arena`.

**Today.**

- A host function runs inside the arena step of the run. It gets `mc` through `HostContext` and its arguments as a window of the caller's registers (`HostArgs`).
- The runtime keeps the arena in `RefCell<State>`, borrowed for the whole run. A `Ragwort` method called from a host function fails with `Error::Busy`.
- `Arena::step` takes `&mut self` and does the collector's work after its body. `Arena::mutate` also takes `&mut self`. So no step can start inside another.
- `Region::words` takes `&mut self` (`gc-region`). That keeps two threads from writing the same words: `Region` is `Sync`, because memmap2's `MmapRaw` is. The fallback backing (`boxed.rs`) also needs `&mut` to turn its `u64`s into `Cell`s without `unsafe`.
- The collector moves objects and stack segments, so a `Gc` that a host function or the VM holds across a collection goes stale.
- The machine can already stop mid-run with its stack in place and continue later (`Outcome::Paused`, and `Reply::HostYield` in coroutines).

**Build.**

1. **Nested steps that never collect.**
   - `gc-region`: `Region::words(&self)`. `Region` becomes `!Sync` with a marker. The arena is `!Sync` already, so nothing in ragwort notices. `release` keeps `&mut self`, so no page is released while a view of the words is alive.
   - The fallback backing stores `Box<[Cell<u64>]>`. It is made from the lazily zeroed `Box<[u64]>` by a one-line `unsafe` cast, sound because `Cell` is `repr(transparent)`. Writing zeros into every word instead would commit the whole heap up front on the platforms that use it. (User, 2026-12-11: the `unsafe` stays in `gc-region`.) `gc-region` becomes the one crate that allows `unsafe` (`mmap.rs` and this cast), and the rule in `CLAUDE.md` says so.
   - `types`: `Arena::mutate(&self)` is a step that never collects. The collector's work that `step` does after its body moves into a method that takes `&mut self`. Every `Mutation` borrows `&Arena`, so the compiler still checks that no collection runs while a step is alive.
   - A nested step leaves the outer step's allocation window (`step_end`) as it is. An allocation that fails in a nested step fails the outer step as out of memory, which poisons the runtime as today.
   - The runtime keeps `RefCell<Arena>`. A step takes `borrow()`, so steps nest as shared borrows. The collector's work takes `borrow_mut()` after the outer step. If a step were still alive, it would fail with an error and touch nothing.
   - The machine stays in its own `RefCell`. A host function that calls a procedure directly still gets `Error::Busy`. It replies with `CallThen` instead, or awaits (see below).
2. **Host calls between steps.** For a host function that allocates a lot and should be collected while it runs.
   - `Reply::HostCall` ends the run with `Outcome::HostCall`. It is allowed in every task, including the machine's first task: the program sees no yield, so the reasons for dropping root yields do not apply. The machine waits for the answer and is not finished.
   - `Machine::pending_call(mc)` gives the operation and its arguments as a view of the caller's registers. While the task waits, they stay in the stack segment, where the task roots them. So the host reads them again in any later step, and nothing is copied or rooted for them.
   - `Machine::answer(mc, reply)` applies the host's answer with the code that applies a reply in the loop today: a value, `Raise`, `Call`, `CallThen` or `HostYield`. Faults, tracebacks and `value-count` behave as for any reply, and errors name the operation (step 0).
   - The host function runs outside any step. Its API calls open ordinary steps, and the collector works between them.
   - The time spent in the host is charged explicitly: the API gets a `charge` that takes fuel from the machine.
   - No new kind of operation. The macro writes a small reply operation that replies `HostCall`. A call costs one dispatch in the loop plus leaving and entering the machine.
3. **The runtime's handles.** `ragwort::Table`, `ragwort::RagwortString` and the rest: the handle of `ragwort::static_types` plus a weak reference to the runtime. Each method opens a step of its own: a nested one inside a host function, an ordinary one outside. They have no lifetime, drop on their own, and can be held across an `.await`. The inner handle stays reachable for code that already has a step. `ragwort.step(|mc| ..)` does bulk work in one step.
4. **Where a host function runs.** The default is the loop: cheap, with the handle API through nested steps, but nothing is collected until the step ends. `#[ragwort(outside)]` runs it between steps (item 2): each call pays for leaving and entering the machine, and the collector works while it runs. The choice is about speed only: the API is the same in both.

**Built (2026-12-11): items 1 and 2, without the runtime's part of item 1.**

- `gc-region`: `Region::words(&self)`. The `!Sync` marker sits on the mmap `Backing`, the type whose `unsafe` relies on it, and compile-time checks reject a `Sync` `Backing` or `Region`. The boxed fallback stores `Box<[Cell<u64>]>` through the one cast.
- Miri runs the `gc-region` tests: mmap and boxed backings, macOS and Linux targets, Stacked and Tree Borrows. Under `cfg(miri)` the mapping skips `MAP_NORESERVE` and `NoHugePage`, and a release frees nothing, because Miri cannot run those calls. The tests shrink their regions under Miri. The `types` tests do not fit: an arena maps at least 32 MB, and Miri, which tracks every byte, swapped past 5 GB on the four nested-step tests. `types` has no `unsafe`, so Miri would only check `gc-region` again there.
- `types`: `Arena::mutate(&self)` never collects. A depth counter, reset on unwind, makes only the outermost step set `step_end`. `begin_step` and `end_step` (`&mut self`) split `step`, which is now those two around `mutate`. A failed allocation in a nested step fails `end_step`.
- VM: `Reply::HostCall`, `Outcome::HostCall`, `Machine::pending_call`, `Machine::answer` and `Machine::charge_fuel`.
  - The run ends as a pause does, in the caller's frame, so the arguments stay in its registers. A value answer to a call that is not in tail position goes on in that frame, as a reply in the loop does, and allocates nothing. Any other answer keeps the frames on the chain, then applies the reply with the code that `CallThen`'s second operation uses (`Outer::reply_then`). Keeping them at the exit would move the stack base above the arguments.
  - After applying an answer, the run pauses if a step is due. Without that, a host that answers every call in the same step never let the collector run, and ran out of memory.
  - The second operation of a `CallThen` can reply `HostCall` too. Its arguments wait in the bottom frame.
  - An answer costs one unit of fuel, so `charge_fuel` that empties the fuel makes the answer fail with `OutOfFuel`. `unwind` cleans up, as after a cancel while the call waits.
  - While a call waits, `run`, the coroutine entries and `restart` fail with `NotPending`. Answering with `HostCall` fails with `WrongType` and leaves the call waiting.
  - The open question is settled: host calls work in the `dynamic-wind` exits that `unwind` and `kill_coroutine` run (user, 2026-12-11). The host answers before anything else runs, so the cleanup goes on where it stopped, as after a pause. A raised answer is dropped, as any value that an exit raises is. Waits stay refused there. Closing a coroutine is an ordinary run, so host calls work there too.
- Costs, from `intrinsic_bench` (instructions for each call, aligned release build, the loop subtracted): a reply operation in the loop 239; a host call answered in the same step 1,569, and in the next step 2,043 (that includes one `Arena::step`). A host yield costs 1,644 and 2,116. The benchmarks of `ab.py` are unchanged against step 6 (all within ±0.25%, except `fib` +0.7%, which flips sign between runs).
- `Reply::TryCallThen { procedure, args, then, catch, state }` (built 2026-12-11, ahead of the async functions it is for). It pushes a `Kind::TryReply` record that holds the three operation indexes, the winders of the call and the state. `Chains::catcher_in` stops at it as at a guard, and skips it when the task has left the winders of the call, as a guard in a `dynamic-wind` that is being left is skipped. The chain is cut below the record after the `after` thunks have run, and the `catch` operation runs with the state and the raised value, traced. A raise of `then` or `catch` goes past the record, and faults that stop the machine are not caught. The operation that catches can reply `HostCall` too. Benchmarks unchanged.
- The runtime split (built 2026-12-11, user asked for it before step 3). `RawRagwort` has `arena: RefCell<Arena>`, `machine: RefCell<Machine>` and `poisoned: Cell<bool>`. A call of the API holds a `Call` guard, which borrows the machine and poisons the runtime if the call panics. `RawRagwort::step` borrows the arena mutably for `begin_step`/`end_step` and shared for the body. Inside a host function, a nested step works, while running code or collecting fails with `Error::Busy` and changes nothing. `Arena::end_step` now resets the start of the step's count, so an `end_step` without `begin_step` paces by what was made since the last step. The runtime and the CLI report an `Outcome::HostCall` as an error until then.
- Nested runs (built 2026-12-11, user asked for them; this replaces the `Error::Busy` of the two items above). A call of the API made while another one runs, such as `ModuleBuilder::run` from a host function, is a nested run. `RawRagwort` keeps its idle machines in `idle: RefCell<Vec<Machine>>` and counts the calls in progress in `depth`; each call takes a machine and puts it back, so a nested run restarts a kept machine (a new one each time would fill the arena, since nothing is collected inside a run). At most four machines stay after a top-level call. A step asked for while a step is alive nests in it. A nested run, and a nested compile, get what the run around them can still pay for (`mc.work_left()` less two slices), and what they use is spent on that run's allowance; a nested run that ends out of fuel is charged one slice more, and is paid for before its exits run. The exits of all the runs of one top-level call share that call's `cleanup_fuel`. So the work of a top-level call stays within its fuel and its cleanup fuel, plus one slice for each. `Limits::depth` caps the nesting and a deeper run fails with `Error::TooDeep`; `Limits::DEPTH` is 200 in an optimized build and 8 in an unoptimized one, because a level takes about 6 KB of host stack optimized and about 146 KB unoptimized (measured on arm64 macOS). A machine that a fault left in the middle of a run is dropped, as before: only a run out of fuel can be unwound. `Error::Busy` is left for a call made while the collector works. Limits: no collection during a nested run, and no host yield through it. The audit of two machines on one arena found no VM bug; its tests are in `runtime/scheme/base/src/tests/module_tests/nested.rs`.

**Documented now, built after step 3's `FromValue` and `IntoValue` (user, 2026-12-11).**

- **Async host functions.** A host function can be an `async fn`. The macro polls its future. An `.await` on `rg.call(&procedure, args)` leaves a call request in the scope, and the macro boxes the future into an external value and replies `CallThen` with a resume operation that it writes. The resume operation hands the future the returned values and polls it again, until it is ready. The embedder writes `.await` and never sees `CallThen`.
  - The future lives across steps, so it holds only handles, never a `Gc`. The compiler checks this: the future is `'static`.
  - A call is one-shot. A continuation that enters the procedure again after the future moved on raises an error, as a one-shot continuation does. A hand-written `CallThen` stays possible for the rare function that needs more.
  - An error of the procedure unwinds past the record and drops the future. `rg.try_call(..).await` returns it as `Err` instead, through `Reply::TryCallThen`: a `CallThen` whose record also catches. That reply is the only change to the VM.
  - A function with no `.await` stays synchronous and boxes nothing.
  - An `.await` on a host future, such as a network request, yields the task to the scheduler of step 6 instead, as mlua's async functions do. So calling a script and waiting for the host look the same to the embedder.

**Open.**

- Whether a host call between steps may happen inside a `dynamic-wind` exit while a run is cancelled or a coroutine closed. Waiting is refused there today (`NotPending`). A host call does not wait, since the host answers before anything else runs, but the state of the cleanup has to survive the exit.
- The cost of each piece, measured when it is built: a nested step from a host function, and a host call between steps against one in the loop (about 170 instructions).

**Done when.** A host function in the loop reads and makes values through `&Ragwort`. An `outside` host function that allocates many times the heap limit in garbage finishes, because the collector ran during the call. Benchmarks in the loop are unchanged. The costs above are written down.

---

## Step 5: the `hosts!` macro

**Goal.** A host function is written once, with typed parameters. The macro produces everything a library needs for it.

**Today.**

- `#[derive(Group)]` declares a group on an enum of its operations. Each variant has an `#[op(..)]` or `#[reply(..)]` attribute with its name, arity and trait flags. The derive writes the static table and the functions that the machine calls for each operation. An embedder uses `ragwort::vm::Group` and writes `crate = ragwort::vm` in `#[group(..)]`.
- A host function reads its arguments one at a time and checks their kinds itself.
- A library's Scheme files define a procedure around each operation with `rg/intr`, such as `(define (coroutine? x) (rg/intr coroutine? x))` in `coro.rg`. The command line's `repl` module is written this way.

**Build.**

A declaration looks roughly like this. The exact form is settled when the step starts.

```rust
hosts! {
    library DISCORD = "discord";

    /// (channel-name channel)
    fn channel_name as "channel-name" (channel: &Channel) -> String { ... }

    /// (send-message channel text), which waits for the network.
    waiting fn send as "send-message" (channel: &Channel, text: &str) -> Request { ... }
}
```

- It expands to an enum with `#[derive(Group)]`. The arity of each operation comes from its parameter list.
- A function is impure unless it is declared `pure fn`. A pure function gets the fold flag: the compiler runs a call with constant arguments when it compiles, and makes one call of two calls with the same arguments.
- A pure function does not get the flag that lets the compiler drop or move a call. That flag is only for an operation that cannot fail. A typed host function can fail, on an argument of the wrong type at least. A call that is moved out of a `guard` fails where the guard does not see it: `symbol-interned?` did exactly that on 2026-12-07, with the flag set by mistake. A function that cannot fail declares so on its own, and only then gets the flag.
- For the whole block: the `PrebuiltModule` static.
- Arguments are unpacked with the conversions of step 3. A parameter of type `&T` reads an external reference.
- A last parameter of type `MultiValue` takes the arguments that are left, and the function's arity says "this many or more". There is no other form for an argument that a call may leave out, and no keyword argument: the language has none.
- A `waiting` function records a request and replies with a yield (step 4a), as step 6 describes.
- The Scheme procedures around the operations are not written by hand. The macro writes their source as a constant of the group, `SCHEME_WRAPPERS`: one definition for each function, such as `(define (send-message channel text) (rg/intr send-message channel text))`. A function whose last parameter is a `MultiValue` gets `rg/intr/apply` and a rest parameter. (User, 2026-12-10.)
  - The embedder decides what to do with it: list it as a file of the library, copy and change it, or write the procedures by hand. A file of the library that is written by hand provides what the library exports, so an operation can stay private.
  - It is a constant, so it can be a file in a `static` `PrebuiltModule`. The macro builds it with `concat!` from the same declaration as the group, so the two cannot drift apart. The expander gets no new form.
  - The builder of step 5a writes the same text for the functions that it registers.
- The macro also writes a small table that describes the library: for each function its name, the names of its parameters, and its doc comment. An embedder makes a reference for the writers of programs from it.
- A plain `macro_rules` macro first. A procedural macro only if the declarations need more than it can do.

**Built, then dropped (2026-12-10).** A `macro_rules!` `hosts!` macro was built and removed: the user wants no function-like macros in the API. Its replacement is the `#[ragwort::group] impl` attribute of step 3's decisions, which writes `SCHEME_WRAPPERS` and `DESCRIPTIONS` the same way. `waiting fn` comes after steps 4 and 6.

**Done when.** The `repl` module and the `task` library are declared with the macro, and a test library shows each kind of parameter, a waiting function, and a function that calls a procedure and goes on (step 5a).

---

## Step 5a: replies that call a procedure and go on

**Goal.** A host function can call a procedure and use its results. A program that learns its host functions only when it starts can register them then, and they behave as static ones do.

**Today.**

- `Reply::Call` calls a procedure in place of the host function: the procedure's results are the results of the call. The host function cannot go on after it.
- The groups of a machine are static: `Groups` is a list of `&'static IntrinsicTable`, and `#[derive(Group)]` makes the tables. Each operation's functions are chosen by the compiler for that operation.

**Build.**

- **Calling and going on.** A host function replies with the procedure, its arguments, an operation of the same group to go on with, and one value of the arena as its state. This is new in the VM.
  - The procedure runs as an ordinary call, so it can wait, raise, and be captured in a continuation. The call sits on a record of the VM, which tracebacks leave out.
  - When the procedure returns, the VM calls the second operation with the state and the results. Its reply can be a value, or another reply of this kind: a sort calls its comparator as often as it needs.
  - A continuation that is entered again inside the procedure runs the second operation again. So what it needs is in the state value, which the collector sees, and not in Rust data that it changes.
  - Each call of the procedure leaves the instruction loop and comes back. A loop that is written in ragwort is faster, where one will do.
  - Errors of such an operation name the procedure (step 0).
**Open.** Nothing so far.

**Registration at run time (not a step: an optional crate, later).** A program that learns the names of its host functions only when it starts can register them without support from the VM. A crate on top of the embedder API does this:

- One declared group with one operation that means "call entry N", in a plain form and in a form with the flags of a pure function. The entry is the first argument.
- A table of plain `fn`s that the crate fills when the program starts. It is host state of the runtime (step 4), so the runtime owns it and frees it. One function can serve many entries: it is called with the entry's number.
- A wrapper procedure for each function, written by the crate as source and loaded as a module: `(define (send-message channel text) (rg/intr host-call entry channel text))`. The wrapper has the real parameters, so a call with a wrong number of arguments fails as for any procedure. A pure function's wrapper uses the pure form, which has the fold flag only (see step 5), so the compiler folds and merges its calls.
- An error names the function, through step 0's flag. The entry in the first argument is a constant pair of the name and the number, such as `'(send-message . 17)`. The operation reads the number from it, so no call looks a function up by name.
- The wrappers are compiled for each arena, unless the crate saves them once as an image.

A pool of groups inside the VM was built first and taken out (`~/rgy/late-groups`): 64 groups and 512 operations in static cells, with an entry function for each place. A call cost 119 instructions against 57 for a declared operation, a binary that used it grew by 430 KB, and libraries of such groups would have needed the same machinery again.

**Built (2026-12-06), calling and going on.** `Reply::CallThen { procedure, args, then, state }`. `then` is the number of the second operation in its group. The call is made in the outer loop, on a record of kind `Kind::Reply` (`vm/src/replies.rs`). The second operation gets the state and then the returned values as its arguments. Its reply can be any reply: a value, a call, a raise, a yield, a deferral, or another `CallThen`.

- A fault of the second operation names the operation that the program called, and lists the values that the procedure returned. A wrong number of returned values is `value-count`.
- A fault that happens when the host's answer returns to a record is now raised in the program. Before, `Machine::reply` and `Machine::resume` gave it to the host as a bare fault.
- One call of the procedure and going on costs 1,810 instructions (`yield_bench each`).

**Done when.** A test calls a procedure many times from a host function and goes on after each call, also when the procedure waits.

---

## Step 6: the scheduler

**Goal.** A crate of its own, `ragwort-scheduler`, runs many tasks of one runtime: a queue of ready tasks, timers, waiting host functions, the `task` library, and an async driver. The `ragwort` crate does not depend on it. It uses only the public interface of the `ragwort` crate, so an embedder could write another.

**Today.** Nothing. Step 4 gives `Runtime::resume`, which is enough to build this.

**Build.**

- **Spawning and running.** `spawn` makes a task and queues it. `run` is an `async fn`: it resumes ready tasks, waits for timers and requests, and returns when no task is left. There is no loop of turns for the embedder to write.
- **Requests.** A host function that waits does two things: it records a request for the running task with the scheduler, through host state, and it replies with a yield of no values. The request is recorded and not yielded, because the resumer can be the program's own code, which must not get it.
  - The embedder answers requests through a trait that it implements, with an `async fn` that takes a request and gives an answer or an error. `Discord { client }` in step 4's example is such a type.
  - An answer resumes the task with a value. An error resumes it with `co/resume-error`, so the call raises at the script's own line.
- **What a library can ask of the scheduler.** It offers host functions three public functions. Each takes the step of the call. They follow `mlua_scheduler`, whose interface is: wait, defer, delay, run an async call, cancel.
  - Resume a coroutine with some values, at a time or as soon as the scheduler can. This one function covers a wait (the running coroutine, at a time), a delay (a new coroutine, at a time) and a defer (a new coroutine, soon).
  - Record a request of a coroutine for the embedder.
  - Cancel a coroutine. Its timers and its request are dropped with it.
  - The queues are in an object of the arena that the scheduler keeps in a root slot, so the collector sees the coroutines in them. Host state holds only plain data, such as the deadlines.
  - To a program, a task is its coroutine. `task/spawn` returns it and `task/cancel` takes it. There is no new kind of object.
- **The `task` library.** `task/spawn`, `task/defer`, `task/delay`, `task/wait` and `task/cancel`, in the scheduler crate. They behave as those of Roblox and of `mlua_scheduler` do:
  - `task/spawn` runs the new task at once, inside the caller, until it first waits or ends. It needs no host function: it makes a coroutine and resumes it.
    - Until its first wait, the new task runs in the caller's turn and spends the caller's fuel. Fuel is a budget for one turn: everything that runs between two returns to the host. If it runs out there, the cleanup ends both tasks, because the caller waits inside the spawn and has no fuel left either.
    - A task that is started with `task/defer` runs in a turn of its own, with fuel of its own. A fuel-out there ends only that task.
  - `task/defer` runs the new task soon, after the caller has gone on.
  - `task/delay` runs it after a time.
  - `task/wait` suspends the caller for a time, and returns the time that passed.
  - `task/spawn`, `task/defer` and `task/delay` take a procedure or a coroutine that exists, and return the coroutine.
  - A program that wants tasks names the library in its set, as it names any library.
- **The shortest wait.** Every wait and delay is raised to at least a shortest time, so a task cannot wake in a tight loop. It is 0.05 seconds unless the embedder sets another, as `mlua_scheduler` has it.
- **Time.** The scheduler uses tokio's clock and timers. A test pauses tokio's clock and moves it forward (`tokio::time::pause`), so it needs no clock of its own.
- **The async driver.** It runs on tokio's runtime of one thread, inside a `LocalSet`, because the arena is not `Send`.
  - Each request runs as a local tokio task (`spawn_local`). When it ends, it sends the waiting task and the answer to the scheduler through a channel.
  - `run` waits on that channel and on the next timer, and resumes the tasks that they wake.
  - A local tokio task allocates once for each request. That is small beside the wait that the request stands for. The step measures it.
  - Dropping the future that `run` returns cancels the running task through the token of step 2, and aborts the requests' tokio tasks.
- **The command line** offers the `task` library and runs the scheduler.

**Open.** Nothing so far.

**Done when.** A test runs many tasks that wait on timers and on requests, with a clock of its own. A test shows that a task which changes a shared table in several steps is never seen halfway by another task. The command line runs a program whose tasks wait on timers.

---

## Step 7: bytecode verification

**Goal.** Bytecode that did not come from the compiler of the same build cannot make the VM misbehave. It is checked once, when it is loaded.

**Today.**

- An image loads only with the stamp of the build that made it, and with a matching checksum. Past those two checks, the loader trusts the image.
- The instruction loop checks some properties on every run and raises `Fault::Malformed`.

**Build.**

- A `verify` module in the VM, with one function that checks a `Bytecode` object:
  - Every jump lands inside the code, and the code cannot run off its end.
  - Every register is inside the frame's window, and a call's base is above the frame's link.
  - Every index into constants, captured values, module slots, hints and the machine's intrinsic operations exists.
  - Every call of a core intrinsic, an intrinsic operation or a request has a number of arguments that the operation takes. A value operation is never called by a reply instruction, and a reply operation never by a value instruction.
- The image loader verifies each `Bytecode` of an image that it loads from a file. It does not verify a prebuilt set that is part of the program: the stamp says that the same build made it.
- A fuzz target for the verifier: code that passes it must never reach `Fault::Malformed`. The target is a crate outside the workspace, with a lock file of its own, so the workspace gets no new dependency.
- The compiler verifies its own output in tests.
- A list of the `Fault::Malformed` checks that verified code can no longer reach. Removing any of them is a separate decision, made with the benchmarks.

**Open.**

- The instruction set must be read again when the step starts. The list above is from the improvement plan and may not match every instruction.

**Done when.** A test for each kind of bad instruction is rejected, and a damaged image fails at load with a clear error.

**Built (2026-12-08).** The `ragwort-bytecode-verify` crate checks the compiler's output. Its `verify` feature is on in all tests, and it rejected none of the 676 compiles of the corpus. Checking at load time was judged unneeded.

---

## Step 8: hot reload

**Goal.** A program's module is replaced while the program runs. Its state stays, and procedures that are already held by other code run the new version.

**Today.**

- A module keeps its top-level variables in numbered slots, with a list of their names.
- A closure refers to its code through a field that can be set.
- The compiler inlines small procedures across modules. Code that inlined an old body would not see a new one.

**Build.**

- A module can be marked as one that may be reloaded. Other modules do not inline its procedures.
- A reload compiles the new source completely before it changes anything. An error leaves the running module as it was.
- The new code is compiled against the old module's slots. A name that exists keeps its slot. A new name gets a new slot. A name that is gone becomes undefined.
- A slot that held a procedure, and gets a procedure with the same captured variables, has the code of the old closure replaced. Everything that holds that closure runs the new code.
- A slot that held data keeps its value.
- `Runtime::reload` does this for one module.

**Open.**

- What happens to macros and struct types that the module provides, and to modules that were compiled against them.
- What happens to a task that is suspended inside a procedure whose code is replaced.
- How a module says which of its data is reset on reload.
- Whether a module loaded from a library or an image can be reloaded.

**Done when.** A test reloads a module while a table holds one of its procedures and a counter in the module is above zero. The procedure runs the new code, and the counter keeps its value. A reload with an error changes nothing.

---

## Not in this plan

- **Tasks that take turns without waiting.** A scheduler could put a task aside after a slice and run another. That was in the plan for a day and was taken out. A task could then be stopped halfway through a change to a table that another task reads, at a point that the program did not choose, and programs written for `mlua_scheduler` rely on that not happening. It would also need the VM to suspend a task with every coroutine that it has resumed. If it returns, it is a choice that a program makes for itself, and not what every program gets.
- **`#[derive(ExternalTable)]`.** It follows step 5, when the shape of host data is clearer.
- **Host procedures made of closures.** See "Decisions already made". If they return, host state gives them a simpler form than the prototype had:
  - The closures live in a registry that is host state. A procedure is an ordinary closure of the VM over a number that names its entry. There is no new kind of object, no value that the embedder must keep alive, and nothing that is frozen in the arena.
  - Arenas can share one registry, so a registered function costs an arena one small closure.
  - A closure lives as long as its registry. That suits an API that is registered once. It does not suit a callback that is made and dropped, which a static host function over an external reference covers.
  - The errors of such a procedure still need step 0, and the compiler still knows nothing about it.
  - Step 5 covers registration at run time without closures, so this form is needed only for a function that must own data of its own.
- **A second language.** The plan does not depend on it and does not prevent it.
- **A C API in the style of Lua's.** Maybe later (user, 2026-12-11). Step 4c prepares it: every `rg_*` call opens a step, nested inside a C host function that runs in the loop, so cheap C functions need no exit from the machine. Handles are slot numbers, usable as C indexes. A C function calls a script through a `callk`-style continuation over `CallThen`, never by entering the machine again. The crate needs `unsafe` for `extern "C"` and raw pointers, which is a new exception for the owner to approve. Errors are return codes, and every entry catches panics.
