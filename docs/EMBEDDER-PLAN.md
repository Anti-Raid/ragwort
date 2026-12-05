# Embedder Plan

How Ragwort gets a high-level embedding API, in nine steps. Each step below says what it is for, what exists today, what will be built, what is still open, and how to tell that it is done.

The plan was agreed on 2026-11-28. It merges the embedding work with the five points of the earlier improvement plan (benchmarks, cancellation, bytecode verification, the engine facade, hot reload).

## Decisions already made

- **The host API is fixed.** A program's host functions are plain Rust `fn`s in a static table, packaged in a `Library`. They are not closures made at run time.
- **State arrives as an argument.** A host function gets its state as an external reference, made with `ExternalRefs::make` and read with `ExternalRef::data::<T>`.
- **A task is a coroutine.** A runtime has one machine. A task that waits yields, and the machine is free for the next task.
- **Waiting inside a script's own coroutine behaves as in Roblox.** The wait suspends that coroutine. Its resumer gets control back at once, and the scheduler resumes the coroutine later.
- **Scheduling is cooperative.** A task runs until it waits, finishes, or runs out of fuel. No other task runs in between, so the code between two waits runs as one piece, as it does in `mlua_scheduler` and in Roblox. Tasks share the tables of their modules, and a program can rely on this when it changes them.
- **A host function suspends its caller with a reply.** It returns a yield, as it returns a value. No wrapper is needed for a function that waits.
- **No async runtime is chosen for embedders.** The base API hands the embedder a request. An optional driver uses `std::future` only. The command line is an embedder like any other, and it chooses tokio.
- **Libraries can be built at compile time.** A build script builds a set of libraries and saves it. The program includes the saved set and starts without compiling them. Building a set when the process starts stays possible.
- **There is one mechanism for prebuilt libraries.** `ragwort-prebuilt-scheme` becomes a prebuilt set that holds only Scheme's libraries. It stops being one image that an arena loads whole.
- **Host functions can also be registered when the process starts.** They are plain functions in a table that is made then, not closures. The compiler knows them as it knows a static one.
- **Standard libraries are crates of their own.** Each is a folder under `crates/std` that holds one `Library`. The `task` library is the first. A program chooses which of them its set holds.
- **Procedures made of Rust closures are dropped.** The prototype is kept outside the tree (`host.rs`). It returns only if a program must register host functions at run time.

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
| 0 | Errors of a host function that runs for a procedure | `vm`, `scheme/printer` |
| 1 | Benchmarks with saved baselines | `bench/`, `cli` |
| 2 | Cancelling a running program | `vm` |
| 3 | Conversions between Rust and arena values | `ragwort` |
| 4 | The `Runtime` type, tasks and timers | `ragwort`, `std/task`, `cli` |
| 4b | Arenas that share the code of Scheme's libraries | `scheme/prebuilt`, `ragwort`, `cli` |
| 5 | The `hosts!` macro, and host functions registered at run time | `ragwort`, `native`, `vm` |
| 6 | An async driver | `ragwort` |
| 7 | Bytecode verification | `vm`, `modules-core` |
| 8 | Hot reload | `modules-core`, `compiler`, `ragwort` |

Steps 0 to 2 are small and independent. Steps 3 to 6 build on each other. Steps 7 and 8 can move earlier if they become urgent.

---

## Step 0: errors of a host function that runs for a procedure

**Goal.** A host function can run on behalf of a procedure that it gets as its first argument. An error that it returns should then name that procedure, not the host function.

**Today.** The error names the host function and lists the procedure as an argument. A prototype that called Rust closures through one host function named `call` reported:

```text
error: call: wrong type of argument: #<procedure double> "hi"
```

The wanted message is `double: wrong type of argument: "hi"`.

**Build.**

- `HostDef` gets a flag that says "this function runs for the procedure in its first argument". The `host!` macro leaves it off. A `const` method turns it on.
- `report::Operation` gets a variant for "the operation is a procedure, and it is the first of the values". `report::origin` uses it for a flagged host function.
- The values listed with the error are the procedure, then the arguments the call passed. A parameter that the call left out is not listed. The elements of a rest list are listed one by one.
- `report::decode` reports a wrong number of arguments as it does for a direct call: the procedure, what it takes, and the number given.
- The printer shows the procedure's name in front of the message when the error is displayed. `error-object-who` returns that name.

**Open.** Nothing in the tree uses the flag once the closure prototype is gone. The step is tested with a host function that exists only in the tests.

**Done when.** A test shows the wanted message for a named procedure, for an anonymous one, for a wrong number of arguments, and for a procedure with a rest parameter. The instruction count of a plain host call does not change.

---

## Step 1: benchmarks with saved baselines

**Goal.** One command runs every benchmark, checks each result, and says what changed since a saved baseline. Later steps use it to show that the VM did not get slower.

**Today.** Measurements are made by hand with scratch scripts. Eight benchmarks were ported from another language's suite on 2026-11-28 and checked against its results: `fib`, `loops`, `closures`, `coroutines`, `strings`, `tables`, `methods` and `callbacks`. They are not in the repository yet.

**Build.**

- A `bench/` folder with one `.rg` file for each benchmark. Each file states its expected result in its first line.
- Two more benchmarks: `structs` (construction, predicates, `match`) and `bot_event` (reading the fields of an external table, matching a command, building a reply).
- A runner, as a small program of its own under `bench/`. It is not a subcommand of the `ragwort` command, which stays small. It runs each file several times, fails on a wrong result, and reports the time and the instruction count. It writes a baseline file and compares against one.
- A check that fails when a benchmark's instruction count rises by more than a set share.
- Comparisons with other languages stay outside the repository.

**Open.**

- How instructions are counted on each system. On the Mac, `/usr/bin/time -l` reports them. On Linux, `perf stat` or `valgrind` would, and neither is a dependency of the workspace.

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
- A cancelled program runs no more of its code. Its `dynamic-wind` exits do not run, as they do not when the fuel runs out. `task/cancel` is the way to end a task and run them.

**Open.** Nothing so far.

**Done when.** A test cancels an endless loop from a second thread and the machine ends within one slice. The benchmarks of step 1 show no change for calls and loops.

---

## Step 3: conversions between Rust and arena values

**Goal.** A host function says what Rust types it takes and returns. Code that unpacks arguments by hand goes away.

**Today.** A host function reads `HostArgs` one value at a time and checks each kind itself. The static `Value` enum and the typed handles of `ragwort-static-types` exist, and convert in both directions inside a step.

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

**Open.** Nothing so far.

**Done when.** Each conversion has a test in both directions, and a wrong argument produces a message that names its position.

---

## Step 4: the `Runtime` type, tasks and timers

**Goal.** One type owns what an embedder needs to run programs: the arena, the libraries, loading, running and waiting. The command line is rewritten on top of it, which shows that it is enough.

**Today.**

- The command line does all of this itself, in about 700 lines (`cli/src/program.rs`).
- `Libraries` builds a set of libraries once. An arena loads a library when its code first requires it (`Shelf`, `Requires`).
- Scheme's own libraries come from the image of `ragwort-prebuilt-scheme`.
- A coroutine can be resumed by any resumer. `co/resume-error` raises at its yield. `co/close` runs its `dynamic-wind` exits.
- A suspended coroutine takes about 145 bytes. A machine's stack takes at least 9.2 KB.

**Build.**

The embedder's program looks like this.

```rust
// Once for the process.
let libraries = Rc::new(Libraries::build(&[&SCHEME, &discord::LIBRARY], 64 << 20)?);

// Once for each program, such as one guild's bot.
let mut runtime = Runtime::new(libraries.clone(), Limits { heap: 8 << 20 })?;
let module = runtime.load("bot", source)?;
let handler = runtime.export(&module, "on-message")?;
let task = runtime.spawn(&handler, &[message])?;

loop {
    match runtime.turn(now)? {
        Event::Request { task, request } => {
            let answer = perform(request).await;
            runtime.reply(task, answer)?;       // or runtime.fail(task, error)
        }
        Event::Finished { task, values } => { /* a task returned */ }
        Event::Raised { task, report } => { /* an error that nothing caught, with its trace */ }
        Event::Idle { until } => { /* nothing can run before `until` */ }
    }
}
```

- **Prebuilt sets of libraries.** This part comes first, because a runtime starts from a set.
  - `Libraries::build` does two things today: it compiles and runs each library into an image, and it turns the images into what arenas load. The two halves are split.
  - The first half gives a value that is saved as bytes: each library's name and image, and which objects of earlier images it refers to. A build script runs this half and writes the bytes to a file.
  - The second half takes the bytes and the same list of `Library` statics, and gives a `Libraries`. It compiles nothing. It needs the statics for the host functions, which an image names by their path.
  - An arena still loads a library only when its code first requires it, and arenas of one thread still share the code of a library.
  - A set is saved whole. A program's own libraries refer to objects of Scheme's libraries, so they are built in one set with them, by one build script.
  - A helper for build scripts writes the file, and a helper for programs includes it.
  - A set that was loaded from bytes is not closed. Step 5 adds libraries to it at run time, so the loader can give every object of an image by its place.
  - An embedder's libraries and their host functions live in a crate of their own, which the program's build script depends on. A build script cannot depend on its own crate. That crate is compiled twice, once for the build script. A way to build a set from the declarations of the host functions alone would avoid that. It is designed only if the build time becomes a problem.
  - `ragwort-prebuilt-scheme` is rebuilt on this: its build script saves a set of Scheme's libraries, and it gives a `Libraries`. A program with libraries of its own does not use the crate, because its own set holds Scheme's libraries too.
- **Runtime.** It owns the arena, the shelf, one machine and the scheduler. `load` compiles a module whose requires resolve through the libraries. `eval` runs a piece of source as a task like any other, so the source can wait.
  - A second form of `eval` returns the value at once. It fails with an error if the source waits. A REPL, a test and a loader of settings use it.
  - The top level of a module may not wait. A required module runs while the module that requires it is compiled, and a compile cannot stop halfway. The second form of `eval` follows the same rule.
- **Tasks.** `spawn` makes a coroutine and queues it. `turn` runs ready tasks until one needs the embedder or none can run.
- **Turns.** A task gives the others a turn only where it waits. A task that must run long without a request of its own calls `task/wait` to let the others go on. A task that never waits holds the machine until its fuel is gone.
- **Host state.** A host function can reach state of the embedder that is not one of its arguments. A function such as `task/wait` or a logger has no object to take its state from.
  - The arena holds one value for each Rust type that the embedder sets, and a host function reads the value of a type through the step that it already has. The VM's loops do not change.
  - The state is plain Rust data. The collector does not look inside it, so it holds no value of the arena. A value of the arena that host functions share goes in a root slot instead.
  - The embedder sets the state between steps, through the runtime. A host function gets a shared reference, and changes the state through a `Cell` or a `RefCell` inside it.
- **A yield as a reply.** A host function can reply with a yield, as it replies with a value or a call today. This is new in the VM.
  - The coroutine that made the call is suspended, and its resumer gets the values of the yield.
  - The values that the coroutine is resumed with are the value of the call. An error that is raised into it is raised at the call.
  - Outside any coroutine that can yield, the reply is an error.
- **Requests.** A host function that waits does two things: it records a request for the running coroutine with the scheduler, and it replies with a yield of no values. `reply` resumes the coroutine with a value. `fail` resumes it with `co/resume-error`, so the call raises at the script's own line. The request is recorded and not yielded, because the resumer can be the program's own code, which must not get it.
- **Timers.** The runtime keeps them. The embedder passes the time to `turn` and gets the next deadline back, so a test can use a clock of its own.
- **What a library can ask of the scheduler.** The runtime keeps the queue of ready tasks and the timers, because `turn` needs them. It offers host functions three public functions of the `ragwort` crate. Each takes the step of the call. They follow the scheduler that the owner wrote for mluau (`mlua_scheduler`), whose interface is: wait, defer, delay, run an async call, cancel.
  - Resume a coroutine with some values, at a time or as soon as the scheduler can. This one function covers a wait (the running coroutine, at a time), a delay (a new coroutine, at a time) and a defer (a new coroutine, soon).
  - Record a request of a coroutine for the embedder. This is the place of the async call: the embedder answers, and the coroutine is resumed once.
  - Cancel a coroutine. Its timers and its request are dropped with it.
  - The queues are in an object of the arena that the runtime keeps in a root slot, so the collector sees the coroutines in them. Host state holds only plain data, such as the deadlines.
  - To a program, a task is its coroutine. `task/spawn` returns it and `task/cancel` takes it. There is no new kind of object.
- **The `task` library.** `task/spawn`, `task/defer`, `task/delay`, `task/wait` and `task/cancel`. It is a crate of its own, `ragwort-std-task` in `crates/std/task`, the first of a folder of standard libraries. Its procedures behave as those of Roblox and of `mlua_scheduler` do:
  - `task/spawn` runs the new task at once, inside the caller, until it first waits or ends. It needs no host function: it makes a coroutine and resumes it.
  - `task/defer` runs the new task soon, after the caller has gone on.
  - `task/delay` runs it after a time.
  - `task/wait` suspends the caller for a time, and returns the time that passed.
  - `task/spawn`, `task/defer` and `task/delay` take a procedure or a coroutine that exists, and return the coroutine.
  - The crate holds a `Library` static: its host functions and their wrappers. It depends on the `ragwort` crate and uses only the interface above. The runtime does not depend on it.
  - A program that wants tasks names the library in its set, as it names any library. A program that does not want them does not get them.
  - Nothing in the crate is special to the runtime. So it shows that an embedder can write a waiting function of its own in the same way.
- **Limits.** A memory limit for the arena, fuel for each task, and the cancel token of step 2.
- **The shortest wait.** Every wait and delay is raised to at least a shortest time, so a task cannot wake in a tight loop. It is 0.05 seconds unless the embedder sets another, as `mlua_scheduler` has it. The embedder sets it with the limits. The scheduler applies it, so every library that waits gets it.
- **Coroutines that have ended are used again.** A task whose coroutine has ended gives the coroutine back, and the next task takes it with `co/reset`, as `mlua_scheduler` does with its pool of threads. The step measures the time and the memory of starting a task with and without this first. It is kept only if the numbers show a gain.
- **Deferred replies.** A deferred reply of the machine (`Reply::Defer`) stays in the VM. The `ragwort` crate does not offer it: a host function that waits records a request and yields.
- **The command line.** It keeps folders, the REPL and images, and uses the runtime for the rest. It offers the `task` library, and it uses tokio to wait: a runtime of one thread sleeps until the next deadline that `turn` reports. tokio is a dependency of the command line only. The `ragwort` crate and the libraries do not depend on it.

**Open.**

- The names of the public types, apart from `Runtime`.

**Done when.** The command line's tests pass on the runtime, and `program.rs` is a fraction of its size. A test runs many tasks that wait on timers and on requests, with a clock of its own. A test shows that a task which changes a shared table in several steps is never seen halfway by another task. A test saves a set with a library that has a host function and requires a library of Scheme, loads it from the bytes, and runs a program on it. The memory of an empty runtime and of each waiting task is measured and written down, and so is the start time from a prebuilt set.

---

## Step 4b: arenas that share the code of Scheme's libraries

**Goal.** Many arenas in one process share the code of Scheme's libraries, and each arena holds only its own objects. This is the largest cost of memory for a program with an arena for each guild.

**Today.** Measured on 2026-12-04 with `tenant_bench` in `ragwort-prebuilt-scheme`. The figures come from Linux with 4 KB system pages: 500 arenas, each running one small bot. Each figure is the resident memory of one arena after 2,000 events and a trim.

- `ragwort_prebuilt_scheme::load` loads the whole image of Scheme's libraries into an arena. The command line uses it (`cli/src/program.rs`).
- That copies the code of the libraries into each arena, outside the collector's pages. It costs about 414 KB of malloc memory for each arena. Such an arena holds 651 KB in all, with 16 KB pages.
- An arena that starts from a `Libraries` and a shelf shares the code. It holds 360 KB with 16 KB pages. It holds 289 KB with 4 KB pages, which are now the default.
- Two fixes for Linux are in already. The region asks for no transparent huge pages: without that, the same arena held 909 KB. The collector's pages are 4 KB, and the `pages-16k` feature of `ragwort-types` makes them 16 KB.
- About 204 KB of the 289 KB is live. That is the objects of the libraries that the bot loaded, its module, and its data.

**Build.**

- Step 4 turns `ragwort-prebuilt-scheme` into a prebuilt set that gives a `Libraries`. Its `load`, which loads one whole image, is then removed.
- The runtime starts each arena from the set. So every program on the runtime shares the code.
- `tenant_bench` moves onto the runtime. It keeps both of its figures: memory for each arena after loading, and after events.
- Images that a program saves with `compile -o` stay as they are. Each holds one program for one arena.

**Open.**

- Whether the objects of the libraries can be shared too. They are most of the 178 KB that an arena holds live after loading. Sharing them needs copy-on-write pages, and those conflict with the hash seed that each arena has. Nothing of this is started.

**Done when.** `ragwort_prebuilt_scheme::load` is gone. On the runtime, `tenant_bench` holds no more memory for each arena than its `--shared` mode does today: 289 KB on Linux after events and a trim.

---

## Step 5: the `hosts!` macro, and host functions registered at run time

**Goal.** A host function is written once. The macro produces everything a library needs for it. A program that learns its host functions only when it starts can register them then, and they behave as static ones do.

**Today.** A host function needs three things written by hand: the Rust function, its entry in a static table (`host!`), and a wrapper in Scheme that calls it with `rg/host`. The command line's `repl` module is the one example.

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

- For each function: the entry of the table, with its arity taken from the parameter list, and the native wrapper.
- A function is impure unless it is declared `pure fn`. The compiler may reorder, fold or drop calls to a pure function only.
- For the whole block: the `Library` static.
- Arguments are unpacked with the conversions of step 3. A parameter of type `&T` reads an external reference.
- A last parameter of type `MultiValue` takes the arguments that are left, and the function's arity says "this many or more". There is no other form for an argument that a call may leave out, and no keyword argument in the first version.
- A `waiting` function records a request and replies with a yield, as step 4 describes. Its wrapper is the same as that of any function.
- The wrappers are not written out by the macro. The native language gets a form that defines a procedure around a host function and takes the parameters from the host table. The macro writes one such line for each function, and so does the builder for functions that are registered at run time.
- A host function can call a procedure and then go on. It replies with the procedure, its arguments, a host function of the same library to go on with, and one value of the arena as its state. This is new in the VM.
  - The procedure runs as an ordinary call, so it can wait, raise, and be captured in a continuation. The call sits on a record of the VM, which tracebacks leave out.
  - When the procedure returns, the VM calls the second host function with the state and the results. Its reply can be a value, or another reply of this kind: a sort calls its comparator as often as it needs.
  - A continuation that is entered again inside the procedure runs the second host function again. So what it needs is in the state value, which the collector sees, and not in Rust data that it changes.
  - Each call of the procedure leaves the instruction loop and comes back. A loop that is written in ragwort is faster, where one will do.
- The macro also writes a small table that describes the library: for each function its name, the names of its parameters, and its doc comment. An embedder makes a reference for the writers of programs from it.
- A plain `macro_rules` macro first. A procedural macro only if the declarations need more than it can do.

Host functions that are registered at run time use the same parts, made when the process starts. Nothing here is a closure.

- With host state, a host function needs no data of its own. So a registered function is a plain `fn`, as a static one is.
- A builder makes the `HostDef` values, their wrappers and the `Library` when the process starts. The set of libraries owns them, and they are freed with it. Nothing is leaked.
- A module holds references to `HostDef` values that live for the whole run today. To let a set own its entries, a module holds them in a shared form instead. This is the first of two changes to the VM, and the step measures that a host call costs the same.
- `Libraries::extend` adds libraries to a set that exists, such as a prebuilt one. So a program keeps its prebuilt set and still registers host functions at run time.
  - It loads the libraries that the new ones need into an arena of its own. That compiles nothing.
  - It compiles and runs each new library against them, saves its image, and adds it to the set.
  - A new library's image refers to objects of the earlier libraries by their place in an image. So the loader must be able to give every object of an image by its place, not only the objects that an earlier library referred to. Step 4 builds the saved form and the loader with that in mind.
  - A set is extended before any arena starts from it.
- A host function can read its own `HostDef`. One Rust function that serves many registered names uses that to learn which entry it was called as. This is the second change to the VM.
- An image finds a host function by its path, name and arity, so the builder gives each entry a path of its own.
- Everything else is as for a static host function: the compiler knows the arity and the purity, a call is compiled to a direct host call, an error names the function, and arenas share the library.

**Open.** Nothing so far.

**Done when.** The `repl` module and the `task` library are declared with the macro, and a test library shows each kind of parameter, a waiting function, and a function that calls a procedure many times and goes on after each call, also when the procedure waits. A test registers functions under names that are made at run time, with one Rust function behind several names, and checks a call, an error message, and that a call is compiled to a direct host call.

---

## Step 6: an async driver

**Goal.** An embedder that uses `async` Rust can write `runtime.drive(...).await` in place of the loop of step 4.

**Today.** Nothing. Step 4 gives the loop, which is enough to build this.

**Build.**

- A feature of the `ragwort` crate. It adds no dependency: it uses `std::future` and `std::task`.
- The command line moves from the loop of step 4 to this driver, on its tokio runtime. That makes it the worked example of an async host.
- The driver's tests use tokio, as a dependency of the tests only. A program that depends on the `ragwort` crate does not get it.
- `drive` takes a function from a request to a future. It keeps the futures of the waiting tasks and resumes each task when its future is ready.
- Each future has a waker of its own. A wake-up polls only the future that is ready, not all of them.
- Each waiting future is kept in a box of its own, with its real type: `drive` is generic over the type of future that the embedder's function returns, so no call goes through a `dyn`. A future must not move once it has been polled, and a set of futures that grows and shrinks cannot promise that without a box for each, in code that has no `unsafe`. The cost is one allocation for each request, which is small beside the wait that the request stands for. The step measures it.
- A waker belongs to a place in the driver's list of waiting futures, not to one future. It is made once and used again by the next future in that place, so a request does not allocate a waker.
- The embedder supplies the function that sleeps until a deadline.
- Dropping the future that `drive` returns cancels the running task through the token of step 2.

**Open.** Nothing so far.

**Done when.** A test drives many waiting tasks, and the command line runs a program whose tasks wait on timers.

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
  - Every index into constants, captured values, module slots, hints and host functions exists.
  - Every intrinsic, request and host call has a number of arguments that the operation takes.
- The image loader verifies each `Bytecode` of an image that it loads from a file. It does not verify a prebuilt set that is part of the program: the stamp says that the same build made it.
- A fuzz target for the verifier: code that passes it must never reach `Fault::Malformed`. The target is a crate outside the workspace, with a lock file of its own, so the workspace gets no new dependency.
- The compiler verifies its own output in tests.
- A list of the `Fault::Malformed` checks that verified code can no longer reach. Removing any of them is a separate decision, made with the benchmarks.

**Open.**

- The instruction set must be read again when the step starts. The list above is from the improvement plan and may not match every instruction.

**Done when.** A test for each kind of bad instruction is rejected, and a damaged image fails at load with a clear error.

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
