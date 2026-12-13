//! Runs a case in one configuration and records what it observed.
//!
//! The reference is plain Wasmtime with a memory of its own. The others back the same memory with an arena through
//! `ragwort-wasm-memory`. Every configuration has the same host functions, so all of them must observe the same run.

use std::cell::Cell;
use std::panic::{self, AssertUnwindSafe};

use ragwort_wasm_memory::wasmtime::{
    self, AsContextMut, Caller, Config, Engine, Extern, ExternType, Func, Instance, Linker, Memory, MemoryType, Module, Store, Trap, Val,
};
#[cfg(unix)]
use ragwort_wasm_memory::{GuardedRegion, SharedRegion};
use ragwort_wasm_memory::{ArenaEngine, ArenaInstance, ArenaScope, ArenaStore, Host, HostCall, ReenterScope};

use crate::case::{Argument, Call, Case};

/// Fuel for one call or one instantiation. It bounds every loop, so no case runs for long.
const FUEL: u64 = 100_000;

/// Nested `reenter` calls allowed below one export call.
const MAX_DEPTH: u32 = 4;

/// The Wasm stack limit. Small, so deep recursion overflows quickly.
const WASM_STACK: usize = 256 << 10;

/// The payload of the panic that the `panic` host function raises on purpose.
pub const HOST_PANIC: &str = "ragwort-wasm-fuzz: host panic";

/// `0xa` in the low four bits of its argument makes the `panic` host function panic.
const PANIC_TRIGGER: i32 = 0xa;

/// What a call or instantiation did.
#[derive(Clone, Debug, PartialEq)]
pub enum Outcome {
    Returned(Vec<Value>),
    /// A Wasm trap, named by its `Debug` form.
    Trapped(String),
    /// An error that is not a trap: a host function refused, or linking failed.
    Failed,
    Panicked,
    /// Not run: its arguments could not be made, or an earlier call panicked.
    Skipped,
}

impl Outcome {
    pub fn is_stack_overflow(&self) -> bool {
        matches!(self, Outcome::Trapped(name) if name == "StackOverflow")
    }
}

/// A value, with floats as bits and references reduced to null or not.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    I32(i32),
    I64(i64),
    F32(u32),
    F64(u64),
    V128(u128),
    Null,
    Reference,
}

impl Value {
    fn of(value: &Val) -> Value {
        match value {
            Val::I32(number) => Value::I32(*number),
            Val::I64(number) => Value::I64(*number),
            Val::F32(bits) => Value::F32(*bits),
            Val::F64(bits) => Value::F64(*bits),
            Val::V128(vector) => Value::V128(vector.as_u128()),
            Val::FuncRef(None) | Val::ExternRef(None) | Val::AnyRef(None) | Val::ExnRef(None) => Value::Null,
            _ => Value::Reference,
        }
    }
}

/// What one configuration observed.
pub struct Run {
    pub instantiated: Outcome,
    pub calls: Vec<Outcome>,
    pub globals: Vec<Value>,
    /// The words Wasm sees, after the last call.
    pub words: Vec<u64>,
    /// Canary words around a plain arena slice that changed, by position in the backing vector.
    pub changed_canaries: Vec<usize>,
    /// A call made outside `ArenaStore::enter` panicked. Host functions must refuse such calls instead.
    pub outside_panicked: bool,
}

/// The engines of a fuzzing session, shared by its workers.
pub struct Engines {
    pub reference: Engine,
    pub arena: ArenaEngine,
    #[cfg(unix)]
    pub guarded: ArenaEngine,
}

impl Engines {
    pub fn new() -> Result<Engines, String> {
        let reference = Engine::new(&Self::config()).map_err(|error| error.to_string())?;
        let arena = ArenaEngine::new(Self::config()).map_err(|error| error.to_string())?;
        #[cfg(unix)]
        let guarded = ArenaEngine::new_guarded(Self::config()).map_err(|error| error.to_string())?;
        Ok(Engines {
            reference,
            arena,
            #[cfg(unix)]
            guarded,
        })
    }

    /// Fuel counts Wasm operators, so every configuration runs out at the same point.
    fn config() -> Config {
        let mut config = Config::new();
        config.consume_fuel(true);
        config.max_wasm_stack(WASM_STACK);
        config.wasm_tail_call(true);
        config.wasm_extended_const(true);
        config
    }
}

/// The store data of the reference, holding what `Context` holds for an arena.
pub struct Plain {
    memory: Option<Memory>,
    exports: Vec<String>,
    depth: u32,
}

pub struct FuzzHost;

impl Host for FuzzHost {
    type Context<'gc> = Context<'gc>;
}

pub struct Context<'gc> {
    /// The words Wasm sees.
    words: &'gc [Cell<u64>],
    exports: &'gc [String],
    depth: Cell<u32>,
}

/// Runs `case` on plain Wasmtime, starting from `initial`.
pub fn reference(engine: &Engine, case: &Case, initial: &[u64]) -> Run {
    let exports = export_names(&case.module);
    let mut store = Store::new(engine, Plain { memory: None, exports, depth: 0 });
    let mut run = Run::new();
    let memory_type = MemoryType::new(case.pages, Some(case.pages));
    let created = match memory_type {
        Ok(memory_type) => Memory::new(&mut store, memory_type),
        Err(error) => Err(error),
    };
    let memory = match created {
        Ok(memory) => memory,
        Err(_) => {
            run.instantiated = Outcome::Failed;
            return run;
        }
    };
    store.data_mut().memory = Some(memory);
    let bytes = memory.data_mut(&mut store);
    for (index, word) in initial.iter().enumerate() {
        bytes[index * 8..index * 8 + 8].copy_from_slice(&word.to_le_bytes());
    }

    let mut linker = Linker::new(engine);
    let defined = Plain::define(&mut linker, &mut store, memory);
    let instance = match defined {
        Ok(()) => {
            let _ = store.set_fuel(FUEL);
            let instantiated = panic::catch_unwind(AssertUnwindSafe(|| linker.instantiate(&mut store, &case.module)));
            Run::instantiate(instantiated, &mut run)
        }
        Err(_) => {
            run.instantiated = Outcome::Failed;
            None
        }
    };
    if let Some(instance) = instance {
        run.calls = call_all(&mut store, instance, &case.calls);
        run.globals = globals(&mut store, instance, &case.module);
    }
    for chunk in memory.data(&store).as_chunks::<8>().0 {
        run.words.push(u64::from_le_bytes(*chunk));
    }
    run
}

/// Runs `case` on a plain arena slice with canaries on both sides, then once more outside `enter`.
pub fn plain(engine: &ArenaEngine, module: &Module, case: &Case, initial: &[u64]) -> Run {
    let mut backing = Vec::with_capacity(case.head_words + initial.len() + case.tail_words);
    for position in 0..case.head_words {
        backing.push(Cell::new(canary(position)));
    }
    for word in initial {
        backing.push(Cell::new(*word));
    }
    for position in 0..case.tail_words {
        backing.push(Cell::new(canary(case.head_words + initial.len() + position)));
    }
    let arena = &backing[case.head_words..];
    let mut run = match ArenaStore::<FuzzHost>::new(engine, arena) {
        Ok(store) => arena_run(engine, store, arena, module, case, true),
        Err(_) => Run::failed(),
    };
    for (position, cell) in backing.iter().enumerate() {
        let inside = position >= case.head_words && position < case.head_words + initial.len();
        if !inside && cell.get() != canary(position) {
            run.changed_canaries.push(position);
        }
    }
    run
}

/// Runs `case` on a guarded region that already holds its starting words.
#[cfg(unix)]
pub fn region(engine: &ArenaEngine, module: &Module, case: &Case, region: &GuardedRegion) -> Run {
    match ArenaStore::<FuzzHost>::new_guarded(engine, region) {
        Ok(store) => arena_run(engine, store, region.words(), module, case, false),
        Err(_) => Run::failed(),
    }
}

/// Runs `case` on a long-lived `SharedRegion`-backed store (reusing `store` across rounds).
#[cfg(unix)]
pub fn shared_round(engine: &ArenaEngine, store: &mut ArenaStore<'static, FuzzHost>, region: &SharedRegion, module: &Module, case: &Case) -> Run {
    arena_run_mut(engine, store, region.words(), module, case, false)
}

/// `words` is the backing the store was made from. Wasm sees all of it, since its length is whole pages.
fn arena_run<'a>(engine: &ArenaEngine, mut store: ArenaStore<'a, FuzzHost>, words: &'a [Cell<u64>], module: &Module, case: &Case, outside: bool) -> Run {
    arena_run_mut(engine, &mut store, words, module, case, outside)
}

fn arena_run_mut(engine: &ArenaEngine, store: &mut ArenaStore<'_, FuzzHost>, words: &[Cell<u64>], module: &Module, case: &Case, outside: bool) -> Run {
    let mut run = Run::new();
    let words = &words[..store.word_len().min(words.len())];
    let mut linker = engine.linker::<FuzzHost>();
    if FuzzHost::define(&mut linker, store).is_err() {
        return Run::failed();
    }
    let _ = store.set_fuel(FUEL);
    let exports = export_names(module);
    let context = Context { words, exports: &exports, depth: Cell::new(0) };
    let instantiated = panic::catch_unwind(AssertUnwindSafe(|| store.enter(&context, |entered| entered.instantiate(&linker, module).map_err(inner_error))));
    if let Some(instance) = Run::instantiate(instantiated, &mut run) {
        run.calls = store.enter(&context, |entered| call_all_scope(entered, instance, &case.calls));
        run.globals = arena_globals(store, instance, module);
        for cell in words {
            run.words.push(cell.get());
        }
        if outside {
            let result = panic::catch_unwind(AssertUnwindSafe(|| call_all_outside(store, instance, &case.calls)));
            run.outside_panicked = result.is_err();
        }
    } else {
        for cell in words {
            run.words.push(cell.get());
        }
    }
    run
}

impl Run {
    fn new() -> Run {
        Run { instantiated: Outcome::Returned(Vec::new()), calls: Vec::new(), globals: Vec::new(), words: Vec::new(), changed_canaries: Vec::new(), outside_panicked: false }
    }

    fn failed() -> Run {
        let mut run = Run::new();
        run.instantiated = Outcome::Failed;
        run
    }

    /// Records how instantiation ended. A start function can trap, fail, or reach the panicking host function.
    fn instantiate<I>(result: std::thread::Result<wasmtime::Result<I>>, run: &mut Run) -> Option<I> {
        match result {
            Ok(Ok(instance)) => Some(instance),
            Ok(Err(error)) => {
                run.instantiated = outcome_of_error(&error);
                None
            }
            Err(_) => {
                run.instantiated = Outcome::Panicked;
                None
            }
        }
    }
}

/// Calls each export in order with fresh fuel. A panic stops the run: later calls are `Skipped`.
fn call_all<T: 'static>(mut store: impl AsContextMut<Data = T>, instance: Instance, calls: &[Call]) -> Vec<Outcome> {
    let mut outcomes = Vec::with_capacity(calls.len());
    let mut panicked = false;
    for call in calls {
        if panicked {
            outcomes.push(Outcome::Skipped);
            continue;
        }
        let outcome = call_one(&mut store, instance, call);
        panicked = outcome == Outcome::Panicked;
        outcomes.push(outcome);
    }
    outcomes
}

fn call_one<T: 'static>(mut store: impl AsContextMut<Data = T>, instance: Instance, call: &Call) -> Outcome {
    let Some(arguments) = &call.arguments else {
        return Outcome::Skipped;
    };
    let Some(function) = instance.get_func(&mut store, &call.name) else {
        return Outcome::Failed;
    };
    let ty = function.ty(&store);
    let mut params = Vec::with_capacity(arguments.len());
    for (argument, param) in arguments.iter().zip(ty.params()) {
        let value = match argument {
            Argument::I32(number) => Val::I32(*number),
            Argument::I64(number) => Val::I64(*number),
            Argument::F32(bits) => Val::F32(*bits),
            Argument::F64(bits) => Val::F64(*bits),
            Argument::V128(bits) => Val::V128((*bits).into()),
            Argument::Null => match param.default_value() {
                Some(value) => value,
                None => return Outcome::Skipped,
            },
        };
        params.push(value);
    }
    let mut results = vec![Val::I32(0); ty.results().len()];
    let _ = store.as_context_mut().set_fuel(FUEL);
    let called = panic::catch_unwind(AssertUnwindSafe(|| function.call(&mut store, &params, &mut results)));
    match called {
        Ok(Ok(())) => {
            let mut values = Vec::with_capacity(results.len());
            for result in &results {
                values.push(Value::of(result));
            }
            Outcome::Returned(values)
        }
        Ok(Err(error)) => outcome_of_error(&error),
        Err(_) => Outcome::Panicked,
    }
}

fn globals<T: 'static>(mut store: impl AsContextMut<Data = T>, instance: Instance, module: &Module) -> Vec<Value> {
    let mut values = Vec::new();
    for export in module.exports() {
        if !matches!(export.ty(), ExternType::Global(_)) {
            continue;
        }
        if let Some(global) = instance.get_global(&mut store, export.name()) {
            values.push(Value::of(&global.get(&mut store)));
        }
    }
    values
}

fn arena_globals(store: &mut ArenaStore<'_, FuzzHost>, instance: ArenaInstance, module: &Module) -> Vec<Value> {
    let mut values = Vec::new();
    for export in module.exports() {
        if !matches!(export.ty(), ExternType::Global(_)) {
            continue;
        }
        if let Some(val) = store.get_global(instance, export.name()) {
            values.push(Value::of(&val));
        }
    }
    values
}

fn call_all_scope(scope: &mut ArenaScope<'_, FuzzHost>, instance: ArenaInstance, calls: &[Call]) -> Vec<Outcome> {
    let mut outcomes = Vec::with_capacity(calls.len());
    let mut panicked = false;
    for call in calls {
        if panicked {
            outcomes.push(Outcome::Skipped);
            continue;
        }
        let outcome = call_one_scope(scope, instance, call);
        panicked = outcome == Outcome::Panicked;
        outcomes.push(outcome);
    }
    outcomes
}

fn call_one_scope(scope: &mut ArenaScope<'_, FuzzHost>, instance: ArenaInstance, call: &Call) -> Outcome {
    let Some(arguments) = &call.arguments else {
        return Outcome::Skipped;
    };
    let Some(ty) = scope.func_ty(instance, &call.name) else {
        return Outcome::Failed;
    };
    let Some(params) = build_params(arguments, &ty) else {
        return Outcome::Skipped;
    };
    let mut results = vec![Val::I32(0); ty.results().len()];
    let _ = scope.set_fuel(FUEL);
    let called = panic::catch_unwind(AssertUnwindSafe(|| scope.call_dynamic(instance, &call.name, &params, &mut results).map_err(inner_error)));
    match called {
        Ok(Ok(())) => Outcome::Returned(results.iter().map(Value::of).collect()),
        Ok(Err(error)) => outcome_of_error(&error),
        Err(_) => Outcome::Panicked,
    }
}

fn call_all_outside(store: &mut ArenaStore<'_, FuzzHost>, instance: ArenaInstance, calls: &[Call]) -> Vec<Outcome> {
    let mut outcomes = Vec::with_capacity(calls.len());
    let mut panicked = false;
    for call in calls {
        if panicked {
            outcomes.push(Outcome::Skipped);
            continue;
        }
        let outcome = call_one_outside(store, instance, call);
        panicked = outcome == Outcome::Panicked;
        outcomes.push(outcome);
    }
    outcomes
}

fn call_one_outside(store: &mut ArenaStore<'_, FuzzHost>, instance: ArenaInstance, call: &Call) -> Outcome {
    let Some(arguments) = &call.arguments else {
        return Outcome::Skipped;
    };
    let Some(ty) = store.func_ty(instance, &call.name) else {
        return Outcome::Failed;
    };
    let Some(params) = build_params(arguments, &ty) else {
        return Outcome::Skipped;
    };
    let mut results = vec![Val::I32(0); ty.results().len()];
    let _ = store.set_fuel(FUEL);
    let called = panic::catch_unwind(AssertUnwindSafe(|| store.call_dynamic_without_host(instance, &call.name, &params, &mut results).map_err(inner_error)));
    match called {
        Ok(Ok(())) => Outcome::Returned(results.iter().map(Value::of).collect()),
        Ok(Err(error)) => outcome_of_error(&error),
        Err(_) => Outcome::Panicked,
    }
}

fn build_params(arguments: &[Argument], ty: &wasmtime::FuncType) -> Option<Vec<Val>> {
    let mut params = Vec::with_capacity(arguments.len());
    for (argument, param) in arguments.iter().zip(ty.params()) {
        let value = match argument {
            Argument::I32(number) => Val::I32(*number),
            Argument::I64(number) => Val::I64(*number),
            Argument::F32(bits) => Val::F32(*bits),
            Argument::F64(bits) => Val::F64(*bits),
            Argument::V128(bits) => Val::V128((*bits).into()),
            Argument::Null => param.default_value()?,
        };
        params.push(value);
    }
    Some(params)
}

fn export_names(module: &Module) -> Vec<String> {
    let mut names = Vec::new();
    for export in module.exports() {
        if matches!(export.ty(), ExternType::Func(_)) {
            names.push(export.name().to_owned());
        }
    }
    names
}

/// Takes Wasmtime's error out of the memory crate's, so a trap stays visible to `downcast_ref`.
fn inner_error(error: ragwort_wasm_memory::Error) -> wasmtime::Error {
    match error {
        ragwort_wasm_memory::Error::Wasmtime(inner) => inner,
        other => wasmtime::Error::msg(other.to_string()),
    }
}

fn outcome_of_error(error: &wasmtime::Error) -> Outcome {
    match error.downcast_ref::<Trap>() {
        Some(trap) => Outcome::Trapped(format!("{trap:?}")),
        None => Outcome::Failed,
    }
}

fn canary(position: usize) -> u64 {
    0xC0DE_CAFE_F00D_0000 ^ position as u64
}

/// The shared parts of the host functions.
mod shared {
    use super::*;

    pub fn add(left: i32, right: i32) -> i32 {
        left.wrapping_add(right)
    }

    pub fn fail(code: i32) -> wasmtime::Result<()> {
        if code & 1 == 1 {
            wasmtime::bail!("ragwort-wasm-fuzz: host failure");
        }
        Ok(())
    }

    pub fn panic(code: i32) {
        if code & 0xf == PANIC_TRIGGER {
            panic::panic_any(HOST_PANIC);
        }
    }

    /// Calls export `index` with default arguments, and reports how it ended as a number.
    ///
    /// A stack overflow is passed on, since its depth may differ between configurations.
    pub fn reenter<T>(caller: &mut Caller<'_, T>, name: &str) -> wasmtime::Result<i32> {
        let Some(function) = caller.get_export(name).and_then(Extern::into_func) else {
            return Ok(-2);
        };
        nested(caller, function)
    }

    fn nested<T>(caller: &mut Caller<'_, T>, function: Func) -> wasmtime::Result<i32> {
        let ty = function.ty(&*caller);
        let mut params = Vec::new();
        for param in ty.params() {
            let Some(value) = param.default_value() else {
                return Ok(-3);
            };
            params.push(value);
        }
        let mut results = vec![Val::I32(0); ty.results().len()];
        let Err(error) = function.call(&mut *caller, &params, &mut results) else {
            return Ok(0);
        };
        match error.downcast_ref::<Trap>() {
            Some(Trap::StackOverflow) => Err(error),
            Some(trap) => Ok(code_of(&format!("{trap:?}"))),
            None => Ok(1),
        }
    }

    /// Calls export `name` with default arguments through a narrow `ReenterScope`.
    pub fn reenter_scope(scope: &mut ReenterScope<'_, '_, FuzzHost>, name: &str) -> wasmtime::Result<i32> {
        let Some(ty) = scope.export_func_ty(name) else {
            return Ok(-2);
        };
        let mut params = Vec::new();
        for param in ty.params() {
            let Some(value) = param.default_value() else {
                return Ok(-3);
            };
            params.push(value);
        }
        let mut results = vec![Val::I32(0); ty.results().len()];
        let Err(error) = scope.call_export_dynamic(name, &params, &mut results).map_err(inner_error) else {
            return Ok(0);
        };
        match error.downcast_ref::<Trap>() {
            Some(Trap::StackOverflow) => Err(error),
            Some(trap) => Ok(code_of(&format!("{trap:?}"))),
            None => Ok(1),
        }
    }

    /// A stable positive number for a trap name.
    fn code_of(name: &str) -> i32 {
        let mut hash: u32 = 0x811c_9dc5;
        for byte in name.bytes() {
            hash = (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193);
        }
        (hash >> 1) as i32 | 2
    }

    pub fn word_index(word: i32) -> usize {
        word as u32 as usize
    }
}

impl Plain {
    fn define(linker: &mut Linker<Plain>, store: &mut Store<Plain>, memory: Memory) -> wasmtime::Result<()> {
        linker.define(&mut *store, "env", "memory", memory)?;
        linker.func_wrap("env", "add", Plain::add)?;
        linker.func_wrap("env", "load", Plain::load)?;
        linker.func_wrap("env", "store", Plain::store)?;
        linker.func_wrap("env", "reenter", Plain::reenter)?;
        linker.func_wrap("env", "fail", Plain::fail)?;
        linker.func_wrap("env", "panic", Plain::panic)?;
        Ok(())
    }

    fn add(_caller: Caller<'_, Plain>, left: i32, right: i32) -> wasmtime::Result<i32> {
        Ok(shared::add(left, right))
    }

    fn load(caller: Caller<'_, Plain>, word: i32) -> wasmtime::Result<i64> {
        let Some(memory) = caller.data().memory else {
            return Ok(-1);
        };
        let start = shared::word_index(word) * 8;
        let Some(bytes) = memory.data(&caller).get(start..start + 8) else {
            return Ok(-1);
        };
        let mut buffer = [0; 8];
        buffer.copy_from_slice(bytes);
        Ok(i64::from_le_bytes(buffer))
    }

    fn store(mut caller: Caller<'_, Plain>, word: i32, value: i64) -> wasmtime::Result<()> {
        let Some(memory) = caller.data().memory else {
            return Ok(());
        };
        let start = shared::word_index(word) * 8;
        if let Some(bytes) = memory.data_mut(&mut caller).get_mut(start..start + 8) {
            bytes.copy_from_slice(&value.to_le_bytes());
        }
        Ok(())
    }

    fn reenter(mut caller: Caller<'_, Plain>, index: i32) -> wasmtime::Result<i32> {
        let data = caller.data();
        if data.depth >= MAX_DEPTH {
            return Ok(-1);
        }
        let Some(name) = data.exports.get(shared::word_index(index) % data.exports.len().max(1)).cloned() else {
            return Ok(-2);
        };
        caller.data_mut().depth += 1;
        let result = shared::reenter(&mut caller, &name);
        caller.data_mut().depth -= 1;
        result
    }

    fn fail(_caller: Caller<'_, Plain>, code: i32) -> wasmtime::Result<()> {
        shared::fail(code)
    }

    fn panic(_caller: Caller<'_, Plain>, code: i32) -> wasmtime::Result<()> {
        shared::panic(code);
        Ok(())
    }
}

impl FuzzHost {
    fn define(linker: &mut ragwort_wasm_memory::ArenaLinker<FuzzHost>, store: &ArenaStore<'_, FuzzHost>) -> Result<(), ragwort_wasm_memory::Error> {
        linker.define_memory(store, "env", "memory")?;
        linker.func_wrap("env", "add", FuzzHost::add)?;
        linker.func_wrap("env", "load", FuzzHost::load)?;
        linker.func_wrap("env", "store", FuzzHost::store)?;
        linker.func_wrap("env", "reenter", FuzzHost::reenter)?;
        linker.func_wrap("env", "fail", FuzzHost::fail)?;
        linker.func_wrap("env", "panic", FuzzHost::panic)?;
        Ok(())
    }

    fn add(_call: HostCall<'_, '_, FuzzHost>, _context: &Context<'_>, left: i32, right: i32) -> wasmtime::Result<i32> {
        Ok(shared::add(left, right))
    }

    fn load(_call: HostCall<'_, '_, FuzzHost>, context: &Context<'_>, word: i32) -> wasmtime::Result<i64> {
        match context.words.get(shared::word_index(word)) {
            Some(cell) => Ok(cell.get() as i64),
            None => Ok(-1),
        }
    }

    fn store(_call: HostCall<'_, '_, FuzzHost>, context: &Context<'_>, word: i32, value: i64) -> wasmtime::Result<()> {
        if let Some(cell) = context.words.get(shared::word_index(word)) {
            cell.set(value as u64);
        }
        Ok(())
    }

    fn reenter(mut call: HostCall<'_, '_, FuzzHost>, context: &Context<'_>, index: i32) -> wasmtime::Result<i32> {
        if context.depth.get() >= MAX_DEPTH {
            return Ok(-1);
        }
        let exports = context.exports;
        let Some(name) = exports.get(shared::word_index(index) % exports.len().max(1)) else {
            return Ok(-2);
        };
        context.depth.set(context.depth.get() + 1);
        let result = call.reenter(context, |scope| shared::reenter_scope(scope, name));
        context.depth.set(context.depth.get() - 1);
        result
    }

    fn fail(_call: HostCall<'_, '_, FuzzHost>, _context: &Context<'_>, code: i32) -> wasmtime::Result<()> {
        shared::fail(code)
    }

    fn panic(_call: HostCall<'_, '_, FuzzHost>, _context: &Context<'_>, code: i32) -> wasmtime::Result<()> {
        shared::panic(code);
        Ok(())
    }
}
