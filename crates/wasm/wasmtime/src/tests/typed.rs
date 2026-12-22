//! Typed host-call imports (`ragwort.host` / `<name>`) under wasmtime: arguments as parameters and the reply as results. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9. A module built here stands in for compiled code.

use ragwort_embedding_host::host::{HostCall, HostCx, HostDef, HostFlags, HostLibrary, Reply, host_call};
use ragwort_embedding_host::{ExpectedArity, Fault};
use ragwort_wasm_host_old::layout::{VALUE_NULL, VALUE_TRUE, WINDOW_SP};
use ragwort_wasm_host_old::{HOST_CALL, HOST_FAULT, HOST_MODULE, HOST_RAISE, HOST_VALUE, HostDispatch, WasmHostLib, WasmRuntime, WasmSession};
use wasm_encoder::{CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection, Module, TypeSection, ValType};
use wasmtime::Val;

use super::*;


#[host_call(crate = ragwort_embedding_host::host, name = "take0")]
fn take0() -> i64 {
    7
}

#[host_call(crate = ragwort_embedding_host::host, name = "take1")]
fn take1(first: i64) -> i64 {
    first
}

#[host_call(crate = ragwort_embedding_host::host, name = "take2")]
fn take2(first: i64, second: i64) -> i64 {
    first + 2 * second
}

#[host_call(crate = ragwort_embedding_host::host, name = "take3")]
fn take3(first: i64, second: i64, third: i64) -> i64 {
    first + 2 * second + 3 * third
}

#[host_call(crate = ragwort_embedding_host::host, name = "take4")]
fn take4(first: i64, second: i64, third: i64, fourth: i64) -> i64 {
    first + 2 * second + 3 * third + 4 * fourth
}

#[host_call(crate = ragwort_embedding_host::host, name = "take5")]
fn take5(first: i64, second: i64, third: i64, fourth: i64, fifth: i64) -> i64 {
    first + 2 * second + 3 * third + 4 * fourth + 5 * fifth
}

#[host_call(crate = ragwort_embedding_host::host, name = "take6")]
fn take6(first: i64, second: i64, third: i64, fourth: i64, fifth: i64, sixth: i64) -> i64 {
    first + 2 * second + 3 * third + 4 * fourth + 5 * fifth + 6 * sixth
}

#[host_call(crate = ragwort_embedding_host::host, name = "take7")]
fn take7(first: i64, second: i64, third: i64, fourth: i64, fifth: i64, sixth: i64, seventh: i64) -> i64 {
    first + 2 * second + 3 * third + 4 * fourth + 5 * fifth + 6 * sixth + 7 * seventh
}

#[host_call(crate = ragwort_embedding_host::host, name = "take8")]
#[allow(clippy::too_many_arguments)]
fn take8(first: i64, second: i64, third: i64, fourth: i64, fifth: i64, sixth: i64, seventh: i64, eighth: i64) -> i64 {
    first + 2 * second + 3 * third + 4 * fourth + 5 * fifth + 6 * sixth + 7 * seventh + 8 * eighth
}

#[host_call(crate = ragwort_embedding_host::host, name = "raise-it")]
fn raise_it<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> Reply<C::Value> {
    Reply::Raise(value)
}

#[host_call(crate = ragwort_embedding_host::host, name = "call-with")]
fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
    let args = cx.list(&[arg])?;
    Ok(Reply::Call(procedure, args))
}

/// Makes a string of the host's text, then `kilobytes` of garbage, each kilobyte in a scope of its own, then a string. Returns
/// the list of `kept`, which only the call holds, and the two strings.
#[host_call(crate = ragwort_embedding_host::host, name = "churn")]
fn churn<'gc, C: HostCx<'gc>>(cx: &mut C, kept: C::Value, kilobytes: i64) -> Result<C::Value, Fault> {
    // The runtime frees the text of a dead host string at once, so a string that the call failed to keep reads wrong.
    let before = cx.external_string(BEFORE)?;
    let before = cx.str_value(before);
    for _ in 0..kilobytes {
        cx.scope(&mut (), &[], make_kilobyte)?;
    }
    let after = cx.string(AFTER)?;
    let after = cx.str_value(after);
    cx.list(&[kept, before, after])
}

const BEFORE: &str = "a string of the host's text, made before the churn, long enough not to be copied";
const AFTER: &str = "a string made after the churn";

/// Makes a string of 1 KB and small objects like those that [`churn`] keeps, and returns void.
fn make_kilobyte<'gc, C: HostCx<'gc>>(cx: &mut C, _data: &mut (), _carried: &[C::Value]) -> Result<C::Value, Fault> {
    cx.string(&"x".repeat(1024))?;
    cx.string("a string made during the churn")?;
    let void = cx.void();
    cx.list(&[void, void])?;
    Ok(void)
}

/// Makes a string of the host's text, then lists in scopes of their own until `kilobytes` of garbage are made, with no export
/// call but `gc_cons`. Returns whether the string still reads as it was made.
#[host_call(crate = ragwort_embedding_host::host, name = "lists-after")]
fn lists_after<'gc, C: HostCx<'gc>>(cx: &mut C, kilobytes: i64) -> Result<bool, Fault> {
    let before = cx.external_string(BEFORE)?;
    // Each list of 1000 items is about 24 KB.
    for _ in 0..kilobytes / 24 {
        cx.scope(&mut (), &[], make_list)?;
    }
    Ok(cx.str_text(before)? == BEFORE)
}

/// Makes a list of 1000 voids and returns void.
fn make_list<'gc, C: HostCx<'gc>>(cx: &mut C, _data: &mut (), _carried: &[C::Value]) -> Result<C::Value, Fault> {
    let void = cx.void();
    cx.list(&[void; 1000])?;
    Ok(void)
}

/// Reads the value of `key` in `table` twice, the first time in a scope that drops it, so the second read finds it through
/// the cell that the first filled. Then it replaces the value in the table, so only the call holds it, and makes `kilobytes`
/// of garbage. Returns the value's text.
#[host_call(crate = ragwort_embedding_host::host, name = "read-then-churn")]
fn read_then_churn<'gc, C: HostCx<'gc>>(cx: &mut C, table: C::Table, key: C::Value, kilobytes: i64) -> Result<String, Fault> {
    let table_value = cx.table_value(table);
    cx.scope(&mut (), &[table_value, key], read_entry)?;
    let value = cx.table_get(table, key)?.ok_or(Fault::Malformed)?;
    let replaced = cx.boolean(false);
    cx.table_set(table, key, replaced)?;
    for _ in 0..kilobytes {
        cx.scope(&mut (), &[], make_kilobyte)?;
    }
    let text = cx.as_str(value).ok_or(Fault::WrongType)?;
    cx.str_text(text)
}

/// Reads the value of key `carried[1]` in table `carried[0]` and returns void.
fn read_entry<'gc, C: HostCx<'gc>>(cx: &mut C, _data: &mut (), carried: &[C::Value]) -> Result<C::Value, Fault> {
    let table = cx.as_table(carried[0]).ok_or(Fault::WrongType)?;
    cx.table_get(table, carried[1])?;
    Ok(cx.void())
}

/// The sum of any number of integers: it has no typed import.
struct SumAll;

impl HostCall for SumAll {
    const DEF: HostDef = HostDef { name: "sum-all", arity: ExpectedArity::AtLeast(0), flags: HostFlags::empty() };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        let mut sum = 0i64;
        for position in 0..cx.len() {
            let arg = cx.arg(position).ok_or(Fault::Malformed)?;
            let number = cx.as_integer(arg).ok_or(Fault::WrongType)?;
            sum = sum.checked_add(number).ok_or(Fault::OutOfRange)?;
        }
        Ok(Reply::Value(cx.integer(sum)?))
    }
}

#[derive(HostLibrary)]
#[host_library(crate = ragwort_embedding_host::host)]
enum Typed {
    #[host(Take0)]
    Take0,
    #[host(Take1)]
    Take1,
    #[host(Take2)]
    Take2,
    #[host(Take3)]
    Take3,
    #[host(Take4)]
    Take4,
    #[host(Take5)]
    Take5,
    #[host(Take6)]
    Take6,
    #[host(Take7)]
    Take7,
    #[host(Take8)]
    Take8,
    #[host(RaiseIt)]
    RaiseIt,
    #[host(CallWith)]
    CallWith,
    #[host(Churn)]
    Churn,
    #[host(SumAll)]
    SumAll,
    #[host(ListsAfter)]
    ListsAfter,
    #[host(ReadThenChurn)]
    ReadThenChurn,
}

static LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<Typed>()];
const HOSTS: HostDispatch = HostDispatch { libs: &LIBS };

/// The number of `sum-all` for `ragwort.host_call`: its position in [`Typed`].
const SUM_ALL: i32 = 12;

/// The number of `churn` for `ragwort.host_call`.
const CHURN: i32 = 11;

/// The typed imports of the module, with their numbers of arguments.
const IMPORTS: [(&str, u32); 14] = [
    ("take0", 0),
    ("take1", 1),
    ("take2", 2),
    ("take3", 3),
    ("take4", 4),
    ("take5", 5),
    ("take6", 6),
    ("take7", 7),
    ("take8", 8),
    ("raise-it", 1),
    ("call-with", 2),
    ("churn", 2),
    ("lists-after", 1),
    ("read-then-churn", 3),
];

/// Builds a module that imports `imports` from `ragwort.host`, each as `arity` `i64`s to `(i32, i64, i64)`, and exports each
/// under its own name as a function that passes its parameters on: what compiled code does for a host call. It also imports
/// `ragwort.host_call` and exports it as `host_call`.
fn caller(imports: &[(&str, u32)]) -> Vec<u8> {
    let mut types = TypeSection::new();
    let mut imported = ImportSection::new();
    let mut functions = FunctionSection::new();
    let mut exports = ExportSection::new();
    let mut code = CodeSection::new();
    let count = imports.len() as u32;
    for (index, (name, arity)) in (0..).zip(imports) {
        types.ty().function(vec![ValType::I64; *arity as usize], [ValType::I32, ValType::I64, ValType::I64]);
        imported.import(HOST_MODULE, name, EntityType::Function(index));
    }
    types.ty().function([ValType::I32, ValType::I32, ValType::I32], [ValType::I32]);
    imported.import("ragwort", "host_call", EntityType::Function(count));
    for (index, (name, arity)) in (0..).zip(imports) {
        functions.function(index);
        let mut function = Function::new([]);
        let mut body = function.instructions();
        for param in 0..*arity {
            body.local_get(param);
        }
        body.call(index).end();
        code.function(&function);
        exports.export(name, ExportKind::Func, count + 1 + index);
    }
    exports.export("host_call", ExportKind::Func, count);
    let mut module = Module::new();
    module.section(&types).section(&imported).section(&functions).section(&exports).section(&code);
    module.finish()
}

/// A runtime with [`Typed`] and the [`caller`] module linked to it.
struct Linked {
    runtime: WasmRuntime<Wasmtime>,
    caller: wasmtime::Instance,
}

impl Linked {
    fn new() -> Self {
        let engine = &test_engine().0;
        let mut runtime = test_runtime(16 << 20, HOSTS);
        let module = engine.load(&caller(&IMPORTS)).expect("the caller module is valid");
        let caller = runtime.instance().link(&module).expect("the caller links");
        Self { runtime, caller }
    }

    /// Runs `body` in a step, with the runtime's session and the caller module.
    fn step<R>(&mut self, body: impl for<'gc> FnOnce(&mut WasmSession<'_, 'gc, Wasmtime>, wasmtime::Instance) -> R) -> R {
        let caller = self.caller;
        self.runtime.step(|session| body(session, caller)).expect("a step")
    }
}

/// Calls the typed import `name` of `caller` with `args` and returns its status and two words.
fn call(instance: &mut WasmtimeInstance, caller: wasmtime::Instance, name: &str, args: &[u64]) -> (i32, u64, u64) {
    let func = caller.get_func(&mut instance.store, name).expect(name);
    let mut params = Vec::new();
    for arg in args {
        params.push(Val::I64(*arg as i64));
    }
    let mut results = [Val::I32(0), Val::I64(0), Val::I64(0)];
    func.call(&mut instance.store, &params, &mut results).expect("the call returns");
    let (Val::I32(status), Val::I64(first), Val::I64(second)) = (&results[0], &results[1], &results[2]) else {
        panic!("the import returns (i32, i64, i64)")
    };
    (*status, *first as u64, *second as u64)
}

/// Calls `index` through `ragwort.host_call` of `caller` with `args` stored at `sp`, and returns its status and the first
/// reply slot.
fn call_by_number(instance: &mut WasmtimeInstance, caller: wasmtime::Instance, index: i32, args: &[u64]) -> (i32, u64) {
    let window = runtime_export(instance, Export::StackWindow, &[]) as u32;
    let (base, end, sp) = window_fields(instance, window);
    assert!(sp + 8 * args.len() as u32 <= end, "the arguments fit the segment");
    let slot = (sp - base) / 8;
    let mut stored = Vec::new();
    for arg in args {
        stored.extend(arg.to_le_bytes());
    }
    instance.write(sp, &stored).expect("the arguments are stored");
    instance.write(window + 8, &(sp + stored.len() as u32).to_le_bytes()).expect("sp is set");
    let host_call = caller.get_typed_func::<(i32, i32, i32), i32>(&mut instance.store, "host_call").expect("host_call");
    let status = host_call.call(&mut instance.store, (index, slot as i32, args.len() as i32)).expect("the call returns");
    let (base, _, _) = window_fields(instance, window);
    let mut word = [0; 8];
    instance.read(base + slot * 8, &mut word).expect("the reply");
    instance.write(window + 8, &(base + slot * 8).to_le_bytes()).expect("sp is set");
    (status, u64::from_le_bytes(word))
}

/// Returns the number of the intrinsic `name`, from the layout JSON next to the asset.
fn intrinsic_number(name: &str) -> i32 {
    let json = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.layout.json"));
    let key = format!("\"intrinsic.{name}.number\": {{ \"type\": \"u16\", \"value\": ");
    let (_, rest) = json.split_once(&key).expect("the intrinsic");
    let (number, _) = rest.split_once(' ').expect("the end of the fact");
    number.parse().expect("a number")
}

/// Runs the intrinsic `name` of the runtime on `argument`, stored at `sp`.
fn intrinsic(instance: &mut WasmtimeInstance, name: &str, argument: u64) -> u64 {
    let window = runtime_export(instance, Export::StackWindow, &[]) as u32;
    let (_, _, sp) = window_fields(instance, window);
    instance.write(sp, &argument.to_le_bytes()).expect("the argument is stored");
    instance.write(window + WINDOW_SP, &(sp + 8).to_le_bytes()).expect("sp is set");
    let run = runtime_func::<(i32, i32), i64>(instance, "gc_intrinsic");
    run.call(&mut instance.store, (intrinsic_number(name), 1)).expect("the intrinsic returns") as u64
}

fn runtime_export(instance: &mut WasmtimeInstance, export: Export, args: &[u64]) -> u64 {
    let mut results = [0; 2];
    instance.call(export, args, &mut results).expect("the export returns");
    results[0]
}

fn window_fields(instance: &mut WasmtimeInstance, window: u32) -> (u32, u32, u32) {
    let mut fields = [0; 12];
    instance.read(window, &mut fields).expect("the stack window");
    let (halves, _) = fields.as_chunks::<4>();
    (u32::from_le_bytes(halves[0]), u32::from_le_bytes(halves[1]), u32::from_le_bytes(halves[2]))
}

/// Returns the runtime's export `name`, typed `P -> R`.
fn runtime_func<P: wasmtime::WasmParams, R: wasmtime::WasmResults>(instance: &mut WasmtimeInstance, name: &str) -> wasmtime::TypedFunc<P, R> {
    let export = instance.linker.borrow().get(&mut instance.store, "gc", name).expect(name);
    let func = export.into_func().expect(name);
    func.typed::<P, R>(&instance.store).expect(name)
}

#[test]
fn typed_imports_take_every_arity_up_to_eight_in_order() {
    let mut linked = Linked::new();
    linked.step(|session, caller| {
        for arity in 0..=8u32 {
            let mut args = Vec::new();
            // Each argument has its own weight, so arguments in another order give another sum.
            let mut expected = 0;
            for position in 1..=i64::from(arity) {
                args.push(fixnum(position));
                expected += position * position;
            }
            if arity == 0 {
                expected = 7;
            }
            let name = format!("take{arity}");
            assert_eq!(call(session.instance(), caller, &name, &args), (HOST_VALUE, fixnum(expected), 0), "{name}");
        }
    });
}

#[test]
fn typed_imports_return_raises_and_tail_calls_as_their_status() {
    let mut linked = Linked::new();
    linked.step(|session, caller| {
        let five = fixnum(5);
        assert_eq!(call(session.instance(), caller, "raise-it", &[five]), (HOST_RAISE, five, 0));
        let procedure = fixnum(9);
        let (status, first, list) = call(session.instance(), caller, "call-with", &[procedure, five]);
        assert_eq!((status, first), (HOST_CALL, procedure));
        let items = session.with_cx(|cx| {
            let items = HostCx::list_items(cx, cx.value_from_bits(list))?.ok_or(Fault::WrongType)?;
            let mut bits = Vec::new();
            for item in items {
                bits.push(item.bits());
            }
            Ok::<Vec<u64>, Fault>(bits)
        });
        assert_eq!(items.expect("a list"), vec![five]);
        // An argument of the wrong type faults, and the fault waits in the state.
        assert_eq!(call(session.instance(), caller, "take1", &[VALUE_NULL]), (HOST_FAULT, 0, 0));
    });
    let fault = linked.runtime.state().borrow_mut().take_fault();
    assert!(matches!(fault, Some(Fault::WrongArgument(_))), "{fault:?}");
}

#[test]
fn a_variadic_or_long_call_goes_through_host_call() {
    let mut linked = Linked::new();
    linked.step(|session, caller| {
        assert_eq!(call_by_number(session.instance(), caller, SUM_ALL, &[]), (HOST_VALUE, fixnum(0)));
        let mut args = Vec::new();
        for number in 1..=12 {
            args.push(fixnum(number));
        }
        assert_eq!(call_by_number(session.instance(), caller, SUM_ALL, &args), (HOST_VALUE, fixnum(78)));
        // A call with a typed import runs by number too.
        assert_eq!(call_by_number(session.instance(), caller, 2, &[fixnum(1), fixnum(2)]), (HOST_VALUE, fixnum(5)));
    });
}

#[test]
fn an_import_that_the_host_lacks_is_refused_when_linking() {
    let engine = &test_engine().0;
    let mut runtime = test_runtime(16 << 20, HOSTS);
    let refused: [(&[(&str, u32)], &str); 3] = [(&[("nope", 1)], "nope"), (&[("take2", 3)], "take2"), (&[("sum-all", 2)], "sum-all")];
    for (imports, name) in refused {
        let module = engine.load(&caller(imports)).expect("the caller module is valid");
        assert_eq!(runtime.instance().link(&module).err(), Some(EngineError::UnknownHost(name.to_string())));
    }
}

#[test]
fn a_host_call_allocates_past_the_arena_and_keeps_what_it_holds() {
    // The arena is 16 MB, and each call makes 40 MB of garbage.
    const KILOBYTES: i64 = 40 << 10;
    let mut linked = Linked::new();
    linked.step(|session, caller| {
        for by_number in [false, true] {
            let instance = session.instance();
            let majors = runtime_func::<(), i64>(instance, "gc_majors");
            let before = majors.call(&mut instance.store, ()).expect("the count");
            // The pair is held only by the call's argument. A weak reference in a root slot tells whether it died.
            let pair = runtime_export(instance, Export::Cons, &[fixnum(1), fixnum(2)]);
            let weak = intrinsic(instance, "make-weak", pair);
            let handle = session.with_cx(|cx| HostCx::root(cx, cx.value_from_bits(weak))).expect("a root");
            let instance = session.instance();
            let list = if by_number {
                let (status, list) = call_by_number(instance, caller, CHURN, &[pair, fixnum(KILOBYTES)]);
                assert_eq!(status, HOST_VALUE);
                assert_eq!(status, HOST_VALUE);
                list
            } else {
                let (status, list, _) = call(instance, caller, "churn", &[pair, fixnum(KILOBYTES)]);
                assert_eq!(status, HOST_VALUE);
                list
            };
            // Each collection frees about an arena of garbage, which the next strings reuse.
            assert!(majors.call(&mut instance.store, ()).expect("the count") >= before + 2, "collections ran in the call");
            // `gc_intrinsic` may collect before it runs, so a root slot holds the list, with the pair in it.
            let _list_root = session.with_cx(|cx| HostCx::root(cx, cx.value_from_bits(list))).expect("a root");
            let weak = session.with_cx(|cx| HostCx::root_value(cx, &handle)).expect("the root").bits();
            let instance = session.instance();
            assert_eq!(intrinsic(instance, "weak/upgrade", weak), pair, "the argument lived");
            let texts = session.with_cx(|cx| {
                let items = HostCx::list_items(cx, cx.value_from_bits(list))?.ok_or(Fault::WrongType)?;
                assert_eq!(items[0].bits(), pair);
                let mut texts = Vec::new();
                for item in &items[1..] {
                    texts.push(HostCx::as_string(cx, *item)?.ok_or(Fault::WrongType)?);
                }
                Ok::<Vec<String>, Fault>(texts)
            });
            assert_eq!(texts.expect("two strings"), [BEFORE, AFTER]);
            let instance = session.instance();
            assert_eq!(runtime_export(instance, Export::Car, &[pair]), fixnum(1));
            assert_eq!(runtime_export(instance, Export::Cdr, &[pair]), fixnum(2));
        }
    });
}

#[test]
fn values_made_outside_a_call_stay_until_the_step_ends() {
    let mut linked = Linked::new();
    linked.step(|session, _caller| {
        let text = session.with_cx(|cx| {
            let text = HostCx::external_string(cx, BEFORE)?;
            Ok::<u64, Fault>(HostCx::str_value(cx, text).bits())
        });
        let text = text.expect("a string");
        let instance = session.instance();
        let majors = runtime_func::<(), i64>(instance, "gc_majors");
        let before = majors.call(&mut instance.store, ()).expect("the count");
        // Garbage as compiled code makes it: 40 MB of vectors of 127 items.
        for _ in 0..(40 << 10) {
            runtime_export(instance, Export::MakeVector, &[127, fixnum(0)]);
        }
        assert!(majors.call(&mut instance.store, ()).expect("the count") > before, "collections ran in the step");
        let read = session.with_cx(|cx| HostCx::as_string(cx, cx.value_from_bits(text)));
        assert_eq!(read.expect("a read").as_deref(), Some(BEFORE));
    });
}

/// A value that a host call makes waits for the next export call to be written to a slot. Calls of `gc_cons` that collect
/// keep it, so each of them writes it first.
#[test]
fn a_value_made_before_an_export_call_that_collects_survives() {
    let mut linked = Linked::new();
    linked.step(|session, caller| {
        let instance = session.instance();
        let majors = runtime_func::<(), i64>(instance, "gc_majors");
        let before = majors.call(&mut instance.store, ()).expect("the count");
        // 40 MB of lists in a 16 MB arena.
        let (status, kept, _) = call(instance, caller, "lists-after", &[fixnum(40 << 10)]);
        assert_eq!((status, kept), (HOST_VALUE, VALUE_TRUE));
        assert!(majors.call(&mut instance.store, ()).expect("the count") > before, "collections ran in the call");
    });
}

/// A value that the host read in place, through a cell of the inline table read, is held as one that an export returned.
#[test]
fn a_value_read_directly_survives_an_allocation_that_collects() {
    let mut linked = Linked::new();
    let kept = linked.step(|session, _caller| {
        let made = session.with_cx(|cx| {
            let key = HostCx::symbol(cx, "text")?;
            let key = HostCx::symbol_value(cx, key);
            let shape = HostCx::shape(cx, &[key])?;
            let text = HostCx::external_string(cx, BEFORE)?;
            let text = HostCx::str_value(cx, text);
            let table = HostCx::shaped_table(cx, shape, &[text])?;
            let table = HostCx::table_value(cx, table);
            Ok::<_, Fault>((HostCx::root(cx, table)?, HostCx::root(cx, key)?, text.bits()))
        });
        let (table, key, text) = made.expect("the table");
        // A weak reference in a root slot tells whether the string died.
        let instance = session.instance();
        let weak = intrinsic(instance, "make-weak", text);
        let weak = session.with_cx(|cx| HostCx::root(cx, cx.value_from_bits(weak))).expect("a root");
        (table, key, weak)
    });
    let (table, key, weak) = kept;
    linked.step(|session, caller| {
        let table = session.with_cx(|cx| HostCx::root_value(cx, &table)).expect("the table").bits();
        let key = session.with_cx(|cx| HostCx::root_value(cx, &key)).expect("the key").bits();
        let weak = session.with_cx(|cx| HostCx::root_value(cx, &weak)).expect("the weak reference").bits();
        let instance = session.instance();
        let text = intrinsic(instance, "weak/upgrade", weak);
        let majors = runtime_func::<(), i64>(instance, "gc_majors");
        let before = majors.call(&mut instance.store, ()).expect("the count");
        let (status, read, _) = call(instance, caller, "read-then-churn", &[table, key, fixnum(40 << 10)]);
        assert_eq!(status, HOST_VALUE);
        assert!(majors.call(&mut instance.store, ()).expect("the count") > before, "collections ran in the call");
        // `gc_intrinsic` may collect before it runs, so root slots hold both strings from here on. If the string of the table died
        // in the call, the weak reference is empty already.
        let _text_root = session.with_cx(|cx| HostCx::root(cx, cx.value_from_bits(text))).expect("a root");
        let _read_root = session.with_cx(|cx| HostCx::root(cx, cx.value_from_bits(read))).expect("a root");
        let instance = session.instance();
        assert_eq!(intrinsic(instance, "weak/upgrade", weak), text, "the value lived");
        let read = session.with_cx(|cx| HostCx::as_string(cx, cx.value_from_bits(read)));
        assert_eq!(read.expect("a read").as_deref(), Some(BEFORE));
    });
}
