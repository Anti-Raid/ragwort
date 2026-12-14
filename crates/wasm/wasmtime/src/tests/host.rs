//! Host calls on the wasm runtime under wasmtime. The calls are those of the VM's tests (`modules-core/src/tests/hosts.rs`), and
//! they give the same results. A small module stands in for compiled code: it calls the import `ragwort.host_call`.

use ragwort_common_front::{Backend, BackendCompile, Callable, CompileError};
use ragwort_modules_core::{Error, Source, load_with};
use ragwort_common_types::external::ExternalKind;
use ragwort_common_types::gc::{Arena, Gc, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_core::Fault;
use ragwort_common_core::host::{HostCx, HostLibrary, Reply, host_call};
use ragwort_common_core::objects::Module;
use ragwort_wasm_host::{HOST_CALL, HOST_FAULT, HOST_RAISE, HOST_VALUE, HostDispatch, Wasm, WasmHostLib, WasmRuntime, WasmValue};

use super::*;

/// The runtime asset, which `scripts/build-wasm-gc.sh` builds.
const RUNTIME: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");

#[host_call(crate = ragwort_common_core::host, name = "shout", flags = DISCARD | REORDER)]
fn shout(text: String) -> String {
    text.to_uppercase()
}

#[host_call(crate = ragwort_common_core::host, name = "sum-list")]
fn sum_list(items: Vec<i64>) -> Result<i64, Fault> {
    let mut sum = 0i64;
    for item in items {
        sum = sum.checked_add(item).ok_or(Fault::OutOfRange)?;
    }
    Ok(sum)
}

#[host_call(crate = ragwort_common_core::host, name = "call-with")]
fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
    let args = cx.list(&[arg])?;
    Ok(Reply::Call(procedure, args))
}

#[host_call(crate = ragwort_common_core::host, name = "raise-it")]
fn raise_it<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> Reply<C::Value> {
    Reply::Raise(value)
}

#[host_call(crate = ragwort_common_core::host, name = "wait-host")]
fn wait_host<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::HostYield(cx.list(&[value])?))
}

/// Returns its arguments as a vector: a real, an integer, a character and a boolean, each made again from its Rust value.
#[host_call(crate = ragwort_common_core::host, name = "echo")]
fn echo<'gc, C: HostCx<'gc>>(cx: &mut C, real: f64, integer: i64, character: char, boolean: bool) -> Result<C::Vector, Fault> {
    let items = [cx.real(real)?, cx.integer(integer)?, cx.char(character), cx.boolean(boolean)];
    cx.vector(&items)
}

/// The data of `wrap`'s references.
struct Wrapped(i64);

static WRAPPED: ExternalKind<Wrapped> = ExternalKind::by_identity("wrapped");

#[host_call(crate = ragwort_common_core::host, name = "wrap")]
fn wrap<'gc, C: HostCx<'gc>>(cx: &mut C, number: i64) -> Result<C::Value, Fault> {
    cx.external(&WRAPPED, Wrapped(number), 8)
}

#[host_call(crate = ragwort_common_core::host, name = "unwrap")]
fn unwrap_it<'gc, C: HostCx<'gc>>(cx: &mut C, wrapped: C::Value) -> Result<i64, Fault> {
    cx.as_external::<Wrapped>(wrapped).map(|data| data.0).ok_or(Fault::WrongType)
}

#[derive(HostLibrary)]
#[host_library(crate = ragwort_common_core::host)]
enum Calls {
    #[host(Shout)]
    Shout,
    #[host(SumList)]
    SumList,
    #[host(CallWith)]
    CallWith,
    #[host(RaiseIt)]
    RaiseIt,
    #[host(WaitHost)]
    WaitHost,
    #[host(Echo)]
    Echo,
    #[host(Wrap)]
    Wrap,
    #[host(UnwrapIt)]
    Unwrap,
}

static LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<Calls>()];
const HOSTS: HostDispatch = HostDispatch { libs: &LIBS };

/// A module that exports `go(index, base, count) -> status`, which calls `ragwort.host_call` with its arguments: what compiled
/// code does for a host call.
const CALLER: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic, version
    0x01, 0x08, 0x01, 0x60, 0x03, 0x7f, 0x7f, 0x7f, 0x01, 0x7f, // type 0: (i32 i32 i32) -> i32
    0x02, 0x15, 0x01, 0x07, b'r', b'a', b'g', b'w', b'o', b'r', b't', 0x09, b'h', b'o', b's', b't', b'_', b'c', b'a', b'l', b'l', 0x00,
    0x00, // import ragwort.host_call: function 0, of type 0
    0x03, 0x02, 0x01, 0x00, // function 1, of type 0
    0x07, 0x06, 0x01, 0x02, b'g', b'o', 0x00, 0x01, // export go = function 1
    0x0a, 0x0c, 0x01, 0x0a, 0x00, 0x20, 0x00, 0x20, 0x01, 0x20, 0x02, 0x10, 0x00, 0x0b, // body: call 0 with the three locals
];

/// A runtime with [`Calls`] and the [`CALLER`] module linked to it.
struct Hosted {
    runtime: WasmRuntime<Wasmtime>,
    go: wasmtime::TypedFunc<(i32, i32, i32), i32>,
}

impl Hosted {
    fn new() -> Self {
        let engine = Wasmtime::new().expect("the engine starts");
        let bytes = std::fs::read(RUNTIME).expect("the runtime asset: build it with scripts/build-wasm-gc.sh");
        let mut runtime = WasmRuntime::new(&engine, &bytes, 16 << 20, HOSTS).expect("the runtime starts");
        let caller = engine.load(CALLER).expect("the caller module is valid");
        let instance = runtime.instance();
        let linked = instance.linker.instantiate(&mut instance.store, &caller).expect("the caller links");
        let go = linked.get_typed_func(&mut instance.store, "go").expect("the caller exports go");
        Self { runtime, go }
    }

    /// Pushes `args`, calls host call `index` through the import, and returns its status and the shadow stack from the base up.
    fn call(&mut self, index: i32, args: &[WasmValue]) -> (i32, Vec<WasmValue>) {
        let instance = self.runtime.instance();
        let base = shadow(instance, Export::ShadowDepth, &[]) as i32;
        for arg in args {
            // A push returns the slot that it filled.
            assert!((shadow(instance, Export::ShadowPush, &[arg.0]) as i64) >= 0);
        }
        let status = self.go.call(&mut instance.store, (index, base, args.len() as i32)).expect("the call returns");
        let depth = shadow(instance, Export::ShadowDepth, &[]) as i32;
        let mut left = Vec::new();
        for slot in base..depth {
            left.push(WasmValue(shadow(instance, Export::ShadowGet, &[slot as u64])));
        }
        shadow(instance, Export::ShadowPop, &[(depth - base) as u64]);
        (status, left)
    }

    /// Takes the fault of the last host call.
    fn fault(&self) -> Option<Fault> {
        self.runtime.state().borrow_mut().take_fault()
    }
}

/// Calls `export` of the runtime and returns its result.
fn shadow(instance: &mut WasmtimeInstance, export: Export, args: &[u64]) -> u64 {
    let mut results = [0];
    instance.call(export, args, &mut results).expect("the export returns");
    results[0]
}

/// Makes the string `text` in a step of `hosted`.
fn string(hosted: &mut Hosted, text: &str) -> WasmValue {
    let mut session = hosted.runtime.begin_step().expect("a step");
    session
        .with_cx(|cx| {
            let made = HostCx::string(cx, text)?;
            Ok::<WasmValue, Fault>(HostCx::str_value(cx, made))
        })
        .expect("room for a string")
}

/// Reads the string `value` in a step of `hosted`.
fn read_string(hosted: &mut Hosted, value: WasmValue) -> Option<String> {
    let mut session = hosted.runtime.begin_step().expect("a step");
    session.with_cx(|cx| HostCx::as_string(cx, value)).expect("the string is read")
}

/// Returns the fixnum `number`. Values made in a step stay valid in later steps until a collection, which runs between steps.
fn fixnum(number: i64) -> WasmValue {
    WasmValue(Value::fixnum(number).expect("a fixnum").to_bits())
}

#[test]
fn host_calls_read_and_make_values_through_the_import() {
    let mut hosted = Hosted::new();
    let text = string(&mut hosted, "hi");
    let (status, reply) = hosted.call(0, &[text]);
    assert_eq!(status, HOST_VALUE);
    assert_eq!(read_string(&mut hosted, reply[0]).as_deref(), Some("HI"));

    let list = {
        let mut session = hosted.runtime.begin_step().expect("a step");
        session.with_cx(|cx| HostCx::list(cx, &[fixnum(1), fixnum(2), fixnum(3)])).expect("room for a list")
    };
    assert_eq!(hosted.call(1, &[list]), (HOST_VALUE, vec![fixnum(6)]));

    let mixed = {
        let mut session = hosted.runtime.begin_step().expect("a step");
        session.with_cx(|cx| HostCx::list(cx, &[fixnum(1), WasmValue(Value::TRUE.to_bits())])).expect("room for a list")
    };
    assert_eq!(hosted.call(1, &[mixed]).0, HOST_FAULT);
    assert!(matches!(hosted.fault(), Some(Fault::WrongArgument(_))));
}

#[test]
fn immediates_and_boxed_numbers_go_both_ways() {
    let mut hosted = Hosted::new();
    let big = i64::MAX - 5;
    let args = {
        let mut session = hosted.runtime.begin_step().expect("a step");
        session.with_cx(|cx| [HostCx::real(cx, 0.1).expect("a real"), fixnum(-42), HostCx::char(cx, 'λ'), HostCx::boolean(cx, true)])
    };
    let (status, reply) = hosted.call(5, &args);
    assert_eq!(status, HOST_VALUE);
    let mut session = hosted.runtime.begin_step().expect("a step");
    let items = session
        .with_cx(|cx| {
            let vector = HostCx::as_vector(cx, reply[0]).ok_or(Fault::WrongType)?;
            HostCx::vector_items(cx, vector)
        })
        .expect("a vector");
    assert_eq!(items.len(), 4);
    session.with_cx(|cx| {
        assert_eq!(cx.as_real(items[0]), Some(0.1));
        assert_eq!(cx.as_integer(items[1]), Some(-42));
        assert_eq!(cx.as_char(items[2]), Some('λ'));
        assert_eq!(cx.as_boolean(items[3]), Some(true));
        let bignum = cx.integer(big).expect("a bignum");
        assert!(Value::from_bits(bignum.0).as_fixnum().is_none());
    });
}

#[test]
fn each_reply_comes_back_as_its_status() {
    let mut hosted = Hosted::new();
    let (procedure, arg) = (fixnum(7), fixnum(8));
    assert_eq!(hosted.call(3, &[arg]), (HOST_RAISE, vec![arg]));
    let (status, reply) = hosted.call(2, &[procedure, arg]);
    assert_eq!((status, reply[0]), (HOST_CALL, procedure));
    let mut session = hosted.runtime.begin_step().expect("a step");
    assert_eq!(session.with_cx(|cx| HostCx::list_items(cx, reply[1])), Ok(Some(vec![arg])));
    drop(session);

    // A host yield needs compiled code that unwinds to the resume loop, and there is no wasm compiler yet.
    assert_eq!(hosted.call(4, &[arg]), (HOST_FAULT, vec![arg]));
    assert_eq!(hosted.fault(), Some(Fault::NoCoroutine));
    assert_eq!(hosted.call(0, &[arg, arg]).0, HOST_FAULT);
    assert_eq!(hosted.fault(), Some(Fault::Arity));
    assert_eq!(hosted.call(99, &[]).0, HOST_FAULT);
    assert_eq!(hosted.fault(), Some(Fault::Malformed));
}

#[test]
fn handles_and_externals_outlive_a_collection() {
    let mut hosted = Hosted::new();
    let text = string(&mut hosted, "kept across a collection");
    let handle = {
        let mut session = hosted.runtime.begin_step().expect("a step");
        Wasm::<Wasmtime>::handle(&mut session, text).expect("a root slot")
    };
    let (status, wrapped) = hosted.call(6, &[fixnum(11)]);
    assert_eq!(status, HOST_VALUE);
    let kept = {
        let mut session = hosted.runtime.begin_step().expect("a step");
        Wasm::<Wasmtime>::handle(&mut session, wrapped[0]).expect("a root slot")
    };
    hosted.runtime.collect().expect("a collection");
    let (text, wrapped) = {
        let mut session = hosted.runtime.begin_step().expect("a step");
        (Wasm::<Wasmtime>::value(&mut session, &handle).expect("the kept string"), Wasm::<Wasmtime>::value(&mut session, &kept).expect("the kept reference"))
    };
    assert_eq!(read_string(&mut hosted, text).as_deref(), Some("kept across a collection"));
    assert_eq!(hosted.call(7, &[wrapped]), (HOST_VALUE, vec![fixnum(11)]));
    assert_eq!(hosted.runtime.state().borrow().externals(), 1);

    // Its slot freed, the reference is garbage. The collection gives its handle back, and the host drops its data.
    drop(kept);
    hosted.runtime.collect().expect("a collection");
    assert_eq!(hosted.runtime.state().borrow().externals(), 0);
}

/// Finds no module.
struct NoModules;

impl<'gc> ragwort_common_front::module::Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        None
    }
}

#[test]
fn the_wasm_back_end_cannot_compile_yet() {
    let backend = Wasm::<Wasmtime>::new();
    let failed = Arena::new(1 << 24, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, "1").expect("room for the source");
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &[&session], implicit: &[] };
        load_with(mc, symbols, &source, &mut NoModules, &backend as &dyn BackendCompile).map(drop).map_err(|located| located.error)
    });
    assert_eq!(failed, Err(Error::Compile(CompileError::NoCompiler)));
}
