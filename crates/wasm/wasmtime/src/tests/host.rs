//! Host calls on the wasm runtime under wasmtime. The calls are those of the VM's tests (`modules-core/src/tests/hosts.rs`), and
//! they give the same results. A small module stands in for compiled code: it calls the import `ragwort.host_call`.

use ragwort_common_front::{Backend, BackendCompile, Callable};
use ragwort_modules_core::{Error, Source, load_with};
use ragwort_common_types::external::ExternalKind;
use ragwort_common_types::gc::{Arena, Gc, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_core::Fault;
use ragwort_common_core::host::{HostCx, HostLibrary, Reply, host_call};
use ragwort_common_core::objects::Module;
use ragwort_wasm_host::{HOST_CALL, HOST_FAULT, HOST_RAISE, HOST_VALUE, HostDispatch, Wasm, WasmHostLib, WasmRuntime, WasmSession, WasmValue};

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
        let linked = instance.linker.borrow().instantiate(&mut instance.store, &caller).expect("the caller links");
        let go = linked.get_typed_func(&mut instance.store, "go").expect("the caller exports go");
        Self { runtime, go }
    }

    /// Runs `body` in a step, in which the test runs code and makes and reads values.
    fn step<R>(&mut self, body: impl for<'gc> FnOnce(&mut Step<'_, '_, 'gc>) -> R) -> R {
        let state = Rc::clone(self.runtime.state());
        let go = &self.go;
        self.runtime.step(|session| body(&mut Step { session, go, state })).expect("a step")
    }
}

/// A step of a [`Hosted`] runtime. Its values are valid until it ends.
struct Step<'a, 's, 'gc> {
    session: &'a mut WasmSession<'s, 'gc, Wasmtime>,
    go: &'a wasmtime::TypedFunc<(i32, i32, i32), i32>,
    state: Rc<RefCell<HostState>>,
}

impl<'gc> Step<'_, '_, 'gc> {
    /// Stores `args` at `sp` of the running segment and raises `sp` past them, as compiled code does, calls host call `index`
    /// through the import, and returns its status and the slots from the base up to `sp`. Then lowers `sp` to where it was.
    fn call(&mut self, index: i32, args: &[WasmValue<'gc>]) -> (i32, Vec<WasmValue<'gc>>) {
        let instance = self.session.instance();
        let window = export(instance, Export::StackWindow, &[]) as u32;
        let (base, end, sp) = stack_window(instance, window);
        let slot = (sp - base) / 8;
        assert!(sp + 8 * args.len() as u32 <= end, "the test's arguments fit the segment");
        let mut stored = Vec::new();
        for arg in args {
            stored.extend(arg.bits().to_le_bytes());
        }
        instance.write(sp, &stored).expect("the arguments are stored");
        instance.write(window + 8, &(sp + stored.len() as u32).to_le_bytes()).expect("sp is set");
        let status = self.go.call(&mut instance.store, (index, slot as i32, args.len() as i32)).expect("the call returns");
        // The call may have moved the segment, but slot offsets stay.
        let (base, _, top) = stack_window(instance, window);
        let mut words = Vec::new();
        for address in (base + slot * 8..top).step_by(8) {
            let mut word = [0; 8];
            instance.read(address, &mut word).expect("a slot");
            words.push(u64::from_le_bytes(word));
        }
        instance.write(window + 8, &(base + slot * 8).to_le_bytes()).expect("sp is set");
        let left = self.session.with_cx(|cx| {
            let mut left = Vec::new();
            for word in words {
                left.push(cx.value_from_bits(word));
            }
            left
        });
        (status, left)
    }

    /// Takes the fault of the last host call.
    fn fault(&self) -> Option<Fault> {
        self.state.borrow_mut().take_fault()
    }

    /// Makes the string `text`.
    fn string(&mut self, text: &str) -> WasmValue<'gc> {
        self.session
            .with_cx(|cx| {
                let made = HostCx::string(cx, text)?;
                Ok::<WasmValue<'gc>, Fault>(HostCx::str_value(cx, made))
            })
            .expect("room for a string")
    }

    /// Reads the string `value`.
    fn read_string(&mut self, value: WasmValue<'gc>) -> Option<String> {
        self.session.with_cx(|cx| HostCx::as_string(cx, value)).expect("the string is read")
    }

    /// Returns the fixnum `number`.
    fn fixnum(&mut self, number: i64) -> WasmValue<'gc> {
        self.session.with_cx(|cx| cx.value_from_bits(fixnum_bits(number)))
    }
}

/// Calls `export` of the runtime and returns its result.
fn export(instance: &mut WasmtimeInstance, export: Export, args: &[u64]) -> u64 {
    let mut results = [0];
    instance.call(export, args, &mut results).expect("the export returns");
    results[0]
}

/// Reads `base`, `end` and `sp` of the stack window at `window`.
fn stack_window(instance: &mut WasmtimeInstance, window: u32) -> (u32, u32, u32) {
    let mut fields = [0; 12];
    instance.read(window, &mut fields).expect("the stack window");
    let (halves, _) = fields.as_chunks::<4>();
    (u32::from_le_bytes(halves[0]), u32::from_le_bytes(halves[1]), u32::from_le_bytes(halves[2]))
}

/// Returns the bits of the fixnum `number`.
fn fixnum_bits(number: i64) -> u64 {
    Value::fixnum(number).expect("a fixnum").to_bits()
}

#[test]
fn host_calls_read_and_make_values_through_the_import() {
    let mut hosted = Hosted::new();
    hosted.step(|step| {
        let text = step.string("hi");
        let (status, reply) = step.call(0, &[text]);
        assert_eq!(status, HOST_VALUE);
        assert_eq!(step.read_string(reply[0]).as_deref(), Some("HI"));

        let numbers = [step.fixnum(1), step.fixnum(2), step.fixnum(3)];
        let list = step.session.with_cx(|cx| HostCx::list(cx, &numbers)).expect("room for a list");
        let six = step.fixnum(6);
        assert_eq!(step.call(1, &[list]), (HOST_VALUE, vec![six]));

        let mixed = step
            .session
            .with_cx(|cx| {
                let truth = HostCx::boolean(cx, true);
                HostCx::list(cx, &[numbers[0], truth])
            })
            .expect("room for a list");
        assert_eq!(step.call(1, &[mixed]).0, HOST_FAULT);
        assert!(matches!(step.fault(), Some(Fault::WrongArgument(_))));
    });
}

#[test]
fn immediates_and_boxed_numbers_go_both_ways() {
    let mut hosted = Hosted::new();
    hosted.step(|step| {
        let big = i64::MAX - 5;
        let minus = step.fixnum(-42);
        let args = step.session.with_cx(|cx| [HostCx::real(cx, 0.1).expect("a real"), minus, HostCx::char(cx, 'λ'), HostCx::boolean(cx, true)]);
        let (status, reply) = step.call(5, &args);
        assert_eq!(status, HOST_VALUE);
        // Four arguments in, one value out: `sp` is just past the reply.
        assert_eq!(reply.len(), 1);
        let items = step
            .session
            .with_cx(|cx| {
                let vector = HostCx::as_vector(cx, reply[0]).ok_or(Fault::WrongType)?;
                HostCx::vector_items(cx, vector)
            })
            .expect("a vector");
        assert_eq!(items.len(), 4);
        step.session.with_cx(|cx| {
            assert_eq!(cx.as_real(items[0]), Some(0.1));
            assert_eq!(cx.as_integer(items[1]), Some(-42));
            assert_eq!(cx.as_char(items[2]), Some('λ'));
            assert_eq!(cx.as_boolean(items[3]), Some(true));
            let bignum = cx.integer(big).expect("a bignum");
            assert!(Value::from_bits(bignum.bits()).as_fixnum().is_none());
        });
    });
}

#[test]
fn each_reply_comes_back_as_its_status() {
    let mut hosted = Hosted::new();
    hosted.step(|step| {
        let (procedure, arg) = (step.fixnum(7), step.fixnum(8));
        assert_eq!(step.call(3, &[arg]), (HOST_RAISE, vec![arg]));
        let (status, reply) = step.call(2, &[procedure, arg]);
        assert_eq!((status, reply[0]), (HOST_CALL, procedure));
        assert_eq!(step.session.with_cx(|cx| HostCx::list_items(cx, reply[1])), Ok(Some(vec![arg])));

        // A host yield needs compiled code that unwinds to the resume loop, and there is no wasm compiler yet.
        assert_eq!(step.call(4, &[arg]), (HOST_FAULT, vec![arg]));
        assert_eq!(step.fault(), Some(Fault::NoCoroutine));
        assert_eq!(step.call(0, &[arg, arg]).0, HOST_FAULT);
        assert_eq!(step.fault(), Some(Fault::Arity));
        assert_eq!(step.call(99, &[]).0, HOST_FAULT);
        assert_eq!(step.fault(), Some(Fault::Malformed));
    });
}

#[test]
fn handles_and_externals_outlive_a_collection() {
    let mut hosted = Hosted::new();
    let (handle, kept) = hosted.step(|step| {
        let text = step.string("kept across a collection");
        let handle = Wasm::<Wasmtime>::handle(step.session, text).expect("a root slot");
        let eleven = step.fixnum(11);
        let (status, wrapped) = step.call(6, &[eleven]);
        assert_eq!(status, HOST_VALUE);
        (handle, Wasm::<Wasmtime>::handle(step.session, wrapped[0]).expect("a root slot"))
    });
    hosted.runtime.collect().expect("a collection");
    hosted.step(|step| {
        let text = Wasm::<Wasmtime>::value(step.session, &handle).expect("the kept string");
        let wrapped = Wasm::<Wasmtime>::value(step.session, &kept).expect("the kept reference");
        assert_eq!(step.read_string(text).as_deref(), Some("kept across a collection"));
        let eleven = step.fixnum(11);
        assert_eq!(step.call(7, &[wrapped]), (HOST_VALUE, vec![eleven]));
    });
    assert_eq!(hosted.runtime.state().borrow().externals(), 1);

    // Its slot freed, the reference is garbage. The collection gives its handle back, and the host drops its data.
    drop(kept);
    hosted.runtime.collect().expect("a collection");
    assert_eq!(hosted.runtime.state().borrow().externals(), 0);
}

/// Returns the address and the slot count of the root table, from the root window.
fn root_table(hosted: &mut Hosted) -> (u32, u32) {
    let instance = hosted.runtime.instance();
    let window = export(instance, Export::RootWindow, &[]) as u32;
    let mut fields = [0; 8];
    instance.read(window, &mut fields).expect("the root window");
    let (halves, _) = fields.as_chunks::<4>();
    (u32::from_le_bytes(halves[0]), u32::from_le_bytes(halves[1]))
}

#[test]
fn handles_grow_the_root_table_and_reuse_freed_slots() {
    let mut hosted = Hosted::new();
    let (first_table, first_len) = root_table(&mut hosted);
    let count = first_len as usize * 3;
    let mut handles = Vec::new();
    for number in 0..count {
        hosted.step(|step| {
            let text = step.string(&format!("handle number {number}"));
            handles.push(Wasm::<Wasmtime>::handle(step.session, text).expect("a root slot"));
        });
    }
    let (table, len) = root_table(&mut hosted);
    assert!(len as usize >= count && table != first_table, "the table grew");
    hosted.runtime.collect().expect("a collection");
    for (number, handle) in handles.iter().enumerate() {
        hosted.step(|step| {
            let text = Wasm::<Wasmtime>::value(step.session, handle).expect("the kept string");
            assert_eq!(step.read_string(text), Some(format!("handle number {number}")));
        });
    }

    // Freed slots are taken again before the table grows.
    handles.truncate(count / 2);
    for _ in count / 2..count {
        hosted.step(|step| {
            let five = step.fixnum(5);
            handles.push(Wasm::<Wasmtime>::handle(step.session, five).expect("a root slot"));
        });
    }
    assert_eq!(root_table(&mut hosted), (table, len));
}

#[test]
fn a_reply_that_does_not_fit_grows_the_segment() {
    let mut hosted = Hosted::new();
    hosted.step(|step| {
        let instance = step.session.instance();
        let window = export(instance, Export::StackWindow, &[]) as u32;
        let (base, end, sp) = stack_window(instance, window);
        let start = (sp - base) / 8;
        // Fill the segment but for one slot: the argument fits, and a reply of two would not.
        let filler = ((end - sp) / 8 - 1) as usize;
        let mut stored = Vec::new();
        for number in 0..filler {
            stored.extend(fixnum_bits(number as i64).to_le_bytes());
        }
        instance.write(sp, &stored).expect("the filler is stored");
        instance.write(window + 8, &(sp + stored.len() as u32).to_le_bytes()).expect("sp is set");

        let eleven = step.fixnum(11);
        assert_eq!(step.call(6, &[eleven]).0, HOST_VALUE);
        let instance = step.session.instance();
        let (base, end, top) = stack_window(instance, window);
        assert!(end - base > (filler as u32 + start + 1) * 8, "the segment grew");
        for number in 0..filler {
            let mut word = [0; 8];
            instance.read(base + (start + number as u32) * 8, &mut word).expect("a slot");
            assert_eq!(u64::from_le_bytes(word), fixnum_bits(number as i64), "the growth kept slot {number}");
        }
        assert_eq!(top, base + (start + filler as u32) * 8);
        instance.write(window + 8, &(base + start * 8).to_le_bytes()).expect("sp is set");
    });
}

/// Finds no module.
struct NoModules;

impl<'gc> ragwort_common_front::module::Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        None
    }
}

#[test]
fn the_wasm_back_end_compiles_into_program_values() {
    let backend = Wasm::<Wasmtime>::new();
    let compiled = Arena::new(1 << 24, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, "1").expect("room for the source");
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &[&session], implicit: &[] };
        let loaded = load_with(mc, symbols, &source, &mut NoModules, &backend as &dyn BackendCompile).map_err(|located| located.error)?;
        let mut programs = 0;
        for thunk in loaded.thunks {
            if ragwort_wasm_compiler::codegen::Compiled::from_value(mc, thunk).map_err(Error::Compile)?.is_some() {
                programs += 1;
            }
        }
        Ok::<usize, Error>(programs)
    });
    assert_eq!(compiled, Ok(1));
}
