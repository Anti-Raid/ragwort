use super::*;
use ragwort_common_types::gc::Value;
use ragwort_wasm_gc::KINDS;
use ragwort_common_intrinsics::IntrinsicIndex;
use ragwort_common_core::layout::{
    IMMUTABLE_VECTOR, INDEX_MASK, MARKS_OFFSET, PAGE, PAIR, RECORD_WORDS, VECTOR, kind_of_type_in, kind_types_in,
};
use wasm_encoder::{
    CodeSection, ConstExpr, ExportKind, ExportSection, Function, FunctionSection, GlobalSection, GlobalType, MemorySection,
    MemoryType, Module,
};
use wasmtime::{Engine, Instance, Linker, Memory, Store, TypedFunc, WasmParams, WasmResults};

const ERROR_SENTINEL: u64 = 1;
const RUNTIME: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");

/// A fast path that the test module exports under its runtime export's name, minus the `gc_` prefix.
#[derive(Clone, Copy)]
enum Probe {
    Car,
    Cdr,
    BoxGet,
    VectorLen,
    VectorRef,
    StructRef,
    IsFixnum,
    IsPair,
    IsVector,
    StructIs,
    BoxSet,
    VectorSet,
    /// Calls of standard intrinsics through `gc_intrinsic`.
    CallCar,
    CallStringAppend,
    CallListTail,
    CallVectorSet,
    CallFxAdd,
}

impl Probe {
    const ALL: [Probe; 17] = [
        Probe::Car,
        Probe::Cdr,
        Probe::BoxGet,
        Probe::VectorLen,
        Probe::VectorRef,
        Probe::StructRef,
        Probe::IsFixnum,
        Probe::IsPair,
        Probe::IsVector,
        Probe::StructIs,
        Probe::BoxSet,
        Probe::VectorSet,
        Probe::CallCar,
        Probe::CallStringAppend,
        Probe::CallListTail,
        Probe::CallVectorSet,
        Probe::CallFxAdd,
    ];

    fn name(self) -> &'static str {
        match self {
            Probe::Car => "car",
            Probe::Cdr => "cdr",
            Probe::BoxGet => "box_get",
            Probe::VectorLen => "vector_len",
            Probe::VectorRef => "vector_ref",
            Probe::StructRef => "struct_ref",
            Probe::IsFixnum => "is_fixnum",
            Probe::IsPair => "is_pair",
            Probe::IsVector => "is_vector",
            Probe::StructIs => "struct_is",
            Probe::BoxSet => "box_set",
            Probe::VectorSet => "vector_set",
            Probe::CallCar => "call_car",
            Probe::CallStringAppend => "call_string_append",
            Probe::CallListTail => "call_list_tail",
            Probe::CallVectorSet => "call_vector_set",
            Probe::CallFxAdd => "call_fx_add",
        }
    }

    fn params(self) -> &'static [ValType] {
        match self {
            Probe::VectorRef | Probe::StructRef => &[ValType::I64, ValType::I32],
            Probe::StructIs
            | Probe::BoxSet
            | Probe::CallStringAppend
            | Probe::CallListTail
            | Probe::CallFxAdd => &[ValType::I64, ValType::I64],
            Probe::CallVectorSet => &[ValType::I64, ValType::I64, ValType::I64],
            Probe::VectorSet => &[ValType::I64, ValType::I32, ValType::I64],
            _ => &[ValType::I64],
        }
    }

    fn result(self) -> ValType {
        match self {
            Probe::VectorLen
            | Probe::IsFixnum
            | Probe::IsPair
            | Probe::IsVector
            | Probe::StructIs
            | Probe::BoxSet
            | Probe::VectorSet => ValType::I32,
            _ => ValType::I64,
        }
    }

    /// Returns the name of the intrinsic that the probe calls, if it calls one.
    fn intrinsic(self) -> Option<&'static str> {
        match self {
            Probe::CallCar => Some("car"),
            Probe::CallStringAppend => Some("string-append"),
            Probe::CallListTail => Some("list-tail"),
            Probe::CallVectorSet => Some("vector-set!"),
            Probe::CallFxAdd => Some("fx+"),
            _ => None,
        }
    }

    fn emit(self, paths: &FastPaths, index: &IntrinsicIndex, code: &mut InstructionSink<'_>) {
        if let Some(name) = self.intrinsic() {
            let op = index.find(name).expect("the runtime has the intrinsic");
            let args: Vec<u32> = (0..self.params().len() as u32).collect();
            paths.intrinsic_call(code, u32::from(op), &args);
            return;
        }
        match self {
            Probe::Car => paths.car(code, 0),
            Probe::Cdr => paths.cdr(code, 0),
            Probe::BoxGet => paths.box_get(code, 0),
            Probe::VectorLen => paths.vector_len(code, 0),
            Probe::VectorRef => paths.vector_ref(code, 0, 1),
            Probe::StructRef => paths.struct_ref(code, 0, 1),
            Probe::IsFixnum => paths.is_fixnum(code, 0),
            Probe::IsPair => paths.is_pair(code, 0),
            Probe::IsVector => paths.is_vector(code, 0),
            Probe::StructIs => paths.struct_is(code, 0, 1),
            Probe::BoxSet => paths.box_set(code, 0, 1),
            Probe::VectorSet => paths.vector_set(code, 0, 1, 2),
            _ => {}
        }
    }
}

/// Returns the runtime asset's bytes.
fn runtime_bytes() -> Vec<u8> {
    std::fs::read(RUNTIME).expect("the runtime asset: build it with scripts/build-wasm-gc.sh")
}

/// Returns the index of intrinsics in the runtime asset's custom section.
fn runtime_index() -> IntrinsicIndex {
    IntrinsicIndex::from_module(&runtime_bytes()).expect("the runtime asset has an intrinsics section")
}

/// Returns the descriptor in the runtime asset's custom section.
fn runtime_descriptor() -> Descriptor {
    Descriptor::from_module(&runtime_bytes()).expect("the runtime asset has a layout section")
}

/// Builds a module that imports the runtime as `gc`, exports `init` (loads the bases, returns whether the stamps match)
/// and one function per probe, built for `layout`.
fn probe_module(layout: &RuntimeLayout) -> Vec<u8> {
    let mut types = TypeSection::new();
    let mut imports = ImportSection::new();
    imports.import("gc", "memory", MemoryType { minimum: 0, maximum: None, memory64: false, shared: false, page_size_log2: None });
    let functions = Import::declare(&mut types, &mut imports, "gc", 0, 0);
    let mut globals = GlobalSection::new();
    for _ in 0..4 {
        globals.global(GlobalType { val_type: ValType::I32, mutable: true, shared: false }, &ConstExpr::i32_const(0));
    }
    let mut declared = FunctionSection::new();
    let mut code = CodeSection::new();
    let mut exports = ExportSection::new();
    let index = runtime_index();
    let first_type = Import::COUNT as u32;
    let first_function = Import::COUNT as u32;

    types.ty().function([], [ValType::I32]);
    declared.function(first_type);
    let paths = FastPaths { layout, memory: 0, heap_base: 0, records_base: 1, marking: 2, window: 3, scratch: 0, imports: functions };
    let mut init = Function::new([]);
    paths.load_bases(&mut init.instructions());
    paths.stamp_matches(&mut init.instructions());
    init.instructions().end();
    code.function(&init);
    exports.export("init", ExportKind::Func, first_function);

    for (position, probe) in (1..).zip(Probe::ALL) {
        types.ty().function(probe.params().iter().copied(), [probe.result()]);
        declared.function(first_type + position);
        let paths = FastPaths { scratch: probe.params().len() as u32, ..paths };
        let mut function = Function::new([(1, ValType::I32)]);
        probe.emit(&paths, &index, &mut function.instructions());
        function.instructions().end();
        code.function(&function);
        exports.export(probe.name(), ExportKind::Func, first_function + position);
    }

    let mut module = Module::new();
    module.section(&types).section(&imports).section(&declared).section(&globals).section(&exports).section(&code);
    module.finish()
}

/// The runtime asset and the probe module, linked in one store, inside a step of a fresh arena.
struct Linked {
    store: Store<()>,
    runtime: Instance,
    probes: Instance,
    memory: Memory,
    /// Whether the probes were built from the runtime's own descriptor. Probes built from an edited one stand for a
    /// compiler that knows less, and their stamp differs.
    built_for_runtime: bool,
}

impl Linked {
    fn new() -> Self {
        Self::with(&runtime_descriptor())
    }

    /// Links probes built from `descriptor`, which must have the runtime's encoding, to the runtime.
    fn with(descriptor: &Descriptor) -> Self {
        let layout = RuntimeLayout::new(descriptor).expect("the descriptor has this crate's encoding");
        let engine = Engine::default();
        let runtime_module = wasmtime::Module::new(&engine, runtime_bytes()).expect("the runtime compiles");
        let probe_module = wasmtime::Module::new(&engine, probe_module(&layout)).expect("the probe module is valid");
        let mut store = Store::new(&engine, ());
        let mut linker = Linker::new(&engine);
        // These tests make no host objects, so the host refuses each one as a wrong type.
        linker.func_wrap("ragwort", "host_object", |_op: i32, _handle: i64, _exchange: i32| -> i64 { -3 }).expect("the import is defined");
        let runtime = linker.instantiate(&mut store, &runtime_module).expect("the runtime instantiates");
        linker.instance(&mut store, "gc", runtime).expect("the runtime links");
        let probes = linker.instantiate(&mut store, &probe_module).expect("the probes link to the runtime");
        let memory = runtime.get_memory(&mut store, "memory").expect("the runtime's memory");
        let mut linked = Self { store, runtime, probes, memory, built_for_runtime: *descriptor == runtime_descriptor() };
        linked.start();
        linked
    }

    /// Starts a fresh arena and a step, and loads the heap base into the probe module.
    fn start(&mut self) {
        assert_eq!(self.runtime_call::<(i32, i32), i32>("gc_init", (8 << 20, 4)), 0);
        assert_eq!(self.runtime_call::<(), i32>("gc_begin_step", ()), 0);
        let matches = self.probe_call::<(), i32>("init", ()) == 1;
        assert_eq!(matches, self.built_for_runtime, "the stamps differ: rebuild the runtime asset");
    }

    fn runtime_call<P: WasmParams, R: WasmResults>(&mut self, name: &str, args: P) -> R {
        let function: TypedFunc<P, R> = self.runtime.get_typed_func(&mut self.store, name).expect(name);
        function.call(&mut self.store, args).expect(name)
    }

    fn probe_call<P: WasmParams, R: WasmResults>(&mut self, name: &str, args: P) -> R {
        let function: TypedFunc<P, R> = self.probes.get_typed_func(&mut self.store, name).expect(name);
        function.call(&mut self.store, args).expect(name)
    }

    fn last_error(&mut self) -> i32 {
        self.runtime_call::<(), i32>("gc_last_error", ())
    }

    /// Leaves a failure status behind, which a call that reaches the runtime clears and a fast path keeps.
    fn fail(&mut self) {
        assert_eq!(self.runtime_call::<i64, i64>("gc_car", fixnum(1) as i64) as u64, ERROR_SENTINEL);
        assert_ne!(self.last_error(), 0);
    }

    fn symbol(&mut self, name: &str) -> u64 {
        let address = self.runtime_call::<i32, i32>("gc_scratch_reserve", name.len() as i32);
        self.memory.write(&mut self.store, address as usize, name.as_bytes()).expect("scratch");
        self.runtime_call::<i32, i64>("gc_intern_from_scratch", name.len() as i32) as u64
    }

    fn cons(&mut self, head: u64, tail: u64) -> u64 {
        self.runtime_call::<(i64, i64), i64>("gc_cons", (head as i64, tail as i64)) as u64
    }

    fn list(&mut self, items: &[u64]) -> u64 {
        let mut list = Value::NULL.to_bits();
        for &item in items.iter().rev() {
            list = self.cons(item, list);
        }
        list
    }

    /// Returns a struct type named `name` with fields `fields`, a subtype of `parent` unless it is `#f`.
    fn struct_type(&mut self, name: &str, parent: u64, fields: &[&str]) -> u64 {
        let name = self.symbol(name);
        let mut names = Vec::new();
        let mut flags = Vec::new();
        for field in fields {
            names.push(self.symbol(field));
            flags.push(fixnum(0));
        }
        let (names, flags) = (self.list(&names), self.list(&flags));
        let no = Value::FALSE.to_bits() as i64;
        let ty = self.runtime_call::<(i64, i64, i64, i64, i64, i64), i64>(
            "gc_make_struct_type",
            (name as i64, parent as i64, names as i64, flags as i64, fixnum(0) as i64, no),
        );
        assert_ne!(ty as u64, ERROR_SENTINEL);
        ty as u64
    }

    /// Returns an instance of `ty` whose `count` fields hold 10, 20, 30 and so on.
    fn instance_of(&mut self, ty: u64, count: i32) -> u64 {
        let instance = self.runtime_call::<i64, i64>("gc_make_struct", ty as i64);
        for field in 0..count {
            let status = self.runtime_call::<(i64, i32, i64), i32>(
                "gc_struct_init_field",
                (instance, field, fixnum(10 * (i64::from(field) + 1)) as i64),
            );
            assert_eq!(status, 0);
        }
        instance as u64
    }

    /// Returns a struct instance whose three fields hold 10, 20 and 30.
    fn instance(&mut self) -> u64 {
        let ty = self.struct_type("point", Value::FALSE.to_bits(), &["x", "y", "z"]);
        self.instance_of(ty, 3)
    }

    /// Values of many kinds, including ones that no fast path accepts.
    fn samples(&mut self) -> Vec<u64> {
        let pair = self.cons(fixnum(1), fixnum(2));
        let vector = self.runtime_call::<(i32, i64), i64>("gc_make_vector", (3, fixnum(5) as i64));
        assert_eq!(self.runtime_call::<(i64, i32, i64), i32>("gc_vector_set", (vector, 1, fixnum(9) as i64)), 0);
        let frozen = self.runtime_call::<i64, i64>("gc_vector_freeze", vector);
        let empty = self.runtime_call::<(i32, i64), i64>("gc_make_vector", (0, fixnum(0) as i64));
        let cell = self.runtime_call::<i64, i64>("gc_make_box", fixnum(4) as i64);
        let instance = self.instance();
        let symbol = self.symbol("pair?");
        // Bytevectors have the type number after immutable vectors.
        let bytes = self.runtime_call::<(i32, i32), i64>("gc_make_bytevector", (3, 7)) as u64;
        let mut samples = vec![pair, vector as u64, frozen as u64, empty as u64, cell as u64, instance, symbol, bytes];
        samples.extend([fixnum(42), fixnum(-1), Value::FALSE.to_bits(), Value::NULL.to_bits(), Value::char('a').to_bits()]);
        samples.push(ERROR_SENTINEL);
        samples
    }
}

fn fixnum(number: i64) -> u64 {
    Value::fixnum(number).expect("fixnum").to_bits()
}

#[test]
fn the_runtime_publishes_one_descriptor_in_its_section_and_its_memory() {
    let mut linked = Linked::new();
    let address = linked.runtime_call::<(), i32>("gc_layout_descriptor", ()) as usize;
    let length = linked.runtime_call::<(), i32>("gc_layout_descriptor_len", ()) as usize;
    let mut bytes = vec![0; length];
    linked.memory.read(&linked.store, address, &mut bytes).expect("the descriptor");
    let exported = Descriptor::parse(&bytes).expect("the exported descriptor parses");
    assert_eq!(exported, runtime_descriptor());
    assert_eq!(exported, ragwort_wasm_gc::layout(), "the asset was built from other sources: rebuild it");
    assert_eq!(linked.runtime_call::<(), i64>("gc_layout_stamp", ()) as u64, exported.stamp());
    assert_ne!(exported.stamp(), Descriptor::with_kinds(&KINDS).stamp(), "the stamp covers the intrinsics");
    assert_eq!(exported.get(Key::Intrinsics), Some(runtime_index().hash()));
    assert_eq!(RuntimeLayout::new(&exported).map(|layout| layout.disabled()), Ok(Vec::new()));
}

/// Every key that the fast paths can do without.
const OPTIONAL: [Key; 18] = [
    Key::Objects,
    Key::IndexMask,
    Key::LengthShift,
    Key::Pair,
    Key::Vector,
    Key::ImmutableVector,
    Key::Box,
    Key::Struct,
    Key::StructType,
    Key::KindOfClass,
    Key::KindOfTypes,
    Key::KindOfConstants,
    Key::Barrier,
    Key::PageShift,
    Key::RecordWords,
    Key::MarksOffset,
    Key::CardsOffset,
    Key::CardShift,
];

/// Returns the runtime's descriptor with `value` in place of the value of `key`.
fn changed(key: Key, value: u64) -> Descriptor {
    let mut descriptor = runtime_descriptor();
    descriptor.remove(key);
    descriptor.push(key as u32, value);
    descriptor
}

fn disabled(descriptor: &Descriptor) -> Vec<&'static str> {
    RuntimeLayout::new(descriptor).expect("the runtime's encoding").disabled()
}

#[test]
fn a_descriptor_without_optional_facts_gives_calls_that_answer_the_same() {
    let mut descriptor = runtime_descriptor();
    for key in OPTIONAL {
        descriptor.remove(key);
    }
    assert_eq!(disabled(&descriptor), ["objects", "pair", "vectors", "box", "structs", "kinds", "barrier"]);
    let mut linked = Linked::with(&descriptor);
    let mut values = linked.samples();
    let ty = linked.struct_type("pt", Value::FALSE.to_bits(), &["x"]);
    values.push(linked.instance_of(ty, 1));
    for value in values {
        for (probe, export) in [("car", "gc_car"), ("cdr", "gc_cdr"), ("box_get", "gc_box_get")] {
            let expected = linked.runtime_call::<i64, i64>(export, value as i64);
            linked.fail();
            assert_eq!(linked.probe_call::<i64, i64>(probe, value as i64), expected, "{probe} of {value:#x}");
            if expected as u64 != ERROR_SENTINEL {
                assert_eq!(linked.last_error(), 0, "{probe} of {value:#x} did not call the runtime");
            }
        }
        for (probe, export) in [("vector_ref", "gc_vector_ref"), ("struct_ref", "gc_struct_ref")] {
            let expected = linked.runtime_call::<(i64, i32), i64>(export, (value as i64, 0));
            linked.fail();
            assert_eq!(linked.probe_call::<(i64, i32), i64>(probe, (value as i64, 0)), expected, "{probe} of {value:#x}");
            if expected as u64 != ERROR_SENTINEL {
                assert_eq!(linked.last_error(), 0, "{probe} of {value:#x} did not call the runtime");
            }
        }
        let expected = linked.runtime_call::<i64, i32>("gc_vector_len", value as i64);
        assert_eq!(linked.probe_call::<i64, i32>("vector_len", value as i64), expected, "vector_len of {value:#x}");
        let kind = Kind::of_in(Value::from_bits(value), &KINDS);
        assert_eq!(linked.probe_call::<i64, i32>("is_pair", value as i64), i32::from(kind == Kind::Pair));
        assert_eq!(linked.probe_call::<i64, i32>("is_vector", value as i64), i32::from(kind == Kind::Vector));
        let expected = linked.runtime_call::<(i64, i64), i32>("gc_struct_is", (value as i64, ty as i64));
        assert_eq!(linked.probe_call::<(i64, i64), i32>("struct_is", (value as i64, ty as i64)), expected);
    }
    let vector = linked.old_vector();
    let pair = linked.cons(fixnum(7), fixnum(8));
    assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, 1, pair as i64)), 0);
    linked.collect("gc_collect_minor", None);
    let vector = linked.root(0);
    let pair = linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (vector as i64, 1)) as u64;
    assert_eq!(linked.runtime_call::<i64, i64>("gc_car", pair as i64) as u64, fixnum(7));
}

#[test]
fn an_unknown_key_changes_only_the_stamp() {
    let mut descriptor = runtime_descriptor();
    descriptor.push(0xFFFF, 1);
    let known = RuntimeLayout::new(&runtime_descriptor()).expect("the runtime's encoding");
    let extended = RuntimeLayout::new(&descriptor).expect("the runtime's encoding");
    assert_ne!(extended.stamp, known.stamp);
    assert_eq!(RuntimeLayout { stamp: known.stamp, ..extended }, known);
    // A runtime without the key is noticed when the module is loaded.
    let mut linked = Linked::new();
    let module = wasmtime::Module::new(linked.store.engine(), probe_module(&RuntimeLayout::new(&descriptor).expect("encoding")));
    let mut linker = Linker::new(linked.store.engine());
    linker.instance(&mut linked.store, "gc", linked.runtime).expect("the runtime links");
    let probes = linker.instantiate(&mut linked.store, &module.expect("valid")).expect("the probes link");
    let init: TypedFunc<(), i32> = probes.get_typed_func(&mut linked.store, "init").expect("init");
    assert_eq!(init.call(&mut linked.store, ()).expect("init"), 0);
}

#[test]
fn an_unknown_barrier_kind_makes_every_store_call_the_barrier() {
    let descriptor = changed(Key::Barrier, 2);
    assert_eq!(disabled(&descriptor), ["barrier"]);
    let mut linked = Linked::with(&descriptor);
    // A fixnum stored into a young vector needs no barrier, but without the barrier's facts the call happens.
    let vector = linked.vector(4);
    linked.fail();
    assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, 1, fixnum(3) as i64)), 0);
    assert_eq!(linked.last_error(), 0, "the store skipped the barrier");
    let vector = linked.old_vector();
    let pair = linked.cons(fixnum(7), fixnum(8));
    assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, 2, pair as i64)), 0);
    linked.collect("gc_collect_minor", None);
    let vector = linked.root(0);
    let pair = linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (vector as i64, 2)) as u64;
    assert_eq!(linked.runtime_call::<i64, i64>("gc_car", pair as i64) as u64, fixnum(7));
}

#[test]
fn another_encoding_or_kind_numbering_is_refused() {
    assert_eq!(RuntimeLayout::new(&changed(Key::TagMask, 7)), Err(Mismatch(Key::TagMask)));
    assert_eq!(RuntimeLayout::new(&changed(Key::KindNames, 1)), Err(Mismatch(Key::KindNames)));
    let mut descriptor = runtime_descriptor();
    descriptor.remove(Key::False);
    assert_eq!(RuntimeLayout::new(&descriptor), Err(Mismatch(Key::False)));
}

#[test]
fn values_the_emitted_code_cannot_use_disable_their_group() {
    let everything = ["objects", "pair", "vectors", "box", "structs", "barrier"];
    assert_eq!(disabled(&changed(Key::IndexMask, u64::from(u32::MAX))), everything);
    assert_eq!(disabled(&changed(Key::Objects, 2)), everything);
    assert_eq!(disabled(&changed(Key::PageShift, 40)), ["barrier"]);
    assert_eq!(disabled(&changed(Key::CardShift, 0)), ["barrier"]);
    assert_eq!(disabled(&changed(Key::MarksOffset, 1 << 20)), ["barrier"]);
    // The pair's tail field past its last field.
    let pair = ObjectEntry { layout: PAIR, first: 0, second: PAIR.fields as usize };
    assert_eq!(disabled(&changed(Key::Pair, pair.pack())), ["pair"]);
    let immutable = ObjectEntry { layout: ObjectLayout { fields: 1, ..IMMUTABLE_VECTOR }, first: 0, second: 0 };
    assert_eq!(disabled(&changed(Key::ImmutableVector, immutable.pack())), ["vectors"]);
    let mut descriptor = runtime_descriptor();
    descriptor.remove(Key::KindOfTypes);
    descriptor.push(Key::KindOfTypes as u32, 5 << 8);
    assert_eq!(disabled(&descriptor), ["kinds"]);
    assert_eq!(disabled(&changed(Key::KindOfClass, 0)), ["kinds"]);
}

#[test]
fn field_reads_return_what_the_exports_return() {
    let mut linked = Linked::new();
    for value in linked.samples() {
        for (probe, export) in [("car", "gc_car"), ("cdr", "gc_cdr"), ("box_get", "gc_box_get")] {
            let expected = linked.runtime_call::<i64, i64>(export, value as i64);
            let expected_error = linked.last_error();
            let got = linked.probe_call::<i64, i64>(probe, value as i64);
            assert_eq!(got, expected, "{probe} of {value:#x}");
            if expected as u64 == ERROR_SENTINEL {
                assert_eq!(linked.last_error(), expected_error, "{probe} of {value:#x}");
            }
        }
        let expected = linked.runtime_call::<i64, i32>("gc_vector_len", value as i64);
        assert_eq!(linked.probe_call::<i64, i32>("vector_len", value as i64), expected, "vector_len of {value:#x}");
    }
}

#[test]
fn item_reads_check_the_index_as_the_exports_do() {
    let mut linked = Linked::new();
    for value in linked.samples() {
        for index in [0, 1, 2, 3, i32::MAX, -1] {
            for (probe, export) in [("vector_ref", "gc_vector_ref"), ("struct_ref", "gc_struct_ref")] {
                let expected = linked.runtime_call::<(i64, i32), i64>(export, (value as i64, index));
                let expected_error = linked.last_error();
                let got = linked.probe_call::<(i64, i32), i64>(probe, (value as i64, index));
                assert_eq!(got, expected, "{probe} of {value:#x} at {index}");
                if expected as u64 == ERROR_SENTINEL {
                    assert_eq!(linked.last_error(), expected_error, "{probe} of {value:#x} at {index}");
                }
            }
        }
    }
}

#[test]
fn type_tests_agree_with_the_runtime_kinds() {
    let mut linked = Linked::new();
    // References to the other vector types, such as external vectors: `vector?` is true for them, though no item read
    // reads them inline. Only the bits are tested, so no such object is needed.
    let mut values = linked.samples();
    for number in 0..kind_types_in(&KINDS) {
        if kind_of_type_in(number, &KINDS) == Kind::Vector && number != VECTOR.number && number != IMMUTABLE_VECTOR.number {
            values.push(1 << INDEX_SHIFT | u64::from(number) << TYPE_SHIFT | OBJECT_TAG);
        }
    }
    assert!(values.len() > linked.samples().len(), "no other vector type: the test needs another sample");
    for value in values {
        let kind = linked.runtime_call::<i64, i32>("gc_kind_of", value as i64);
        assert_eq!(kind, i32::from(Kind::of_in(Value::from_bits(value), &KINDS).number()));
        let is_pair = i32::from(kind == i32::from(Kind::Pair.number()));
        let is_vector = i32::from(kind == i32::from(Kind::Vector.number()));
        assert_eq!(linked.probe_call::<i64, i32>("is_pair", value as i64), is_pair, "{value:#x}");
        assert_eq!(linked.probe_call::<i64, i32>("is_vector", value as i64), is_vector, "{value:#x}");
        assert_eq!(linked.probe_call::<i64, i32>("is_fixnum", value as i64), i32::from(value & 1 == 0));
    }
}

#[test]
fn a_new_arena_needs_the_heap_base_loaded_again() {
    let mut linked = Linked::new();
    linked.start();
    let pair = linked.cons(fixnum(3), fixnum(4));
    assert_eq!(linked.probe_call::<i64, i64>("car", pair as i64) as u64, fixnum(3));
}

#[test]
fn a_struct_check_answers_as_the_export_does_for_types_and_subtypes() {
    let mut linked = Linked::new();
    let parent = linked.struct_type("shape", Value::FALSE.to_bits(), &["x"]);
    let child = linked.struct_type("circle", parent, &["r"]);
    let other = linked.struct_type("unrelated", Value::FALSE.to_bits(), &[]);
    let (shape, circle) = (linked.instance_of(parent, 1), linked.instance_of(child, 2));
    let mut values = linked.samples();
    values.extend([shape, circle]);
    // A reference with a struct type's index but a pair's type number.
    let forged = child & !(TYPE_MASK << TYPE_SHIFT) | u64::from(PAIR.number) << TYPE_SHIFT;
    let types = [parent, child, other, circle, forged, fixnum(3), Value::FALSE.to_bits()];
    for value in values {
        for ty in types {
            let expected = linked.runtime_call::<(i64, i64), i32>("gc_struct_is", (value as i64, ty as i64));
            let expected_error = linked.last_error();
            let got = linked.probe_call::<(i64, i64), i32>("struct_is", (value as i64, ty as i64));
            assert_eq!(got, expected, "struct_is {value:#x} {ty:#x}");
            if expected < 0 {
                assert_eq!(linked.last_error(), expected_error);
            }
        }
    }
    assert_eq!(linked.probe_call::<(i64, i64), i32>("struct_is", (circle as i64, parent as i64)), 1);
    assert_eq!(linked.probe_call::<(i64, i64), i32>("struct_is", (shape as i64, child as i64)), 0);
}

/// Byte address where a kind module's checks store one result byte per sample.
const RESULTS: u32 = 1 << 20;
/// The most samples a kind module holds: their words sit below `RESULTS`.
const MOST_SAMPLES: usize = (RESULTS / 8) as usize;

/// Builds a module with its own memory that exports `memory` and, for each set in `sets`, `kinds<i>(n)`: for each of the
/// `n` words at address 0, it stores at `RESULTS` one byte, `is_kind` of the word. `kinds<sets.len()>` stores `is_false`.
fn kind_module(sets: &[Kinds], layout: &RuntimeLayout) -> Vec<u8> {
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], []);
    let mut memories = MemorySection::new();
    memories.memory(MemoryType { minimum: 32, maximum: None, memory64: false, shared: false, page_size_log2: None });
    let mut declared = FunctionSection::new();
    let mut code = CodeSection::new();
    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    let paths = FastPaths { layout, memory: 0, heap_base: 0, records_base: 0, marking: 0, window: 0, scratch: 0, imports: [0; Import::COUNT] };
    for position in 0..=sets.len() {
        // Locals: 0 = sample count, 1 = sample number, 2 = sample word.
        let mut function = Function::new([(1, ValType::I32), (1, ValType::I64)]);
        let mut sink = function.instructions();
        sink.block(BlockType::Empty).loop_(BlockType::Empty);
        sink.local_get(1).local_get(0).i32_ge_u().br_if(1);
        let word = MemArg { offset: 0, align: 3, target: MemArgTarget::Memory(0), ordering: None };
        sink.local_get(1).i32_const(3).i32_shl().i64_load(word).local_set(2);
        sink.local_get(1);
        match sets.get(position) {
            Some(&kinds) => paths.is_kind(&mut sink, 2, kinds),
            None => paths.is_false(&mut sink, 2),
        }
        let byte = MemArg { offset: u64::from(RESULTS), align: 0, target: MemArgTarget::Memory(0), ordering: None };
        sink.i32_store8(byte);
        sink.local_get(1).i32_const(1).i32_add().local_set(1).br(0).end().end().end();
        declared.function(0);
        code.function(&function);
        exports.export(&format!("kinds{position}"), ExportKind::Func, position as u32);
    }
    let mut module = Module::new();
    module.section(&types).section(&declared).section(&memories).section(&exports).section(&code);
    module.finish()
}

/// Words of every tag: every type number, constant ids with and without bits between the tag and the id, characters,
/// strings, cursors, numbers, and pseudo-random words.
fn kind_samples() -> Vec<u64> {
    let mut words = Vec::new();
    for number in 0..=TYPE_MASK {
        words.push((number % 7 + 1) << INDEX_SHIFT | number << TYPE_SHIFT | OBJECT_TAG);
    }
    for id in (0..80).chain([1000, (1 << 31) - 2, (1 << 31) - 1]) {
        words.push(id << CONSTANT_SHIFT | CONSTANT_TAG);
        words.push(id << CONSTANT_SHIFT | 0xABC0 | CONSTANT_TAG);
    }
    for character in ['a', '\0', 'λ', '\u{10FFFF}'] {
        words.push(Value::char(character).to_bits());
    }
    words.extend([CHAR_BIT | 0xFFF0 | CONSTANT_TAG, INLINE_STRING_TAG, 0x6162_6335 | INLINE_STRING_TAG, CURSOR_TAG]);
    words.extend([0, 2, u64::MAX - 1, FLONUM_MASK, u64::MAX, ERROR_SENTINEL, FALSE, Value::NIL.to_bits()]);
    let mut state = 0x9E37_79B9_7F4A_7C15_u64;
    while words.len() < MOST_SAMPLES {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        words.push(state);
    }
    words
}

/// Runs each set's checks over every sample and compares them with `expected`.
fn check_kinds(sets: &[Kinds], expected: fn(Kinds, u64) -> bool, expected_false: fn(u64) -> bool) {
    let layout = RuntimeLayout::new(&runtime_descriptor()).expect("the runtime's encoding");
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, kind_module(sets, &layout)).expect("the kind module is valid");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("the kind module instantiates");
    let memory = instance.get_memory(&mut store, "memory").expect("memory");
    let samples = kind_samples();
    let mut bytes = Vec::new();
    for &word in &samples {
        bytes.extend(word.to_le_bytes());
    }
    memory.write(&mut store, 0, &bytes).expect("samples fit");
    for position in 0..=sets.len() {
        let run: TypedFunc<i32, ()> = instance.get_typed_func(&mut store, &format!("kinds{position}")).expect("run");
        run.call(&mut store, samples.len() as i32).expect("run");
        let mut results = vec![0; samples.len()];
        memory.read(&store, RESULTS as usize, &mut results).expect("results");
        for (&word, &result) in samples.iter().zip(&results) {
            let wanted = match sets.get(position) {
                Some(&kinds) => expected(kinds, word),
                None => expected_false(word),
            };
            assert_eq!(result == 1, wanted, "set {position} on {word:#018x}");
        }
    }
}

fn kind_of_word(kinds: Kinds, word: u64) -> bool {
    kinds.has(Kind::of_in(Value::from_bits(word), &KINDS))
}

fn false_word(word: u64) -> bool {
    Value::from_bits(word).is_false()
}

#[test]
fn kind_checks_agree_with_kind_of_on_every_tag() {
    let mut sets = Vec::new();
    for &kind in Kind::ALL {
        sets.push(Kinds::of(kind));
        sets.push(Kinds::of(kind).not());
    }
    sets.push(Kinds::NONE);
    sets.push(Kinds::ALL);
    sets.push(Kinds::of(Kind::Number).or(Kinds::of(Kind::String)));
    sets.push(Kinds::of(Kind::Boolean).or(Kinds::of(Kind::Null)).or(Kinds::of(Kind::Void)));
    sets.push(Kinds::of(Kind::Procedure).or(Kinds::of(Kind::Struct)).or(Kinds::of(Kind::Char)));
    check_kinds(&sets, kind_of_word, false_word);
}

#[test]
fn the_common_cases_take_the_fast_path() {
    let mut linked = Linked::new();
    let pair = linked.cons(fixnum(1), fixnum(2));
    let vector = linked.runtime_call::<(i32, i64), i64>("gc_make_vector", (3, fixnum(5) as i64));
    let cell = linked.runtime_call::<i64, i64>("gc_make_box", fixnum(4) as i64);
    let ty = linked.struct_type("point", Value::FALSE.to_bits(), &["x"]);
    let instance = linked.instance_of(ty, 1) as i64;
    let mut statuses = Vec::new();
    linked.fail();
    linked.probe_call::<i64, i64>("car", pair as i64);
    statuses.push(("car", linked.last_error()));
    linked.probe_call::<i64, i64>("box_get", cell);
    statuses.push(("box_get", linked.last_error()));
    linked.probe_call::<i64, i32>("vector_len", vector);
    statuses.push(("vector_len", linked.last_error()));
    linked.probe_call::<(i64, i32), i64>("vector_ref", (vector, 2));
    statuses.push(("vector_ref", linked.last_error()));
    linked.probe_call::<(i64, i32), i64>("struct_ref", (instance, 0));
    statuses.push(("struct_ref", linked.last_error()));
    assert_eq!(linked.probe_call::<(i64, i64), i32>("struct_is", (instance, ty as i64)), 1);
    statuses.push(("struct_is", linked.last_error()));
    for (probe, status) in statuses {
        assert_ne!(status, 0, "{probe} called the runtime");
    }
}

impl Linked {
    fn vector(&mut self, len: i32) -> u64 {
        self.runtime_call::<(i32, i64), i64>("gc_make_vector", (len, Value::FALSE.to_bits() as i64)) as u64
    }

    /// Ends the step, runs `collection` (`gc_collect`, `gc_collect_minor`, or `gc_collect_slice` with `work`), and
    /// begins a new step.
    fn collect(&mut self, collection: &str, work: Option<i32>) {
        assert_eq!(self.runtime_call::<(), i32>("gc_end_step", ()), 0);
        let status = match work {
            Some(work) => self.runtime_call::<i32, i32>(collection, work),
            None => self.runtime_call::<(), i32>(collection, ()),
        };
        assert!(status >= 0, "{collection}: {status}");
        assert_eq!(self.runtime_call::<(), i32>("gc_begin_step", ()), 0);
    }

    fn root(&mut self, index: i32) -> u64 {
        self.runtime_call::<i32, i64>("gc_get_root", index) as u64
    }

    fn set_root(&mut self, index: i32, value: u64) {
        assert_eq!(self.runtime_call::<(i32, i64), i32>("gc_set_root", (index, value as i64)), 0);
    }

    /// Returns a vector in root 0 that a major collection has made old.
    fn old_vector(&mut self) -> u64 {
        let vector = self.vector(4);
        self.set_root(0, vector);
        self.collect("gc_collect", None);
        self.root(0)
    }

    /// Stores a new pair as item 1 of the vector in root 0 through the fast path, and watches it from root 1. Returns
    /// whether the store called the runtime.
    fn store_watched_pair(&mut self) -> bool {
        let vector = self.root(0);
        let pair = self.cons(fixnum(7), fixnum(8));
        let watch = self.runtime_call::<i64, i64>("gc_make_weak", pair as i64) as u64;
        self.set_root(1, watch);
        self.fail();
        assert_eq!(self.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, 1, pair as i64)), 0);
        self.last_error() == 0
    }
}

#[test]
fn stores_return_what_the_exports_return_and_land() {
    let mut linked = Linked::new();
    let fresh = linked.cons(fixnum(5), fixnum(6));
    for value in linked.samples() {
        for new in [fixnum(9), fresh] {
            let expected = linked.runtime_call::<(i64, i64), i32>("gc_box_set", (value as i64, new as i64));
            let expected_error = linked.last_error();
            assert_eq!(linked.probe_call::<(i64, i64), i32>("box_set", (value as i64, new as i64)), expected);
            if expected < 0 {
                assert_eq!(linked.last_error(), expected_error);
            } else {
                assert_eq!(linked.runtime_call::<i64, i64>("gc_box_get", value as i64) as u64, new);
            }
            for index in [0, 2, 3, -1] {
                let args = (value as i64, index, new as i64);
                let expected = linked.runtime_call::<(i64, i32, i64), i32>("gc_vector_set", args);
                let expected_error = linked.last_error();
                assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", args), expected, "{value:#x} {index}");
                if expected < 0 {
                    assert_eq!(linked.last_error(), expected_error);
                } else {
                    assert_eq!(linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (value as i64, index)) as u64, new);
                }
            }
        }
    }
}

#[test]
fn only_an_object_stored_into_an_old_owner_calls_the_barrier() {
    let mut linked = Linked::new();
    let young = linked.vector(2);
    let pair = linked.cons(fixnum(1), fixnum(2));
    linked.fail();
    assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (young as i64, 0, pair as i64)), 0);
    assert_ne!(linked.last_error(), 0, "a young owner called the barrier");
    let old = linked.old_vector();
    linked.fail();
    assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (old as i64, 0, fixnum(3) as i64)), 0);
    assert_ne!(linked.last_error(), 0, "an immediate called the barrier");
    assert!(linked.store_watched_pair(), "an object stored into an old owner skipped the barrier");
    let cell = linked.runtime_call::<i64, i64>("gc_make_box", fixnum(0) as i64) as u64;
    linked.set_root(2, cell);
    linked.collect("gc_collect", None);
    let (cell, pair) = (linked.root(2), linked.cons(fixnum(1), fixnum(2)));
    linked.fail();
    assert_eq!(linked.probe_call::<(i64, i64), i32>("box_set", (cell as i64, pair as i64)), 0);
    assert_eq!(linked.last_error(), 0, "an object stored into an old box skipped the barrier");
}

#[test]
fn a_young_object_stored_into_an_old_one_survives_a_minor_collection() {
    let mut linked = Linked::new();
    let vector = linked.vector(200);
    linked.set_root(0, vector);
    linked.collect("gc_collect", None);
    let vector = linked.root(0);
    // Store where the slot starts a card, so a barrier that names the slot before it dirties the wrong card.
    let slot = (vector >> INDEX_SHIFT) + 1;
    let index = ((64 - slot % 64) % 64) as i32;
    let pair = linked.cons(fixnum(7), fixnum(8));
    let watch = linked.runtime_call::<i64, i64>("gc_make_weak", pair as i64) as u64;
    linked.set_root(1, watch);
    assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, index, pair as i64)), 0);
    linked.collect("gc_collect_minor", None);
    let watch = linked.root(1);
    let pair = linked.runtime_call::<i64, i64>("gc_weak_get", watch as i64) as u64;
    assert_ne!(pair, Value::NIL.to_bits(), "the stored pair was collected");
    let vector = linked.root(0);
    assert_eq!(linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (vector as i64, index)) as u64, pair);
}

/// Vectors between a root and the vector that holds the moved pair, so marking reaches that vector late.
const CHAIN: usize = 2000;

impl Linked {
    /// Returns the vector at the end of the chain that starts at `head`.
    fn chain_end(&mut self, head: u64) -> u64 {
        let mut link = head;
        for _ in 0..CHAIN {
            link = self.runtime_call::<(i64, i32), i64>("gc_vector_ref", (link as i64, 0)) as u64;
        }
        link
    }
}

impl Linked {
    /// Returns whether the object `value` refers to is marked, read from the page records as the collector keeps them.
    fn is_marked(&mut self, value: u64) -> bool {
        let records = self.runtime_call::<(), i32>("gc_records_base", ()) as u64;
        let index = value >> INDEX_SHIFT & INDEX_MASK;
        let word = index / PAGE * RECORD_WORDS + MARKS_OFFSET + index % PAGE / 64;
        let mut bytes = [0; 8];
        self.memory.read(&self.store, (records + word * 8) as usize, &mut bytes).expect("the records");
        u64::from_le_bytes(bytes) >> (index % 64) & 1 == 1
    }
}

#[test]
fn an_object_moved_into_a_marked_owner_while_a_major_collection_marks_survives_it() {
    // A pair that marking has not reached yet moves from the end of a long chain into a vector that marking has already
    // scanned, and the chain lets it go. The store must mark the pair. Objects do not move while marking runs, so the
    // test keeps their references across slices.
    let mut reached = 0;
    for (owner, holder) in [(0, 2), (2, 0)] {
        let mut linked = Linked::new();
        let target = linked.vector(2);
        // Only the target holds the witness, so the witness is marked once the target has been scanned.
        let witness = linked.vector(1);
        assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gc_vector_set", (target as i64, 0, witness as i64)), 0);
        let end = linked.vector(1);
        let pair = linked.cons(fixnum(7), fixnum(8));
        assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gc_vector_set", (end as i64, 0, pair as i64)), 0);
        let mut head = end;
        for _ in 0..CHAIN {
            let link = linked.vector(1);
            assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gc_vector_set", (link as i64, 0, head as i64)), 0);
            head = link;
        }
        linked.set_root(owner, target);
        linked.set_root(holder, head);
        linked.collect("gc_collect", None);
        linked.collect("gc_collect_slice", Some(1));
        let (target, head) = (linked.root(owner), linked.root(holder));
        let witness = linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (target as i64, 0)) as u64;
        let end = linked.chain_end(head);
        let pair = linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (end as i64, 0)) as u64;
        let mut slices = 0;
        while !linked.is_marked(witness) && slices < 10_000 {
            linked.collect("gc_collect_slice", Some(64));
            slices += 1;
        }
        if linked.is_marked(pair) {
            continue;
        }
        reached += 1;
        let watch = linked.runtime_call::<i64, i64>("gc_make_weak", pair as i64) as u64;
        linked.set_root(1, watch);
        // Dirty the slot's card first: while marking runs, a store into a dirty card still needs the barrier.
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (target as i64, 1, witness as i64)), 0);
        linked.fail();
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (target as i64, 1, pair as i64)), 0);
        assert_eq!(linked.last_error(), 0, "a store while marking skipped the barrier");
        let empty = Value::FALSE.to_bits() as i64;
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (end as i64, 0, empty)), 0);
        linked.collect("gc_collect", None);
        let watch = linked.root(1);
        let pair = linked.runtime_call::<i64, i64>("gc_weak_get", watch as i64) as u64;
        assert_ne!(pair, Value::NIL.to_bits(), "the moved pair was collected (owner {owner})");
        let target = linked.root(owner);
        assert_eq!(linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (target as i64, 1)) as u64, pair);
        assert_eq!(linked.runtime_call::<i64, i64>("gc_car", pair as i64) as u64, fixnum(7));
    }
    assert!(reached > 0, "marking never scanned the target before the end of the chain");
}

#[test]
fn a_store_into_a_dirty_card_skips_the_barrier_and_its_object_survives() {
    let mut linked = Linked::new();
    let vector = linked.vector(200);
    linked.set_root(0, vector);
    linked.collect("gc_collect", None);
    let vector = linked.root(0);
    // The first index whose slot starts a card, so the next index shares its card and the one 64 later does not.
    let index = ((64 - ((vector >> INDEX_SHIFT) + 1) % 64) % 64) as i32;
    let mut called = Vec::new();
    for (root, at) in [(1, index), (2, index + 1), (3, index + 64)] {
        let pair = linked.cons(fixnum(i64::from(at)), fixnum(0));
        let watch = linked.runtime_call::<i64, i64>("gc_make_weak", pair as i64) as u64;
        linked.set_root(root, watch);
        linked.fail();
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, at, pair as i64)), 0);
        called.push(linked.last_error() == 0);
    }
    assert_eq!(called, [true, false, true], "the barrier calls for a clean card, a dirty one, and the next clean one");
    linked.collect("gc_collect_minor", None);
    let vector = linked.root(0);
    for (root, at) in [(1, index), (2, index + 1), (3, index + 64)] {
        let watch = linked.root(root);
        let pair = linked.runtime_call::<i64, i64>("gc_weak_get", watch as i64) as u64;
        assert_ne!(pair, Value::NIL.to_bits(), "the pair at {at} was collected");
        assert_eq!(linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (vector as i64, at)) as u64, pair);
        assert_eq!(linked.runtime_call::<i64, i64>("gc_car", pair as i64) as u64, fixnum(i64::from(at)));
    }
}

#[test]
fn the_runtime_publishes_one_index_of_intrinsics_in_its_section_and_its_memory() {
    let mut linked = Linked::new();
    let address = linked.runtime_call::<(), i32>("gc_intrinsic_index", ()) as usize;
    let length = linked.runtime_call::<(), i32>("gc_intrinsic_index_len", ()) as usize;
    let mut bytes = vec![0; length];
    linked.memory.read(&linked.store, address, &mut bytes).expect("the index");
    let exported = IntrinsicIndex::parse(&bytes).expect("the exported index parses");
    assert_eq!(exported, runtime_index());
    assert_eq!(exported, ragwort_common_intrinsics::index(), "the asset was built from other sources: rebuild it");
}

impl Linked {
    /// Returns the slots in use below `sp` of the running segment, from the stack window.
    fn stack_depth(&mut self) -> i32 {
        let window = self.runtime_call::<(), i32>("gc_stack_window", ()) as usize;
        let mut fields = [0; 12];
        self.memory.read(&self.store, window, &mut fields).expect("the window");
        let base = u32::from_le_bytes([fields[0], fields[1], fields[2], fields[3]]);
        let sp = u32::from_le_bytes([fields[8], fields[9], fields[10], fields[11]]);
        ((sp - base) / 8) as i32
    }

    fn string(&mut self, text: &str) -> u64 {
        let address = self.runtime_call::<i32, i32>("gc_scratch_reserve", text.len() as i32);
        self.memory.write(&mut self.store, address as usize, text.as_bytes()).expect("scratch");
        self.runtime_call::<i32, i64>("gc_string_from_scratch", text.len() as i32) as u64
    }
}

#[test]
fn intrinsic_calls_return_what_the_intrinsics_return() {
    let mut linked = Linked::new();
    let pair = linked.cons(fixnum(1), fixnum(2));
    assert_eq!(linked.probe_call::<i64, i64>("call_car", pair as i64) as u64, fixnum(1));
    assert_eq!(linked.probe_call::<i64, i64>("call_car", fixnum(1) as i64) as u64, ERROR_SENTINEL);
    assert_ne!(linked.last_error(), 0);
    assert_eq!(linked.stack_depth(), 0);

    let list = linked.list(&[fixnum(1), fixnum(2), fixnum(3)]);
    let tail = linked.probe_call::<(i64, i64), i64>("call_list_tail", (list as i64, fixnum(1) as i64)) as u64;
    assert_eq!(linked.runtime_call::<i64, i64>("gc_car", tail as i64) as u64, fixnum(2));

    assert_eq!(linked.probe_call::<(i64, i64), i64>("call_fx_add", (fixnum(2) as i64, fixnum(3) as i64)) as u64, fixnum(5));
    // Two fixnums whose sum is not one, and the first argument must be the first operand.
    let mut largest = i64::MAX;
    while Value::fixnum(largest).is_none() {
        largest >>= 1;
    }
    let big = fixnum(largest);
    assert_eq!(linked.probe_call::<(i64, i64), i64>("call_fx_add", (big as i64, big as i64)) as u64, ERROR_SENTINEL);

    let vector = linked.runtime_call::<(i32, i64), i64>("gc_make_vector", (3, fixnum(0) as i64)) as u64;
    let stored = linked.probe_call::<(i64, i64, i64), i64>("call_vector_set", (vector as i64, fixnum(2) as i64, fixnum(9) as i64));
    assert_ne!(stored as u64, ERROR_SENTINEL);
    assert_eq!(linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (vector as i64, 2)) as u64, fixnum(9));
    assert_eq!(linked.runtime_call::<(i64, i32), i64>("gc_vector_ref", (vector as i64, 1)) as u64, fixnum(0));

    let left = linked.string("ab");
    let right = linked.string("cd");
    let joined = linked.probe_call::<(i64, i64), i64>("call_string_append", (left as i64, right as i64)) as u64;
    let expected = linked.string("abcd");
    assert_eq!(linked.runtime_call::<(i64, i64), i32>("gc_equal", (joined as i64, expected as i64)), 1);
    let reversed = linked.string("cdab");
    assert_eq!(linked.runtime_call::<(i64, i64), i32>("gc_equal", (joined as i64, reversed as i64)), 0);
    assert_eq!(linked.stack_depth(), 0);
}

#[test]
fn the_first_kind_entry_of_a_class_counts() {
    let mut descriptor = Descriptor::with_kinds(&KINDS);
    let first = descriptor.all(Key::KindOfClass)[0];
    // A later entry for the same class with another kind.
    descriptor.push(Key::KindOfClass as u32, (first & !0xFF) | ((first + 1) & 0xFF));
    let read = RuntimeLayout::new(&descriptor).expect("encoding");
    let expected = RuntimeLayout::new(&Descriptor::with_kinds(&KINDS)).expect("encoding");
    assert_eq!(read.kinds, expected.kinds);
}
