use super::*;
use ragwort_common_types::gc::Value;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_wasm_layout::{
    ALLOC_CURSOR, ALLOC_END, ALLOC_YOUNG, ARITY_REST, HINT_CELL_BYTES, HINT_CELL_POSITION, HINT_CELL_SHAPE, HINT_EPOCH_SHIFT,
    EXTERNAL_INDEXED, INDEX_MASK, KINDS, LENGTH_SHIFT, MARKS_OFFSET, PAGE, RECORD_WORDS, ROOTS_BASE, ROOTS_LEN, TABLE, TABLE_RECORD,
    TABLE_RECORD_SHAPE, TABLE_SHAPE, WASM_CLOSURE, WASM_CLOSURE_ARITY, WASM_CLOSURE_FUNC, WASM_WINDER, WASM_WINDER_AFTER,
    WASM_WINDER_BEFORE, WASM_WINDER_PARENT, WINDOW_SP,
};
use wasm_encoder::{
    CodeSection, ConstExpr, ExportKind, ExportSection, Function, FunctionSection, GlobalSection, GlobalType, MemorySection,
    MemoryType, Module,
};
use wasmtime::{Caller, Engine, Extern, Func, Instance, Linker, Memory, Store, TypedFunc, Val, WasmParams, WasmResults};

const ERROR_SENTINEL: u64 = 1;
const RUNTIME: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");

/// A fast path that the test module exports under its runtime export's name, minus the prefix.
#[derive(Clone, Copy)]
enum Probe {
    Car,
    Cdr,
    BoxGet,
    IsFixnum,
    IsPair,
    IsVector,
    BoxSet,
    VectorSet,
    Cons,
    MakeBox,
    MakeWinder,
    MakeClosure,
    MakeClosureWide,
    MakeVector,
    MakeVectorEmpty,
    MakeVectorWide,
    /// Makes a struct of two fields.
    MakeStruct,
    /// Reads of the first and third upvalue of a closure.
    ClosureFirst,
    ClosureThird,
    /// Calls of standard intrinsics through their exports.
    CallCar,
    CallStringAppend,
    CallListTail,
    CallVectorSet,
    CallQuotient,
    CallLength,
    CallIsList,
    /// Inline table reads, each with its own cell.
    TableRef,
    TableRefOther,
}

impl Probe {
    const ALL: [Probe; 28] = [
        Probe::Car,
        Probe::Cdr,
        Probe::BoxGet,
        Probe::IsFixnum,
        Probe::IsPair,
        Probe::IsVector,
        Probe::BoxSet,
        Probe::VectorSet,
        Probe::Cons,
        Probe::MakeBox,
        Probe::MakeWinder,
        Probe::MakeClosure,
        Probe::MakeClosureWide,
        Probe::MakeVector,
        Probe::MakeVectorEmpty,
        Probe::MakeVectorWide,
        Probe::MakeStruct,
        Probe::ClosureFirst,
        Probe::ClosureThird,
        Probe::CallCar,
        Probe::CallStringAppend,
        Probe::CallListTail,
        Probe::CallVectorSet,
        Probe::CallQuotient,
        Probe::CallLength,
        Probe::CallIsList,
        Probe::TableRef,
        Probe::TableRefOther,
    ];

    fn name(self) -> &'static str {
        match self {
            Probe::Car => "car",
            Probe::Cdr => "cdr",
            Probe::BoxGet => "box_get",
            Probe::IsFixnum => "is_fixnum",
            Probe::IsPair => "is_pair",
            Probe::IsVector => "is_vector",
            Probe::BoxSet => "box_set",
            Probe::VectorSet => "vector_set",
            Probe::Cons => "cons",
            Probe::MakeBox => "make_box",
            Probe::MakeWinder => "make_winder",
            Probe::MakeClosure => "make_closure",
            Probe::MakeClosureWide => "make_closure_wide",
            Probe::MakeVector => "make_vector",
            Probe::MakeVectorEmpty => "make_vector_empty",
            Probe::MakeVectorWide => "make_vector_wide",
            Probe::MakeStruct => "make_struct",
            Probe::ClosureFirst => "closure_first",
            Probe::ClosureThird => "closure_third",
            Probe::CallCar => "call_car",
            Probe::CallStringAppend => "call_string_append",
            Probe::CallListTail => "call_list_tail",
            Probe::CallVectorSet => "call_vector_set",
            Probe::CallQuotient => "call_quotient",
            Probe::CallLength => "call_length",
            Probe::CallIsList => "call_is_list",
            Probe::TableRef => "table_ref",
            Probe::TableRefOther => "table_ref_other",
        }
    }

    fn params(self) -> &'static [ValType] {
        match self {
            Probe::MakeClosure | Probe::MakeClosureWide => &[ValType::I32],
            Probe::Cons
            | Probe::BoxSet
            | Probe::CallStringAppend
            | Probe::CallListTail
            | Probe::CallQuotient
            | Probe::TableRef
            | Probe::TableRefOther => &[ValType::I64, ValType::I64],
            Probe::MakeWinder | Probe::CallVectorSet | Probe::MakeVector | Probe::MakeStruct => &[ValType::I64, ValType::I64, ValType::I64],
            Probe::VectorSet => &[ValType::I64, ValType::I32, ValType::I64],
            _ => &[ValType::I64],
        }
    }

    fn results(self) -> &'static [ValType] {
        match self {
            Probe::IsFixnum
            | Probe::IsPair
            | Probe::IsVector
            | Probe::BoxSet
            | Probe::VectorSet => &[ValType::I32],
            _ => &[ValType::I64],
        }
    }

    /// Returns the name of the intrinsic that the probe calls, if it calls one.
    fn intrinsic(self) -> Option<&'static str> {
        match self {
            Probe::CallCar => Some("car"),
            Probe::CallStringAppend => Some("string-append"),
            Probe::CallListTail => Some("list-tail"),
            Probe::CallVectorSet => Some("vector-set!"),
            Probe::CallQuotient => Some("quotient"),
            Probe::CallLength => Some("length"),
            Probe::CallIsList => Some("list?"),
            _ => None,
        }
    }

    /// Emits the probe, with calls of the helpers of [`PROBE_HELPERS`] from function `helpers` on if there are any.
    fn emit(self, paths: &FastPaths, code: &mut InstructionSink<'_>, helpers: Option<u32>) {
        let (mut barrier, mut tables, mut cons, mut make_closure) = (None, None, None, None);
        if let Some(first) = helpers {
            barrier = Some(first);
            tables = Some(TableHelpers { read: first + 1, get: first + 2 });
            cons = Some(first + 3);
            make_closure = Some(first + 4);
        }
        if let Some(name) = self.intrinsic() {
            let args: Vec<u32> = (0..self.params().len() as u32).collect();
            paths.intrinsic_call(code, import_of(name), &args, &[], None);
            return;
        }
        match self {
            Probe::Car => paths.car(code, 0),
            Probe::Cdr => paths.cdr(code, 0),
            Probe::BoxGet => paths.box_get(code, 0),
            Probe::IsFixnum => paths.is_fixnum(code, 0),
            Probe::IsPair => paths.is_pair(code, 0),
            Probe::IsVector => paths.is_vector_object(code, 0),
            Probe::BoxSet => paths.box_set(code, 0, 1, barrier),
            Probe::VectorSet => {
                paths.store_vector_item(code, 0, 1, 2, barrier);
                code.i32_const(0);
            }
            Probe::Cons => paths.cons(code, 0, 1, &[], cons),
            Probe::MakeBox => paths.make_box(code, 0, &[]),
            Probe::MakeWinder => paths.make_winder(code, 0, 1, Some(2), &[]),
            Probe::MakeClosure => paths.make_closure(code, |c| { c.local_get(0); }, ARITY_REST | 2, 3, &[], make_closure),
            Probe::MakeClosureWide => paths.make_closure(code, |c| { c.local_get(0); }, 1, MAX_INLINE_UPVALUES + 2, &[], None),
            Probe::MakeVector => paths.make_vector(code, import_of("vector"), &[0, 1, 2], &[], None),
            Probe::MakeVectorEmpty => paths.make_vector(code, import_of("vector"), &[], &[], None),
            Probe::MakeVectorWide => paths.make_vector(code, import_of("vector"), &[0; MAX_INLINE_ITEMS + 1], &[], None),
            Probe::MakeStruct => paths.make_struct(code, import_of("make-struct"), &[0, 1, 2], &[], None),
            Probe::ClosureFirst => paths.closure_item(code, 0, 0),
            Probe::ClosureThird => paths.closure_item(code, 0, 2),
            Probe::TableRef => paths.table_ref_hinted(code, 0, 1, CELLS, 0, 3, &[], tables),
            Probe::TableRefOther => paths.table_ref_hinted(code, 0, 1, CELLS, HINT_CELL_BYTES, 3, &[], tables),
            _ => {}
        }
    }
}

/// The intrinsics that the probe module imports, after the imports of [`Import`].
const PROBE_INTRINSICS: [&str; 9] = ["car", "string-append", "list-tail", "vector-set!", "quotient", "length", "list?", "vector", "make-struct"];

/// Returns the function of the probe module's import of the intrinsic `name`.
fn import_of(name: &str) -> u32 {
    let position = PROBE_INTRINSICS.iter().position(|intrinsic| *intrinsic == name).expect("an import of the probe module");
    (Import::COUNT + position) as u32
}

/// The helpers that the probes of a sharing probe module call.
const PROBE_HELPERS: [Helper; 5] =
    [Helper::WriteBarrier, Helper::TableRead, Helper::Kept(Import::TableGetHinted, 0), Helper::Kept(Import::Cons, 0), Helper::Kept(Import::MakeClosure, 0)];

/// The shared intrinsic calls that the probe module exports: a name, the intrinsic, and the numbers of its arguments and of the
/// values it keeps.
const SHARED: [(&str, &str, usize, usize); 6] = [
    ("append_none", "string-append", 0, 0),
    ("append", "string-append", 2, 0),
    ("append_keeping_one", "string-append", 2, 1),
    ("append_keeping_two", "string-append", 2, 2),
    ("vector_keeping_one", "vector", 0, 1),
    ("quotient_keeping_one", "quotient", 2, 1),
];

/// The probe module's global that holds the address of its cells for inline table reads, which it exports as `cells`.
const CELLS: u32 = 7;
/// Cells of the probe module: one per table read probe.
const CELL_COUNT: u32 = 2;

/// Returns the runtime asset's bytes.
fn runtime_bytes() -> Vec<u8> {
    std::fs::read(RUNTIME).expect("the runtime asset: build it with scripts/build-wasm-gc.sh")
}

/// Builds a module that imports the runtime as `gc`, exports `init` (loads the bases, asks for its cells the first time,
/// returns whether the stamps match) and one function per probe. With `sharing`, the probes call [`PROBE_HELPERS`].
fn probe_module(sharing: bool) -> Vec<u8> {
    let mut types = TypeSection::new();
    let mut imports = ImportSection::new();
    imports.import("gc", "memory", MemoryType { minimum: 0, maximum: None, memory64: false, shared: false, page_size_log2: None });
    let functions = Import::declare(&mut types, &mut imports, "gc", 0, 0);
    for name in PROBE_INTRINSICS {
        let intrinsic = Intrinsic::find(name).expect("the runtime has the intrinsic");
        // `gc_table_set_hinted` has the same type.
        imports.import("gc", intrinsic.export(), EntityType::Function(Import::TableSetHinted as u32));
    }
    let mut globals = GlobalSection::new();
    for _ in 0..=CELLS {
        globals.global(GlobalType { val_type: ValType::I32, mutable: true, shared: false }, &ConstExpr::i32_const(0));
    }
    let mut declared = FunctionSection::new();
    let mut code = CodeSection::new();
    let mut exports = ExportSection::new();
    let first_type = Import::COUNT as u32;
    let first_function = (Import::COUNT + PROBE_INTRINSICS.len()) as u32;

    types.ty().function([], [ValType::I32]);
    declared.function(first_type);
    let paths = FastPaths {
        memory: 0,
        heap_base: 0,
        records_base: 1,
        marking: 2,
        alloc_window: 3,
        window: 4,
        last_error: 5,
        hint_epoch: 6,
        scratch: 0,
        result: 0,
        imports: functions,
    };
    let mut init = Function::new([]);
    paths.load_bases(&mut init.instructions());
    // The cells stay through a new arena, so the module asks once.
    init.instructions().global_get(CELLS).i32_eqz().if_(BlockType::Empty);
    paths.hint_cells(&mut init.instructions(), CELL_COUNT, CELLS);
    init.instructions().end();
    paths.stamp_matches(&mut init.instructions());
    init.instructions().end();
    code.function(&init);
    exports.export("init", ExportKind::Func, first_function);
    exports.export("cells", ExportKind::Global, CELLS);

    // The helpers follow the probes, the shared intrinsic calls and the helper of two kept values.
    let mut helpers = None;
    if sharing {
        helpers = Some(first_function + 1 + (Probe::ALL.len() + SHARED.len()) as u32 + 1);
    }
    for (position, probe) in (1..).zip(Probe::ALL) {
        types.ty().function(probe.params().iter().copied(), probe.results().iter().copied());
        declared.function(first_type + position);
        let paths = FastPaths { scratch: probe.params().len() as u32, result: probe.params().len() as u32 + 2, ..paths };
        // Locals after the parameters: the scratch `i32`, then an `i64` for the table reads and one for results.
        let mut function = Function::new([(1, ValType::I32), (2, ValType::I64)]);
        probe.emit(&paths, &mut function.instructions(), helpers);
        function.instructions().end();
        code.function(&function);
        exports.export(probe.name(), ExportKind::Func, first_function + position);
    }
    for (position, (name, intrinsic, args, kept)) in (1 + Probe::ALL.len() as u32..).zip(SHARED) {
        types.ty().function(vec![ValType::I64; kept + args], [ValType::I64]);
        declared.function(first_type + position);
        code.function(&paths.helper(Helper::Intrinsic { function: import_of(intrinsic), args, kept }));
        exports.export(name, ExportKind::Func, first_function + position);
    }
    let mut others = vec![Helper::Kept(Import::TableGetHinted, 2)];
    if sharing {
        others.extend(PROBE_HELPERS);
    }
    others.extend([Helper::TableWrite, Helper::Hinted(Import::TableSetHinted, 4)]);
    for (helper, _) in EXPORTED_HELPERS {
        if !others.contains(&helper) {
            others.push(helper);
        }
    }
    for (position, helper) in (1 + (Probe::ALL.len() + SHARED.len()) as u32..).zip(others) {
        types.ty().function(vec![ValType::I64; helper.params()], [ValType::I64]);
        declared.function(first_type + position);
        code.function(&paths.helper(helper));
        if helper == Helper::Kept(Import::TableGetHinted, 2) {
            exports.export("table_get_keeping_two", ExportKind::Func, first_function + position);
        }
        if helper == Helper::TableWrite {
            exports.export("table_write", ExportKind::Func, first_function + position);
        }
        if helper == Helper::Hinted(Import::TableSetHinted, 4) {
            exports.export("table_set_keeping_one", ExportKind::Func, first_function + position);
        }
        for (exported, name) in EXPORTED_HELPERS {
            if helper == exported {
                exports.export(name, ExportKind::Func, first_function + position);
            }
        }
    }

    let mut module = Module::new();
    module.section(&types).section(&imports).section(&declared).section(&globals).section(&exports).section(&code);
    module.finish()
}

/// The helpers that the test module exports, whose parameters are all values.
const EXPORTED_HELPERS: [(Helper, &str); 12] = [
    (Helper::TableRead, "table_read"),
    (Helper::DotRead, "dot_read"),
    (Helper::DotWrite, "dot_write"),
    (Helper::StructRef, "struct_ref"),
    (Helper::StructField, "struct_field"),
    (Helper::StructSet, "struct_set"),
    (Helper::KeyedRead, "keyed_read"),
    (Helper::KeyedWrite, "keyed_write"),
    (Helper::TableLength, "table_length"),
    (Helper::StringLength, "string_length"),
    (Helper::StringRef, "string_ref"),
    (Helper::CursorAfter, "cursor_after"),
];

/// Returns little-endian word `index` of `bytes`.
fn word_of(bytes: &[u8], index: usize) -> u64 {
    u64::from_le_bytes(bytes[8 * index..8 * index + 8].try_into().expect("a word"))
}

thread_local! {
    /// The runtime's `gc_table_get_hinted`, which [`counted_table_get_hinted`] calls.
    static TABLE_GET_HINTED: std::cell::Cell<Option<Func>> = const { std::cell::Cell::new(None) };
    /// The calls of the probe module to `gc_table_get_hinted`, the slow path of its table reads.
    static HINTED_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The runtime's memory, and the address of the stack window in it.
    static STACK_WINDOW: std::cell::Cell<Option<(Memory, usize)>> = const { std::cell::Cell::new(None) };
    /// The two words below `sp` at the last of those calls.
    static HINTED_KEPT: std::cell::Cell<[u64; 2]> = const { std::cell::Cell::new([0; 2]) };
    /// The struct types that [`link_program`] found.
    static STRUCT_TYPES: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Stands for the runtime's `gc_table_get_hinted` in the probe module's imports, and counts its calls.
fn counted_table_get_hinted(mut caller: Caller<'_, ()>, table: i64, key: i64, cell: i32) -> i64 {
    HINTED_CALLS.set(HINTED_CALLS.get() + 1);
    let (memory, window) = STACK_WINDOW.get().expect("the runtime is linked");
    let mut sp = [0; 4];
    memory.read(&caller, window + WINDOW_SP as usize, &mut sp).expect("the window");
    // `sp` is 0 until the first push, which makes the segment.
    if let Some(at) = u32::from_le_bytes(sp).checked_sub(16) {
        let mut kept = [0; 16];
        memory.read(&caller, at as usize, &mut kept).expect("the stack");
        HINTED_KEPT.set([word_of(&kept, 0), word_of(&kept, 1)]);
    }
    let function = TABLE_GET_HINTED.get().expect("the runtime is linked");
    let typed = function.typed::<(i64, i64, i32), i64>(&caller).expect("the export's type");
    typed.call(&mut caller, (table, key, cell)).expect("gc_table_get_hinted")
}

/// Stands for the host function that links a compiled form, and notes the struct types among the form's constants. The form does
/// not run, so any table slot does for its body.
fn link_program(mut caller: Caller<'_, ()>, program: i64, module: i64) -> i32 {
    let mut call = |name: &str, args: &[Val], result: Val| -> Val {
        let function = caller.get_export(name).and_then(Extern::into_func).expect(name);
        let mut results = [result];
        function.call(&mut caller, args, &mut results).expect(name);
        results[0]
    };
    let constants = call("gch_program", &[Val::I64(program), Val::I64(module)], Val::I64(0));
    let heap = call("gc_heap_base", &[], Val::I32(0)).unwrap_i32() as u64;
    let memory = caller.get_export("memory").and_then(Extern::into_memory).expect("the memory");
    let vector = (heap + 8 * (constants.unwrap_i64() as u64 >> INDEX_SHIFT & INDEX_MASK)) as usize;
    let mut word = [0; 8];
    memory.read(&caller, vector, &mut word).expect("the header");
    for index in 0..(u64::from_le_bytes(word) >> LENGTH_SHIFT) as usize {
        memory.read(&caller, vector + VECTOR.items_offset() as usize + 8 * index, &mut word).expect("the item");
        let constant = u64::from_le_bytes(word);
        let is_type = constant & (TAG_MASK | TYPE_MASK << TYPE_SHIFT) == STRUCT_TYPE.reference_bits();
        STRUCT_TYPES.with_borrow_mut(|types| {
            if is_type && !types.contains(&constant) {
                types.push(constant);
            }
        });
    }
    0
}

/// The runtime asset and the probe module, linked in one store, with a fresh arena.
struct Linked {
    store: Store<()>,
    runtime: Instance,
    probes: Instance,
    memory: Memory,
    /// The address of the last-error word, read once: `gc_last_error_addr` is an export call too, and clears the word.
    error_word: usize,
}

impl Linked {
    fn new() -> Self {
        Self::with(false)
    }

    /// Links a probe module whose probes call helpers for their slow parts, or one that has every fast path in place.
    fn with(sharing: bool) -> Self {
        let engine = Engine::default();
        let runtime_module = wasmtime::Module::new(&engine, runtime_bytes()).expect("the runtime compiles");
        let probe_module = wasmtime::Module::new(&engine, probe_module(sharing)).expect("the probe module is valid");
        let mut store = Store::new(&engine, ());
        let mut linker = Linker::new(&engine);
        linker.func_wrap("ragwort", "host_link", link_program).expect("the import is defined");
        linker.func_wrap("ragwort", "host_call", |_index: i32, _base: i32, _count: i32| -> i32 { -1 }).expect("the import is defined");
        let runtime = linker.instantiate(&mut store, &runtime_module).expect("the runtime instantiates");
        linker.instance(&mut store, "gc", runtime).expect("the runtime links");
        let hinted = runtime.get_func(&mut store, "gc_table_get_hinted").expect("gc_table_get_hinted");
        TABLE_GET_HINTED.set(Some(hinted));
        linker.allow_shadowing(true);
        linker.func_wrap("gc", "gc_table_get_hinted", counted_table_get_hinted).expect("the import is defined");
        let probes = linker.instantiate(&mut store, &probe_module).expect("the probes link to the runtime");
        let memory = runtime.get_memory(&mut store, "memory").expect("the runtime's memory");
        let mut linked = Self { store, runtime, probes, memory, error_word: 0 };
        linked.error_word = linked.runtime_call::<(), i32>("gc_last_error_addr", ()) as usize;
        linked.start();
        STACK_WINDOW.set(Some((memory, linked.runtime_call::<(), i32>("gc_stack_window", ()) as usize)));
        linked
    }

    /// Starts a fresh arena, and loads the heap base into the probe module.
    fn start(&mut self) {
        assert_eq!(self.runtime_call::<(i32, i32), i32>("gch_init", (8 << 20, 4)), 0);
        assert_eq!(self.probe_call::<(), i32>("init", ()), 1, "the stamps differ: rebuild the runtime asset");
    }

    fn runtime_call<P: WasmParams, R: WasmResults>(&mut self, name: &str, args: P) -> R {
        let function: TypedFunc<P, R> = self.runtime.get_typed_func(&mut self.store, name).expect(name);
        function.call(&mut self.store, args).expect(name)
    }

    fn probe_call<P: WasmParams, R: WasmResults>(&mut self, name: &str, args: P) -> R {
        let function: TypedFunc<P, R> = self.probes.get_typed_func(&mut self.store, name).expect(name);
        function.call(&mut self.store, args).expect(name)
    }

    fn runtime_value<P: WasmParams>(&mut self, name: &str, args: P) -> i64 {
        self.runtime_call::<P, i64>(name, args)
    }

    fn probe_value<P: WasmParams>(&mut self, name: &str, args: P) -> i64 {
        self.probe_call::<P, i64>(name, args)
    }

    /// Reads the last-error word.
    fn last_error(&mut self) -> i32 {
        let mut word = [0; 4];
        self.memory.read(&self.store, self.error_word, &mut word).expect("the last-error word");
        i32::from_le_bytes(word)
    }

    /// Leaves a failure status behind, which a call that reaches the runtime clears and a fast path keeps.
    fn fail(&mut self) {
        assert_eq!(self.runtime_value::<i64>("gcc_car", fixnum(1) as i64) as u64, ERROR_SENTINEL);
        assert_ne!(self.last_error(), 0);
    }

    fn symbol(&mut self, name: &str) -> u64 {
        let address = self.runtime_call::<i32, i32>("gch_scratch_reserve", name.len() as i32);
        self.memory.write(&mut self.store, address as usize, name.as_bytes()).expect("scratch");
        self.runtime_value::<i32>("gch_intern_from_scratch", name.len() as i32) as u64
    }

    fn cons(&mut self, head: u64, tail: u64) -> u64 {
        self.runtime_value::<(i64, i64)>("gc_cons", (head as i64, tail as i64)) as u64
    }

    fn list(&mut self, items: &[u64]) -> u64 {
        let mut list = Value::NULL.to_bits();
        for &item in items.iter().rev() {
            list = self.cons(item, list);
        }
        list
    }

    /// Runs the intrinsic `name` on `args`, which it stores at `sp` of the running segment as compiled code does.
    fn intrinsic(&mut self, name: &str, args: &[u64]) -> u64 {
        self.push(args);
        self.runtime_value::<i32>(&format!("gci_{name}"), args.len() as i32) as u64
    }

    /// Pushes `args` on the running segment, which must have room for them.
    fn push(&mut self, args: &[u64]) {
        let sp_address = self.runtime_call::<(), i32>("gc_stack_window", ()) as usize + WINDOW_SP as usize;
        let mut word = [0; 4];
        self.memory.read(&self.store, sp_address, &mut word).expect("the window");
        let mut sp = u32::from_le_bytes(word);
        for arg in args {
            self.memory.write(&mut self.store, sp as usize, &arg.to_le_bytes()).expect("the segment");
            sp += 8;
        }
        self.memory.write(&mut self.store, sp_address, &sp.to_le_bytes()).expect("the window");
    }

    /// Returns the word `offset` bytes past the header of the object `object`.
    fn object_word(&mut self, object: u64, offset: u32) -> u64 {
        let base = self.runtime_call::<(), i32>("gc_heap_base", ()) as u32 as usize;
        let header = base + ((object >> INDEX_SHIFT & INDEX_MASK) * 8) as usize;
        let mut word = [0; 8];
        self.memory.read(&self.store, header + offset as usize, &mut word).expect("the object");
        u64::from_le_bytes(word)
    }

    /// Returns the function, the arity and the count of upvalues of a closure.
    fn closure_parts(&mut self, closure: i64) -> (u32, u32, u64) {
        let closure = closure as u64;
        let func = self.object_word(closure, WASM_CLOSURE.field_offset(WASM_CLOSURE_FUNC)) as u32;
        let arity = self.object_word(closure, WASM_CLOSURE.field_offset(WASM_CLOSURE_ARITY)) as u32;
        (func, arity, self.object_word(closure, 0) >> LENGTH_SHIFT)
    }

    /// Returns the types of the `struct` forms in `source`, in order, and keeps them in root 3. The load may move or free objects,
    /// so a test makes its struct types before its other values.
    fn struct_types<const COUNT: usize>(&mut self, source: &str) -> [u64; COUNT] {
        STRUCT_TYPES.take();
        let (name, source) = (self.string("structs"), self.string(source));
        let none = Value::FALSE.to_bits() as i64;
        let loaded = self.runtime_value::<(i64, i64, i64, i64)>("gch_load_module", (name as i64, source as i64, none, none));
        assert_ne!(loaded as u64, ERROR_SENTINEL, "gch_load_module: {}", self.last_error());
        assert_eq!(self.runtime_value::<i64>("gcc_car", loaded) as u64, Value::TRUE.to_bits(), "the source loads");
        let types = STRUCT_TYPES.take();
        let held = self.list(&types);
        self.set_root(3, held);
        types.try_into().expect("a type for each form")
    }

    /// Returns an instance of `ty` whose `count` fields hold 10, 20, 30 and so on.
    fn instance_of(&mut self, ty: u64, count: i32) -> u64 {
        let mut args = vec![ty];
        for field in 0..count {
            args.push(fixnum(10 * (i64::from(field) + 1)));
        }
        let instance = self.intrinsic("make-struct", &args);
        assert_ne!(instance, ERROR_SENTINEL);
        instance
    }

    /// Returns a struct instance whose three fields hold 10, 20 and 30.
    fn instance(&mut self) -> u64 {
        let [ty] = self.struct_types("(struct point (x y z))");
        self.instance_of(ty, 3)
    }

    /// Returns the address of the probe module's cells.
    fn cells(&mut self) -> usize {
        let cells = self.probes.get_global(&mut self.store, "cells").expect("the cells global");
        cells.get(&mut self.store).i32().expect("an address") as u32 as usize
    }

    /// Returns the shape word of the cell of probe `probe`: 0 while it is empty.
    fn cell_shape(&mut self, probe: Probe) -> u64 {
        let cell = match probe {
            Probe::TableRefOther => HINT_CELL_BYTES as usize,
            _ => 0,
        };
        let mut word = [0; 8];
        let address = self.cells() + cell + HINT_CELL_SHAPE as usize;
        self.memory.read(&self.store, address, &mut word).expect("the cell");
        u64::from_le_bytes(word)
    }

    /// Returns the shape word of `table`, a table that is no compact one.
    fn table_shape_word(&mut self, table: u64) -> u64 {
        let base = self.runtime_call::<(), i32>("gc_heap_base", ()) as u32 as usize;
        let header = base + ((table >> INDEX_SHIFT & INDEX_MASK) * 8) as usize;
        let mut word = [0; 8];
        let address = header + TABLE.field_offset(TABLE_SHAPE) as usize;
        self.memory.read(&self.store, address, &mut word).expect("the shape field");
        u64::from_le_bytes(word)
    }

    /// Returns the word index of the shape of `table`, an own table or a compact one.
    fn shape_word_of(&mut self, table: u64) -> u64 {
        let compact = table & (TAG_MASK | TYPE_MASK << TYPE_SHIFT) == TABLE_RECORD.reference_bits();
        if compact {
            self.record_shape(table) & INDEX_MASK
        } else {
            self.table_shape_word(table) & INDEX_MASK
        }
    }

    /// Returns the shape field of the compact table `record`: its shape's word index.
    fn record_shape(&mut self, record: u64) -> u64 {
        let base = self.runtime_call::<(), i32>("gc_heap_base", ()) as u32 as usize;
        let header = base + ((record >> INDEX_SHIFT & INDEX_MASK) * 8) as usize;
        let mut word = [0; 8];
        let address = header + TABLE_RECORD.field_offset(TABLE_RECORD_SHAPE) as usize;
        self.memory.read(&self.store, address, &mut word).expect("the shape field");
        u64::from_le_bytes(word)
    }

    fn table(&mut self, entries: &[(u64, u64)]) -> u64 {
        let table = self.runtime_value::<()>("gch_make_table", ()) as u64;
        for &(key, value) in entries {
            let status = self.runtime_call::<(i64, i64, i64), i32>("gch_table_set", (table as i64, key as i64, value as i64));
            assert_eq!(status, 0);
        }
        table
    }

    /// Returns the shape of the tables with the symbols `keys`.
    fn shape(&mut self, keys: &[u64]) -> u64 {
        let (mut bytes, mut names) = (Vec::new(), Vec::new());
        for &key in keys {
            let len = self.runtime_call::<i64, i32>("gch_symbol_to_scratch", key as i64) as usize;
            let address = self.runtime_call::<i32, i32>("gch_scratch_reserve", 0) as usize;
            bytes.extend((len as u32).to_le_bytes());
            names.extend_from_slice(&self.memory.data(&self.store)[address..address + len]);
        }
        bytes.extend(names);
        let address = self.runtime_call::<i32, i32>("gch_scratch_reserve", bytes.len() as i32) as usize;
        self.memory.write(&mut self.store, address, &bytes).expect("scratch");
        let shape = self.runtime_value::<(i32, i32)>("gch_shape_from_scratch", (keys.len() as i32, bytes.len() as i32)) as u64;
        assert_ne!(shape, ERROR_SENTINEL);
        shape
    }

    /// Returns a compact table of `shape` with `values`.
    fn record(&mut self, shape: u64, values: &[u64]) -> u64 {
        self.push(values);
        let record = self.runtime_value::<(i64, i32)>("gch_shaped_table", (shape as i64, values.len() as i32)) as u64;
        assert_ne!(record, ERROR_SENTINEL);
        record
    }

    /// Reads `key` of `table` through probe `probe` and checks that it answers as `gch_table_get`.
    fn check_read(&mut self, probe: Probe, table: u64, key: u64) -> u64 {
        let expected = self.runtime_call::<(i64, i64), i64>("gch_table_get", (table as i64, key as i64));
        let expected_error = self.last_error();
        let got = self.probe_call::<(i64, i64), i64>(probe.name(), (table as i64, key as i64));
        assert_eq!(got, expected, "{} of {table:#x} at {key:#x}", probe.name());
        if expected as u64 == ERROR_SENTINEL {
            assert_eq!(self.last_error(), expected_error, "{} of {table:#x} at {key:#x}", probe.name());
        }
        got as u64
    }

    /// Reads `key` of `table` through probe `probe` and returns whether the read called the runtime.
    /// The status that [`Linked::fail`] leaves is not one that these reads give.
    fn read_calls(&mut self, probe: Probe, table: u64, key: u64, expected: u64) -> bool {
        self.fail();
        let left = self.last_error();
        let got = self.probe_call::<(i64, i64), i64>(probe.name(), (table as i64, key as i64)) as u64;
        assert_eq!(got, expected, "{} of {table:#x} at {key:#x}", probe.name());
        self.last_error() != left
    }

    /// Reads `key` of `table` through probe `probe`, checks that it answers as `gch_table_get` with the same status, and returns
    /// whether the read called `gc_table_get_hinted`. Unlike [`Linked::read_calls`], it tells an absent key answered inline
    /// from one that the runtime answered.
    fn slow_read(&mut self, probe: Probe, table: u64, key: u64) -> bool {
        let before = HINTED_CALLS.get();
        self.check_read(probe, table, key);
        HINTED_CALLS.get() != before
    }

    /// Values of many kinds, including ones that no fast path accepts.
    fn samples(&mut self) -> Vec<u64> {
        let instance = self.instance();
        let pair = self.cons(fixnum(1), fixnum(2));
        let vector = self.make_vector(3, fixnum(5) as i64);
        assert_eq!(self.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", (vector, 1, fixnum(9) as i64)), 0);
        let frozen = self.runtime_value::<i64>("gch_vector_freeze", vector);
        let empty = self.make_vector(0, fixnum(0) as i64);
        let cell = self.runtime_value::<i64>("gc_make_box", fixnum(4) as i64);
        let symbol = self.symbol("pair?");
        // Bytevectors have the type number after immutable vectors.
        self.runtime_call::<i32, i32>("gch_scratch_reserve", 3);
        let bytes = self.runtime_value::<(i32, i32)>("gch_bytevector_from_scratch", (3, 0)) as u64;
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
fn the_runtime_asset_has_the_stamp_of_these_constants() {
    let mut linked = Linked::new();
    let stamp = linked.runtime_call::<(), i64>("gc_layout_stamp", ()) as u64;
    assert_eq!(stamp, ragwort_wasm_layout::stamp(), "the asset was built from other sources: rebuild it");
}

#[test]
fn field_reads_return_what_the_exports_return() {
    let mut linked = Linked::new();
    for value in linked.samples() {
        for (probe, export) in [("car", "gcc_car"), ("cdr", "gcc_cdr"), ("box_get", "gcc_box_get")] {
            // A fast path that falls back leaves the runtime's status in the word.
            let expected = linked.runtime_call::<i64, i64>(export, value as i64);
            let expected_error = linked.last_error();
            let got = linked.probe_call::<i64, i64>(probe, value as i64);
            assert_eq!(got, expected, "{probe} of {value:#x}");
            if expected as u64 == ERROR_SENTINEL {
                assert_eq!(linked.last_error(), expected_error, "{probe} of {value:#x}");
            }
        }
    }
}

#[test]
fn type_tests_agree_with_the_runtime_kinds() {
    let mut linked = Linked::new();
    for value in linked.samples() {
        let kind = Kind::of_in(Value::from_bits(value), &KINDS);
        let is_pair = i32::from(kind == Kind::Pair);
        let is_vector = i32::from(kind == Kind::Vector);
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
    assert_eq!(linked.probe_value::<i64>("car", pair as i64) as u64, fixnum(3));
}

/// Byte address where a kind module's checks store one result byte per sample.
const RESULTS: u32 = 1 << 20;
/// The most samples a kind module holds: their words sit below `RESULTS`.
const MOST_SAMPLES: usize = (RESULTS / 8) as usize;

/// Builds a module with its own memory that exports `memory` and, for each set in `sets`, `kinds<i>(n)`: for each of the
/// `n` words at address 0, it stores at `RESULTS` one byte, `is_kind` of the word. `kinds<sets.len()>` stores `is_false`.
fn kind_module(sets: &[Kinds]) -> Vec<u8> {
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], []);
    let mut memories = MemorySection::new();
    memories.memory(MemoryType { minimum: 32, maximum: None, memory64: false, shared: false, page_size_log2: None });
    let mut declared = FunctionSection::new();
    let mut code = CodeSection::new();
    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    let paths = FastPaths {
        memory: 0,
        heap_base: 0,
        records_base: 0,
        marking: 0,
        alloc_window: 0,
        window: 0,
        last_error: 0,
        hint_epoch: 0,
        scratch: 0,
        result: 0,
        imports: [0; Import::COUNT],
    };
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
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, kind_module(sets)).expect("the kind module is valid");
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
    let cell = linked.runtime_value::<i64>("gc_make_box", fixnum(4) as i64);
    let mut statuses = Vec::new();
    linked.fail();
    linked.probe_value::<i64>("car", pair as i64);
    statuses.push(("car", linked.last_error()));
    linked.probe_value::<i64>("box_get", cell);
    statuses.push(("box_get", linked.last_error()));
    for (probe, status) in statuses {
        assert_ne!(status, 0, "{probe} called the runtime");
    }
}

impl Linked {
    fn vector(&mut self, len: i32) -> u64 {
        self.make_vector(len, Value::FALSE.to_bits() as i64) as u64
    }

    fn make_vector(&mut self, len: i32, fill: i64) -> i64 {
        self.intrinsic("make-vector", &[fixnum(i64::from(len)), fill as u64]) as i64
    }

    fn vector_len(&mut self, vector: i64) -> i64 {
        (self.object_word(vector as u64, 0) >> LENGTH_SHIFT) as i64
    }

    fn vector_ref(&mut self, vector: i64, index: i32) -> i64 {
        self.object_word(vector as u64, VECTOR.items_offset() + 8 * index as u32) as i64
    }

    fn struct_ref(&mut self, instance: i64, index: i32) -> i64 {
        self.object_word(instance as u64, STRUCT.items_offset() + 8 * index as u32) as i64
    }

    /// Runs `collection` (`gch_collect`, `gch_collect_minor`, or `gch_collect_slice` with `work`).
    fn collect(&mut self, collection: &str, work: Option<i32>) {
        let status = match work {
            Some(work) => self.runtime_call::<i32, i32>(collection, work),
            None => self.runtime_call::<(), i32>(collection, ()),
        };
        assert!(status >= 0, "{collection}: {status}");
    }

    /// Returns the address of root slot `index`.
    fn root_address(&mut self, index: i32) -> usize {
        let window = self.runtime_call::<(), i32>("gc_root_window", ()) as u32 as usize;
        let mut word = [0; 4];
        self.memory.read(&self.store, window + ROOTS_LEN as usize, &mut word).expect("the root window");
        assert!((index as u32) < u32::from_le_bytes(word), "root {index}");
        self.memory.read(&self.store, window + ROOTS_BASE as usize, &mut word).expect("the root window");
        u32::from_le_bytes(word) as usize + index as usize * 8
    }

    fn root(&mut self, index: i32) -> u64 {
        let address = self.root_address(index);
        let mut slot = [0; 8];
        self.memory.read(&self.store, address, &mut slot).expect("the root slot");
        u64::from_le_bytes(slot)
    }

    fn set_root(&mut self, index: i32, value: u64) {
        let address = self.root_address(index);
        self.memory.write(&mut self.store, address, &value.to_le_bytes()).expect("the root slot");
    }

    /// Returns a vector in root 0 that a major collection has made old.
    fn old_vector(&mut self) -> u64 {
        let vector = self.vector(4);
        self.set_root(0, vector);
        self.collect("gch_collect", None);
        self.root(0)
    }

    /// Checks that a moving collection traces `held`, the one object that refers to `watched`. A weak reference tells whether
    /// `watched` was kept: the memory of a freed object would still read as before.
    fn assert_traces(&mut self, held: u64, watched: u64) {
        let garbage = self.cons(fixnum(5), fixnum(6));
        let mut weaks = Vec::new();
        for target in [watched, garbage] {
            weaks.push(self.intrinsic("make-weak", &[target]));
        }
        let weaks = self.list(&weaks);
        self.set_root(0, held);
        self.set_root(1, weaks);
        self.collect("gch_collect_evacuating", None);
        let mut at = self.root(1) as i64;
        for (name, lives) in [("the watched object", true), ("garbage", false)] {
            let weak = self.runtime_value::<i64>("gcc_car", at) as u64;
            let found = self.intrinsic("weak/upgrade", &[weak]);
            assert_eq!(found != Value::NIL.to_bits(), lives, "{name}");
            at = self.runtime_value::<i64>("gcc_cdr", at);
        }
    }

    /// Stores a new pair as item 1 of the vector in root 0 through the fast path, and watches it from root 1. Returns
    /// whether the store called the runtime.
    fn store_watched_pair(&mut self) -> bool {
        let vector = self.root(0);
        let pair = self.cons(fixnum(7), fixnum(8));
        let watch = self.intrinsic("make-weak", &[pair]);
        self.set_root(1, watch);
        self.fail();
        assert_eq!(self.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, 1, pair as i64)), 0);
        self.last_error() == 0
    }
}

#[test]
fn stores_return_what_the_exports_return_and_land() {
    for sharing in [false, true] {
        check_stores(Linked::with(sharing));
    }
}

fn check_stores(mut linked: Linked) {
    let fresh = linked.cons(fixnum(5), fixnum(6));
    for value in linked.samples() {
        for new in [fixnum(9), fresh] {
            let expected = linked.runtime_call::<(i64, i64), i32>("gcc_box_set", (value as i64, new as i64));
            let expected_error = linked.last_error();
            assert_eq!(linked.probe_call::<(i64, i64), i32>("box_set", (value as i64, new as i64)), expected);
            if expected < 0 {
                assert_eq!(linked.last_error(), expected_error);
            } else {
                assert_eq!(linked.runtime_value::<i64>("gcc_box_get", value as i64) as u64, new);
            }
            for index in [0, 2, 3, -1] {
                let args = (value as i64, index, new as i64);
                let expected = linked.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", args);
                // The fast path is for a mutable vector and an index inside it only.
                if expected == 0 {
                    linked.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", (value as i64, index, fixnum(0) as i64));
                    linked.probe_call::<(i64, i32, i64), i32>("vector_set", args);
                    assert_eq!(linked.vector_ref(value as i64, index) as u64, new);
                }
            }
        }
    }
}

#[test]
fn only_an_object_stored_into_an_old_owner_calls_the_barrier() {
    for sharing in [false, true] {
        check_barrier_calls(Linked::with(sharing));
    }
}

fn check_barrier_calls(mut linked: Linked) {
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
    let cell = linked.runtime_value::<i64>("gc_make_box", fixnum(0) as i64) as u64;
    linked.set_root(2, cell);
    linked.collect("gch_collect", None);
    let (cell, pair) = (linked.root(2), linked.cons(fixnum(1), fixnum(2)));
    linked.fail();
    assert_eq!(linked.probe_call::<(i64, i64), i32>("box_set", (cell as i64, pair as i64)), 0);
    assert_eq!(linked.last_error(), 0, "an object stored into an old box skipped the barrier");
}

#[test]
fn a_young_object_stored_into_an_old_one_survives_a_minor_collection() {
    for sharing in [false, true] {
        check_young_store(Linked::with(sharing));
    }
}

fn check_young_store(mut linked: Linked) {
    let vector = linked.vector(200);
    linked.set_root(0, vector);
    linked.collect("gch_collect", None);
    let vector = linked.root(0);
    // Store where the slot starts a card, so a barrier that names the slot before it dirties the wrong card.
    let slot = (vector >> INDEX_SHIFT) + 1;
    let index = ((64 - slot % 64) % 64) as i32;
    let pair = linked.cons(fixnum(7), fixnum(8));
    let watch = linked.intrinsic("make-weak", &[pair]);
    linked.set_root(1, watch);
    assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, index, pair as i64)), 0);
    linked.collect("gch_collect_minor", None);
    let watch = linked.root(1);
    let pair = linked.intrinsic("weak/upgrade", &[watch]);
    assert_ne!(pair, Value::NIL.to_bits(), "the stored pair was collected");
    let vector = linked.root(0);
    assert_eq!(linked.vector_ref(vector as i64, index) as u64, pair);
}

/// Vectors between a root and the vector that holds the moved pair, so marking reaches that vector late.
const CHAIN: usize = 2000;

impl Linked {
    /// Returns the vector at the end of the chain that starts at `head`.
    fn chain_end(&mut self, head: u64) -> u64 {
        let mut link = head;
        for _ in 0..CHAIN {
            link = self.vector_ref(link as i64, 0) as u64;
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
        assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", (target as i64, 0, witness as i64)), 0);
        let end = linked.vector(1);
        let pair = linked.cons(fixnum(7), fixnum(8));
        assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", (end as i64, 0, pair as i64)), 0);
        let mut head = end;
        for _ in 0..CHAIN {
            let link = linked.vector(1);
            assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", (link as i64, 0, head as i64)), 0);
            head = link;
        }
        linked.set_root(owner, target);
        linked.set_root(holder, head);
        linked.collect("gch_collect", None);
        linked.collect("gch_collect_slice", Some(1));
        let (target, head) = (linked.root(owner), linked.root(holder));
        let witness = linked.vector_ref(target as i64, 0) as u64;
        let end = linked.chain_end(head);
        let pair = linked.vector_ref(end as i64, 0) as u64;
        let mut slices = 0;
        while !linked.is_marked(witness) && slices < 10_000 {
            linked.collect("gch_collect_slice", Some(64));
            slices += 1;
        }
        if linked.is_marked(pair) {
            continue;
        }
        reached += 1;
        let watch = linked.intrinsic("make-weak", &[pair]);
        linked.set_root(1, watch);
        // Dirty the slot's card first: while marking runs, a store into a dirty card still needs the barrier.
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (target as i64, 1, witness as i64)), 0);
        linked.fail();
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (target as i64, 1, pair as i64)), 0);
        assert_eq!(linked.last_error(), 0, "a store while marking skipped the barrier");
        let empty = Value::FALSE.to_bits() as i64;
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (end as i64, 0, empty)), 0);
        linked.collect("gch_collect", None);
        let watch = linked.root(1);
        let pair = linked.intrinsic("weak/upgrade", &[watch]);
        assert_ne!(pair, Value::NIL.to_bits(), "the moved pair was collected (owner {owner})");
        let target = linked.root(owner);
        assert_eq!(linked.vector_ref(target as i64, 1) as u64, pair);
        assert_eq!(linked.runtime_value::<i64>("gcc_car", pair as i64) as u64, fixnum(7));
    }
    assert!(reached > 0, "marking never scanned the target before the end of the chain");
}

#[test]
fn a_store_into_a_dirty_card_skips_the_barrier_and_its_object_survives() {
    for sharing in [false, true] {
        check_dirty_card_store(Linked::with(sharing));
    }
}

fn check_dirty_card_store(mut linked: Linked) {
    let vector = linked.vector(200);
    linked.set_root(0, vector);
    linked.collect("gch_collect", None);
    let vector = linked.root(0);
    // The first index whose slot starts a card, so the next index shares its card and the one 64 later does not.
    let index = ((64 - ((vector >> INDEX_SHIFT) + 1) % 64) % 64) as i32;
    let mut called = Vec::new();
    for (root, at) in [(1, index), (2, index + 1), (3, index + 64)] {
        let pair = linked.cons(fixnum(i64::from(at)), fixnum(0));
        let watch = linked.intrinsic("make-weak", &[pair]);
        linked.set_root(root, watch);
        linked.fail();
        assert_eq!(linked.probe_call::<(i64, i32, i64), i32>("vector_set", (vector as i64, at, pair as i64)), 0);
        called.push(linked.last_error() == 0);
    }
    assert_eq!(called, [true, false, true], "the barrier calls for a clean card, a dirty one, and the next clean one");
    linked.collect("gch_collect_minor", None);
    let vector = linked.root(0);
    for (root, at) in [(1, index), (2, index + 1), (3, index + 64)] {
        let watch = linked.root(root);
        let pair = linked.intrinsic("weak/upgrade", &[watch]);
        assert_ne!(pair, Value::NIL.to_bits(), "the pair at {at} was collected");
        assert_eq!(linked.vector_ref(vector as i64, at) as u64, pair);
        assert_eq!(linked.runtime_value::<i64>("gcc_car", pair as i64) as u64, fixnum(i64::from(at)));
    }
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
        let address = self.runtime_call::<i32, i32>("gch_scratch_reserve", text.len() as i32);
        self.memory.write(&mut self.store, address as usize, text.as_bytes()).expect("scratch");
        self.runtime_value::<i32>("gch_string_from_scratch", text.len() as i32) as u64
    }

    /// Returns the text of the string `string`, read through the scratch buffer.
    fn text(&mut self, string: u64) -> String {
        let length = self.runtime_call::<i64, i32>("gch_string_to_scratch", string as i64);
        let address = self.runtime_call::<i32, i32>("gch_scratch_reserve", 0);
        let mut bytes = vec![0; length as usize];
        self.memory.read(&self.store, address as usize, &mut bytes).expect("scratch");
        String::from_utf8(bytes).expect("UTF-8")
    }
}

#[test]
fn intrinsic_calls_return_what_the_intrinsics_return() {
    let mut linked = Linked::new();
    let pair = linked.cons(fixnum(1), fixnum(2));
    assert_eq!(linked.probe_value::<i64>("call_car", pair as i64) as u64, fixnum(1));
    assert_eq!(linked.probe_value::<i64>("call_car", fixnum(1) as i64) as u64, ERROR_SENTINEL);
    assert_ne!(linked.last_error(), 0);
    assert_eq!(linked.stack_depth(), 0);

    let list = linked.list(&[fixnum(1), fixnum(2), fixnum(3)]);
    let tail = linked.probe_value::<(i64, i64)>("call_list_tail", (list as i64, fixnum(1) as i64)) as u64;
    assert_eq!(linked.runtime_value::<i64>("gcc_car", tail as i64) as u64, fixnum(2));

    // The first argument must be the first operand.
    assert_eq!(linked.probe_value::<(i64, i64)>("call_quotient", (fixnum(7) as i64, fixnum(2) as i64)) as u64, fixnum(3));
    assert_eq!(linked.probe_value::<(i64, i64)>("call_quotient", (fixnum(1) as i64, fixnum(0) as i64)) as u64, ERROR_SENTINEL);

    let vector = linked.make_vector(3, fixnum(0) as i64) as u64;
    let stored = linked.probe_value::<(i64, i64, i64)>("call_vector_set", (vector as i64, fixnum(2) as i64, fixnum(9) as i64));
    assert_ne!(stored as u64, ERROR_SENTINEL);
    assert_eq!(linked.vector_ref(vector as i64, 2) as u64, fixnum(9));
    assert_eq!(linked.vector_ref(vector as i64, 1) as u64, fixnum(0));

    let left = linked.string("ab");
    let right = linked.string("cd");
    let joined = linked.probe_value::<(i64, i64)>("call_string_append", (left as i64, right as i64)) as u64;
    assert_eq!(linked.text(joined), "abcd");
    assert_eq!(linked.stack_depth(), 0);
}

#[test]
fn a_shared_intrinsic_call_returns_what_the_intrinsic_returns_and_lowers_sp() {
    let mut linked = Linked::new();
    let (left, right) = (linked.string("ab") as i64, linked.string("cd") as i64);
    let kept = fixnum(5) as i64;

    // The arguments are the last of the values, after those that are only kept.
    let empty = linked.probe_value::<()>("append_none", ()) as u64;
    assert_eq!(linked.text(empty), "");
    let joined = linked.probe_value::<(i64, i64)>("append", (left, right)) as u64;
    assert_eq!(linked.text(joined), "abcd");
    let joined = linked.probe_value::<(i64, i64, i64, i64)>("append_keeping_two", (kept, kept, right, left)) as u64;
    assert_eq!(linked.text(joined), "cdab");
    let made = linked.probe_value::<i64>("vector_keeping_one", kept) as u64;
    assert_eq!(linked.vector_len(made as i64), 0);
    assert_eq!(linked.stack_depth(), 0);

    // A failure is the intrinsic's, with its status in the last-error word.
    let one = fixnum(1) as i64;
    let failed = linked.probe_value::<(i64, i64, i64)>("quotient_keeping_one", (kept, one, fixnum(0) as i64)) as u64;
    assert_eq!(failed, ERROR_SENTINEL);
    let status = linked.last_error();
    assert_eq!(linked.probe_value::<(i64, i64)>("call_quotient", (one, fixnum(0) as i64)) as u64, ERROR_SENTINEL);
    assert_eq!(linked.last_error(), status);
    assert_eq!(linked.stack_depth(), 0);
}

#[test]
fn a_helper_that_keeps_values_has_them_on_the_stack_during_its_call() {
    let mut linked = Linked::new();
    let key = linked.symbol("a");
    let table = linked.table(&[(key, fixnum(7))]);
    let cell = linked.cells() as i64;
    let (first, second) = (fixnum(11), fixnum(12));
    let read = linked.probe_value::<(i64, i64, i64, i64, i64)>("table_get_keeping_two", (first as i64, second as i64, table as i64, key as i64, cell)) as u64;
    assert_eq!(read, fixnum(7));
    assert_eq!(HINTED_KEPT.get(), [first, second]);
    assert_eq!(linked.stack_depth(), 0);
}

#[test]
fn a_shared_intrinsic_call_grows_a_full_segment() {
    let mut linked = Linked::new();
    let (left, right) = (linked.string("ab") as i64, linked.string("cd") as i64);
    let window = linked.runtime_call::<(), i32>("gc_stack_window", ()) as usize;
    let mut fields = [0; 12];
    linked.memory.read(&linked.store, window, &mut fields).expect("the window");
    let base = u32::from_le_bytes([fields[0], fields[1], fields[2], fields[3]]);
    let end = u32::from_le_bytes([fields[4], fields[5], fields[6], fields[7]]);
    // One free slot is left, so the three values need another segment. The slots hold fixnums, as zeros are.
    let filled = (end - base) / 8 - 1;
    linked.memory.write(&mut linked.store, base as usize, &vec![0; filled as usize * 8]).expect("the segment");
    linked.memory.write(&mut linked.store, window + 8, &(end - 8).to_le_bytes()).expect("sp");
    assert_eq!(linked.stack_depth(), filled as i32);
    let joined = linked.probe_value::<(i64, i64, i64)>("append_keeping_one", (0, left, right)) as u64;
    assert_eq!(linked.text(joined), "abcd");
    assert_eq!(linked.stack_depth(), filled as i32);
}

/// Tables of every kind that the inline read takes, and values that are no tables, with symbol keys `a` to `e` and
/// fixnum keys. Each table kind is checked to be there.
fn read_samples(linked: &mut Linked) -> (Vec<u64>, Vec<u64>) {
    let [a, b, c, d, e] = ["a", "b", "c", "d", "e"].map(|name| linked.symbol(name));
    let keys = vec![a, b, c, d, e, fixnum(1), fixnum(5), fixnum(150)];
    let grown = linked.table(&[(a, fixnum(1)), (b, fixnum(2)), (c, fixnum(3))]);
    // The same keys in another order give another shape, with `a` at another position.
    let reordered = linked.table(&[(b, fixnum(20)), (a, fixnum(10))]);
    let deleted = linked.table(&[(a, fixnum(4)), (b, fixnum(5)), (c, fixnum(6))]);
    assert_eq!(linked.runtime_call::<(i64, i64), i32>("gch_table_delete", (deleted as i64, b as i64)), 1);
    let frozen = linked.table(&[(c, fixnum(7)), (a, fixnum(8))]);
    assert_ne!(linked.intrinsic("table-freeze!", &[frozen]), ERROR_SENTINEL);
    // A fixnum key takes a table out of shape mode.
    let map = linked.table(&[(a, fixnum(11)), (fixnum(5), fixnum(55)), (e, fixnum(12))]);
    let emptied = linked.table(&[(fixnum(1), fixnum(9)), (a, fixnum(13))]);
    assert_eq!(linked.runtime_call::<(i64, i64), i32>("gch_table_delete", (emptied as i64, fixnum(1) as i64)), 1);
    for (table, shaped) in [(grown, true), (reordered, true), (frozen, true), (map, false), (emptied, false)] {
        assert_eq!(linked.table_shape_word(table) != 0, shaped, "{table:#x}");
    }
    let abc = linked.shape(&[a, b, c]);
    let ca = linked.shape(&[c, a]);
    let record = linked.record(abc, &[fixnum(100), fixnum(200), fixnum(300)]);
    let other_record = linked.record(ca, &[fixnum(30), fixnum(10)]);
    let short_record = linked.record(abc, &[fixnum(1)]);
    let pair = linked.cons(a, fixnum(1));
    let tables = vec![
        grown,
        reordered,
        deleted,
        frozen,
        map,
        emptied,
        record,
        other_record,
        short_record,
        pair,
        fixnum(3),
        Value::FALSE.to_bits(),
    ];
    (tables, keys)
}

#[test]
fn inline_table_reads_answer_as_the_export_does() {
    for sharing in [false, true] {
        check_table_reads(Linked::with(sharing));
    }
}

fn check_table_reads(mut linked: Linked) {
    let (tables, keys) = read_samples(&mut linked);
    // Each probe has one cell for every read, so each read may follow one of another key or table. The second probe
    // sees the reads in another order.
    for _ in 0..3 {
        for &table in &tables {
            for &key in &keys {
                linked.check_read(Probe::TableRef, table, key);
                linked.check_read(Probe::TableRef, table, key);
            }
        }
        for &key in &keys {
            for &table in tables.iter().rev() {
                linked.check_read(Probe::TableRefOther, table, key);
            }
        }
    }
}

/// Each write goes to an old object at another slot, so a barrier with the wrong owner or slot dirties the wrong card.
#[test]
fn inline_table_writes_store_the_value_and_apply_the_barrier() {
    for (keys, shaped) in [(16, true), (16, false), (40, false)] {
        let mut linked = Linked::new();
        let names: Vec<String> = (0..keys).map(|key| format!("key{key}")).collect();
        let symbols: Vec<u64> = names.iter().map(|name| linked.symbol(name)).collect();
        let table = if shaped {
            let shape = linked.shape(&symbols);
            linked.record(shape, &vec![fixnum(0); keys])
        } else {
            let entries: Vec<(u64, u64)> = symbols.iter().map(|&key| (key, fixnum(0))).collect();
            linked.table(&entries)
        };
        linked.set_root(0, table);
        linked.collect("gch_collect", None);
        let cell = linked.cells() as i64;
        for (position, name) in names.iter().enumerate() {
            let (table, key) = (linked.root(0), linked.symbol(name));
            let written = linked.probe_call::<(i64, i64, i64, i64), i64>("table_write", (table as i64, key as i64, fixnum(1) as i64, cell));
            assert_eq!(written as u64, BROKEN, "the cell is of another key");
            let before = linked.stack_depth();
            let set = linked.probe_call::<(i64, i64, i64, i64, i64), i64>("table_set_keeping_one", (fixnum(5) as i64, table as i64, key as i64, fixnum(2) as i64, cell));
            assert_eq!(set as u64, Value::VOID.to_bits());
            assert_eq!(linked.stack_depth(), before, "the call left its values on the stack");
            let pair = linked.cons(fixnum(position as i64), fixnum(8));
            let watch = linked.intrinsic("make-weak", &[pair]);
            linked.set_root(1, watch);
            let written = linked.probe_call::<(i64, i64, i64, i64), i64>("table_write", (table as i64, key as i64, pair as i64, cell));
            assert_eq!(written as u64, Value::VOID.to_bits(), "{name} of {keys}");
            linked.collect("gch_collect_minor", None);
            let watch = linked.root(1);
            assert_eq!(linked.intrinsic("weak/upgrade", &[watch]), pair, "{name} of {keys}: the stored pair was collected");
        }
        // Every value is where the export finds it, so no write went to another entry.
        for (position, name) in names.iter().enumerate() {
            let (table, key) = (linked.root(0), linked.symbol(name));
            let pair = linked.runtime_call::<(i64, i64), i64>("gch_table_get", (table as i64, key as i64));
            assert_eq!(linked.intrinsic("car", &[pair as u64]), fixnum(position as i64));
        }
    }
}

/// The entries lie in the order that they were added in, from any first key. Each write goes to an old object, as above.
#[test]
fn numbered_writes_store_the_value_and_apply_the_barrier() {
    for (first, count) in [(1, 9), (0, 100), (-50, 100)] {
        let mut linked = Linked::new();
        let entries: Vec<(u64, u64)> = (first..first + count).map(|key| (fixnum(key), fixnum(0))).collect();
        let table = linked.table(&entries);
        assert_eq!(linked.shape_word_of(table), 0);
        linked.set_root(0, table);
        linked.collect("gch_collect", None);
        for key in first..first + count {
            let pair = linked.cons(fixnum(key), fixnum(8));
            let watch = linked.intrinsic("make-weak", &[pair]);
            linked.set_root(1, watch);
            let table = linked.root(0) as i64;
            let written = linked.probe_call::<(i64, i64, i64), i64>("keyed_write", (table, fixnum(key) as i64, pair as i64));
            assert_eq!(written as u64, Value::VOID.to_bits(), "key {key}");
            linked.collect("gch_collect_minor", None);
            let watch = linked.root(1);
            assert_eq!(linked.intrinsic("weak/upgrade", &[watch]), pair, "key {key}: the stored pair was collected");
        }
        let table = linked.root(0) as i64;
        for key in first..first + count {
            let pair = linked.runtime_call::<(i64, i64), i64>("gch_table_get", (table, fixnum(key) as i64));
            assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("keyed_read", (table, fixnum(key) as i64, 0)), pair);
            assert_eq!(linked.intrinsic("car", &[pair as u64]), fixnum(key));
        }
        assert_eq!(linked.probe_call::<i64, i64>("table_length", table) as u64, fixnum(count));
        // The table lacks a key past either end. The runtime adds it, and refuses every write to a frozen table.
        for key in [first - 1, first + count, i64::MAX >> 1, i64::MIN >> 1] {
            // `BROKEN` leaves a long search to the runtime. Which keys need one depends on the seed of the arena.
            assert!([6, BROKEN].contains(&linked.keyed_read(table as u64, fixnum(key), 6)));
            assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("keyed_write", (table, fixnum(key) as i64, 2)) as u64, BROKEN);
        }
        linked.intrinsic("table-freeze!", &[table as u64]);
        assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("keyed_write", (table, fixnum(first) as i64, 2)) as u64, BROKEN);
        assert!(![6, BROKEN].contains(&(linked.probe_call::<(i64, i64, i64), i64>("keyed_read", (table, fixnum(first) as i64, 6)) as u64)));
    }
}

/// The ways in which a table can keep its keys.
#[derive(Clone, Copy, Debug)]
enum Keeps {
    /// A compact table.
    Record,
    /// A compact table that grew past its shape.
    Grown,
    /// A table with a shape of its own.
    Shaped,
    /// A table without a shape.
    Map,
}

impl Linked {
    /// Returns key `number` of the tests below: a symbol, a string in its word, a string in the arena or a large number. Two calls with one
    /// number give the same key.
    fn key(&mut self, number: usize, symbols: bool) -> u64 {
        match number % 4 {
            _ if symbols => self.symbol(&format!("symbol{number}")),
            0 => self.symbol(&format!("symbol{number}")),
            1 => self.string(&format!("s{number}")),
            2 => self.string(&format!("a longer string {number}")),
            _ => fixnum(1_099_511_627_776_000 + 7_919_777 * number as i64),
        }
    }

    /// Returns a table that keeps keys `0..count` as `keeps` says, each with the value 0, and the keys.
    fn table_that(&mut self, keeps: Keeps, count: usize) -> u64 {
        let symbols = matches!(keeps, Keeps::Record | Keeps::Shaped);
        let keys: Vec<u64> = (0..count).map(|number| self.key(number, symbols)).collect();
        let entries: Vec<(u64, u64)> = keys.iter().map(|&key| (key, fixnum(0))).collect();
        match keeps {
            Keeps::Record => {
                let shape = self.shape(&keys);
                self.record(shape, &vec![fixnum(0); count])
            }
            Keeps::Grown => {
                let shape = self.shape(&keys[..1]);
                let table = self.record(shape, &[fixnum(0)]);
                for (key, value) in &entries[1..] {
                    assert_eq!(self.runtime_call::<(i64, i64, i64), i32>("gch_table_set", (table as i64, *key as i64, *value as i64)), 0);
                }
                table
            }
            Keeps::Shaped | Keeps::Map => self.table(&entries),
        }
    }

    fn keyed_read(&mut self, table: u64, key: u64, default: u64) -> u64 {
        self.probe_call::<(i64, i64, i64), i64>("keyed_read", (table as i64, key as i64, default as i64)) as u64
    }

    fn keyed_write(&mut self, table: u64, key: u64, value: u64) -> u64 {
        self.probe_call::<(i64, i64, i64), i64>("keyed_write", (table as i64, key as i64, value as i64)) as u64
    }
}

/// Every key is found without the runtime, so the hashes agree with it. Each write goes to an old object, as above.
#[test]
fn keyed_reads_and_writes_find_every_kind_of_key() {
    let absent = fixnum(-1);
    for (keeps, count) in [(Keeps::Record, 16), (Keeps::Grown, 9), (Keeps::Grown, 60), (Keeps::Shaped, 16), (Keeps::Map, 9), (Keeps::Map, 200)] {
        let symbols = matches!(keeps, Keeps::Record | Keeps::Shaped);
        let mut linked = Linked::new();
        // The second arena has another seed.
        for _ in 0..2 {
            linked.start();
            let table = linked.table_that(keeps, count);
            linked.set_root(0, table);
            linked.collect("gch_collect", None);
            let mut left = 0;
            for number in 0..count {
                let key = linked.key(number, symbols);
                let pair = linked.cons(fixnum(number as i64), fixnum(8));
                let watch = linked.intrinsic("make-weak", &[pair]);
                linked.set_root(1, watch);
                let table = linked.root(0);
                let written = linked.keyed_write(table, key, pair);
                if written == BROKEN {
                    // A search of more than `TABLE_PROBES` slots, which few keys of a large table take.
                    left += 1;
                    assert_eq!(linked.runtime_call::<(i64, i64, i64), i32>("gch_table_set", (table as i64, key as i64, pair as i64)), 0);
                } else {
                    assert_eq!(written, Value::VOID.to_bits(), "{keeps:?} {count}: key {number}");
                }
                linked.collect("gch_collect_minor", None);
                let watch = linked.root(1);
                assert_eq!(linked.intrinsic("weak/upgrade", &[watch]), pair, "{keeps:?} {count}: the pair stored at key {number} was collected");
            }
            for number in 0..count {
                let (table, key) = (linked.root(0), linked.key(number, symbols));
                let pair = linked.runtime_call::<(i64, i64), i64>("gch_table_get", (table as i64, key as i64)) as u64;
                assert_eq!(linked.intrinsic("car", &[pair]), fixnum(number as i64));
                let read = linked.keyed_read(table, key, absent);
                assert!(read == pair || read == BROKEN && left > 0, "{keeps:?} {count}: key {number}");
            }
            // The seed is random, so a few keys may lie far from their slot. A wrong hash would leave nearly all of them.
            assert!(left <= count / 4 + 1, "{keeps:?} {count}: the runtime searched for {left} keys");
            for number in count..count + 8 {
                let (table, key) = (linked.root(0), linked.key(number, symbols));
                assert!([absent, BROKEN].contains(&linked.keyed_read(table, key, absent)));
                assert_eq!(linked.keyed_write(table, key, 2), BROKEN, "the runtime adds a key");
            }
            let (table, key) = (linked.root(0), linked.key(2, symbols));
            linked.intrinsic("table-delete!", &[table, key]);
            assert!([absent, BROKEN].contains(&linked.keyed_read(table, key, absent)), "{keeps:?} {count}: a deleted key");
            assert_eq!(linked.keyed_write(table, key, 2), BROKEN);
            linked.intrinsic("table-freeze!", &[table]);
            for number in [0, 1, 3] {
                let (table, key) = (linked.root(0), linked.key(number, symbols));
                assert_eq!(linked.keyed_write(table, key, 2), BROKEN, "{keeps:?} {count}: a frozen table was written");
                assert!(![absent, BROKEN].contains(&linked.keyed_read(table, key, absent)) || left > 0);
            }
        }
    }
}

impl Linked {
    /// Returns the seed of the arena's hashes.
    fn seed(&mut self) -> u64 {
        let address = self.runtime_call::<(), i32>("gc_hint_epoch_addr", ()) as u32 + ragwort_wasm_layout::TABLE_READS_SEED;
        let mut word = [0; 8];
        self.memory.read(&self.store, address as usize, &mut word).expect("the seed");
        u64::from_le_bytes(word)
    }
}

/// Returns the upper half of the hash of the key whose word, xor the seed, is `word`.
fn tag_of(word: u64) -> u64 {
    let product = u128::from(word) * u128::from(ragwort_wasm_layout::TABLE_HASH_MULTIPLIER);
    ((product >> 64) as u64 ^ product as u64) >> 32
}

/// Compiled code adds the product up from four smaller ones. In these keys, the carry from the lowest ones reaches the bits that the tag uses,
/// which it does for about one key in 2^32.
#[test]
fn the_hash_of_a_key_counts_every_carry() {
    let mut linked = Linked::new();
    let seed = linked.seed();
    let multiplier = ragwort_wasm_layout::TABLE_HASH_MULTIPLIER;
    let (low, high) = (multiplier & 0xFFFF_FFFF, multiplier >> 32);
    let mut found = 0;
    for upper in 1..2_000_u64 {
        // The lower half that fills the bits below the tag's with ones, but for the carry.
        let missing = 0xFFFF_FFFF - ((upper * high + ((upper * low) >> 32)) & 0xFFFF_FFFF);
        let start = (u128::from(missing) << 64).div_ceil(u128::from(multiplier));
        for lower in start..start + 2 {
            let Ok(lower) = u32::try_from(lower) else { continue };
            let word = upper << 32 | u64::from(lower);
            let middle = u64::from(lower) * high + ((u64::from(lower) * low) >> 32);
            let without = upper * high + (middle >> 32) + ((upper * low) >> 32);
            let key = word ^ seed;
            if key & 1 != 0 || (without ^ word.wrapping_mul(multiplier)) >> 32 == tag_of(word) {
                continue;
            }
            found += 1;
            let table = linked.table(&[(6, 6), (key, fixnum(5))]);
            assert_eq!(linked.keyed_read(table, key, 6), fixnum(5), "word {word:#x}");
        }
    }
    assert!(found > 50, "{found} such keys");
}

/// Two numbers with one tag. The search meets the first when it looks for the second, and must not take it for that.
#[test]
fn a_key_with_the_hash_of_another_is_not_that_key() {
    let mut linked = Linked::new();
    let seed = linked.seed();
    let mut seen = std::collections::HashMap::new();
    let mut found = 0;
    for number in 1..400_000_u64 {
        // Consecutive numbers have hashes that are too even to meet.
        let key = fixnum((number.wrapping_mul(0x5851_F42D_4C95_7F2D) >> 3) as i64);
        if let Some(first) = seen.insert(tag_of(key ^ seed), key) {
            found += 1;
            let table = linked.table(&[(fixnum(-1), 6), (first, fixnum(5))]);
            assert_eq!(linked.keyed_read(table, first, 6), fixnum(5));
            assert_eq!(linked.keyed_read(table, key, 6), BROKEN, "only the runtime tells that the keys differ");
            assert_eq!(linked.keyed_write(table, key, 6), BROKEN);
        }
    }
    assert!(found > 0, "no two numbers have one tag");
}

/// With so few keys no search is long, so each answer comes without the runtime.
#[test]
fn a_keyed_read_answers_for_a_deleted_key() {
    for keeps in [Keeps::Record, Keeps::Grown, Keeps::Shaped, Keeps::Map] {
        let symbols = matches!(keeps, Keeps::Record | Keeps::Shaped);
        let mut linked = Linked::new();
        let table = linked.table_that(keeps, 4);
        let (deleted, kept, never) = (linked.key(2, symbols), linked.key(1, symbols), linked.key(5, symbols));
        linked.intrinsic("table-delete!", &[table, deleted]);
        assert_eq!(linked.keyed_read(table, deleted, 6), 6, "{keeps:?}");
        assert_eq!(linked.keyed_read(table, never, 6), 6, "{keeps:?}");
        assert_eq!(linked.keyed_read(table, kept, 6), fixnum(0), "{keeps:?}");
    }
}

/// A shape shares its arrays with the shapes made from it, whose keys it lacks.
#[test]
fn a_keyed_read_finds_no_key_of_a_longer_shape() {
    let mut linked = Linked::new();
    let (first, second) = (linked.symbol("first"), linked.symbol("second"));
    let short = linked.shape(&[first]);
    let long = linked.shape(&[first, second]);
    let (one, two) = (linked.record(short, &[fixnum(1)]), linked.record(long, &[fixnum(1), fixnum(2)]));
    assert_eq!(linked.keyed_read(two, second, 6), fixnum(2));
    assert_eq!(linked.keyed_read(one, second, 6), 6);
    assert_eq!(linked.keyed_write(one, second, 6), BROKEN);
}

/// A rebuild that failed left some keys out of the index, so a search must not answer that a key is absent.
#[test]
fn a_keyed_read_leaves_a_part_built_index_to_the_runtime() {
    let mut linked = Linked::new();
    let table = linked.table_that(Keeps::Map, 9);
    let key = linked.key(0, false);
    assert_eq!(linked.keyed_read(table, key, 6), fixnum(0));
    let base = linked.runtime_call::<(), i32>("gc_heap_base", ()) as u32 as usize;
    let header = base + ((table >> INDEX_SHIFT & INDEX_MASK) * 8) as usize;
    let epoch = header + TABLE.field_offset(ragwort_wasm_layout::TABLE_EPOCH) as usize;
    linked.memory.write(&mut linked.store, epoch, &ragwort_wasm_layout::TABLE_UNLINKED.to_le_bytes()).expect("the epoch");
    assert_eq!(linked.keyed_read(table, key, 6), BROKEN);
    assert_eq!(linked.keyed_write(table, key, 6), BROKEN);
}

/// The object after the entries holds the key and a value where an entry past the end would have them.
#[test]
fn a_numbered_read_stays_inside_the_entries() {
    let mut linked = Linked::new();
    let entries: Vec<(u64, u64)> = (1..=6).map(|key| (fixnum(key), fixnum(0))).collect();
    let table = linked.table(&entries);
    let vector = linked.intrinsic("vector", &[fixnum(0), fixnum(8), fixnum(99)]);
    let array = linked.object_word(table, TABLE.field_offset(TABLE_PAIRS)) & INDEX_MASK;
    // The header and the 12 items of 6 entries.
    assert_eq!(vector >> INDEX_SHIFT & INDEX_MASK, array + 13, "the vector does not follow the entries");
    assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("keyed_read", (table as i64, fixnum(8) as i64, 6)), 6);
}

/// The helpers answer these themselves, so that the comparisons with the runtime test them and not their slow paths.
#[test]
fn strings_in_the_arena_are_read_without_the_runtime() {
    let mut linked = Linked::new();
    let inline = linked.string("abcdefg");
    let flat = linked.string("a text of several words");
    let mixed = linked.string("caf\u{e9} and more text");
    for (string, text) in [(inline, "abcdefg"), (flat, "a text of several words")] {
        assert_eq!(linked.probe_call::<i64, i64>("string_length", string as i64) as u64, fixnum(text.len() as i64));
        for (index, character) in text.chars().enumerate() {
            let read = linked.probe_call::<(i64, i64), i64>("string_ref", (string as i64, fixnum(index as i64) as i64));
            assert_eq!(read as u64, Value::char(character).to_bits());
        }
        let read = linked.probe_call::<(i64, i64), i64>("string_ref", (string as i64, fixnum(text.len() as i64) as i64));
        assert_eq!(read as u64, BROKEN);
    }
    assert_eq!(linked.probe_call::<i64, i64>("string_length", mixed as i64) as u64, fixnum(18));
    assert_eq!(linked.probe_call::<(i64, i64), i64>("string_ref", (mixed as i64, 0)) as u64, BROKEN);
    // A cursor reads the ASCII characters of any text in the arena. This text has its hash once a cursor was made for it.
    let mut cursor = linked.intrinsic("string-cursor-start", &[mixed]);
    for character in "caf\u{e9} and more text".chars() {
        let read = linked.probe_call::<(i64, i64), i64>("string_ref", (mixed as i64, cursor as i64)) as u64;
        let expected = if character.is_ascii() {
            Value::char(character).to_bits()
        } else {
            BROKEN
        };
        assert_eq!(read, expected);
        assert_eq!(linked.probe_call::<(i64, i64), i64>("string_ref", (flat as i64, cursor as i64)) as u64, BROKEN, "a cursor of another text");
        cursor = linked.probe_call::<(i64, i64), i64>("cursor_after", (cursor as i64, Value::char(character).to_bits() as i64)) as u64;
    }
    assert_eq!(cursor, linked.intrinsic("string-cursor-end", &[mixed]));
    assert_eq!(linked.probe_call::<(i64, i64), i64>("string_ref", (mixed as i64, cursor as i64)) as u64, BROKEN, "the end");
}

#[test]
fn a_cursor_never_moves_past_the_largest_offset() {
    let mut linked = Linked::new();
    let last = Value::cursor(Value::MAX_CURSOR - 2, 7).unwrap().to_bits() as i64;
    let moved = linked.probe_call::<(i64, i64), i64>("cursor_after", (last, Value::char('\u{e9}').to_bits() as i64));
    assert_eq!(moved as u64, Value::cursor(Value::MAX_CURSOR, 7).unwrap().to_bits());
    let moved = linked.probe_call::<(i64, i64), i64>("cursor_after", (last, Value::char('\u{20ac}').to_bits() as i64));
    assert_eq!(moved as u64, BROKEN);
}

#[test]
fn a_filled_cell_reads_without_calling_the_runtime() {
    for sharing in [false, true] {
        check_filled_cell(Linked::with(sharing), sharing);
    }
}

fn check_filled_cell(mut linked: Linked, sharing: bool) {
    let (tables, keys) = read_samples(&mut linked);
    let (a, e) = (keys[0], keys[4]);
    // Tables with and without a shape, frozen and compact.
    let present = [(tables[0], a), (tables[3], a), (tables[4], e), (tables[5], a), (tables[6], a)];
    for (table, key) in present {
        let value = linked.check_read(Probe::TableRef, table, key);
        assert_ne!(value, ERROR_SENTINEL);
        assert_ne!(linked.cell_shape(Probe::TableRef) >> HINT_EPOCH_SHIFT, 0);
        assert!(!linked.read_calls(Probe::TableRef, table, key, value), "a filled cell for {table:#x} called the runtime");
    }
    // A cell of another key calls the runtime. With a cell of another table's shape, only the shared helper searches the table itself.
    let (b, d) = (keys[1], keys[3]);
    linked.check_read(Probe::TableRef, tables[0], a);
    assert!(linked.read_calls(Probe::TableRef, tables[0], b, 2 << 1));
    linked.check_read(Probe::TableRef, tables[1], a);
    assert_eq!(linked.read_calls(Probe::TableRef, tables[0], a, 1 << 1), !sharing);
    linked.check_read(Probe::TableRef, tables[2], b);
    assert!(linked.read_calls(Probe::TableRef, tables[2], b, ERROR_SENTINEL));
    // An absent key fills the cell with the shape that lacks it.
    linked.check_read(Probe::TableRef, tables[0], d);
    assert_eq!(linked.cell_shape(Probe::TableRef) as u32 as u64, linked.shape_word_of(tables[0]));
}

#[test]
fn a_filled_cell_finds_no_value_in_a_table_of_the_same_shape_that_lacks_it() {
    for sharing in [false, true] {
        let mut linked = Linked::with(sharing);
        let (tables, keys) = read_samples(&mut linked);
        // A table with `b` and one that `b` was deleted from, then two records of a shape, the second with a value for `a` only.
        for (full, lacking) in [(tables[0], tables[2]), (tables[6], tables[8])] {
            assert_ne!(linked.check_read(Probe::TableRef, full, keys[1]), ERROR_SENTINEL);
            assert_eq!(linked.shape_word_of(full), linked.shape_word_of(lacking));
            assert_eq!(linked.check_read(Probe::TableRef, lacking, keys[1]), ERROR_SENTINEL);
        }
    }
}

/// Only `HINT_ABSENT` means an absent key. The runtime writes no other position past the items, so this test does.
#[test]
fn a_position_past_the_items_is_not_read() {
    for sharing in [false, true] {
        let mut linked = Linked::with(sharing);
        let (tables, keys) = read_samples(&mut linked);
        // A table with a shape and a record.
        for table in [tables[0], tables[6]] {
            assert_ne!(linked.check_read(Probe::TableRef, table, keys[0]), ERROR_SENTINEL);
            let position = linked.cells() + HINT_CELL_POSITION as usize;
            linked.memory.write(&mut linked.store, position, &1_000_u32.to_le_bytes()).expect("the cell");
            // The shared helper searches the table instead. `slow_read` checks the value.
            assert_eq!(linked.slow_read(Probe::TableRef, table, keys[0]), !sharing, "{table:#x}");
        }
    }
}

/// A minor collection moves nothing, so one that frees no shape or symbol keeps every cell.
#[test]
fn a_collection_that_frees_no_shape_keeps_the_cells() {
    let mut linked = Linked::new();
    let (b, c) = (linked.symbol("b"), linked.symbol("c"));
    let collections: [(&str, i32); 2] = [("gch_collect_minor", 0), ("gch_trim", 0)];
    for (collection, status) in collections {
        let table = linked.table(&[(c, fixnum(1)), (b, fixnum(2))]);
        let shape = linked.shape(&[b, c]);
        let record = linked.record(shape, &[fixnum(3), fixnum(4)]);
        for (slot, value) in [(0, table), (1, record), (2, b), (3, c)] {
            linked.set_root(slot, value);
        }
        for (slot, expected) in [(0, fixnum(2)), (1, fixnum(3))] {
            let object = linked.root(slot);
            let key = linked.root(2);
            assert_eq!(linked.check_read(Probe::TableRef, object, key), expected);
            assert!(!linked.read_calls(Probe::TableRef, object, key, expected));
            assert_eq!(linked.runtime_call::<(), i32>(collection, ()), status, "{collection}");
            let object = linked.root(slot);
            let key = linked.root(2);
            assert!(!linked.read_calls(Probe::TableRef, object, key, expected), "a read after {collection} called the runtime");
        }
    }
}

/// A collection that frees a shape makes every cell call the runtime once, though the shape of the cell lives on.
#[test]
fn a_collection_that_frees_a_shape_makes_the_next_read_call_the_runtime() {
    for sharing in [false, true] {
        check_freed_shape(Linked::with(sharing));
    }
}

fn check_freed_shape(mut linked: Linked) {
    let (a, b) = (linked.symbol("a"), linked.symbol("b"));
    let shape = linked.shape(&[a, b]);
    let record = linked.record(shape, &[fixnum(1), fixnum(2)]);
    for (slot, value) in [(0, record), (1, a), (2, b)] {
        linked.set_root(slot, value);
    }
    for collection in ["gch_collect_minor", "gch_collect"] {
        let record = linked.root(0);
        let (a, b) = (linked.root(1), linked.root(2));
        assert_eq!(linked.check_read(Probe::TableRef, record, a), fixnum(1));
        assert!(!linked.read_calls(Probe::TableRef, record, a, fixnum(1)));
        // A shape of the same keys in another order, which nothing keeps.
        linked.shape(&[b, a]);
        assert_eq!(linked.runtime_call::<(), i32>(collection, ()), 0);
        let record = linked.root(0);
        let a = linked.root(1);
        assert!(linked.read_calls(Probe::TableRef, record, a, fixnum(1)), "a read after {collection} freed a shape used an old cell");
        assert!(!linked.read_calls(Probe::TableRef, record, a, fixnum(1)));
    }
}

/// A cell of a shape that lacks the key answers as `gch_table_get` does, with no call. The cell never remembers
/// an absent key of a table without a shape: only a search or the runtime can answer.
#[test]
fn an_absent_key_of_a_shape_reads_without_calling_the_runtime() {
    for sharing in [false, true] {
        check_absent_key(Linked::with(sharing), sharing);
    }
}

fn check_absent_key(mut linked: Linked, sharing: bool) {
    let (tables, keys) = read_samples(&mut linked);
    let d = keys[3];
    // The grown table, the frozen table, and the compact records.
    for table in [tables[0], tables[3], tables[6], tables[7]] {
        for key in [d, fixnum(150)] {
            linked.slow_read(Probe::TableRef, table, key);
            assert_eq!(linked.cell_shape(Probe::TableRef) as u32 as u64, linked.shape_word_of(table), "{table:#x} at {key:#x}");
            assert!(!linked.slow_read(Probe::TableRef, table, key), "an absent key of {table:#x} called the runtime");
            // The answer leaves its own status, not the one of the call before it.
            linked.fail();
            let absent = linked.probe_call::<(i64, i64), i64>(Probe::TableRef.name(), (table as i64, key as i64)) as u64;
            assert_eq!((absent, linked.last_error()), (ERROR_SENTINEL, ragwort_wasm_layout::ERR_NOT_FOUND));
        }
    }
    // Two tables that left shape mode.
    for table in [tables[4], tables[5]] {
        for key in [d, fixnum(150)] {
            linked.slow_read(Probe::TableRef, tables[7], key);
            for _ in 0..2 {
                assert_eq!(linked.slow_read(Probe::TableRef, table, key), !sharing, "a key of {table:#x}");
                assert_ne!(linked.cell_shape(Probe::TableRef) as u32 as u64, linked.shape_word_of(table), "an absent key of {table:#x} was remembered");
            }
        }
    }
}

#[test]
fn a_cell_never_reads_for_a_shape_that_took_a_dead_shapes_index() {
    for sharing in [false, true] {
        check_reused_shape_index(Linked::with(sharing));
    }
}

fn check_reused_shape_index(mut linked: Linked) {
    let a = linked.symbol("a");
    linked.set_root(0, a);
    let mut reused = 0;
    for round in 0..40 {
        // A collection first, so that the shapes below take the space that the last round left.
        assert_eq!(linked.runtime_call::<(), i32>("gch_collect", ()), 0);
        let a = linked.root(0);
        // Nothing keeps the record or its shape, in which `a` is at position 0.
        let filler = linked.symbol(&format!("x{round}"));
        let old_shape = linked.shape(&[a, filler]);
        let old = linked.record(old_shape, &[fixnum(1), fixnum(2)]);
        assert_eq!(linked.check_read(Probe::TableRef, old, a), fixnum(1));
        let collection = if round % 2 == 0 {
            "gch_collect_minor"
        } else {
            "gch_collect"
        };
        assert_eq!(linked.runtime_call::<(), i32>(collection, ()), 0);
        let a = linked.root(0);
        // New shapes of as many keys, with `a` at position 1, until one takes the old shape's index. That one is read while
        // the cell still holds what the read of the old record left.
        for other in 0..64 {
            let filler = linked.symbol(&format!("y{round}.{other}"));
            let new_shape = linked.shape(&[filler, a]);
            if new_shape >> INDEX_SHIFT != old_shape >> INDEX_SHIFT {
                continue;
            }
            reused += 1;
            // Without the epoch, the cell would match the new shape and read position 0.
            let new = linked.record(new_shape, &[fixnum(3), fixnum(4)]);
            assert_eq!(linked.check_read(Probe::TableRef, new, a), fixnum(4), "round {round} after {collection}");
            break;
        }
    }
    assert!(reused > 0, "no shape took a dead shape's index: the test needs another way to reuse one");
}

#[test]
fn a_boundary_collection_that_moves_the_shape_makes_the_next_read_call_the_runtime() {
    for sharing in [false, true] {
        check_moved_shape(Linked::with(sharing));
    }
}

fn check_moved_shape(mut linked: Linked) {
    let (a, b) = (linked.symbol("a"), linked.symbol("b"));
    // Vectors that die around a shape that lives, so that its page is nearly empty after a collection and is evacuated.
    let mut kept = 0;
    for round in 0..2000 {
        linked.make_vector(20, fixnum(0) as i64);
        if round == 1000 {
            let filler = linked.symbol("z");
            let shape = linked.shape(&[filler, a, b]);
            kept = linked.record(shape, &[fixnum(1), fixnum(2), fixnum(3)]);
            linked.set_root(0, kept);
            linked.set_root(1, a);
        }
    }
    let old_shape = linked.record_shape(kept);
    assert_eq!(linked.check_read(Probe::TableRef, kept, a), fixnum(2));
    assert!(!linked.read_calls(Probe::TableRef, kept, a, fixnum(2)));
    let mut moved = false;
    for _ in 0..4 {
        assert_eq!(linked.runtime_call::<(), i32>("gch_collect", ()), 0);
        let record = linked.root(0);
        let key = linked.root(1);
        moved = linked.record_shape(record) != old_shape;
        // A collection that moves nothing and frees no shape may keep the cell.
        let called = linked.read_calls(Probe::TableRef, record, key, fixnum(2));
        assert!(called || !moved, "a read after a collection that moved the shape used an old cell");
        assert!(!linked.read_calls(Probe::TableRef, record, key, fixnum(2)));
        if moved {
            break;
        }
    }
    assert!(moved, "no collection moved the shape: the test needs another way to move one");
}

#[test]
fn every_export_returns_one_result() {
    let mut linked = Linked::new();
    for group in ragwort_wasm_gc::EXPORTS {
        for signature in group {
            let func = linked.runtime.get_func(&mut linked.store, signature.name).expect(signature.name);
            let ty = func.ty(&linked.store);
            let results: Vec<wasmtime::ValType> = ty.results().collect();
            let expected = match signature.returns {
                ragwort_wasm_gc::Returns::Plain => results.len() <= 1,
                ragwort_wasm_gc::Returns::Value | ragwort_wasm_gc::Returns::Number => results.len() == 1 && results[0].is_i64(),
            };
            assert!(expected, "{} returns {results:?}", signature.name);
        }
    }
}

#[test]
fn a_failed_export_of_each_group_leaves_its_status_in_the_word() {
    const ERR_TYPE: i32 = 3;
    const ERR_OUT_OF_MEMORY: i32 = 2;
    const ERR_OUT_OF_BOUNDS: i32 = 4;
    const ERR_NOT_FOUND: i32 = 7;
    let mut linked = Linked::new();
    let pair = linked.cons(fixnum(1), fixnum(2));
    // Lifecycle: more root slots than the arena has room for.
    assert_eq!(linked.runtime_call::<i32, i32>("gch_grow_roots", 100_000_000), -ERR_OUT_OF_MEMORY);
    assert_eq!(linked.last_error(), ERR_OUT_OF_MEMORY);
    // Collections: the head of a fixnum, then a key that a table lacks. A success after a failure leaves 0.
    assert_eq!(linked.runtime_call::<i64, i64>("gcc_car", fixnum(1) as i64) as u64, ERROR_SENTINEL);
    assert_eq!(linked.last_error(), ERR_TYPE);
    assert_eq!(linked.runtime_call::<i64, i64>("gcc_car", pair as i64) as u64, fixnum(1));
    assert_eq!(linked.last_error(), 0);
    let table = linked.runtime_value::<()>("gch_make_table", ());
    assert_eq!(linked.runtime_call::<(i64, i64), i64>("gch_table_get", (table, fixnum(5) as i64)) as u64, ERROR_SENTINEL);
    assert_eq!(linked.last_error(), ERR_NOT_FOUND);
    // Control: a box read of a pair, and an external whose index has no bit.
    assert_eq!(linked.runtime_call::<i64, i64>("gcc_box_get", pair as i64) as u64, ERROR_SENTINEL);
    assert_eq!(linked.last_error(), ERR_TYPE);
    assert_eq!(linked.runtime_call::<(i32, i32), i64>("gch_make_external", (EXTERNAL_INDEXED as i32, 1)) as u64, ERROR_SENTINEL);
    assert_eq!(linked.last_error(), ERR_OUT_OF_BOUNDS);
    linked.runtime_value::<(i32, i32)>("gch_make_external", (7, 1));
    assert_eq!(linked.last_error(), 0);
}

/// The layout JSON next to the runtime asset, which `scripts/build-wasm-gc.sh` writes.
const LAYOUT_JSON: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.layout.json");

#[test]
fn the_layout_json_next_to_the_asset_is_this_build_s_and_has_the_runtime_stamp() {
    let text = std::fs::read_to_string(LAYOUT_JSON).expect("the layout JSON: build it with scripts/build-wasm-gc.sh");
    let mut linked = Linked::new();
    let runtime_stamp = linked.runtime_call::<(), i64>("gc_layout_stamp", ()) as u64;
    assert!(text.contains(&format!("\n  \"stamp\": \"{runtime_stamp:#018x}\",\n")), "the JSON is not the asset's: rebuild both");
    for (line, (read, written)) in text.lines().zip(ragwort_wasm_layout::layout_json().lines()).enumerate() {
        assert_eq!(read, written, "line {}: rebuild the JSON", line + 1);
    }
    assert_eq!(text.len(), ragwort_wasm_layout::layout_json().len());
}

#[test]
fn the_layout_json_gives_the_arities_that_the_runtime_takes() {
    let mut facts = std::collections::HashMap::new();
    for fact in ragwort_wasm_layout::intrinsic_facts() {
        if let Some(key) = fact.name.strip_prefix("intrinsic.") {
            facts.insert(key.to_string(), fact.value);
        }
    }
    let mut linked = Linked::new();
    let wrong_count = i32::try_from(ragwort_common_core::Fault::Arity.kind()).expect("a small number");
    let mut names = Vec::new();
    for (key, &least) in &facts {
        let Some(name) = key.strip_suffix(".args_min") else { continue };
        names.push(name);
        let most = facts[&format!("{name}.args_max")];
        // The runtime checks the count before it runs the intrinsic, so counts that it refuses are safe to try.
        let mut refused = Vec::new();
        if least > 0 {
            refused.push(least - 1);
        }
        if most >= 0 {
            refused.push(most + 1);
        }
        if facts.contains_key(&format!("{name}.args_even")) {
            refused.push(1);
        }
        for count in refused {
            let args = vec![fixnum(0); count as usize];
            assert_eq!(linked.intrinsic(name, &args), ERROR_SENTINEL, "{name} of {count}");
            assert_eq!(linked.runtime_call::<(), i32>("gch_last_fault", ()), wrong_count, "{name} of {count}");
        }
    }
    names.sort_unstable();
    let mut expected: Vec<&str> = Intrinsic::ALL.iter().map(|intrinsic| intrinsic.name()).collect();
    expected.sort_unstable();
    assert_eq!(names, expected, "the JSON has each intrinsic of the runtime once");
}

/// Reads `(cursor, end, young)` directly from the runtime's bump-allocation window in linear memory.
fn read_alloc_window(linked: &mut Linked) -> (u32, u32, u32) {
    let base = linked.runtime_call::<(), i32>("gc_alloc_window", ()) as u32 as usize;
    let data = linked.memory.data(&linked.store);
    let u32_at = |off: u32| u32::from_le_bytes(data[base + off as usize..base + off as usize + 4].try_into().unwrap());
    (u32_at(ALLOC_CURSOR), u32_at(ALLOC_END), u32_at(ALLOC_YOUNG))
}

#[test]
fn inline_alloc_fresh_arena_survives_moving_gc_and_computes_list_lengths() {
    let mut linked = Linked::new();
    // Open a bump hole using a vector so Rust has NOT yet allocated any Pair, Box, WasmWinder, or WasmClosure:
    // every object allocated below takes the Wasm inline fast path on its very first appearance in this arena.
    let seed = linked.make_vector(1, fixnum(99) as i64);
    let (c0, e0, y0) = read_alloc_window(&mut linked);
    assert!(e0 - c0 >= 64, "expected an active bump hole after seed vector");

    let bx = {
        linked.fail();
        let val = linked.probe_call::<i64, i64>("make_box", seed);
        assert_ne!(linked.last_error(), 0, "make_box should take the fast path");
        val
    };
    let (c1, _, y1) = read_alloc_window(&mut linked);
    assert_eq!(c1 - c0, 2, "inline box takes 2 words");
    assert_eq!(y1 - y0, 16, "inline box charges 16 young bytes");

    let winder = {
        linked.fail();
        let val = linked.probe_call::<(i64, i64, i64), i64>("make_winder", (bx, fixnum(7) as i64, Value::NULL.to_bits() as i64));
        assert_ne!(linked.last_error(), 0, "make_winder should take the fast path");
        val
    };
    let (c2, _, y2) = read_alloc_window(&mut linked);
    assert_eq!(c2 - c1, 4, "inline winder takes 4 words");
    assert_eq!(y2 - y1, 32, "inline winder charges 32 young bytes");

    let cl = {
        linked.fail();
        let val = linked.probe_call::<i32, i64>("make_closure", 17);
        assert_ne!(linked.last_error(), 0, "make_closure should take the fast path");
        val
    };
    let (c3, _, y3) = read_alloc_window(&mut linked);
    assert_eq!(c3 - c2, 6, "inline 3-upvalue closure takes 6 words");
    assert_eq!(y3 - y2, 48, "inline 3-upvalue closure charges 48 young bytes");
    assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gcc_closure_set", (cl, 0, bx)), 0);
    assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gcc_closure_set", (cl, 1, winder)), 0);
    assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gcc_closure_set", (cl, 2, fixnum(55) as i64)), 0);

    // Build a proper list of length 3 and an improper pair inline.
    let nil = Value::NULL.to_bits() as i64;
    linked.fail();
    let p3 = linked.probe_call::<(i64, i64), i64>("cons", (cl, nil));
    let p2 = linked.probe_call::<(i64, i64), i64>("cons", (winder, p3));
    let p1 = linked.probe_call::<(i64, i64), i64>("cons", (bx, p2));
    assert_ne!(linked.last_error(), 0, "cons should take the fast path");
    let (c4, _, y4) = read_alloc_window(&mut linked);
    assert_eq!(c4 - c3, 9, "three inline pairs take 9 words");
    assert_eq!(y4 - y3, 72, "three inline pairs charge 72 young bytes");

    let dotted = linked.probe_call::<(i64, i64), i64>("cons", (fixnum(1) as i64, fixnum(2) as i64));
    let nested_dotted = linked.probe_call::<(i64, i64), i64>("cons", (fixnum(0) as i64, dotted));

    // Check list length and list? before GC.
    assert_eq!(linked.probe_call::<i64, i64>("call_length", p1) as u64, fixnum(3));
    assert_eq!(linked.probe_call::<i64, i64>("call_is_list", p1) as u64, Value::TRUE.to_bits());
    assert_eq!(linked.probe_call::<i64, i64>("call_is_list", dotted) as u64, Value::FALSE.to_bits());
    assert_eq!(linked.probe_call::<i64, i64>("call_is_list", nested_dotted) as u64, Value::FALSE.to_bits());

    // Root only the outer list plus weak watchers on every inner object, then force an evacuating collection.
    // Because no Rust path has constructed a Pair, Box, WasmWinder, or WasmClosure yet, survival proves pre-registration.
    let w_seed = linked.intrinsic("make-weak", &[seed as u64]) as i64;
    let w_bx = linked.intrinsic("make-weak", &[bx as u64]) as i64;
    let w_winder = linked.intrinsic("make-weak", &[winder as u64]) as i64;
    let w_cl = linked.intrinsic("make-weak", &[cl as u64]) as i64;
    let watchers = linked.make_vector(4, Value::FALSE.to_bits() as i64);
    for (idx, weak) in [w_seed, w_bx, w_winder, w_cl].into_iter().enumerate() {
        assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", (watchers, idx as i32, weak)), 0);
    }
    linked.set_root(0, p1 as u64);
    linked.set_root(1, watchers as u64);
    linked.collect("gch_collect_evacuating", None);
    let p1 = linked.root(0) as i64;
    let watchers = linked.root(1) as i64;
    for (idx, name) in [(0, "seed"), (1, "bx"), (2, "winder"), (3, "cl")] {
        let weak = linked.vector_ref(watchers, idx);
        let watched = linked.intrinsic("weak/upgrade", &[weak as u64]) as i64;
        assert_ne!(watched, Value::NIL.to_bits() as i64, "{name} was not traced through inline-allocated parents");
    }

    // Every nested object must have been traced (proving pre-registration and Bits::Starts) and updated in place.
    assert_eq!(linked.probe_call::<i64, i64>("call_length", p1) as u64, fixnum(3));
    let bx = linked.runtime_call::<i64, i64>("gcc_car", p1);
    let p2 = linked.runtime_call::<i64, i64>("gcc_cdr", p1);
    let winder = linked.runtime_call::<i64, i64>("gcc_car", p2);
    let p3 = linked.runtime_call::<i64, i64>("gcc_cdr", p2);
    let cl = linked.runtime_call::<i64, i64>("gcc_car", p3);
    let tail = linked.runtime_call::<i64, i64>("gcc_cdr", p3);
    assert_eq!(tail, nil);

    let seed = linked.runtime_call::<i64, i64>("gcc_box_get", bx);
    assert_eq!(linked.vector_ref(seed, 0) as u64, fixnum(99));
    for (field, expected) in [(WASM_WINDER_BEFORE, bx as u64), (WASM_WINDER_AFTER, fixnum(7)), (WASM_WINDER_PARENT, nil as u64)] {
        assert_eq!(linked.object_word(winder as u64, WASM_WINDER.field_offset(field)), expected, "winder field {field}");
    }

    assert_eq!(linked.closure_parts(cl), (17, ARITY_REST | 2, 3));
    assert_eq!(linked.probe_call::<i64, i64>("closure_first", cl), bx);
    assert_eq!(linked.object_word(cl as u64, WASM_CLOSURE.items_offset() + 8), winder as u64);
    assert_eq!(linked.probe_call::<i64, i64>("closure_third", cl) as u64, fixnum(55));

    // Also verify closures with > MAX_INLINE_UPVALUES fall back directly to `gcc_make_closure`.
    let wide_cl = {
        linked.fail();
        let val = linked.probe_call::<i32, i64>("make_closure_wide", 23);
        assert_eq!(linked.last_error(), 0, "wide closure (> MAX_INLINE_UPVALUES) must call gcc_make_closure");
        val
    };
    assert_eq!(linked.closure_parts(wide_cl), (23, 1, u64::from(MAX_INLINE_UPVALUES) + 2));
}

#[test]
fn inline_alloc_falls_back_during_marking_and_across_holes_and_triggers_nursery_gc() {
    for sharing in [false, true] {
        check_allocation_fallback(Linked::with(sharing));
    }
}

fn check_allocation_fallback(mut linked: Linked) {
    // 1. Allocate across many page holes (2000 pairs = 64 KiB > 16 pages) and verify list integrity.
    let mut list = Value::NULL.to_bits() as i64;
    linked.set_root(0, list as u64);
    for i in 0..2000u64 {
        list = linked.probe_call::<(i64, i64), i64>("cons", (fixnum(i as i64) as i64, list));
        linked.set_root(0, list as u64);
    }
    assert_eq!(linked.probe_call::<i64, i64>("call_length", list) as u64, fixnum(2000));
    linked.collect("gch_collect", None);
    let mut cur = linked.root(0) as i64;
    for i in (0..2000u64).rev() {
        assert_eq!(linked.probe_call::<i64, i64>("car", cur) as u64, fixnum(i as i64));
        cur = linked.probe_call::<i64, i64>("cdr", cur);
    }
    assert_eq!(cur, Value::NULL.to_bits() as i64);

    // 2. While a major collection is in Phase::Marking, inline alloc must fall back to the runtime so newly
    // allocated objects are colored marked.
    let anchor = linked.make_vector(2, fixnum(0) as i64);
    linked.set_root(0, anchor as u64);
    linked.collect("gch_collect_slice", Some(1));
    // Open a bump hole so only the `marking != 0` check forces the slow path.
    let _ = linked.make_vector(1, fixnum(0) as i64);
    let (c_before, e_before, _) = read_alloc_window(&mut linked);
    assert!(e_before - c_before >= 16, "hole should have room");
    linked.fail();
    let bx = linked.probe_call::<i64, i64>("make_box", fixnum(1234) as i64);
    assert_eq!(linked.last_error(), 0, "make_box during Phase::Marking must take the slow path");
    linked.fail();
    let pair = linked.probe_call::<(i64, i64), i64>("cons", (bx, Value::NULL.to_bits() as i64));
    assert_eq!(linked.last_error(), 0, "cons during Phase::Marking must take the slow path");
    linked.set_root(1, pair as u64);
    linked.collect("gch_collect", None);
    let pair = linked.root(1) as i64;
    let bx = linked.runtime_call::<i64, i64>("gcc_car", pair);
    assert_eq!(linked.runtime_call::<i64, i64>("gcc_box_get", bx) as u64, fixnum(1234));

    // 3. Inline allocations update `young`, so allocating past the nursery triggers minor collections.
    let minors_before = linked.runtime_call::<(), i64>("gch_minors", ());
    for _ in 0..40 {
        assert_eq!(linked.runtime_call::<(), i32>("gch_maybe_collect", ()), 0);
        // Allocate ~16 KiB of dead pairs per round (~640 KiB total > 256 KiB nursery).
        for i in 0..512i64 {
            let _ = linked.probe_call::<(i64, i64), i64>("cons", (fixnum(i) as i64, Value::NULL.to_bits() as i64));
        }
    }
    let minors_after = linked.runtime_call::<(), i64>("gch_minors", ());
    assert!(minors_after > minors_before, "inline young-byte accounting must trigger minor GC ({minors_before} -> {minors_after})");

    // 4. Dirty-card scan on an old inline-allocated box: `scan_cards` uses `Bits::Starts` to locate headers inside a
    // dirty card during minor GC. Without `Bits::Starts`, a young object stored into an old inline box is lost.
    let _ = linked.make_vector(1, fixnum(0) as i64);
    linked.fail();
    let old_box = linked.probe_call::<i64, i64>("make_box", fixnum(0) as i64);
    assert_ne!(linked.last_error(), 0, "old_box must be allocated inline");
    linked.set_root(0, old_box as u64);
    // Promote `old_box` in place (minor GC marks surviving young objects without moving them, keeping its `Bits::Starts` bit).
    linked.collect("gch_collect_minor", None);
    let old_box = linked.root(0) as i64;
    // Allocate a young pair held ONLY by `old_box`, then watch it with a weak ref across minor GC.
    let young_pair = linked.probe_call::<(i64, i64), i64>("cons", (fixnum(777) as i64, Value::NULL.to_bits() as i64));
    let watch = linked.intrinsic("make-weak", &[young_pair as u64]) as i64;
    linked.set_root(1, watch as u64);
    assert_eq!(linked.probe_call::<(i64, i64), i32>("box_set", (old_box, young_pair)), 0);
    linked.collect("gch_collect_minor", None);
    let watch = linked.root(1) as i64;
    let alive = linked.intrinsic("weak/upgrade", &[watch as u64]) as i64;
    assert_ne!(alive, Value::NIL.to_bits() as i64, "dirty card on old inline box must retain young target (needs Bits::Starts)");
    assert_eq!(linked.runtime_call::<i64, i64>("gcc_car", alive) as u64, fixnum(777));
}

#[test]
fn inline_vectors_and_structs_survive_a_moving_collection() {
    let mut linked = Linked::new();
    let ty = linked.struct_types::<1>("(struct point (x y))")[0] as i64;
    // A pair that Rust made opens a hole.
    let seed = linked.cons(fixnum(98), fixnum(99)) as i64;
    let (cursor, _, young) = read_alloc_window(&mut linked);
    linked.fail();
    let vector = linked.probe_call::<(i64, i64, i64), i64>("make_vector", (seed, fixnum(2) as i64, seed));
    let point = linked.probe_call::<(i64, i64, i64), i64>("make_struct", (ty, vector, fixnum(5) as i64));
    let empty = linked.probe_call::<i64, i64>("make_vector_empty", 0);
    assert_ne!(linked.last_error(), 0, "the vectors and the struct are made inline");
    let (after, _, after_young) = read_alloc_window(&mut linked);
    // A header and three items, a header, the type and two fields, and a header alone.
    assert_eq!(after - cursor, 4 + 4 + 1);
    assert_eq!(after_young - young, (4 + 4 + 1) * 8);

    let held = linked.cons(point as u64, empty as u64);
    linked.set_root(0, held);
    linked.collect("gch_collect_evacuating", None);
    let held = linked.root(0) as i64;
    let point = linked.runtime_value::<i64>("gcc_car", held);
    let empty = linked.runtime_value::<i64>("gcc_cdr", held);
    assert_eq!(linked.vector_len(empty), 0);
    assert_eq!(linked.struct_ref(point, 1) as u64, fixnum(5));
    let vector = linked.struct_ref(point, 0);
    assert_eq!(linked.vector_len(vector), 3);
    assert_eq!(linked.vector_ref(vector, 1) as u64, fixnum(2));
    let seed = linked.vector_ref(vector, 0);
    assert_eq!(linked.vector_ref(vector, 2), seed);
    assert_eq!(linked.runtime_value::<i64>("gcc_cdr", seed) as u64, fixnum(99));
    // The struct still names its type, and the vector is mutable.
    let named = linked.intrinsic("struct-type", &[point as u64]) as i64;
    assert_eq!(linked.intrinsic("struct-derived-from?", &[point as u64, named as u64]), Value::TRUE.to_bits());
    assert_eq!(linked.runtime_call::<(i64, i32, i64), i32>("gch_vector_set", (vector, 1, fixnum(3) as i64)), 0);
}

#[test]
fn the_collector_traces_inline_vectors_and_structs_that_rust_never_made() {
    // The load that makes a struct type also makes vectors, so the vector has a runtime of its own.
    let mut linked = Linked::new();
    let in_vector = linked.cons(fixnum(1), fixnum(2)) as i64;
    let null = Value::NULL.to_bits() as i64;
    linked.fail();
    let vector = linked.probe_call::<(i64, i64, i64), i64>("make_vector", (in_vector, null, null));
    assert_ne!(linked.last_error(), 0, "the vector is made inline");
    linked.assert_traces(vector as u64, in_vector as u64);

    let mut linked = Linked::new();
    let ty = linked.struct_types::<1>("(struct point (x y))")[0] as i64;
    let in_struct = linked.cons(fixnum(3), fixnum(4)) as i64;
    linked.fail();
    let point = linked.probe_call::<(i64, i64, i64), i64>("make_struct", (ty, in_struct, null));
    assert_ne!(linked.last_error(), 0, "the struct is made inline");
    linked.assert_traces(point as u64, in_struct as u64);
}

#[test]
fn an_inline_struct_or_vector_falls_back_to_the_runtime() {
    let mut linked = Linked::new();
    let [ty, three, one] = linked.struct_types("(struct point (x y)) (struct solid (x y z)) (struct dot (x))").map(|ty| ty as i64);
    // A vector whose words are all 2, so the word where a struct type holds its number of fields is right.
    let vector = linked.make_vector(12, 2);
    let (first, second) = (fixnum(1) as i64, fixnum(2) as i64);
    // Every value that names no struct type of two fields fails as the runtime's own call does.
    for kind in [three, one, vector, first, Value::FALSE.to_bits() as i64] {
        let expected = linked.intrinsic("make-struct", &[kind as u64, first as u64, second as u64]);
        let error = linked.last_error();
        assert_eq!(expected, ERROR_SENTINEL, "{kind:#x}");
        assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("make_struct", (kind, first, second)) as u64, ERROR_SENTINEL, "{kind:#x}");
        assert_eq!(linked.last_error(), error, "{kind:#x}");
    }
    linked.fail();
    let wide = linked.probe_call::<i64, i64>("make_vector_wide", first);
    assert_eq!(linked.last_error(), 0, "a wide vector is made by the runtime");
    assert_eq!(linked.vector_len(wide), MAX_INLINE_ITEMS as i64 + 1);

    // While a major collection marks, the runtime makes both.
    linked.set_root(0, ty as u64);
    linked.collect("gch_collect_slice", Some(1));
    let ty = linked.root(0) as i64;
    let _ = linked.cons(fixnum(0), fixnum(0));
    for name in ["make_vector", "make_struct"] {
        linked.fail();
        let made = linked.probe_call::<(i64, i64, i64), i64>(name, (ty, first, second));
        assert_ne!(made as u64, ERROR_SENTINEL);
        assert_eq!(linked.last_error(), 0, "{name} while marking");
    }
}

#[test]
fn inline_vectors_cross_holes() {
    let mut linked = Linked::new();
    let mut last = Value::NULL.to_bits() as i64;
    for index in 0..2000i64 {
        last = linked.probe_call::<(i64, i64, i64), i64>("make_vector", (fixnum(index) as i64, last, fixnum(-index) as i64));
        linked.set_root(0, last as u64);
    }
    linked.collect("gch_collect_evacuating", None);
    let mut at = linked.root(0) as i64;
    for index in (0..2000i64).rev() {
        assert_eq!(linked.vector_ref(at, 0) as u64, fixnum(index));
        assert_eq!(linked.vector_ref(at, 2) as u64, fixnum(-index));
        at = linked.vector_ref(at, 1);
    }
    assert_eq!(at as u64, Value::NULL.to_bits());
}

/// The fields of each struct hold 10, 20, 30 and so on.
#[test]
fn a_struct_field_is_read_for_the_type_and_its_ancestors() {
    let mut linked = Linked::new();
    // Three types in a line, and one of its own with as many fields as the last of them.
    let kinds: [u64; 4] = linked.struct_types("(struct a (x)) (struct b a (y)) (struct c b (z)) (struct d (x y z))");
    let counts = [1, 2, 3, 3];
    let mut structs = Vec::new();
    for (kind, count) in kinds.iter().zip(counts) {
        structs.push(linked.instance_of(*kind, count));
    }
    for (own, made) in structs.iter().enumerate() {
        for (from, kind) in kinds.iter().enumerate() {
            let read = linked.probe_call::<(i64, i64, i64), i64>("struct_ref", (*made as i64, *kind as i64, fixnum(0) as i64)) as u64;
            let derives = own == from || (own < 3 && from < own);
            let expected = if derives {
                fixnum(10)
            } else {
                BROKEN
            };
            assert_eq!(read, expected, "a struct of type {own} for type {from}");
        }
        for field in 0..i64::from(counts[own]) {
            let (index, held) = (fixnum(field) as i64, fixnum(10 * (field + 1)));
            assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("struct_ref", (*made as i64, kinds[own] as i64, index)) as u64, held);
            assert_eq!(linked.probe_call::<(i64, i64), i64>("struct_field", (*made as i64, index)) as u64, held);
        }
        for index in [fixnum(i64::from(counts[own])), fixnum(-1), Value::TRUE.to_bits()] {
            assert_eq!(linked.probe_call::<(i64, i64), i64>("struct_field", (*made as i64, index as i64)) as u64, BROKEN);
        }
    }
    let vector = linked.make_vector(3, fixnum(5) as i64);
    for other in [fixnum(1), Value::NULL.to_bits(), vector as u64, kinds[0]] {
        assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("struct_ref", (other as i64, kinds[0] as i64, 0)) as u64, BROKEN);
        assert_eq!(linked.probe_call::<(i64, i64), i64>("struct_field", (other as i64, 0)) as u64, BROKEN);
    }
    for other in [fixnum(1), Value::NULL.to_bits(), vector as u64, structs[0]] {
        assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("struct_ref", (structs[0] as i64, other as i64, 0)) as u64, BROKEN);
    }
}

/// Each write goes to an old struct, so only the write barrier keeps the new pair alive in a minor collection.
#[test]
fn a_struct_field_is_written_for_the_type_and_its_ancestors() {
    let mut linked = Linked::new();
    let kinds: [u64; 3] = linked.struct_types("(struct a ((x #:mutable))) (struct b a ((y #:mutable))) (struct d ((x #:mutable) (y #:mutable)))");
    let made = linked.instance_of(kinds[1], 2);
    linked.set_root(0, made);
    linked.collect("gch_collect", None);
    let held = linked.root(3);
    // The collection may have moved the types.
    let (mut types, mut rest) = (Vec::new(), held);
    while rest != Value::NULL.to_bits() {
        types.push(linked.intrinsic("car", &[rest]));
        rest = linked.runtime_value::<i64>("gcc_cdr", rest as i64) as u64;
    }
    for (kind, field) in [(types[1], 0), (types[1], 1), (types[0], 0)] {
        let pair = linked.cons(fixnum(field), fixnum(8));
        let watch = linked.intrinsic("make-weak", &[pair]);
        linked.set_root(1, watch);
        let made = linked.root(0) as i64;
        let written = linked.probe_call::<(i64, i64, i64, i64), i64>("struct_set", (made, kind as i64, fixnum(field) as i64, pair as i64));
        assert_eq!(written as u64, Value::VOID.to_bits());
        linked.collect("gch_collect_minor", None);
        let watch = linked.root(1);
        assert_eq!(linked.intrinsic("weak/upgrade", &[watch]), pair, "field {field}: the stored pair was collected");
        assert_eq!(linked.probe_call::<(i64, i64), i64>("struct_field", (made, fixnum(field) as i64)) as u64, pair);
    }
    let made = linked.root(0) as i64;
    let before = linked.probe_call::<(i64, i64), i64>("struct_field", (made, 0));
    for (object, kind, field) in [(made, types[2], 0), (made, types[1], 2), (fixnum(1) as i64, types[1], 0), (made, fixnum(1), 0)] {
        let refused = linked.probe_call::<(i64, i64, i64, i64), i64>("struct_set", (object, kind as i64, fixnum(field) as i64, 2));
        assert_eq!(refused as u64, BROKEN);
    }
    assert_eq!(linked.probe_call::<(i64, i64), i64>("struct_field", (made, 0)), before);
}

/// The cells are filled here, not by the runtime, so a read that misses its cell shows as `BROKEN`.
#[test]
fn one_cell_of_a_dot_serves_a_type_and_its_subtypes() {
    let mut linked = Linked::new();
    let kinds: [u64; 5] = linked.struct_types("(struct a (x)) (struct b a (y)) (struct c b (z)) (struct d (x)) (struct e d (y))");
    let counts = [1, 2, 3, 1, 2];
    let mut structs = Vec::new();
    for (kind, count) in kinds.iter().zip(counts) {
        structs.push(linked.instance_of(*kind, count));
    }
    let cell = linked.cells();
    // The type that declares the field, the field's position, and the types whose instances have it.
    for (field, declaring, depth, having) in [("x", 0, 0u32, vec![0, 1, 2]), ("y", 1, 1, vec![1, 2]), ("z", 2, 2, vec![2]), ("x", 3, 0, vec![3, 4]), ("y", 4, 1, vec![4])] {
        let name = linked.symbol(field);
        let number = linked.object_word(kinds[declaring], STRUCT_TYPE.field_offset(STRUCT_TYPE_NUMBER));
        let place = u64::from(depth) | u64::from(depth) << 32;
        for (offset, word) in [(HINT_CELL_KEY, name), (HINT_CELL_SHAPE, number), (HINT_CELL_POSITION, place)] {
            linked.memory.write(&mut linked.store, cell + offset as usize, &word.to_le_bytes()).expect("the cell");
        }
        for (own, made) in structs.iter().enumerate() {
            let held = fixnum(10 * (i64::from(depth) + 1));
            let (read_before, written, changed) = if having.contains(&own) {
                (held, Value::VOID.to_bits(), fixnum(7))
            } else {
                (BROKEN, BROKEN, BROKEN)
            };
            let (object, name, cell) = (*made as i64, name as i64, cell as i64);
            assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("dot_read", (object, name, cell)) as u64, read_before, "{field} of {declaring} in {own}");
            assert_eq!(linked.probe_call::<(i64, i64, i64, i64), i64>("dot_write", (object, name, fixnum(7) as i64, cell)) as u64, written);
            assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("dot_read", (object, name, cell)) as u64, changed);
            if having.contains(&own) {
                linked.probe_call::<(i64, i64, i64, i64), i64>("dot_write", (object, name, held as i64, cell));
            }
        }
    }
}

/// The struct is old when it gets a young pair, so only the write barrier keeps the pair alive in a minor collection.
#[test]
fn a_dot_that_writes_a_field_applies_the_barrier() {
    let mut linked = Linked::new();
    let [kind] = linked.struct_types("(struct a ((x #:mutable)))");
    let made = linked.instance_of(kind, 1);
    linked.set_root(0, made);
    linked.collect("gch_collect", None);
    let made = linked.root(0);
    // The collection may have moved the type.
    let held = linked.root(3);
    let kind = linked.intrinsic("car", &[held]);
    let name = linked.symbol("x");
    let number = linked.object_word(kind, STRUCT_TYPE.field_offset(STRUCT_TYPE_NUMBER));
    let cell = linked.cells();
    for (offset, word) in [(HINT_CELL_KEY, name), (HINT_CELL_SHAPE, number), (HINT_CELL_POSITION, 0)] {
        linked.memory.write(&mut linked.store, cell + offset as usize, &word.to_le_bytes()).expect("the cell");
    }
    let pair = linked.cons(fixnum(1), fixnum(2));
    let watch = linked.intrinsic("make-weak", &[pair]);
    linked.set_root(1, watch);
    let written = linked.probe_call::<(i64, i64, i64, i64), i64>("dot_write", (made as i64, name as i64, pair as i64, cell as i64));
    assert_eq!(written as u64, Value::VOID.to_bits());
    linked.collect("gch_collect_minor", None);
    let watch = linked.root(1);
    assert_eq!(linked.intrinsic("weak/upgrade", &[watch]), pair);
}

/// The tables of a site that meets several shapes: each has another shape than the first, whose shape the site's cell knows.
struct Mixed {
    linked: Linked,
    key: u64,
    /// Tables that hold the key, with the value 1 for the first, 2 for the second and so on.
    tables: Vec<u64>,
    /// A table without the key.
    lacking: u64,
    cell: u32,
}

impl Mixed {
    fn new() -> Mixed {
        let mut linked = Linked::new();
        let key = linked.symbol("id");
        let names: Vec<u64> = (0..20).map(|name| linked.symbol(&format!("other{name}"))).collect();
        let mut tables = Vec::new();
        for shape in [vec![key, names[0]], vec![names[1], key], vec![names[2], names[0], key]] {
            let mut values = vec![fixnum(0); shape.len()];
            let at = shape.iter().position(|name| *name == key).expect("the shape has the key");
            values[at] = fixnum(tables.len() as i64 + 1);
            let shape = linked.shape(&shape);
            tables.push(linked.record(shape, &values));
        }
        // A table past the size of a record, one with number keys, which has no shape, and a record that grew one.
        let mut entries: Vec<(u64, u64)> = names.iter().map(|name| (*name, fixnum(0))).collect();
        entries.push((key, fixnum(4)));
        tables.push(linked.table(&entries));
        tables.push(linked.table(&[(fixnum(7), fixnum(0)), (key, fixnum(5))]));
        let shape = linked.shape(&[names[3], key]);
        let grown = linked.record(shape, &[fixnum(0), fixnum(6)]);
        assert_eq!(linked.runtime_call::<(i64, i64, i64), i32>("gch_table_set", (grown as i64, fixnum(3) as i64, 0)), 0);
        tables.push(grown);
        let lacking = linked.shape(&names[4..6]);
        let lacking = linked.record(lacking, &[fixnum(0), fixnum(0)]);
        let cell = linked.cells() as u32;
        let mut mixed = Mixed { linked, key, tables, lacking, cell };
        mixed.fill();
        mixed
    }

    /// Lets the runtime fill the empty cell with the shape of the first table.
    fn fill(&mut self) {
        let read = self.linked.runtime_value::<(i64, i64, i32)>("gc_table_get_hinted", (self.tables[0] as i64, self.key as i64, self.cell as i32));
        assert_eq!(read as u64, fixnum(1));
        assert_eq!(self.word(HINT_CELL_KEY), self.key);
    }

    fn word(&self, offset: u32) -> u64 {
        let mut word = [0; 8];
        self.linked.memory.read(&self.linked.store, (self.cell + offset) as usize, &mut word).expect("the cell");
        u64::from_le_bytes(word)
    }

    fn set_word(&mut self, offset: u32, word: u64) {
        self.linked.memory.write(&mut self.linked.store, (self.cell + offset) as usize, &word.to_le_bytes()).expect("the cell");
    }

    fn read(&mut self, helper: &str, table: u64) -> u64 {
        self.linked.probe_call::<(i64, i64, i64), i64>(helper, (table as i64, self.key as i64, i64::from(self.cell))) as u64
    }

    fn write(&mut self, helper: &str, table: u64, value: u64) -> u64 {
        self.linked.probe_call::<(i64, i64, i64, i64), i64>(helper, (table as i64, self.key as i64, value as i64, i64::from(self.cell))) as u64
    }
}

#[test]
fn a_site_reads_and_writes_tables_of_other_shapes_without_the_runtime() {
    let mut mixed = Mixed::new();
    let shape = mixed.word(HINT_CELL_SHAPE);
    for (index, table) in mixed.tables.clone().into_iter().enumerate() {
        for helper in ["table_read", "dot_read"] {
            assert_eq!(mixed.read(helper, table), fixnum(index as i64 + 1), "{helper} of table {index}");
        }
        for helper in ["table_write", "dot_write"] {
            assert_eq!(mixed.write(helper, table, fixnum(50)), Value::VOID.to_bits(), "{helper} of table {index}");
            assert_eq!(mixed.linked.runtime_call::<(i64, i64), i64>("gch_table_get", (table as i64, mixed.key as i64)) as u64, fixnum(50));
            assert_eq!(mixed.write(helper, table, fixnum(index as i64 + 1)), Value::VOID.to_bits());
        }
    }
    // An absent key is answered too, but only the runtime adds it.
    let lacking = mixed.lacking;
    assert_eq!((mixed.read("table_read", lacking), mixed.linked.last_error()), (ERROR_SENTINEL, ragwort_wasm_layout::ERR_NOT_FOUND));
    assert_eq!(mixed.read("dot_read", lacking), Value::NIL.to_bits());
    let frozen = mixed.tables[1];
    assert_ne!(mixed.linked.intrinsic("table-freeze!", &[frozen]), ERROR_SENTINEL);
    for helper in ["table_write", "dot_write"] {
        assert_eq!(mixed.write(helper, lacking, fixnum(1)), BROKEN);
        assert_eq!(mixed.write(helper, frozen, fixnum(1)), BROKEN);
    }
    assert_eq!(mixed.read("table_read", frozen), fixnum(2));
    for other in [fixnum(1), mixed.key, Value::NULL.to_bits()] {
        assert_eq!(mixed.read("table_read", other), BROKEN);
        assert_eq!(mixed.read("dot_read", other), BROKEN);
        assert_eq!(mixed.write("table_write", other, fixnum(1)), BROKEN);
    }
    assert_eq!(mixed.word(HINT_CELL_SHAPE), shape);
}

/// A cell that the runtime has to fill is one that knows nothing, another key, or a shape of an older epoch.
#[test]
fn a_site_searches_only_while_its_cell_knows_a_shape() {
    let mut mixed = Mixed::new();
    let (other, shape) = (mixed.tables[1], mixed.word(HINT_CELL_SHAPE));
    for helper in ["table_read", "dot_read"] {
        for stale in [0, shape + (1 << HINT_EPOCH_SHIFT), shape & 0xFFFF_FFFF] {
            mixed.set_word(HINT_CELL_SHAPE, stale);
            assert_eq!(mixed.read(helper, other), BROKEN, "{helper}, {stale:#x}");
        }
        mixed.set_word(HINT_CELL_SHAPE, shape);
        mixed.set_word(HINT_CELL_KEY, fixnum(3));
        assert_eq!(mixed.read(helper, other), BROKEN);
        mixed.set_word(HINT_CELL_KEY, mixed.key);
        assert_eq!(mixed.read(helper, other), fixnum(2));
    }
}

#[test]
fn a_site_that_goes_on_with_another_shape_gets_a_cell_for_it() {
    let mut mixed = Mixed::new();
    let (first, other) = (mixed.tables[0], mixed.tables[1]);
    let mut searched = 0;
    while mixed.read("table_read", other) == fixnum(2) {
        searched += 1;
        assert!(searched < 1000, "the site never asked the runtime");
        assert_eq!(mixed.read("table_read", first), fixnum(1));
    }
    assert_eq!(searched, 63);
    // The next access of any kind finds the cell empty, so the runtime fills it.
    assert_eq!(mixed.read("table_read", first), BROKEN);
    let filled = mixed.linked.runtime_value::<(i64, i64, i32)>("gc_table_get_hinted", (other as i64, mixed.key as i64, mixed.cell as i32));
    assert_eq!(filled as u64, fixnum(2));
    let misses = mixed.word(HINT_CELL_POSITION) >> 32;
    assert_eq!((misses, mixed.read("table_read", other)), (0, fixnum(2)));
    assert_eq!(mixed.word(HINT_CELL_POSITION) >> 32, 0, "a hit counts as a miss");
    assert_eq!(mixed.read("table_read", first), fixnum(1));
}

/// Each table is old when it gets a young pair, so only the write barrier keeps the pair alive in a minor collection.
#[test]
fn a_write_to_a_table_of_another_shape_applies_the_barrier() {
    for index in 1..6 {
        let mut mixed = Mixed::new();
        let table = mixed.tables[index];
        mixed.linked.set_root(0, table);
        let first = mixed.tables[0];
        mixed.linked.set_root(2, first);
        mixed.linked.collect("gch_collect", None);
        // The collection may have moved everything and changed the epoch.
        (mixed.tables[0], mixed.key) = (mixed.linked.root(2), mixed.linked.symbol("id"));
        mixed.fill();
        let table = mixed.linked.root(0);
        let pair = mixed.linked.cons(fixnum(1), fixnum(8));
        let watch = mixed.linked.intrinsic("make-weak", &[pair]);
        mixed.linked.set_root(1, watch);
        assert_eq!(mixed.write("table_write", table, pair), Value::VOID.to_bits(), "table {index}");
        mixed.linked.collect("gch_collect_minor", None);
        let watch = mixed.linked.root(1);
        assert_eq!(mixed.linked.intrinsic("weak/upgrade", &[watch]), pair, "table {index}: the stored pair was collected");
    }
}

/// The depth in the cell leads to a word outside the type that holds the type that the cell knows. Without a look at how many ancestors
/// the type has, the struct would pass as one of its subtypes.
#[test]
fn a_type_is_not_searched_past_its_ancestors() {
    let mut linked = Linked::new();
    let [declaring, other] = linked.struct_types("(struct a (x)) (struct d (x))");
    let made = linked.instance_of(other, 1);
    let pair = linked.cons(declaring, fixnum(0));
    let head = (pair >> INDEX_SHIFT & INDEX_MASK) + u64::from(PAIR.field_offset(PAIR_HEAD)) / 8;
    let ancestors = (other >> INDEX_SHIFT & INDEX_MASK) + u64::from(STRUCT_TYPE.items_offset()) / 8;
    let depth = head.wrapping_sub(ancestors) as u32;
    let name = linked.symbol("x");
    let number = linked.object_word(declaring, STRUCT_TYPE.field_offset(STRUCT_TYPE_NUMBER));
    let cell = linked.cells();
    for (offset, word) in [(HINT_CELL_KEY, name), (HINT_CELL_SHAPE, number), (HINT_CELL_POSITION, u64::from(depth) << 32)] {
        linked.memory.write(&mut linked.store, cell + offset as usize, &word.to_le_bytes()).expect("the cell");
    }
    assert_eq!(linked.probe_call::<(i64, i64, i64), i64>("dot_read", (made as i64, name as i64, cell as i64)) as u64, BROKEN);
}

/// The inline code leaves every write to a table with a read-only key to the runtime, whatever kind of table it is.
#[test]
fn a_searched_write_takes_no_table_with_a_read_only_key() {
    let mut mixed = Mixed::new();
    for (index, table) in mixed.tables.clone().into_iter().enumerate() {
        assert_ne!(mixed.linked.intrinsic("table-freeze-keys!", &[table, mixed.key]), ERROR_SENTINEL);
        for helper in ["table_write", "dot_write"] {
            assert_eq!(mixed.write(helper, table, fixnum(50)), BROKEN, "{helper} of table {index}");
        }
        for helper in ["table_read", "dot_read"] {
            assert_eq!(mixed.read(helper, table), fixnum(index as i64 + 1), "{helper} of table {index}");
        }
    }
}

/// The inline code finds the keys of strict tables, and leaves an absent key to the runtime, which raises the error.
#[test]
fn an_absent_key_of_a_strict_table_is_left_to_the_runtime() {
    let mut mixed = Mixed::new();
    let lacking = mixed.lacking;
    assert_eq!(mixed.read("dot_read", lacking), Value::NIL.to_bits());
    let mut tables = mixed.tables.clone();
    let numbers = mixed.linked.table(&[(fixnum(7), fixnum(0)), (fixnum(9), fixnum(0))]);
    assert_eq!(mixed.read("dot_read", numbers), Value::NIL.to_bits());
    tables.extend([lacking, numbers]);
    for table in tables {
        assert_ne!(mixed.linked.intrinsic("table-strict!", &[table]), ERROR_SENTINEL);
    }
    for (index, table) in mixed.tables.clone().into_iter().enumerate() {
        for helper in ["table_read", "dot_read"] {
            assert_eq!(mixed.read(helper, table), fixnum(index as i64 + 1), "{helper} of table {index}");
        }
    }
    for table in [lacking, numbers] {
        for helper in ["table_read", "dot_read"] {
            assert_eq!(mixed.read(helper, table), BROKEN, "{helper}");
        }
    }
}
