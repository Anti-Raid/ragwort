//! The code generator against the bytecode VM: each program's result must agree with the VM's, recorded in [`vm_recorded`] before the VM
//! was deleted. The wasm side
//! loads the compiled module as a host does (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18), and drives it through its pauses with a moving
//! collection at each boundary.

use std::sync::atomic::{AtomicU32, Ordering};

use super::*;
use crate::support::{SUPPORT_FUNCTIONS, SupportModule, enter_name};
use crate::{RUNTIME_MODULE, TABLE_MODULE};
use ragwort_common_compiler::CompilerOptions;
use ragwort_wasm_gc::compile::LiveBackend;
use ragwort_common_compiler::{Pipeline, Var, ir};
use ragwort_common_core::kind::Kind;
use ragwort_common_front::{Core, Lambda, Place};
use ragwort_common_types::gc::Arena;
use ragwort_wasm_layout::{
    INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, MODULE, ROOTS_BASE, ROOTS_LEN, STATUS_PAUSED, STATUS_RAISED, VECTOR, WASM_CLAUSES, WASM_CLOSURE,
    WASM_CLOSURE_FUNC, WINDOW_SP, WINDOW_VALUE,
};
use ragwort_common_types::syntax::SyntaxSpan;
use wasmtime::{Config, Engine, Global, Instance, Linker, Memory, Mutability, Ref, Store, Table, Val};


/// Work in each slice: small, so loops pause often.
const SLICE: u64 = 64 * ragwort_common_core::equal::PER_FUEL;
const ALLOWANCE: u64 = 1 << 30;
const FUEL: u64 = 1 << 34;
const SENTINEL: i64 = ragwort_wasm_layout::ERROR_SENTINEL as i64;

/// A result, the same on both back ends.
#[derive(Clone, Debug, PartialEq)]
enum Seen {
    Fixnum(i64),
    Flonum(f64),
    Boolean(bool),
    Null,
    Void,
    String(String),
    Symbol(String),
    Pair(Box<Seen>, Box<Seen>),
    Vector(Vec<Seen>),
    /// A value of another kind, by its kind's name.
    Other(&'static str),
    /// A raise of an error object of this fault kind.
    Raised(&'static str),
}

fn fix<'gc>(n: i64) -> Value<'gc> {
    Value::fixnum(n).expect("a fixnum")
}

fn q<'gc>(n: i64) -> Core<'gc> {
    Core::Quote(fix(n))
}

fn var<'gc>(v: u32) -> Core<'gc> {
    Core::Ref(Place::Local(Var(v)))
}

fn prim<'gc>(intrinsic: Intrinsic, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(Prim::Intrinsic(intrinsic), args, None)
}

fn when<'gc>(test: Core<'gc>, then: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
    Core::If(Box::new(test), Box::new(then), Box::new(other))
}

fn let_<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    let mut pairs = Vec::new();
    for (v, e) in binds {
        pairs.push((Var(v), e));
    }
    Core::Let(pairs, Box::new(body))
}

fn letrec<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    let mut pairs = Vec::new();
    for (v, e) in binds {
        pairs.push((Var(v), e));
    }
    Core::Letrec(pairs, Box::new(body))
}

fn lambda_id() -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

fn lambda<'gc>(params: &[u32], body: Core<'gc>) -> Core<'gc> {
    let mut vars = Vec::new();
    for v in params {
        vars.push(Var(*v));
    }
    Core::Lambda(Lambda { id: lambda_id(), params: vars, optional: 0, rest: None, body: Box::new(body), name: None, at: None })
}

fn app<'gc>(f: Core<'gc>, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::App(Box::new(f), args, None)
}

fn text<'gc>(mc: &Mutation<'gc>, content: &str) -> Value<'gc> {
    ragwort_common_types::string::from_str(&Strings::new(mc), content).expect("a string").value()
}

fn symbol<'gc>(mc: &Mutation<'gc>, name: &str) -> Value<'gc> {
    let symbols = ragwort_common_types::symbol::Symbols::of_arena(mc).expect("the intern table");
    symbols.intern_str(&Strings::new(mc), name).expect("a symbol").value(mc)
}

fn slot<'gc>(slot: u32, checked: bool) -> Core<'gc> {
    Core::Ref(Place::Slot { slot, checked })
}

fn set_slot<'gc>(slot: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Set(Place::Slot { slot, checked: false }, Box::new(value))
}

/// The initial values of the module's variables, on both back ends.
fn initial<'gc>() -> [Value<'gc>; 4] {
    [fix(0), fix(1), fix(2), Value::UNDEFINED]
}

#[path = "vm_recorded.rs"]
mod vm_recorded;

thread_local! {
    /// How many programs [`agree_with`] ran on this thread: the key of each recorded VM result.
    static AGREE_INDEX: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// The wasm side: the runtime, the support module and one compiled module, linked in one store.
struct Loaded {
    store: Store<()>,
    runtime: Instance,
    support: Instance,
    compiled: Instance,
    memory: Memory,
    error_word: usize,
    window: usize,
    table_base: u32,
    root: u32,
    /// The work of a slice between pauses.
    slice: u64,
}

thread_local! {
    /// The calls of `gc_table_get_hinted` from compiled code on this thread: the misses of its inline table reads.
    static HINTED_MISSES: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// The calls of `gc_table_set_hinted` by compiled code.
    static WRITE_MISSES: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// The calls of `gc_call_target` from compiled code on this thread: the calls that took no inline or direct path.
    static CALL_TARGETS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// The calls of `gc_cons` from compiled code on this thread: the conses that took no inline path.
    static RUNTIME_CONSES: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// The engine, the runtime and the support module, compiled once for all the tests.
struct Shared {
    engine: Engine,
    runtime: wasmtime::Module,
    support: wasmtime::Module,
}

fn shared() -> &'static Shared {
    static SHARED: std::sync::OnceLock<Shared> = std::sync::OnceLock::new();
    SHARED.get_or_init(|| {
        let mut config = Config::new();
        config.wasm_tail_call(true);
        config.consume_fuel(true);
        let engine = Engine::new(&config).expect("an engine");
        let runtime = wasmtime::Module::new(&engine, crate::runtime_asset()).expect("the runtime");
        let support = wasmtime::Module::new(&engine, SupportModule::bytes()).expect("the support module");
        Shared { engine, runtime, support }
    })
}

/// Checks that `bytes` validate with exactly the features of the baseline (`docs/wasm-abi/module-and-memory.md`, section 1).
fn validate_baseline(bytes: &[u8]) {
    use wasmparser::WasmFeatures;
    let features = WasmFeatures::WASM1
        | WasmFeatures::MULTI_VALUE
        | WasmFeatures::TAIL_CALL
        | WasmFeatures::SIMD
        | WasmFeatures::BULK_MEMORY
        | WasmFeatures::SIGN_EXTENSION
        | WasmFeatures::SATURATING_FLOAT_TO_INT;
    wasmparser::Validator::new_with_features(features).validate_all(bytes).expect("the module validates with the baseline features");
}

impl Loaded {
    fn new(compiled: &Compiled, slice: u64) -> Loaded {
        Loaded::with_heap(compiled, slice, 256 << 20)
    }

    /// Loads as [`Loaded::new`] does, in an arena of `heap` bytes.
    fn with_heap(compiled: &Compiled, slice: u64, heap: i32) -> Loaded {
        validate_baseline(&compiled.bytes);
        let shared = shared();
        let engine = &shared.engine;
        let compiled_module = wasmtime::Module::new(engine, &compiled.bytes).expect("the compiled module compiles");
        let mut store = Store::new(engine, ());
        store.set_fuel(FUEL).expect("fuel");
        let mut linker = Linker::new(engine);
        linker.allow_shadowing(true);
        // These tests run no compiled code from inside the runtime.
        linker.func_wrap("ragwort", "host_code", |_op: i32, _a: i64, _b: i64, _exchange: i32| -> i32 { -1 }).expect("the import");
        linker.func_wrap("ragwort", "host_call", |_index: i32, _base: i32, _count: i32| -> i32 { -1 }).expect("the import");
        let runtime = linker.instantiate(&mut store, &shared.runtime).expect("the runtime instantiates");
        linker.instance(&mut store, RUNTIME_MODULE, runtime).expect("the runtime links");
        let size = SUPPORT_FUNCTIONS + compiled.table_size;
        let table = Table::new(&mut store, wasmtime::TableType::new(wasmtime::RefType::FUNCREF, size, None).expect("a table type"), Ref::Func(None)).expect("a table");
        linker.define(&store, TABLE_MODULE, "table", table).expect("the table");
        let base_type = wasmtime::GlobalType::new(wasmtime::ValType::I32, Mutability::Const);
        let support_base = Global::new(&mut store, base_type.clone(), Val::I32(0)).expect("a global");
        linker.define(&store, TABLE_MODULE, "table_base", support_base).expect("the base");
        let support = linker.instantiate(&mut store, &shared.support).expect("the support module links");
        let compiled_base = Global::new(&mut store, base_type, Val::I32(SUPPORT_FUNCTIONS as i32)).expect("a global");
        linker.define(&store, TABLE_MODULE, "table_base", compiled_base).expect("the base");
        // The compiled module's slow table reads go through a counter, so a test sees how often its cells missed.
        let hinted = runtime.get_typed_func::<(i64, i64, i32), i64>(&mut store, "gc_table_get_hinted").expect("the export");
        linker
            .func_wrap(RUNTIME_MODULE, "gc_table_get_hinted", move |mut caller: wasmtime::Caller<'_, ()>, table: i64, key: i64, cell: i32| {
                HINTED_MISSES.with(|misses| misses.set(misses.get() + 1));
                hinted.call(&mut caller, (table, key, cell))
            })
            .expect("the counted import");
        let written = runtime.get_typed_func::<i32, i64>(&mut store, "gc_table_set_hinted").expect("the export");
        linker
            .func_wrap(RUNTIME_MODULE, "gc_table_set_hinted", move |mut caller: wasmtime::Caller<'_, ()>, cell: i32| {
                WRITE_MISSES.with(|misses| misses.set(misses.get() + 1));
                written.call(&mut caller, cell)
            })
            .expect("the counted import");
        let target = runtime.get_typed_func::<(i64, i32), i32>(&mut store, "gc_call_target").expect("the export");
        linker
            .func_wrap(RUNTIME_MODULE, "gc_call_target", move |mut caller: wasmtime::Caller<'_, ()>, procedure: i64, count: i32| {
                CALL_TARGETS.with(|calls| calls.set(calls.get() + 1));
                target.call(&mut caller, (procedure, count))
            })
            .expect("the counted import");
        let cons = runtime.get_typed_func::<(i64, i64), i64>(&mut store, "gc_cons").expect("the export");
        linker
            .func_wrap(RUNTIME_MODULE, "gc_cons", move |mut caller: wasmtime::Caller<'_, ()>, head: i64, tail: i64| {
                RUNTIME_CONSES.with(|conses| conses.set(conses.get() + 1));
                cons.call(&mut caller, (head, tail))
            })
            .expect("the counted import");
        let compiled_instance = linker.instantiate(&mut store, &compiled_module).expect("the compiled module links");
        let memory = runtime.get_memory(&mut store, "memory").expect("the runtime's memory");
        let mut loaded = Loaded {
            store,
            runtime,
            support,
            compiled: compiled_instance,
            memory,
            error_word: 0,
            window: 0,
            table_base: SUPPORT_FUNCTIONS,
            root: compiled.root,
            slice,
        };
        assert_eq!(loaded.call(Which::Runtime, "gc_init", &[Val::I32(heap), Val::I32(8)]), 0);
        loaded.error_word = loaded.call(Which::Runtime, "gc_last_error_addr", &[]) as usize;
        assert_eq!(loaded.call(Which::Support, "init", &[]), 1);
        loaded.window = loaded.call(Which::Runtime, "gc_stack_window", &[]) as usize;
        assert_eq!(loaded.call(Which::Runtime, "gc_begin_step", &[]), 0);
        assert_eq!(loaded.call(Which::Runtime, "gc_set_work", &[Val::I64(ALLOWANCE as i64)]), 0);
        loaded.load(compiled);
        loaded.next_slice();
        loaded
    }

    /// Loads `compiled`: makes the module and the program vector with its constants, roots the program vector in
    /// slot 0, and runs the module's `init`.
    fn load(&mut self, compiled: &Compiled) {
        // The program vector goes to its root slot first: each value made after it is stored in it before the next call that
        // may collect, so a collection inside the step keeps it.
        let count = ragwort_wasm_layout::PROGRAM_CONSTANTS + compiled.constants.len() as u32;
        let program = self.call(Which::Runtime, "gc_make_vector", &[Val::I32(count as i32), Val::I64(bits(Value::VOID))]);
        self.set_root(0, program);
        let slots = compiled.slots.max(initial().len() as u32);
        let undefined = bits(Value::UNDEFINED);
        // Only the runtime makes modules, when it loads one. The code reads variable `i` at the offset of item `i` of a module, so a
        // vector with as many items before the first variable as a module has fields stands for one.
        let module = self.call(Which::Runtime, "gc_make_vector", &[Val::I32((MODULE.fields + slots) as i32), Val::I64(undefined)]);
        for (index, value) in (MODULE.fields..).zip(initial()) {
            self.vector_set(module, index, bits(value));
        }
        self.vector_set(program, ragwort_wasm_layout::PROGRAM_MODULE, module);
        for (position, constant) in (0..).zip(&compiled.constants) {
            let made = if later_entries(constant, position) {
                // A table with a part made after it starts empty and not frozen; its entries come last.
                match constant {
                    Constant::EphemeronTable(_) => self.intrinsic("make-ephemeron-table", &[]),
                    _ => self.call(Which::Runtime, "gc_make_table", &[]),
                }
            } else {
                self.make(program, constant)
            };
            self.vector_set(program, ragwort_wasm_layout::PROGRAM_CONSTANTS + position, made);
        }
        // The parts of cyclic constants refer to constants made after them, so they are written last.
        for (position, constant) in (0u32..).zip(&compiled.constants) {
            if later_entries(constant, position) {
                let table = self.part(program, Part::Constant(position));
                self.set_entries(program, table, constant);
                continue;
            }
            let later: Vec<(u32, u32)> = match constant {
                Constant::Vector(items) => (0u32..).zip(items).filter_map(|(item, part)| match part {
                    Part::Constant(index) if *index >= position => Some((item, *index)),
                    _ => None,
                }).collect(),
                Constant::Box(Part::Constant(index)) if *index >= position => vec![(0, *index)],
                _ => Vec::new(),
            };
            for (item, index) in later {
                let owner = self.part(program, Part::Constant(position));
                let value = self.part(program, Part::Constant(index));
                // The value of a box and the items of an immutable vector both start right after the header.
                let slot = item + 1;
                self.write_word(owner, 8 * slot, value as u64);
                assert_eq!(self.call(Which::Runtime, "gc_write_barrier", &[Val::I64(owner), Val::I32(slot as i32), Val::I64(value)]), 0);
            }
        }
        assert_eq!(self.call(Which::Compiled, "init", &[Val::I32(0)]), 1, "the stamps match");
    }

    /// Runs the intrinsic `name` on `args`, which it stores at `sp` of the running segment as compiled code does.
    fn intrinsic(&mut self, name: &str, args: &[i64]) -> i64 {
        let number = Intrinsic::find(name).expect("an intrinsic").to_u16();
        self.push(args);
        let result = self.call(Which::Runtime, "gc_intrinsic", &[Val::I32(i32::from(number)), Val::I32(args.len() as i32)]);
        assert_ne!(result, SENTINEL, "{name} failed with status {}", self.status());
        result
    }

    /// Pushes `args` on the running segment, which must have room for them.
    fn push(&mut self, args: &[i64]) {
        let sp_address = self.window + WINDOW_SP as usize;
        let mut word = [0; 4];
        self.memory.read(&self.store, sp_address, &mut word).expect("the window");
        let mut sp = u32::from_le_bytes(word);
        for arg in args {
            self.memory.write(&mut self.store, sp as usize, &arg.to_le_bytes()).expect("the segment");
            sp += 8;
        }
        self.memory.write(&mut self.store, sp_address, &sp.to_le_bytes()).expect("the window");
    }

    /// Returns the address of the word `offset` bytes past the header of `object`.
    fn word_address(&mut self, object: i64, offset: u32) -> usize {
        let base = self.call(Which::Runtime, "gc_heap_base", &[]) as u32 as usize;
        base + ((object as u64 >> INDEX_SHIFT & INDEX_MASK) * 8) as usize + offset as usize
    }

    /// Stores `value` in root slot `index`, as a host does.
    fn set_root(&mut self, index: usize, value: i64) {
        let window = self.call(Which::Runtime, "gc_root_window", &[]) as usize;
        let mut word = [0; 4];
        self.memory.read(&self.store, window + ROOTS_LEN as usize, &mut word).expect("the root window");
        assert!(index < u32::from_le_bytes(word) as usize, "root {index}");
        self.memory.read(&self.store, window + ROOTS_BASE as usize, &mut word).expect("the root window");
        let address = u32::from_le_bytes(word) as usize + index * 8;
        self.memory.write(&mut self.store, address, &value.to_le_bytes()).expect("the root slot");
    }

    fn write_word(&mut self, object: i64, offset: u32, word: u64) {
        let address = self.word_address(object, offset);
        self.memory.write(&mut self.store, address, &word.to_le_bytes()).expect("the object");
    }

    /// Makes the clause table of a `case-lambda`, which only the runtime's own loader makes: a vector of as many items, whose
    /// header and reference get the type of a clause table.
    fn clauses(&mut self, entries: &[(u32, u32)]) -> i64 {
        const _: () = assert!(WASM_CLAUSES.fields == VECTOR.fields);
        self.register_clauses();
        let vector = self.call(Which::Runtime, "gc_make_vector", &[Val::I32(entries.len() as i32), Val::I64(bits(Value::VOID))]);
        self.write_word(vector, 0, u64::from(WASM_CLAUSES.number) | (entries.len() as u64) << LENGTH_SHIFT);
        for (index, &(rel, arity)) in entries.iter().enumerate() {
            self.write_word(vector, WASM_CLAUSES.items_offset() + 8 * index as u32, u64::from(rel) | u64::from(arity) << 32);
        }
        let index = vector as u64 >> INDEX_SHIFT;
        (index << INDEX_SHIFT | WASM_CLAUSES.reference_bits()) as i64
    }

    /// Has the runtime compile a `case-lambda`, which makes a clause table of its own. The collector keeps no object of a type
    /// that the arena has not made yet. The load then fails, since these tests run no code from inside the runtime.
    fn register_clauses(&mut self) {
        let name = self.text("clauses");
        self.set_root(1, name);
        let source = self.text("(define pick (case-lambda ((one) one) ((one two) two)))");
        let none = Val::I64(bits(Value::FALSE));
        let loaded = self.call(Which::Runtime, "gc_load_module", &[Val::I64(name), Val::I64(source), none, none]);
        assert_eq!(loaded, SENTINEL, "the load fails when the host links its form");
    }

    /// Makes a string of `text`.
    fn text(&mut self, text: &str) -> i64 {
        let address = self.call(Which::Runtime, "gc_scratch_reserve", &[Val::I32(text.len() as i32)]) as usize;
        self.memory.write(&mut self.store, address, text.as_bytes()).expect("the scratch buffer");
        self.call(Which::Runtime, "gc_string_from_scratch", &[Val::I32(text.len() as i32)])
    }

    fn part(&mut self, program: i64, part: Part) -> i64 {
        match part {
            Part::Bits(bits) => bits as i64,
            Part::Constant(index) => {
                let at = ragwort_wasm_layout::PROGRAM_CONSTANTS + index;
                self.call(Which::Runtime, "gc_vector_ref", &[Val::I64(program), Val::I32(at as i32)])
            }
        }
    }

    /// Sets the entries of the table or ephemeron table `constant` in `table`, in order, and freezes a frozen one after them.
    fn set_entries(&mut self, program: i64, table: i64, constant: &Constant) {
        let (entries, setter) = match constant {
            Constant::Table { entries, .. } => (entries, "table-set!"),
            Constant::EphemeronTable(entries) => (entries, "ephemeron-table-set!"),
            _ => panic!("not a table"),
        };
        for (key, val) in entries {
            let key = self.part(program, *key);
            let val = self.part(program, *val);
            self.intrinsic(setter, &[table, key, val]);
        }
        if let Constant::Table { frozen: true, .. } = constant {
            self.intrinsic("table-freeze!", &[table]);
        }
    }

    fn make(&mut self, program: i64, constant: &Constant) -> i64 {
        match constant {
            Constant::String(text)
            | Constant::Symbol(text)
            | Constant::UninternedSymbol { name: text, .. }
            | Constant::Keyword(text) => {
                let address = self.call(Which::Runtime, "gc_scratch_reserve", &[Val::I32(text.len() as i32)]) as usize;
                self.memory.write(&mut self.store, address, text.as_bytes()).expect("the scratch buffer");
                let name = match constant {
                    Constant::Symbol(_) => "gc_intern_from_scratch",
                    _ => "gc_string_from_scratch",
                };
                let made = self.call(Which::Runtime, name, &[Val::I32(text.len() as i32)]);
                match constant {
                    Constant::UninternedSymbol { .. } => self.intrinsic("string->uninterned-symbol", &[made]),
                    Constant::Keyword(_) => self.intrinsic("string->keyword", &[made]),
                    _ => made,
                }
            }
            Constant::Bytevector { bytes, immutable } => {
                let address = self.call(Which::Runtime, "gc_scratch_reserve", &[Val::I32(bytes.len() as i32)]) as usize;
                self.memory.write(&mut self.store, address, bytes).expect("the scratch buffer");
                self.call(Which::Runtime, "gc_bytevector_from_scratch", &[Val::I32(bytes.len() as i32), Val::I32(i32::from(*immutable))])
            }
            Constant::BigInt { negative, limbs } => {
                let mut digits = String::new();
                if *negative {
                    digits.push('-');
                }
                for limb in limbs.iter().rev() {
                    digits.push_str(&format!("{limb:016x}"));
                }
                let digits = self.make(program, &Constant::String(digits));
                self.intrinsic("string->number", &[digits, bits(fix(16))])
            }
            Constant::Ratio(num, den) => {
                let num = self.part(program, *num);
                let den = self.part(program, *den);
                self.intrinsic("/", &[num, den])
            }
            Constant::Complex(re, im) => {
                let re = self.part(program, *re);
                let im = self.part(program, *im);
                self.intrinsic("make-rectangular", &[re, im])
            }
            Constant::Shape(keys) => {
                let (mut bytes, mut names) = (Vec::new(), Vec::new());
                for key in keys {
                    let key = self.part(program, *key);
                    let len = self.call(Which::Runtime, "gc_symbol_to_scratch", &[Val::I64(key)]) as usize;
                    let address = self.call(Which::Runtime, "gc_scratch_reserve", &[Val::I32(0)]) as usize;
                    bytes.extend((len as u32).to_le_bytes());
                    names.extend_from_slice(&self.memory.data(&self.store)[address..address + len]);
                }
                bytes.extend(names);
                let address = self.call(Which::Runtime, "gc_scratch_reserve", &[Val::I32(bytes.len() as i32)]) as usize;
                self.memory.write(&mut self.store, address, &bytes).expect("the scratch buffer");
                self.call(Which::Runtime, "gch_shape_from_scratch", &[Val::I32(keys.len() as i32), Val::I32(bytes.len() as i32)])
            }
            Constant::Table { .. } => {
                let table = self.call(Which::Runtime, "gc_make_table", &[]);
                self.set_entries(program, table, constant);
                table
            }
            Constant::StructType { .. } | Constant::EnumBase { .. } | Constant::EnumVariant { .. } | Constant::Struct { .. } => {
                panic!("struct/enum constants are tested in ragwort-wasm-wasmtime")
            }
            Constant::SyntaxScope { .. }
            | Constant::SyntaxSource { .. }
            | Constant::SyntaxContext(_)
            | Constant::SyntaxOrigin { .. }
            | Constant::SyntaxMeta { .. }
            | Constant::Syntax { .. }
            | Constant::ModuleBinding { .. }
            | Constant::SyntaxPattern { .. }
            | Constant::SyntaxTemplate { .. } => panic!("syntax constants are tested in ragwort-wasm-wasmtime"),
            Constant::Clauses(entries) => self.clauses(entries),
            Constant::Flonum(double) => self.call(Which::Runtime, "gc_flonum", &[Val::F64(double.to_bits())]),
            Constant::Pair(head, tail) => {
                let head = self.part(program, *head);
                let tail = self.part(program, *tail);
                self.call(Which::Runtime, "gc_cons", &[Val::I64(head), Val::I64(tail)])
            }
            Constant::Vector(items) => {
                let vector = self.call(Which::Runtime, "gc_make_vector", &[Val::I32(items.len() as i32), Val::I64(bits(Value::VOID))]);
                for (index, item) in (0..).zip(items) {
                    let value = self.part(program, *item);
                    self.vector_set(vector, index, value);
                }
                self.call(Which::Runtime, "gc_vector_freeze", &[Val::I64(vector)])
            }
            Constant::Box(value) => {
                let value = self.part(program, *value);
                self.call(Which::Runtime, "gc_make_box", &[Val::I64(value)])
            }
            Constant::WeakRef(target) => {
                let target = match target {
                    Some(target) => self.part(program, *target),
                    None => bits(Value::NIL),
                };
                self.intrinsic("make-weak", &[target])
            }
            Constant::EphemeronTable(_) => {
                let table = self.intrinsic("make-ephemeron-table", &[]);
                self.set_entries(program, table, constant);
                table
            }
            Constant::StringBuilder(text) | Constant::StringBuffer(text) => {
                let added = self.make(program, &Constant::String(text.clone()));
                // The next call may collect, so a root slot holds the text.
                self.set_root(1, added);
                let room = bits(fix(text.len() as i64));
                if let Constant::StringBuilder(_) = constant {
                    let builder = self.intrinsic("make-string-builder", &[room]);
                    self.intrinsic("string-builder-add!", &[builder, bits(fix(0)), added])
                } else {
                    let buffer = self.intrinsic("make-string-buffer", &[room]);
                    self.intrinsic("string-buffer-add!", &[buffer, added]);
                    buffer
                }
            }
            Constant::Condition { failure, message, irritants, trace } => {
                // The tests quote only error objects that `make-error` makes: no irritants, not raised yet.
                let error = ragwort_common_core::failure::Failure { fault: Fault::Error, operation: None };
                let mut expected = ragwort_common_types::wire::Writer::new();
                ragwort_common_types::Wire::write(&error, &mut expected);
                assert_eq!(failure, &expected.finish());
                assert_eq!((self.part(program, *irritants), self.part(program, *trace)), (bits(Value::NULL), bits(Value::FALSE)));
                let message = self.part(program, *message);
                self.intrinsic("make-error", &[message])
            }
            Constant::Module(name) => panic!("no library {name} in these tests"),
            Constant::Live => panic!("no live constant in these tests"),
        }
    }

    fn vector_set(&mut self, vector: i64, index: u32, value: i64) {
        assert_eq!(self.call(Which::Runtime, "gc_vector_set", &[Val::I64(vector), Val::I32(index as i32), Val::I64(value)]), 0);
    }

    fn instance(&self, which: Which) -> Instance {
        match which {
            Which::Runtime => self.runtime,
            Which::Support => self.support,
            Which::Compiled => self.compiled,
        }
    }

    fn call(&mut self, which: Which, name: &str, params: &[Val]) -> i64 {
        let function = self.instance(which).get_func(&mut self.store, name).unwrap_or_else(|| panic!("export {name}"));
        let mut results = [Val::I64(0)];
        let count = function.ty(&self.store).results().len();
        function.call(&mut self.store, params, &mut results[..count]).unwrap_or_else(|error| panic!("{name}: {error:?}"));
        if count == 0 {
            return 0;
        }
        match results[0] {
            Val::I32(number) => i64::from(number),
            Val::I64(number) => number,
            _ => panic!("{name} returned no number"),
        }
    }

    fn next_slice(&mut self) {
        let left = self.call(Which::Runtime, "gc_work_left", &[]) as u64;
        assert_eq!(self.call(Which::Runtime, "gc_set_pause", &[Val::I64(left.saturating_sub(self.slice) as i64)]), 0);
    }

    fn status(&self) -> i32 {
        let mut word = [0; 4];
        self.memory.read(&self.store, self.error_word, &mut word).expect("the last-error word");
        i32::from_le_bytes(word)
    }

    /// Runs the program's body, through its pauses. Returns the result and the count of pauses.
    fn run_root(&mut self) -> (i64, u32) {
        let index = self.table_base + self.root;
        let this = self.call(Which::Runtime, "gc_make_closure", &[Val::I32(index as i32), Val::I32(0), Val::I32(0)]);
        let result = self.call(Which::Support, &enter_name(0), &[Val::I32(index as i32), Val::I64(this)]);
        self.drive(result)
    }

    /// Runs the closure `procedure` of the compiled module with `args`, through its pauses.
    fn run_closure(&mut self, procedure: i64, args: &[i64]) -> (i64, u32) {
        let address = self.word_address(procedure, WASM_CLOSURE.field_offset(WASM_CLOSURE_FUNC));
        let mut word = [0; 8];
        self.memory.read(&self.store, address, &mut word).expect("the closure");
        let index = u64::from_le_bytes(word);
        let mut params = vec![Val::I32(index as i32), Val::I64(procedure)];
        for arg in args {
            params.push(Val::I64(*arg));
        }
        let result = self.call(Which::Support, &enter_name(args.len()), &params);
        self.drive(result)
    }

    fn drive(&mut self, result: i64) -> (i64, u32) {
        let mut result = result;
        let mut pauses = 0;
        while result == SENTINEL && self.status() == STATUS_PAUSED {
            pauses += 1;
            assert_eq!(self.call(Which::Runtime, "gc_end_step", &[]), 0);
            assert_eq!(self.call(Which::Runtime, "gc_collect_evacuating", &[]), 0);
            assert_eq!(self.call(Which::Runtime, "gc_begin_step", &[]), 0);
            self.next_slice();
            result = self.call(Which::Support, "continue_run", &[]);
        }
        (result, pauses)
    }

    /// Reads the result of a run.
    fn seen(&mut self, result: i64) -> Seen {
        if result == SENTINEL && self.status() == STATUS_RAISED {
            let mut word = [0; 8];
            self.memory.read(&self.store, self.window + WINDOW_VALUE as usize, &mut word).expect("the window");
            let raised = i64::from_le_bytes(word);
            let kind = self.call(Which::Runtime, "gc_error_kind", &[Val::I64(raised)]);
            return Seen::Raised(ragwort_common_core::Fault::KINDS[kind as usize]);
        }
        assert_ne!(result, SENTINEL, "the run failed with status {}", self.status());
        self.read(result)
    }

    fn read(&mut self, value: i64) -> Seen {
        let word = value as u64;
        if word & 1 == 0 {
            return Seen::Fixnum(value >> 1);
        }
        for (constant, seen) in [(Value::TRUE, Seen::Boolean(true)), (Value::FALSE, Seen::Boolean(false)), (Value::NULL, Seen::Null), (Value::VOID, Seen::Void)] {
            if word == constant.to_bits() {
                return seen;
            }
        }
        let kind = Kind::of_in(Value::from_bits(word), &ragwort_wasm_layout::KINDS);
        match kind {
            Kind::Number => {
                let function = self.runtime.get_func(&mut self.store, "gc_as_flonum").expect("gc_as_flonum");
                let mut results = [Val::F64(0)];
                function.call(&mut self.store, &[Val::I64(value)], &mut results).expect("a flonum");
                Seen::Flonum(f64::from_bits(results[0].unwrap_f64().to_bits()))
            }
            Kind::String | Kind::Symbol => {
                let name = if kind == Kind::String {
                    "gc_string_to_scratch"
                } else {
                    "gc_symbol_to_scratch"
                };
                let len = self.call(Which::Runtime, name, &[Val::I64(value)]) as usize;
                let address = self.call(Which::Runtime, "gc_scratch_reserve", &[Val::I32(0)]) as usize;
                let mut bytes = vec![0; len];
                self.memory.read(&self.store, address, &mut bytes).expect("the scratch buffer");
                let text = String::from_utf8(bytes).expect("UTF-8");
                if kind == Kind::String {
                    Seen::String(text)
                } else {
                    Seen::Symbol(text)
                }
            }
            Kind::Pair => {
                let head = self.call(Which::Runtime, "gc_car", &[Val::I64(value)]);
                let tail = self.call(Which::Runtime, "gc_cdr", &[Val::I64(value)]);
                Seen::Pair(Box::new(self.read(head)), Box::new(self.read(tail)))
            }
            Kind::Vector => {
                let len = self.call(Which::Runtime, "gc_vector_len", &[Val::I64(value)]);
                let mut items = Vec::new();
                for index in 0..len {
                    let item = self.call(Which::Runtime, "gc_vector_ref", &[Val::I64(value), Val::I32(index as i32)]);
                    items.push(self.read(item));
                }
                Seen::Vector(items)
            }
            _ => Seen::Other("other"),
        }
    }
}

#[derive(Clone, Copy)]
enum Which {
    Runtime,
    Support,
    Compiled,
}

fn bits(value: Value<'_>) -> i64 {
    value.to_bits() as i64
}

/// Compiles the program from `build` for both back ends.
fn both<'gc>(mc: &Mutation<'gc>, build: &Core<'gc>) -> (Value<'gc>, Result<Compiled, CompileError>) {
    both_with(mc, build, CompilerOptions::DEFAULT)
}

/// Compiles as [`both`] does, with `options` for the wasm back end's shared passes.
fn both_with<'gc>(mc: &Mutation<'gc>, build: &Core<'gc>, options: CompilerOptions) -> (Value<'gc>, Result<Compiled, CompileError>) {
    let trees = ragwort_common_alloc::Arena::new();
    let backend = LiveBackend::new();
    let pipeline = Pipeline { backend: &backend, options };
    let compiled = pipeline.core_to_l5(mc, &trees, build, &mut ir::Origins::default()).and_then(|mut program| {
        pipeline.optimize_l5(mc, &mut program);
        compile(mc, &program)
    });
    (Value::VOID, compiled)
}

/// Runs the program from `build` on both back ends, checks that they agree, and returns the result and the pauses.
/// What a run on both back ends gave.
struct Agreed {
    seen: Seen,
    /// The pauses of the wasm run.
    pauses: u32,
    /// The region heads of the compiled module: each has a resume function in the table, past one entry per function.
    heads: u32,
    /// The calls of `gc_call_target` in the wasm run.
    call_targets: u32,
    /// The calls of `gc_cons` in the wasm run.
    runtime_conses: u32,
}

fn agree(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Agreed {
    agree_in_slices(SLICE, build)
}

/// Runs as [`agree`] does, with `slice` units of work between pauses.
fn agree_in_slices(slice: u64, build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Agreed {
    agree_with(CompilerOptions::DEFAULT, slice, build)
}

/// Runs as [`agree_in_slices`] does, with `options` for the wasm back end's shared passes.
fn agree_with(options: CompilerOptions, slice: u64, build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> Agreed {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let core = build(mc);
        let (_, compiled) = both_with(mc, &core, options);
        let compiled = compiled.expect("the wasm back end compiles it");
        let name = std::thread::current().name().unwrap_or("?").to_string();
        let index = AGREE_INDEX.with(|cell| {
            let index = cell.get();
            cell.set(index + 1);
            index
        });
        let expected = vm_recorded::vm_recorded(&format!("{name}#{index}"));
        let mut loaded = Loaded::new(&compiled, slice);
        CALL_TARGETS.with(|calls| calls.set(0));
        RUNTIME_CONSES.with(|conses| conses.set(0));
        let (result, pauses) = loaded.run_root();
        let call_targets = CALL_TARGETS.with(std::cell::Cell::get);
        let runtime_conses = RUNTIME_CONSES.with(std::cell::Cell::get);
        let seen = loaded.seen(result);
        assert_eq!(format!("{seen:?}"), expected);
        Agreed { seen, pauses, heads: compiled.table_size - (compiled.root + 1), call_targets, runtime_conses }
    })
}

/// Returns why the wasm back end cannot compile the program from `build`.
fn refused(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> CompileError {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let core = build(mc);
        let (_, compiled) = both(mc, &core);
        compiled.expect_err("the wasm back end refuses it")
    })
}

/// `(let loop ((i n) (acc 0)) (if (= i 0) acc (loop (- i 1) (+ acc i))))`.
fn sum_to<'gc>(n: Core<'gc>) -> Core<'gc> {
    sum_to_in(90, n)
}

/// [`sum_to`] with its variables numbered from `first`, so that one program can hold two.
fn sum_to_in<'gc>(first: u32, n: Core<'gc>) -> Core<'gc> {
    let span = SyntaxSpan::default();
    let (label, i, acc) = (first, first + 1, first + 2);
    Core::Loop(
        Var(label),
        vec![(Var(i), n), (Var(acc), q(0))],
        Box::new(when(
            prim(Intrinsic::NumEq, vec![var(i), q(0)]),
            Core::Break(Var(label), Box::new(var(acc)), span),
            Core::Continue(Var(label), vec![prim(Intrinsic::Sub, vec![var(i), q(1)]), prim(Intrinsic::Add, vec![var(acc), var(i)])], span),
        )),
    )
}

#[test]
fn arithmetic_agrees_with_the_vm_and_overflows_to_bignums() {
    agree(|_| prim(Intrinsic::Add, vec![q(40), q(2)]));
    agree(|_| prim(Intrinsic::Sub, vec![q(2), q(40)]));
    agree(|_| prim(Intrinsic::Lt, vec![q(2), q(40)]));
    agree(|_| prim(Intrinsic::Ge, vec![q(2), q(40)]));
    agree(|_| prim(Intrinsic::Mul, vec![q(6), q(7)]));
    // Past the largest fixnum and back.
    let max = Value::MAX_FIXNUM;
    agree(|_| prim(Intrinsic::Sub, vec![prim(Intrinsic::Add, vec![q(max), q(5)]), q(max)]));
    agree(|_| prim(Intrinsic::Add, vec![q(1), Core::Quote(Value::TRUE)]));
}

/// `(begin (set! v0 first) (set! v1 second) body)`: the operands come from module variables, so no pass folds them.
fn with_operands<'gc>(first: Core<'gc>, second: Core<'gc>, body: Core<'gc>) -> Core<'gc> {
    let_(vec![(1, set_slot(0, first)), (2, set_slot(1, second))], body)
}

/// `(* v0 v1)`.
fn product<'gc>() -> Core<'gc> {
    prim(Intrinsic::Mul, vec![slot(0, false), slot(1, false)])
}

/// `(make-vector 3 5)`.
fn new_vector<'gc>() -> Core<'gc> {
    prim(Intrinsic::MakeVector, vec![q(3), q(5)])
}

#[test]
fn inline_multiplication_agrees_with_the_vm_at_its_limits() {
    agree(|_| with_operands(q(6), q(-7), product()));
    agree(|_| with_operands(q(0), q(-7), product()));
    // The largest factors that the inline path takes, and their product.
    let big = i64::from(i32::MAX);
    agree(|_| with_operands(q(big), q(big), product()));
    agree(|_| with_operands(q(-big - 1), q(big), product()));
    // (-2^31)^2 = 2^62 is one past the largest fixnum: the result must be a bignum, so subtracting the largest fixnum
    // gives 1.
    let small = i64::from(i32::MIN);
    let seen = agree(|_| with_operands(q(small), q(small), prim(Intrinsic::Sub, vec![product(), q(Value::MAX_FIXNUM)])));
    assert_eq!(seen.seen, Seen::Fixnum(1));
    // Factors past 32 bits, a flonum, and a non-number take the runtime's path.
    agree(|_| with_operands(q(1 << 40), q(3), prim(Intrinsic::Sub, vec![product(), q(3 << 40)])));
    agree(|mc| with_operands(Core::Quote(Value::flonum(mc, 1.5).expect("a flonum")), q(2), product()));
    agree(|_| with_operands(Core::Quote(Value::TRUE), q(2), product()));
}

#[test]
fn inline_vector_operations_agree_with_the_vm() {
    // Read, write, length, and each refusal.
    agree(|_| with_operands(new_vector(), q(2), prim(Intrinsic::VectorRef, vec![slot(0, false), slot(1, false)])));
    agree(|_| with_operands(new_vector(), q(3), prim(Intrinsic::VectorRef, vec![slot(0, false), slot(1, false)])));
    agree(|_| with_operands(new_vector(), q(-1), prim(Intrinsic::VectorRef, vec![slot(0, false), slot(1, false)])));
    agree(|_| with_operands(new_vector(), Core::Quote(Value::TRUE), prim(Intrinsic::VectorRef, vec![slot(0, false), slot(1, false)])));
    agree(|_| with_operands(q(4), q(0), prim(Intrinsic::VectorRef, vec![slot(0, false), slot(1, false)])));
    agree(|_| {
        with_operands(
            new_vector(),
            q(1),
            let_(
                vec![(3, prim(Intrinsic::VectorSet, vec![slot(0, false), slot(1, false), q(9)]))],
                prim(Intrinsic::Add, vec![prim(Intrinsic::VectorRef, vec![slot(0, false), q(1)]), prim(Intrinsic::VectorLength, vec![slot(0, false)])]),
            ),
        )
    });
    agree(|_| with_operands(new_vector(), q(7), prim(Intrinsic::VectorSet, vec![slot(0, false), slot(1, false), q(9)])));
    agree(|mc| {
        let constant = ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&[fix(1), fix(2)]).expect("a vector").value(mc);
        with_operands(Core::Quote(constant), q(0), prim(Intrinsic::VectorSet, vec![slot(0, false), slot(1, false), q(9)]))
    });
    agree(|mc| {
        let constant = ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&[fix(1), fix(2)]).expect("a vector").value(mc);
        with_operands(Core::Quote(constant), q(0), prim(Intrinsic::VectorLength, vec![slot(0, false)]))
    });
    agree(|_| with_operands(q(4), q(0), prim(Intrinsic::VectorLength, vec![slot(0, false)])));
    // A store of a young object into an old vector after a collection goes through the write barrier.
    agree(|mc| {
        let kept = text(mc, "a string kept by the vector");
        with_operands(
            new_vector(),
            q(0),
            let_(
                vec![(3, sum_to(q(20_000))), (4, prim(Intrinsic::VectorSet, vec![slot(0, false), q(0), prim(Intrinsic::StringAppend, vec![Core::Quote(kept), Core::Quote(kept)])]))],
                let_(vec![(5, sum_to_in(80, q(20_000)))], prim(Intrinsic::VectorRef, vec![slot(0, false), q(0)])),
            ),
        )
    });
}

#[test]
fn type_predicates_agree_with_the_vm() {
    let predicates = [Intrinsic::IsPair, Intrinsic::IsVector, Intrinsic::IsString, Intrinsic::IsSymbol, Intrinsic::IsFixnum, Intrinsic::IsProcedure, Intrinsic::IsTable, Intrinsic::IsBoolean];
    for predicate in predicates {
        agree(|_| with_operands(prim(Intrinsic::MakeVector, vec![q(1), q(0)]), q(0), prim(predicate, vec![slot(0, false)])));
        agree(|mc| with_operands(Core::Quote(text(mc, "text")), q(0), prim(predicate, vec![slot(0, false)])));
        agree(|mc| with_operands(Core::Quote(symbol(mc, "name")), q(0), prim(predicate, vec![slot(0, false)])));
        agree(|_| with_operands(q(5), q(0), prim(predicate, vec![slot(0, false)])));
        agree(|_| with_operands(Core::Quote(Value::TRUE), q(0), prim(predicate, vec![slot(0, false)])));
        agree(|_| with_operands(prim(Intrinsic::MakeTable, vec![]), q(0), prim(predicate, vec![slot(0, false)])));
        agree(|_| with_operands(lambda(&[7], var(7)), q(0), prim(predicate, vec![slot(0, false)])));
    }
}

#[test]
fn strings_symbols_lists_and_vectors_come_through_as_constants() {
    agree(|mc| Core::Quote(text(mc, "hello, wasm")));
    agree(|mc| {
        let first = text(mc, "a longer string than fits inline");
        let second = text(mc, "!");
        prim(Intrinsic::StringAppend, vec![Core::Quote(first), Core::Quote(second)])
    });
    agree(|mc| {
        let symbol = symbol(mc, "a-symbol");
        let text = text(mc, "text in a list");
        let tail = ragwort_common_types::pair::Pairs::new(mc).list(&[symbol, text, fix(3)]).expect("a list");
        Core::Quote(tail)
    });
    agree(|mc| {
        let vector = ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&[fix(1), fix(2), Value::TRUE]).expect("a vector").value(mc);
        prim(Intrinsic::VectorRef, vec![Core::Quote(vector), q(1)])
    });
    agree(|mc| Core::Quote(Value::flonum(mc, 0.1).expect("a flonum")));
    // A part that two items share is one constant.
    agree(|mc| {
        let shared = text(mc, "shared by both items");
        let pair = ragwort_common_types::pair::Pairs::new(mc).list(&[shared, shared]).expect("a list");
        Core::Quote(ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&[pair, shared, pair]).expect("a vector").value(mc))
    });
}

#[test]
fn tables_agree_with_the_vm() {
    agree(|mc| {
        let key = symbol(mc, "key");
        let_(
            vec![(1, prim(Intrinsic::MakeTable, vec![]))],
            let_(
                vec![(2, prim(Intrinsic::TableSet, vec![var(1), Core::Quote(key), q(7)]))],
                prim(Intrinsic::TableRef, vec![var(1), Core::Quote(key), Core::Quote(Value::FALSE)]),
            ),
        )
    });
}

/// `(table-ref v0 key #f)` for each key in turn, summed, with absent keys as 100.
fn read_keys<'gc>(mc: &Mutation<'gc>, keys: &[&str]) -> Core<'gc> {
    let mut sum = q(0);
    for key in keys {
        let read = prim(Intrinsic::TableRef, vec![slot(0, false), Core::Quote(symbol(mc, key)), q(100)]);
        sum = prim(Intrinsic::Add, vec![sum, read]);
    }
    sum
}

#[test]
fn inline_table_reads_agree_with_the_vm_across_table_kinds() {
    // A table that grows key by key, and a frozen one. A literal table's shape is a constant that this round cannot
    // compile.
    agree(|mc| {
        with_operands(
            prim(Intrinsic::MakeTable, vec![]),
            q(0),
            let_(
                vec![
                    (3, prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(symbol(mc, "x")), q(1)])),
                    (4, prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(symbol(mc, "y")), q(2)])),
                ],
                read_keys(mc, &["x", "y", "absent"]),
            ),
        )
    });
    agree(|mc| {
        with_operands(
            prim(Intrinsic::MakeTable, vec![]),
            q(0),
            let_(
                vec![
                    (3, prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(symbol(mc, "a")), q(1)])),
                    (4, prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(symbol(mc, "b")), q(2)])),
                    (5, prim(Intrinsic::TableFreeze, vec![slot(0, false)])),
                ],
                read_keys(mc, &["a", "b", "c"]),
            ),
        )
    });
    // A string key, and a table that is no table.
    agree(|mc| {
        let key = text(mc, "a string key");
        with_operands(
            prim(Intrinsic::MakeTable, vec![]),
            q(0),
            let_(
                vec![(3, prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(key), q(5)]))],
                prim(Intrinsic::TableRef, vec![slot(0, false), Core::Quote(key), q(100)]),
            ),
        )
    });
    agree(|mc| with_operands(q(3), q(0), read_keys(mc, &["a"])));
}

/// A loop of `n` turns over table `v0`: each turn reads key `y` from the same site, then adds key `i`, which changes the
/// table's shape; turn 10 sets `y`. Returns the sum of the reads, absent reads counting 100.
fn reads_while_the_shape_changes<'gc>(mc: &Mutation<'gc>, n: i64) -> Core<'gc> {
    let span = SyntaxSpan::default();
    let y = Core::Quote(symbol(mc, "y"));
    let read = prim(Intrinsic::TableRef, vec![slot(0, false), y.clone(), q(100)]);
    let grow = prim(Intrinsic::TableSet, vec![slot(0, false), var(91), var(91)]);
    let set_y = when(prim(Intrinsic::NumEq, vec![var(91), q(10)]), prim(Intrinsic::TableSet, vec![slot(0, false), y, q(1)]), q(0));
    Core::Loop(
        Var(90),
        vec![(Var(91), q(0)), (Var(92), q(0))],
        Box::new(when(
            prim(Intrinsic::NumEq, vec![var(91), q(n)]),
            Core::Break(Var(90), Box::new(var(92)), span),
            let_(
                vec![(93, read), (94, grow), (95, set_y)],
                Core::Continue(Var(90), vec![prim(Intrinsic::Add, vec![var(91), q(1)]), prim(Intrinsic::Add, vec![var(92), var(93)])], span),
            ),
        )),
    )
}

/// A loop of `n` turns that reads keys `x` and `absent` of table `v0` from the same two sites each turn, summed, with absent
/// reads counting 100.
fn repeated_reads<'gc>(mc: &Mutation<'gc>, n: i64) -> Core<'gc> {
    let span = SyntaxSpan::default();
    let reads = read_keys(mc, &["x", "absent"]);
    Core::Loop(
        Var(90),
        vec![(Var(91), q(0)), (Var(92), q(0))],
        Box::new(when(
            prim(Intrinsic::NumEq, vec![var(91), q(n)]),
            Core::Break(Var(90), Box::new(var(92)), span),
            Core::Continue(Var(90), vec![prim(Intrinsic::Add, vec![var(91), q(1)]), prim(Intrinsic::Add, vec![var(92), reads])], span),
        )),
    )
}

#[test]
fn an_inline_table_read_follows_shape_changes_and_absent_keys() {
    let seen = agree(|mc| with_operands(prim(Intrinsic::MakeTable, vec![]), q(0), reads_while_the_shape_changes(mc, 40)));
    // Turns 0 to 10 read before `y` is set, then 29 turns read 1.
    assert_eq!(seen.seen, Seen::Fixnum(11 * 100 + 29));
    // The same sites read a present and an absent key many times, so their cells are filled and then hit. Each site has
    // its own cell: a shared one would miss at every read.
    HINTED_MISSES.with(|misses| misses.set(0));
    let seen = agree(|mc| {
        with_operands(
            prim(Intrinsic::MakeTable, vec![]),
            q(0),
            let_(vec![(3, prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(symbol(mc, "x")), q(1)]))], repeated_reads(mc, 50)),
        )
    });
    assert_eq!(seen.seen, Seen::Fixnum(50 * 101));
    let misses = HINTED_MISSES.with(std::cell::Cell::get);
    assert!(misses <= 6, "the cells missed {misses} times in 100 reads");
}

/// Sets key `name` of the table in slot 0.
fn set_key<'gc>(mc: &Mutation<'gc>, name: &str, value: Core<'gc>) -> Core<'gc> {
    prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(symbol(mc, name)), value])
}

/// A record and a table past the size of a record take the inline write once the cell of the site is filled.
#[test]
fn an_inline_table_write_calls_the_runtime_only_to_fill_its_cell() {
    for keys in [1, 20] {
        let arena = Arena::new(1 << 26, 0);
        arena.mutate(|mc| {
            let span = SyntaxSpan::default();
            let turns = Core::Loop(
                Var(90),
                vec![(Var(91), q(0))],
                Box::new(when(
                    prim(Intrinsic::NumEq, vec![var(91), q(50)]),
                    Core::Break(Var(90), Box::new(prim(Intrinsic::TableRef, vec![slot(0, false), Core::Quote(symbol(mc, "k0")), q(-1)])), span),
                    let_(vec![(93, set_key(mc, "k0", var(91)))], Core::Continue(Var(90), vec![prim(Intrinsic::Add, vec![var(91), q(1)])], span)),
                )),
            );
            let added = (0..keys).map(|key| (100 + key, set_key(mc, &format!("k{key}"), q(0)))).collect();
            let core = with_operands(prim(Intrinsic::MakeTable, vec![]), q(0), let_(added, turns));
            let (_, compiled) = both(mc, &core);
            let mut loaded = Loaded::new(&compiled.expect("it compiles"), SLICE);
            WRITE_MISSES.with(|misses| misses.set(0));
            let (result, _) = loaded.run_root();
            assert_eq!(loaded.seen(result), Seen::Fixnum(49));
            let misses = WRITE_MISSES.with(std::cell::Cell::get);
            assert!(misses <= keys + 2, "{keys} keys: {misses} calls of the runtime");
        });
    }
}

#[test]
fn loops_pause_and_survive_moving_collections() {
    let summed = agree(|_| sum_to(q(100_000)));
    assert_eq!(summed.seen, Seen::Fixnum(5_000_050_000));
    assert!(summed.pauses > 10, "the loop paused {} times", summed.pauses);
    // A loop that keeps a growing list across pauses, so each boundary moves live objects.
    let consed = agree(|_| {
        let span = SyntaxSpan::default();
        Core::Loop(
            Var(80),
            vec![(Var(81), q(20_000)), (Var(82), Core::Quote(Value::NULL))],
            Box::new(when(
                prim(Intrinsic::NumEq, vec![var(81), q(0)]),
                Core::Break(Var(80), Box::new(prim(Intrinsic::Length, vec![var(82)])), span),
                Core::Continue(Var(80), vec![prim(Intrinsic::Sub, vec![var(81), q(1)]), prim(Intrinsic::Cons, vec![var(81), var(82)])], span),
            )),
        )
    });
    assert_eq!(consed.seen, Seen::Fixnum(20_000));
    assert!(consed.pauses > 0);
}

#[test]
fn allocations_make_compiled_code_pause_for_a_due_collection() {
    // The slice never runs out, so only the runtime's request at a due collection pauses this loop.
    let allocated = agree_in_slices(ALLOWANCE, |_| {
        let span = SyntaxSpan::default();
        Core::Loop(
            Var(70),
            vec![(Var(71), q(3_000)), (Var(72), Core::Quote(Value::NULL))],
            Box::new(when(
                prim(Intrinsic::NumEq, vec![var(71), q(0)]),
                Core::Break(Var(70), Box::new(prim(Intrinsic::Length, vec![var(72)])), span),
                Core::Continue(Var(70), vec![prim(Intrinsic::Sub, vec![var(71), q(1)]), prim(Intrinsic::Cons, vec![prim(Intrinsic::MakeVector, vec![q(64), var(71)]), var(72)])], span),
            )),
        )
    });
    assert_eq!(allocated.seen, Seen::Fixnum(3_000));
    assert!(allocated.pauses > 0, "no collection was due");
}

#[test]
fn switches_of_each_kind_agree_with_the_vm() {
    for index in [-1, 0, 1, 2, 3, 9] {
        agree(|_| Core::Switch(Box::new(q(index)), vec![q(10), q(11), q(12)], Box::new(q(99))));
    }
    agree(|mc| Core::Switch(Box::new(Core::Quote(text(mc, "no"))), vec![q(1)], Box::new(q(2))));
}

#[test]
fn mutually_recursive_loops_compile_as_an_irreducible_join() {
    // even? and odd? called in tail position become one join group of blocks that jump to each other.
    // Module variable 1 holds 1, which the compiler cannot see, so the loop has two entries.
    for (n, first) in [(0, 1), (7, 1), (7, 0), (10_000, 0)] {
        let joined = agree(|_| {
            letrec(
                vec![
                    (10, lambda(&[11], when(prim(Intrinsic::NumEq, vec![var(11), q(0)]), Core::Quote(Value::TRUE), app(var(20), vec![prim(Intrinsic::Sub, vec![var(11), q(1)])])))),
                    (20, lambda(&[21], when(prim(Intrinsic::NumEq, vec![var(21), q(0)]), Core::Quote(Value::FALSE), app(var(10), vec![prim(Intrinsic::Sub, vec![var(21), q(1)])])))),
                ],
                when(prim(Intrinsic::NumEq, vec![slot(1, false), q(first)]), app(var(10), vec![q(n)]), app(var(20), vec![q(n)])),
            )
        });
        assert!(joined.heads >= 3, "the join has {} heads", joined.heads);
    }
}

#[test]
fn closures_capture_values_and_the_host_runs_them() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        // `(let ((k (+ m 40))) (lambda (x) (+ x k)))`, where module variable `m` holds 1, run with 1 on both back ends.
        let core = let_(vec![(1, prim(Intrinsic::Add, vec![slot(1, false), q(40)]))], lambda(&[2], prim(Intrinsic::Add, vec![var(2), var(1)])));
        let (_, compiled) = both(mc, &core);
        let compiled = compiled.expect("it compiles");
        let mut loaded = Loaded::new(&compiled, SLICE);
        let (made, _) = loaded.run_root();
        assert_ne!(made, SENTINEL);
        let (result, _) = loaded.run_closure(made, &[bits(fix(1))]);
        assert_eq!(loaded.seen(result), Seen::Fixnum(42));
    });
}

#[test]
fn upvalues_reach_loops_and_inner_closures() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        // `(let ((k (+ m 40))) (lambda (n) (loop ((i n) (acc 0)) (if (= i 0) (cons acc (lambda () k)) (loop (- i 1) (+ acc k))))))`:
        // the loop reads the upvalue in its own region, and the inner closure captures it there.
        let span = SyntaxSpan::default();
        let body = Core::Loop(
            Var(90),
            vec![(Var(91), var(2)), (Var(92), q(0))],
            Box::new(when(
                prim(Intrinsic::NumEq, vec![var(91), q(0)]),
                Core::Break(Var(90), Box::new(prim(Intrinsic::Cons, vec![var(92), lambda(&[], var(1))])), span),
                Core::Continue(Var(90), vec![prim(Intrinsic::Sub, vec![var(91), q(1)]), prim(Intrinsic::Add, vec![var(92), var(1)])], span),
            )),
        );
        let core = let_(vec![(1, prim(Intrinsic::Add, vec![slot(1, false), q(40)]))], lambda(&[2], body));
        let (_, compiled) = both(mc, &core);
        let compiled = compiled.expect("it compiles");
        let mut loaded = Loaded::new(&compiled, SLICE);
        let (made, _) = loaded.run_root();
        assert_ne!(made, SENTINEL);
        let (result, pauses) = loaded.run_closure(made, &[bits(fix(5_000))]);
        assert!(pauses > 0);
        let pair = loaded.call(Which::Runtime, "gc_car", &[Val::I64(result)]);
        assert_eq!(loaded.read(pair), Seen::Fixnum(205_000));
        let inner = loaded.call(Which::Runtime, "gc_cdr", &[Val::I64(result)]);
        let (captured, _) = loaded.run_closure(inner, &[]);
        assert_eq!(loaded.seen(captured), Seen::Fixnum(41));
    });
}

/// Returns whether `constant`, at `position`, is a table or ephemeron table with a key or value made after it.
fn later_entries(constant: &Constant, position: u32) -> bool {
    let entries = match constant {
        Constant::Table { entries, .. } | Constant::EphemeronTable(entries) => entries,
        _ => return false,
    };
    entries.iter().any(|(key, value)| [key, value].iter().any(|part| matches!(part, Part::Constant(index) if *index >= position)))
}

#[test]
fn module_variables_are_read_written_and_checked() {
    agree(|_| prim(Intrinsic::Add, vec![slot(1, false), slot(2, false)]));
    agree(|_| let_(vec![(1, set_slot(0, q(30)))], prim(Intrinsic::Add, vec![slot(0, true), q(1)])));
    agree(|_| slot(3, true));
}

/// A printer that writes nothing, for a constant that compiled code cannot hold.
static SILENT: ragwort_common_core::printer::PrinterDef = ragwort_common_core::printer::PrinterDef { name: "silent", display: silent };

fn silent<'gc>(_mc: &Mutation<'gc>, _value: Value<'gc>, _depth: usize, _fuel: &mut ragwort_common_core::Fuel, _out: &mut String) -> Result<(), Fault> {
    Ok(())
}

/// Returns a quoted printer object, a constant of the VM that the wasm back end refuses.
fn printer_constant<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
    Core::Quote(ragwort_common_core::printer::Printers(mc).make(&SILENT).expect("a printer"))
}

#[test]
fn a_constant_that_compiled_code_cannot_hold_is_refused() {
    assert_eq!(refused(printer_constant), CompileError::InvalidIrFound("VM control or host object in L5 constant"));
}

/// Returns the locals and the bytes of the largest function in `module`.
fn largest_function(module: &[u8]) -> (u32, u64) {
    let mut largest = (0, 0);
    for payload in wasmparser::Parser::new(0).parse_all(module) {
        let wasmparser::Payload::CodeSectionEntry(body) = payload.expect("a module") else { continue };
        let mut locals = 0;
        for group in body.get_locals_reader().expect("the locals") {
            locals += group.expect("a group of locals").0;
        }
        let range = body.range();
        largest = (locals.max(largest.0), (range.end - range.start).max(largest.1));
    }
    largest
}

/// `(lambda (v1) (let ((v2 (+ v1 1)) (v3 (+ v1 2)) ...) (+ v2 (+ v3 ...))))` with `count` variables that are live together.
fn live_together<'gc>(count: u32) -> Core<'gc> {
    let mut binds = Vec::new();
    let mut sum = q(0);
    for index in 0..count {
        binds.push((index + 2, prim(Intrinsic::Add, vec![var(1), q(i64::from(index) + 1)])));
        sum = prim(Intrinsic::Add, vec![var(count + 1 - index), sum]);
    }
    lambda(&[1], let_(binds, sum))
}

#[test]
fn a_large_function_is_cut_into_small_ones_that_share_locals() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let mut nested = var(1);
        for _ in 0..5000 {
            nested = prim(Intrinsic::Car, vec![nested]);
        }
        let (_, compiled) = both(mc, &lambda(&[1], nested));
        let (locals, bytes) = largest_function(&compiled.expect("it compiles").bytes);
        assert!(locals < 30 && bytes < 64 << 10, "{locals} locals, {bytes} bytes");
    });
}

#[test]
fn a_large_function_that_cannot_be_cut_is_refused() {
    assert_eq!(refused(|_| live_together(1100)), CompileError::TooLarge);
}

#[test]
fn calls_recursion_and_closures_agree_with_the_vm() {
    // Non-tail recursive fib(14) through a closure variable (forces continuation records + pauses + moving GC).
    agree(|_| {
        letrec(
            vec![(
                1,
                lambda(
                    &[2],
                    when(
                        prim(Intrinsic::Lt, vec![var(2), q(2)]),
                        var(2),
                        prim(
                            Intrinsic::Add,
                            vec![
                                app(var(1), vec![prim(Intrinsic::Sub, vec![var(2), q(1)])]),
                                app(var(1), vec![prim(Intrinsic::Sub, vec![var(2), q(2)])]),
                            ],
                        ),
                    ),
                ),
            )],
            app(var(1), vec![q(14)]),
        )
    });

    // Higher-order closure passed through a module slot (unknown callee at call site).
    agree(|_| {
        let_(
            vec![
                (1, set_slot(0, lambda(&[2, 3], prim(Intrinsic::Add, vec![prim(Intrinsic::Mul, vec![var(2), q(10)]), var(3)])))),
                (4, app(slot(0, false), vec![q(3), q(4)])),
            ],
            app(slot(0, false), vec![var(4), q(5)]),
        )
    });

    // Deep tail recursion (must not overflow the Wasm stack; pauses and collects across steps).
    agree(|_| {
        letrec(
            vec![(
                1,
                lambda(
                    &[2, 3],
                    when(
                        prim(Intrinsic::NumEq, vec![var(2), q(0)]),
                        var(3),
                        app(var(1), vec![prim(Intrinsic::Sub, vec![var(2), q(1)]), prim(Intrinsic::Add, vec![var(3), var(2)])]),
                    ),
                ),
            )],
            app(var(1), vec![q(20_000), q(0)]),
        )
    });

    // Wrong arity and non-procedure call faults.
    agree(|_| let_(vec![(1, set_slot(0, lambda(&[2], var(2))))], app(slot(0, false), vec![q(1), q(2)])));
    agree(|_| app(slot(1, false), vec![q(1)]));
}

#[test]
fn rest_args_and_many_parameters_agree_with_the_vm() {
    // Rest argument only: (lambda r r)
    agree(|_| {
        let f = Core::Lambda(Lambda {
            id: lambda_id(),
            params: vec![],
            optional: 0,
            rest: Some(Var(1)),
            body: Box::new(var(1)),
            name: None,
            at: None,
        });
        let_(vec![(2, set_slot(0, f))], app(slot(0, false), vec![q(10), q(20), q(30)]))
    });

    // Fixed + rest: (lambda (a b . r) (cons (+ a b) r))
    agree(|_| {
        let f = Core::Lambda(Lambda {
            id: lambda_id(),
            params: vec![Var(1), Var(2)],
            optional: 0,
            rest: Some(Var(3)),
            body: Box::new(prim(Intrinsic::Cons, vec![prim(Intrinsic::Add, vec![var(1), var(2)]), var(3)])),
            name: None,
            at: None,
        });
        let_(vec![(4, set_slot(0, f))], app(slot(0, false), vec![q(1), q(2), q(3), q(4)]))
    });

    // More than PARAMS_MAX (8 required parameters, no rest).
    agree(|_| {
        let f = lambda(
            &[1, 2, 3, 4, 5, 6, 7, 8],
            prim(
                Intrinsic::Add,
                vec![
                    prim(Intrinsic::Add, vec![prim(Intrinsic::Add, vec![var(1), var(2)]), prim(Intrinsic::Add, vec![var(3), var(4)])]),
                    prim(Intrinsic::Add, vec![prim(Intrinsic::Add, vec![var(5), var(6)]), prim(Intrinsic::Add, vec![var(7), var(8)])]),
                ],
            ),
        );
        let_(vec![(9, set_slot(0, f))], app(slot(0, false), vec![q(1), q(2), q(3), q(4), q(5), q(6), q(7), q(8)]))
    });

    // 7 required parameters + rest list.
    agree(|_| {
        let f = Core::Lambda(Lambda {
            id: lambda_id(),
            params: vec![Var(1), Var(2), Var(3), Var(4), Var(5), Var(6), Var(7)],
            optional: 0,
            rest: Some(Var(8)),
            body: Box::new(prim(Intrinsic::Cons, vec![prim(Intrinsic::Add, vec![var(6), var(7)]), var(8)])),
            name: None,
            at: None,
        });
        let_(
            vec![(9, set_slot(0, f))],
            app(slot(0, false), vec![q(1), q(2), q(3), q(4), q(5), q(6), q(7), q(8), q(9)]),
        )
    });
}

#[test]
fn multi_value_returns_and_take_agree_with_the_vm() {
    use ragwort_common_core::Request;

    // Producer returning 3 values consumed by call-with-values (lowers to Inst::Take).
    agree(|_| {
        let producer = lambda(&[], prim(Intrinsic::Values, vec![q(10), q(20), q(30)]));
        let consumer = lambda(&[1, 2, 3], prim(Intrinsic::Add, vec![var(1), prim(Intrinsic::Mul, vec![var(2), var(3)])]));
        let_(
            vec![(4, set_slot(0, producer))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
        )
    });

    // Producer returning 0 values consumed by 0-arg lambda.
    agree(|_| {
        let producer = lambda(&[], prim(Intrinsic::Values, vec![]));
        let consumer = lambda(&[], q(77));
        let_(
            vec![(1, set_slot(0, producer))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
        )
    });

    // Mismatched value count (2 values into 1-value context and 3-arg consumer) raises value-count.
    agree(|_| {
        let producer = lambda(&[], prim(Intrinsic::Values, vec![q(1), q(2)]));
        let_(vec![(1, set_slot(0, producer))], prim(Intrinsic::Add, vec![app(slot(0, false), vec![]), q(1)]))
    });
    agree(|_| {
        let producer = lambda(&[], prim(Intrinsic::Values, vec![q(1), q(2)]));
        let consumer = lambda(&[1, 2, 3], var(1));
        let_(
            vec![(4, set_slot(0, producer))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
        )
    });

    // Unused multi-value in effect position succeeds.
    agree(|_| let_(vec![(1, prim(Intrinsic::Values, vec![q(1), q(2)]))], q(99)));

    // Reading an upvalue after a non-tail call (ensures `this` stays live across continuation records).
    agree(|_| {
        let helper = lambda(&[1], prim(Intrinsic::Add, vec![var(1), q(1)]));
        let make = lambda(
            &[2],
            lambda(
                &[],
                let_(vec![(3, app(slot(0, false), vec![q(10)]))], prim(Intrinsic::Add, vec![var(3), var(2)])),
            ),
        );
        let_(
            vec![(4, set_slot(0, helper)), (5, set_slot(1, make))],
            app(app(slot(1, false), vec![q(31)]), vec![]),
        )
    });

    // Spread `(apply values ...)` with 1 value, multiple values, and improper list (`improper-list`).
    agree(|_| {
        let single = prim(Intrinsic::Cons, vec![q(42), Core::Quote(Value::NULL)]);
        Core::ApplyIntrinsic(Prim::Intrinsic(Intrinsic::Values), vec![single], None)
    });
    agree(|_| {
        let producer = lambda(
            &[],
            Core::ApplyIntrinsic(
                Prim::Intrinsic(Intrinsic::Values),
                vec![q(5), prim(Intrinsic::Cons, vec![q(6), Core::Quote(Value::NULL)])],
                None,
            ),
        );
        let consumer = lambda(&[1, 2], prim(Intrinsic::Mul, vec![var(1), var(2)]));
        let_(
            vec![(3, set_slot(0, producer))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
        )
    });
    agree(|_| Core::ApplyIntrinsic(Prim::Intrinsic(Intrinsic::Values), vec![q(7)], None));
}

#[test]
fn apply_agrees_with_the_vm() {
    use ragwort_common_core::Request;

    fn apply_call<'gc>(args: Vec<Core<'gc>>) -> Core<'gc> {
        Core::Intrinsic(Prim::Request(Request::Apply), args, None)
    }

    // Tail apply with leading args + list. The leading args are consed inline, as `cons` is: a runtime cons costs as much as
    // the call it feeds.
    let leading = agree(|_| {
        let f = lambda(&[1, 2, 3], prim(Intrinsic::Add, vec![var(1), prim(Intrinsic::Mul, vec![var(2), var(3)])]));
        let tail = prim(Intrinsic::Cons, vec![q(4), prim(Intrinsic::Cons, vec![q(5), Core::Quote(Value::NULL)])]);
        let_(vec![(4, set_slot(0, f))], apply_call(vec![slot(0, false), q(2), tail]))
    });
    assert_eq!(leading.runtime_conses, 0);

    // Non-tail apply (splits block + resumes).
    agree(|_| {
        let f = lambda(&[1, 2], prim(Intrinsic::Add, vec![var(1), var(2)]));
        let list = prim(Intrinsic::Cons, vec![q(10), prim(Intrinsic::Cons, vec![q(20), Core::Quote(Value::NULL)])]);
        let_(
            vec![(3, set_slot(0, f)), (4, apply_call(vec![slot(0, false), list]))],
            prim(Intrinsic::Add, vec![var(4), q(5)]),
        )
    });

    // Improper list raises improper-list.
    agree(|_| {
        let f = lambda(&[1, 2], var(1));
        let_(vec![(3, set_slot(0, f))], apply_call(vec![slot(0, false), q(1), q(2)]))
    });

    // `apply`, `debug-info` and `debug-traceback` have no spread form: the libraries write them as `case-lambda`s of fixed-arity
    // requests, so the code generator refuses a spread one.
    for request in [Request::Apply, Request::DebugInfo, Request::DebugTraceback] {
        for tail in [false, true] {
            let checked = super::check_prim(&Prim::Request(request), true, tail);
            assert_eq!(checked, Err(CompileError::InvalidIrFound("a spread request that cannot be spread")), "{request:?}");
        }
    }
}

/// Options of the shared passes that keep calls of known procedures as calls: no inlining and no contification.
fn calls_kept() -> CompilerOptions {
    use ragwort_common_compiler::{Cp0Passes, Passes};
    CompilerOptions { passes: Passes::all() - Passes::CONTIFY, cp0: Cp0Passes::all() - Cp0Passes::INLINE - Cp0Passes::WRAPPERS, abort_trials: false, own_inline_limit: None }
}

/// `(guard (v (#t handler)) body)`.
fn guarded<'gc>(v: u32, body: Core<'gc>, handler: Core<'gc>) -> Core<'gc> {
    Core::Guard(Box::new(ragwort_common_front::Guard { var: Var(v), body, handler, traced: false }))
}

/// `(raise value)`.
fn raise<'gc>(value: Core<'gc>) -> Core<'gc> {
    Core::Intrinsic(Prim::Request(ragwort_common_core::Request::Raise), vec![value], None)
}

/// `(define (leaf x y) (if (< x y) (* x y) (- x y)))`, then the sum of `(leaf i 50)` and `(leaf 50 i)` for `i` below
/// 200, with `leaf` called as `callee`.
fn leaf_sum<'gc>(callee: impl Fn() -> Core<'gc>) -> Core<'gc> {
    let span = SyntaxSpan::default();
    Core::Loop(
        Var(90),
        vec![(Var(91), q(0)), (Var(92), q(0))],
        Box::new(when(
            prim(Intrinsic::NumEq, vec![var(91), q(200)]),
            Core::Break(Var(90), Box::new(var(92)), span),
            Core::Continue(
                Var(90),
                vec![
                    prim(Intrinsic::Add, vec![var(91), q(1)]),
                    prim(
                        Intrinsic::Add,
                        vec![var(92), prim(Intrinsic::Add, vec![app(callee(), vec![var(91), q(50)]), app(callee(), vec![q(50), var(91)])])],
                    ),
                ],
                span,
            ),
        )),
    )
}

fn leaf<'gc>() -> Core<'gc> {
    lambda(&[21, 22], when(prim(Intrinsic::Lt, vec![var(21), var(22)]), prim(Intrinsic::Mul, vec![var(21), var(22)]), prim(Intrinsic::Sub, vec![var(21), var(22)])))
}

#[test]
fn calls_of_closures_of_exact_arity_skip_the_runtime() {
    // A closure through a module variable is unknown, but its arity word matches, so no call asks `gc_call_target`.
    let exact = agree(|_| let_(vec![(1, set_slot(0, lambda(&[2], prim(Intrinsic::Add, vec![var(2), q(1)]))))], app(slot(0, false), vec![q(41)])));
    assert_eq!(exact.call_targets, 0);
    // A closure with a rest list, or called with the wrong count, still asks.
    let listed = agree(|_| {
        let rest = Core::Lambda(Lambda { id: lambda_id(), params: vec![Var(2)], optional: 0, rest: Some(Var(3)), body: Box::new(var(3)), name: None, at: None });
        let_(vec![(1, set_slot(0, rest))], app(slot(0, false), vec![q(1), q(2)]))
    });
    assert!(listed.call_targets > 0);
    let wrong = agree(|_| let_(vec![(1, set_slot(0, lambda(&[2], var(2))))], app(slot(0, false), vec![q(1), q(2)])));
    assert!(wrong.call_targets > 0);
    // A continuation is no closure.
    agree(|_| {
        let escape = lambda(&[1], prim(Intrinsic::Add, vec![app(var(1), vec![q(5)]), q(100)]));
        Core::Intrinsic(Prim::Request(ragwort_common_core::Request::CallEc), vec![escape], None)
    });
}

#[test]
fn known_callees_are_called_directly() {
    // Non-tail self-recursion: `fib` calls itself through `this`, and the body calls the closure it made.
    let fib = agree_with(calls_kept(), SLICE, |_| {
        let n = || var(11);
        let body = when(
            prim(Intrinsic::Lt, vec![n(), q(2)]),
            n(),
            prim(
                Intrinsic::Add,
                vec![app(var(10), vec![prim(Intrinsic::Sub, vec![n(), q(1)])]), app(var(10), vec![prim(Intrinsic::Sub, vec![n(), q(2)])])],
            ),
        );
        letrec(vec![(10, lambda(&[11], body))], app(var(10), vec![q(15)]))
    });
    assert_eq!(fib.seen, Seen::Fixnum(610));
    assert_eq!(fib.call_targets, 0);
    // A known callee reached through an upvalue: `twice` captures `step` from the closures that the body made.
    let captured = agree_with(calls_kept(), SLICE, |_| {
        let step = lambda(&[31], when(prim(Intrinsic::Lt, vec![var(31), q(0)]), q(0), prim(Intrinsic::Add, vec![app(var(30), vec![prim(Intrinsic::Sub, vec![var(31), q(1)])]), q(2)])));
        let twice = lambda(&[33], prim(Intrinsic::Add, vec![app(var(30), vec![var(33)]), app(var(30), vec![q(3)])]));
        letrec(vec![(30, step), (32, twice)], prim(Intrinsic::Add, vec![app(var(32), vec![q(4)]), app(var(32), vec![q(5)])]))
    });
    assert_eq!(captured.call_targets, 0);
    // Omitted optional parameters are padded, in a direct tail call and a native call.
    agree_with(calls_kept(), SLICE, |_| {
        let optional = Core::Lambda(Lambda {
            id: lambda_id(),
            params: vec![Var(41), Var(42)],
            optional: 1,
            rest: None,
            body: Box::new(var(41)),
            name: None,
            at: None,
        });
        letrec(vec![(40, optional)], let_(vec![(43, prim(Intrinsic::Add, vec![app(var(40), vec![q(1)]), app(var(40), vec![q(2), q(3)])]))], app(var(40), vec![var(43)])))
    });
}

#[test]
fn leaves_run_as_native_calls() {
    // The same loop, with `leaf` known and through a module variable: the native calls need no continuation heads.
    let native = agree_with(calls_kept(), SLICE, |_| letrec(vec![(20, leaf())], leaf_sum(|| var(20))));
    let unknown = agree_with(calls_kept(), SLICE, |_| let_(vec![(20, set_slot(0, leaf()))], leaf_sum(|| slot(0, false))));
    assert_eq!(native.seen, unknown.seen);
    assert!(native.heads < unknown.heads, "{} heads native, {} unknown", native.heads, unknown.heads);
    assert_eq!(native.call_targets, 0);
    // A native callee charges its work without pausing; the caller's loop still pauses.
    assert!(native.pauses > 0);
    // With a slice of one unit of fuel, the native calls take what is left and the loop pauses at every round.
    let tiny = agree_with(calls_kept(), ragwort_common_core::equal::PER_FUEL, |_| letrec(vec![(20, leaf())], leaf_sum(|| var(20))));
    assert!(tiny.pauses >= 200);
}

/// A call of the leaf in variable 20 that makes a string of 2 MB and returns its length.
fn big_string<'gc>() -> Core<'gc> {
    app(var(20), vec![q(2_000_000)])
}

/// `(cons (make-string 1 #\a) tail)`: a pair that no pass folds into a constant, which no collection would free.
fn fresh_pair<'gc>(tail: i64) -> Core<'gc> {
    prim(Intrinsic::Cons, vec![prim(Intrinsic::MakeString, vec![q(1), Core::Quote(Value::char('a'))]), q(tail)])
}

#[test]
fn native_callees_keep_the_caller_s_values_through_collections_inside_the_step() {
    // Eight native calls make 16 MB of strings in an arena of 8 MB, with collections inside steps on, as hosts run
    // compiled code: the callee collects while `keep` is only in the caller's locals. The result is 1 if `keep` lived and
    // the pair that only `g` named was freed, 2 if `keep` was freed, and 3 if nothing collected.
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let leaf = lambda(&[21], prim(Intrinsic::StringLength, vec![prim(Intrinsic::MakeString, vec![var(21), Core::Quote(Value::char('a'))])]));
        let verdict = when(
            prim(Intrinsic::Eq, vec![prim(Intrinsic::WeakUpgrade, vec![var(32)]), var(31)]),
            when(prim(Intrinsic::Eq, vec![prim(Intrinsic::WeakUpgrade, vec![var(30)]), Core::Quote(Value::NIL)]), q(1), q(3)),
            q(2),
        );
        let mut body = when(prim(Intrinsic::NumEq, vec![prim(Intrinsic::Add, vec![var(40), var(47)]), q(4_000_000)]), verdict, q(4));
        for index in (40..48).rev() {
            body = let_(vec![(index, big_string())], body);
        }
        let body = let_(
            vec![(30, prim(Intrinsic::MakeWeak, vec![fresh_pair(4)]))],
            let_(vec![(31, fresh_pair(2))], let_(vec![(32, prim(Intrinsic::MakeWeak, vec![var(31)]))], body)),
        );
        let core = letrec(vec![(20, leaf)], body);
        let (_, compiled) = both_with(mc, &core, calls_kept());
        let compiled = compiled.expect("the wasm back end compiles it");
        let mut loaded = Loaded::with_heap(&compiled, SLICE, 8 << 20);
        let (result, _) = loaded.run_root();
        assert_eq!(loaded.seen(result), Seen::Fixnum(1));
    });
}

#[test]
fn native_raises_land_in_the_callers_guard() {
    // `(define (check x) (if (< x 0) (raise x) (car x)))`: a raise and a fault, each caught, and a fault that escapes.
    fn check<'gc>() -> Core<'gc> {
        lambda(&[51], when(prim(Intrinsic::Lt, vec![var(51), q(0)]), raise(var(51)), prim(Intrinsic::Car, vec![var(51)])))
    }
    agree_with(calls_kept(), SLICE, |_| {
        let raised = guarded(52, prim(Intrinsic::Add, vec![app(var(50), vec![q(-5)]), q(1)]), prim(Intrinsic::Add, vec![var(52), q(100)]));
        let faulted = guarded(53, app(var(50), vec![q(5)]), prim(Intrinsic::ErrorObjectKind, vec![var(53)]));
        letrec(vec![(50, check())], prim(Intrinsic::Cons, vec![raised, faulted]))
    });
    let escaped = agree_with(calls_kept(), SLICE, |_| letrec(vec![(50, check())], prim(Intrinsic::Add, vec![app(var(50), vec![q(7)]), app(var(50), vec![q(8)])])));
    assert_eq!(escaped.seen, Seen::Raised("wrong-type"));
}

#[test]
fn native_values_are_checked_as_a_resume_would() {
    use ragwort_common_core::Request;
    // `(define (pair x) (values x (+ x 1)))`.
    fn pair<'gc>() -> Core<'gc> {
        lambda(&[61], prim(Intrinsic::Values, vec![var(61), prim(Intrinsic::Add, vec![var(61), q(1)])]))
    }
    /// `(call-with-values (lambda () (pair arg)) consumer)`.
    fn receive<'gc>(consumer: Core<'gc>, arg: i64) -> Core<'gc> {
        Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(var(60), vec![q(arg)]))], None)
    }
    // Taken by a consumer of two, and of three, which raises `arity`.
    agree_with(calls_kept(), SLICE, |_| {
        let two = receive(lambda(&[62, 63], prim(Intrinsic::Mul, vec![var(62), var(63)])), 6);
        let three = guarded(64, receive(lambda(&[65, 66, 67], var(65)), 2), prim(Intrinsic::ErrorObjectKind, vec![var(64)]));
        letrec(vec![(60, pair())], prim(Intrinsic::Cons, vec![two, three]))
    });
    // Two values where one is read raise `value-count`, in a guard and out of one.
    agree_with(calls_kept(), SLICE, |_| {
        let caught = guarded(68, prim(Intrinsic::Add, vec![app(var(60), vec![q(1)]), q(1)]), prim(Intrinsic::ErrorObjectKind, vec![var(68)]));
        letrec(vec![(60, pair())], prim(Intrinsic::Cons, vec![caught, prim(Intrinsic::Add, vec![app(var(60), vec![q(2)]), q(1)])]))
    });
    // All the values pass through a call whose values the caller returns.
    agree_with(calls_kept(), SLICE, |_| {
        let both = lambda(&[69], app(var(60), vec![var(69)]));
        letrec(vec![(60, pair()), (70, both)], receive(lambda(&[71, 72], prim(Intrinsic::Sub, vec![var(72), var(71)])), 9))
    });
}

#[test]
fn a_native_call_that_returns_too_many_values_raises() {
    use ragwort_common_core::Request;
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        // `(define (triple x) (values x (+ x 1) 5))`, taken by a consumer of three, then by one of two. A procedure that is called
        // once would be inlined.
        let triple = lambda(&[61], prim(Intrinsic::Values, vec![var(61), prim(Intrinsic::Add, vec![var(61), q(1)]), q(5)]));
        let three = lambda(&[62, 63, 64], prim(Intrinsic::Add, vec![var(62), prim(Intrinsic::Mul, vec![var(63), var(64)])]));
        let two = lambda(&[65, 66], var(65));
        let mut received = Vec::new();
        for consumer in [three, two] {
            let producer = lambda(&[], app(var(60), vec![q(2)]));
            received.push(Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, producer], None));
        }
        let core = letrec(vec![(60, triple)], prim(Intrinsic::Add, received));
        let (_, compiled) = both_with(mc, &core, calls_kept());
        let compiled = compiled.expect("it compiles");
        let mut loaded = Loaded::new(&compiled, SLICE);
        let (result, _) = loaded.run_root();
        assert_eq!(loaded.seen(result), Seen::Raised("arity"));
    });
}

/// A clause of a `case-lambda`.
fn clause<'gc>(params: &[u32], rest: Option<u32>, body: Core<'gc>) -> Lambda<'gc> {
    Lambda { id: lambda_id(), params: params.iter().map(|&v| Var(v)).collect(), optional: 0, rest: rest.map(Var), body: Box::new(body), name: None, at: None }
}

fn case_lambda<'gc>(clauses: Vec<Lambda<'gc>>) -> Core<'gc> {
    Core::CaseLambda(ragwort_common_front::CaseLambda { id: lambda_id(), clauses, name: None, at: None })
}

/// [`calls_kept`] without the `split` pass, which would make each clause of a local `case-lambda` a procedure of its own.
fn clauses_kept() -> CompilerOptions {
    CompilerOptions { passes: calls_kept().passes - ragwort_common_compiler::Passes::SPLIT, ..calls_kept() }
}

#[test]
fn calls_of_known_case_lambdas_pick_their_clause_at_compile_time() {
    // `(define add (case-lambda [(x) (add x 10)] [(x y) (+ x y)]))`: the first clause calls the second through `this`.
    fn add<'gc>() -> Core<'gc> {
        case_lambda(vec![clause(&[81], None, app(var(80), vec![var(81), q(10)])), clause(&[82, 83], None, prim(Intrinsic::Add, vec![var(82), var(83)]))])
    }
    let picked = agree_with(clauses_kept(), SLICE, |_| {
        letrec(vec![(80, add())], prim(Intrinsic::Add, vec![app(var(80), vec![q(5)]), app(var(80), vec![q(2), q(3)])]))
    });
    assert_eq!(picked.seen, Seen::Fixnum(20));
    assert_eq!(picked.call_targets, 0);
    // A clause reached through an upvalue, as a native call in a loop.
    let captured = agree_with(clauses_kept(), SLICE, |_| {
        let user = lambda(&[84], prim(Intrinsic::Add, vec![app(var(80), vec![var(84), q(1)]), app(var(80), vec![q(3), var(84)])]));
        letrec(vec![(80, add()), (85, user)], prim(Intrinsic::Add, vec![app(var(85), vec![q(4)]), app(var(85), vec![q(6)])]))
    });
    assert_eq!(captured.call_targets, 0);
    // A later clause of a `case-lambda` calls `add` through an upvalue of the closure that all its clauses share.
    let shared = agree_with(clauses_kept(), SLICE, |_| {
        let user = case_lambda(vec![clause(&[91], None, var(91)), clause(&[92, 93], None, app(var(80), vec![var(92), var(93)]))]);
        letrec(vec![(80, add()), (90, user)], prim(Intrinsic::Add, vec![app(var(90), vec![q(4), q(5)]), app(var(90), vec![q(6), q(7)])]))
    });
    assert_eq!(shared.seen, Seen::Fixnum(22));
    assert_eq!(shared.call_targets, 0);
    // A count that picks a clause with a rest list goes through the runtime, and so does one that no clause takes.
    agree_with(clauses_kept(), SLICE, |_| {
        let rest = case_lambda(vec![clause(&[86], None, var(86)), clause(&[87], Some(88), var(88))]);
        let none = guarded(89, app(var(80), vec![]), prim(Intrinsic::ErrorObjectKind, vec![var(89)]));
        letrec(vec![(80, rest)], prim(Intrinsic::Cons, vec![app(var(80), vec![q(1)]), prim(Intrinsic::Cons, vec![app(var(80), vec![q(1), q(2), q(3)]), none])]))
    });
    // `(case-lambda)` takes no call.
    agree_with(clauses_kept(), SLICE, |_| letrec(vec![(80, case_lambda(Vec::new()))], guarded(89, app(var(80), vec![q(1)]), prim(Intrinsic::ErrorObjectKind, vec![var(89)]))));
}

#[test]
fn guards_and_pinned_mutations_agree_with_the_vm() {
    use ragwort_common_core::Request;
    use ragwort_common_front::{Guard, Place};

    fn guard<'gc>(v: u32, body: Core<'gc>, handler: Core<'gc>) -> Core<'gc> {
        Core::Guard(Box::new(Guard { var: Var(v), body, handler, traced: false }))
    }

    // Direct raise inside a guard body (no call in body).
    agree(|_| guard(1, Core::Intrinsic(Prim::Request(Request::Raise), vec![q(77)], None), prim(Intrinsic::Add, vec![var(1), q(1)])));

    // Direct fault inside a guard body (car of non-pair), caught and inspected via error-object-kind.
    agree(|_| guard(1, prim(Intrinsic::Car, vec![q(5)]), prim(Intrinsic::ErrorObjectKind, vec![var(1)])));

    // Guard catching a raise from a nested callee across continuation records.
    agree(|_| {
        let boom = lambda(&[1], Core::Intrinsic(Prim::Request(Request::Raise), vec![prim(Intrinsic::Mul, vec![var(1), q(10)])], None));
        let_(
            vec![(2, set_slot(0, boom))],
            guard(3, prim(Intrinsic::Add, vec![app(slot(0, false), vec![q(4)]), q(1)]), prim(Intrinsic::Add, vec![var(3), q(2)])),
        )
    });

    // Guard catching value-count mismatch on a call returning 2 values into a single-value context.
    agree(|_| {
        let two = lambda(&[], prim(Intrinsic::Values, vec![q(1), q(2)]));
        let_(
            vec![(1, set_slot(0, two))],
            guard(2, prim(Intrinsic::Add, vec![app(slot(0, false), vec![]), q(1)]), prim(Intrinsic::ErrorObjectKind, vec![var(2)])),
        )
    });

    // Guard catching arity mismatch on `Inst::Take` (2 values into 3-arg consumer).
    agree(|_| {
        let two = lambda(&[], prim(Intrinsic::Values, vec![q(1), q(2)]));
        let consumer = lambda(&[1, 2, 3], var(1));
        let_(
            vec![(4, set_slot(0, two))],
            guard(
                5,
                Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
                prim(Intrinsic::ErrorObjectKind, vec![var(5)]),
            ),
        )
    });

    // Outer local mutated inside a guard body (`Inst::Pin` / `Inst::Store`), visible in the handler after a direct fault and after a call.
    agree(|_| {
        let_(
            vec![(1, q(10))],
            guard(2, let_(vec![(3, Core::Set(Place::Local(Var(1)), Box::new(q(25))))], prim(Intrinsic::Car, vec![q(0)])), var(1)),
        )
    });
    agree(|_| {
        let step = lambda(&[10], prim(Intrinsic::Add, vec![var(10), q(5)]));
        let boom = lambda(&[], Core::Intrinsic(Prim::Request(Request::Raise), vec![q(9)], None));
        let_(
            vec![(1, set_slot(0, step)), (2, set_slot(1, boom)), (3, q(1))],
            guard(
                4,
                let_(
                    vec![
                        (5, Core::Set(Place::Local(Var(3)), Box::new(app(slot(0, false), vec![var(3)])))),
                        (6, Core::Set(Place::Local(Var(3)), Box::new(app(slot(0, false), vec![var(3)])))),
                    ],
                    app(slot(1, false), vec![]),
                ),
                prim(Intrinsic::Add, vec![var(3), var(4)]),
            ),
        )
    });
}

#[test]
fn marks_continuations_and_coroutines_agree_with_the_vm() {
    use ragwort_common_core::{MachineOp, Request};

    // Non-tail `with-mark` restores outer mark on return; tail `with-mark` replaces mark in place.
    agree(|_| {
        let read_k = lambda(
            &[],
            Core::Intrinsic(Prim::Machine(MachineOp::MarkValue), vec![q(1), q(0)], None),
        );
        let tail_replace = lambda(
            &[],
            Core::Intrinsic(Prim::Request(Request::WithMark), vec![q(1), q(99), slot(0, false)], None),
        );
        let_(
            vec![(1, set_slot(0, read_k)), (2, set_slot(1, tail_replace))],
            Core::Intrinsic(
                Prim::Request(Request::WithMark),
                vec![
                    q(1),
                    q(10),
                    lambda(
                        &[],
                        let_(
                            vec![(3, Core::Intrinsic(Prim::Request(Request::WithMark), vec![q(1), q(20), slot(1, false)], None))],
                            prim(Intrinsic::Add, vec![var(3), app(slot(0, false), vec![])]),
                        ),
                    ),
                ],
                None,
            ),
        )
    });

    // `call/cc`, `call/ec` (both non-tail and tail at the base of the stack) plus `continuation?`.
    agree(|_| {
        Core::Intrinsic(
            Prim::Request(Request::CallCc),
            vec![lambda(
                &[1],
                let_(
                    vec![(2, prim(Intrinsic::IsContinuation, vec![var(1)]))],
                    when(var(2), app(var(1), vec![q(42)]), q(0)),
                ),
            )],
            None,
        )
    });
    agree(|_| {
        prim(
            Intrinsic::Add,
            vec![
                q(10),
                Core::Intrinsic(Prim::Request(Request::CallEc), vec![lambda(&[1], app(var(1), vec![q(32)]))], None),
            ],
        )
    });
    agree(|_| {
        Core::Intrinsic(Prim::Request(Request::CallEc), vec![lambda(&[1], app(var(1), vec![q(55)]))], None)
    });

    // `collect` in non-tail and tail position, and `receive` with a non-lambda consumer.
    agree(|_| {
        let prod = lambda(&[], prim(Intrinsic::Values, vec![q(3), q(4), q(5)]));
        let_(
            vec![(1, set_slot(0, prod))],
            Core::Intrinsic(Prim::Request(Request::Collect), vec![slot(0, false)], None),
        )
    });
    agree(|_| {
        let prod = lambda(&[], prim(Intrinsic::Values, vec![q(3), q(4), q(5)]));
        let add3 = lambda(&[1, 2, 3], prim(Intrinsic::Add, vec![var(1), prim(Intrinsic::Add, vec![var(2), var(3)])]));
        let_(
            vec![(4, set_slot(0, prod)), (5, set_slot(1, add3))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![slot(1, false), slot(0, false)], None),
        )
    });

    // Coroutine with 0-arg resume, multi-value yield, multi-arg resume, and coroutine-state transitions.
    agree(|_| {
        let body = lambda(
            &[],
            let_(
                vec![(
                    1,
                    Core::Intrinsic(Prim::Request(Request::Yield), vec![q(10)], None),
                )],
                prim(Intrinsic::Add, vec![var(1), q(5)]),
            ),
        );
        let_(
            vec![(2, Core::Intrinsic(Prim::Machine(MachineOp::MakeCoroutine), vec![body], None))],
            let_(
                vec![(3, Core::Intrinsic(Prim::Machine(MachineOp::CoroutineState), vec![var(2)], None))],
                let_(
                    vec![(4, Core::Intrinsic(Prim::Request(Request::Resume), vec![var(2)], None))],
                    let_(
                        vec![(5, Core::Intrinsic(Prim::Machine(MachineOp::CoroutineState), vec![var(2)], None))],
                        let_(
                            vec![(6, Core::Intrinsic(Prim::Request(Request::Resume), vec![var(2), q(27)], None))],
                            let_(
                                vec![(7, Core::Intrinsic(Prim::Machine(MachineOp::CoroutineState), vec![var(2)], None))],
                                prim(
                                    Intrinsic::Add,
                                    vec![
                                        prim(Intrinsic::Mul, vec![var(3), q(1000)]),
                                        prim(
                                            Intrinsic::Add,
                                            vec![
                                                prim(Intrinsic::Mul, vec![var(5), q(100)]),
                                                prim(
                                                    Intrinsic::Add,
                                                    vec![prim(Intrinsic::Mul, vec![var(7), q(10)]), prim(Intrinsic::Add, vec![var(4), var(6)])],
                                                ),
                                            ],
                                        ),
                                    ],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
    });

    // Spread intrinsic `(rg/intr/apply + 1 '(2 3 4))`.
    agree(|_| {
        let list = prim(
            Intrinsic::Cons,
            vec![q(2), prim(Intrinsic::Cons, vec![q(3), prim(Intrinsic::Cons, vec![q(4), Core::Quote(Value::NULL)])])],
        );
        Core::ApplyIntrinsic(Prim::Intrinsic(Intrinsic::Add), vec![q(1), list], None)
    });
}

/// Lowers `build` to L5 with no allowance, then runs the code generator alone, under an allowance of `allowance` units of
/// work if there is one. Returns its result and the work it spent.
fn codegen_under<'gc>(mc: &Mutation<'gc>, build: &Core<'gc>, allowance: Option<u64>) -> (Result<Compiled, CompileError>, u64) {
    let trees = ragwort_common_alloc::Arena::new();
    let backend = LiveBackend::new();
    let pipeline = Pipeline { backend: &backend, options: CompilerOptions::DEFAULT };
    let mut program = pipeline.core_to_l5(mc, &trees, build, &mut ir::Origins::default()).expect("the shared passes lower it");
    pipeline.optimize_l5(mc, &mut program);
    let outer = mc.begin_work(allowance.unwrap_or(u64::MAX));
    let compiled = compile(mc, &program);
    let spent = mc.end_work(outer);
    (compiled, spent)
}

/// A vector constant of `len` fixnums.
fn long_vector<'gc>(mc: &Mutation<'gc>, len: usize) -> Value<'gc> {
    let mut items = Vec::with_capacity(len);
    for index in 0..len {
        items.push(fix(index as i64));
    }
    ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&items).expect("a vector").value(mc)
}

/// `(if (= x 0) 0 (if (= x 1) 1 ...))` over module variable 0, `depth` deep: one block or more for each test.
fn branches<'gc>(depth: i64) -> Core<'gc> {
    let mut built = q(-1);
    for index in (0..depth).rev() {
        built = when(prim(Intrinsic::NumEq, vec![slot(0, false), q(index)]), q(index), built);
    }
    built
}

#[test]
fn the_code_generator_charges_compile_work_and_stops_at_the_allowance() {
    let arena = Arena::new(1 << 27, 0);
    arena.mutate(|mc| {
        // A small program spends little, so the allowances that hosts give are far from its cost.
        let (small, spent) = codegen_under(mc, &sum_to(q(10)), None);
        small.expect("a small program compiles");
        assert!(spent > 0 && spent < 200_000, "a small program spent {spent} units");
        let (within, _) = codegen_under(mc, &sum_to(q(10)), Some(10_000_000 * ragwort_common_core::equal::PER_FUEL));
        within.expect("a small program compiles within a host's allowance");

        // A long constant costs work for each item.
        let vector = long_vector(mc, 100_000);
        let (unbounded, spent) = codegen_under(mc, &Core::Quote(vector), None);
        unbounded.expect("a long constant compiles without an allowance");
        assert!(spent > 1_000_000, "the constant's items were charged: {spent} units");
        let (bounded, _) = codegen_under(mc, &Core::Quote(vector), Some(1_000_000));
        assert_eq!(bounded, Err(CompileError::OutOfFuel));

        // So does a large function: each pass over its blocks, and each byte that the emitter writes.
        let (unbounded, spent) = codegen_under(mc, &branches(3_000), None);
        unbounded.expect("a large function compiles without an allowance");
        assert!(spent > 1_000_000, "the passes were charged: {spent} units");
        let (bounded, _) = codegen_under(mc, &branches(3_000), Some(500_000));
        assert_eq!(bounded, Err(CompileError::OutOfFuel));
    });
}

#[test]
fn a_program_value_keeps_the_compiled_module() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let shared = text(mc, "shared by both items");
        let pair = ragwort_common_types::pair::Pairs::new(mc).list(&[shared, symbol(mc, "s"), fix(3)]).expect("a list");
        let vector = ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&[pair, shared]).expect("a vector").value(mc);
        let build = prim(Intrinsic::VectorRef, vec![Core::Quote(vector), slot(1, false)]);
        let trees = ragwort_common_alloc::Arena::new();
        let backend = LiveBackend::new();
        let pipeline = Pipeline { backend: &backend, options: CompilerOptions::DEFAULT };
        let mut program = pipeline.core_to_l5(mc, &trees, &build, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(mc, &mut program);
        let (compiled, values) = compile_with_values(mc, &program, &ir::Origins::default(), &[], false).expect("it compiles");
        let value = compiled.to_value(mc, &values).expect("a program value");
        assert_eq!(Compiled::from_value(mc, value), Ok(Some(compiled)));
        assert_eq!(Compiled::from_value(mc, vector), Ok(None), "another vector is no program value");
        assert_eq!(Compiled::from_value(mc, fix(1)), Ok(None));
    });
}

#[test]
fn a_builder_writes_each_form_with_its_own_items() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let key = symbol(mc, "k");
        let builds = [
            sum_to(q(10)),
            let_(vec![(1, lambda(&[7], prim(Intrinsic::Add, vec![var(7), q(1)])))], prim(Intrinsic::IsProcedure, vec![var(1)])),
            with_operands(prim(Intrinsic::MakeTable, vec![]), q(0), prim(Intrinsic::TableRef, vec![slot(0, false), Core::Quote(key), q(3)])),
            Core::Quote(text(mc, "a string constant")),
        ];
        let mut builder = Builder::new();
        let mut forms = Vec::new();
        for (index, build) in builds.iter().enumerate() {
            let alone = both(mc, build).1.expect("the form compiles");
            let trees = ragwort_common_alloc::Arena::new();
            let backend = LiveBackend::new();
            let pipeline = Pipeline { backend: &backend, options: CompilerOptions::DEFAULT };
            let mut program = pipeline.core_to_l5(mc, &trees, build, &mut ir::Origins::default()).expect("L5");
            pipeline.optimize_l5(mc, &mut program);
            let (form, _values) = builder.add(mc, &program, &format!("init{index}")).expect("the form compiles");
            forms.push((alone, form));
        }
        let linked = builder.finish();
        validate_baseline(&linked.bytes);
        let mut table = 0;
        for (index, (alone, form)) in forms.iter().enumerate() {
            assert_eq!(form.root, table + alone.root, "form {index}");
            assert_eq!(form.init, format!("init{index}"));
            assert_eq!(form.constants, alone.constants);
            assert_eq!(form.table_size, alone.table_size);
            assert_eq!((form.slots, form.cells), (alone.slots, alone.cells));
            assert_eq!(&linked.forms[index], form);
            table += alone.table_size;
        }
        assert_eq!(linked.table_size, table);
        assert!(linked.bytes.len() < forms.iter().map(|(alone, _form)| alone.bytes.len()).sum::<usize>(), "the imports are written once");

        // A form that fails to compile leaves the builder as it was.
        let mut builder = Builder::new();
        let trees = ragwort_common_alloc::Arena::new();
        let backend = LiveBackend::new();
        let pipeline = Pipeline { backend: &backend, options: CompilerOptions::DEFAULT };
        let mut program = pipeline.core_to_l5(mc, &trees, &builds[0], &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(mc, &mut program);
        builder.add(mc, &program, "init").expect("the form compiles");
        let mut failing = Builder::new();
        failing.add(mc, &program, "init").expect("the form compiles");
        let refused = printer_constant(mc);
        let mut program = pipeline.core_to_l5(mc, &trees, &refused, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(mc, &mut program);
        assert_eq!(failing.add(mc, &program, "init1").err(), Some(CompileError::InvalidIrFound("VM control or host object in L5 constant")));
        assert_eq!(failing.len(), 1);
        assert_eq!(failing.finish(), builder.finish(), "the failed form left nothing behind");
    });
}

/// Returns the number of functions that the module `bytes` defines.
fn functions_of(bytes: &[u8]) -> u32 {
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::FunctionSection(functions) = payload.expect("a valid module") {
            return functions.count();
        }
    }
    0
}

#[test]
fn the_forms_of_a_module_share_their_slow_paths() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let trees = ragwort_common_alloc::Arena::new();
        let backend = LiveBackend::new();
        let pipeline = Pipeline { backend: &backend, options: CompilerOptions::DEFAULT };
        let added = prim(Intrinsic::Add, vec![slot(0, false), slot(1, false)]);
        let mut program = pipeline.core_to_l5(mc, &trees, &added, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(mc, &mut program);

        let mut one = Builder::new();
        one.add(mc, &program, "init0").expect("the form compiles");
        let one = one.finish();
        let mut two = Builder::new();
        two.add(mc, &program, "init0").expect("the form compiles");
        two.add(mc, &program, "init1").expect("the form compiles");
        let two = two.finish();
        validate_baseline(&one.bytes);
        validate_baseline(&two.bytes);
        // The second form needs no raise helper, no setup function, no shared call, no flonum helper and no pause helper of its own.
        assert_eq!(functions_of(&two.bytes), 2 * functions_of(&one.bytes) - 5);

        // A first form that fails leaves no helper behind for the next one to call.
        let refused = prim(Intrinsic::Add, vec![prim(Intrinsic::Add, vec![slot(0, false), slot(1, false)]), printer_constant(mc)]);
        let mut refused = pipeline.core_to_l5(mc, &trees, &refused, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(mc, &mut refused);
        let mut failing = Builder::new();
        assert!(failing.add(mc, &refused, "init0").is_err());
        failing.add(mc, &program, "init0").expect("the form compiles");
        assert_eq!(failing.finish(), one);
    });
}

/// Charges nothing, for building constants in tests.
struct Free;

impl ragwort_common_core::builder::Meter for Free {
    fn spend_work(&mut self, _: &Mutation<'_>, _: u64) -> Result<(), ragwort_common_core::Fault> {
        Ok(())
    }
}

#[test]
fn every_kind_of_constant_agrees_with_the_vm() {
    use ragwort_common_core::builder::Builders;
    use ragwort_common_core::failure::Failure;
    use ragwort_common_core::objects::{Box as Boxed, Condition, EphemeronTable, HELD, WeakRef};
    use ragwort_common_types::gc::table::{Ephemerons, Table as GcTable};

    let boxed = agree(|mc| prim(Intrinsic::Unbox, vec![Core::Quote(Value::object(mc, Boxed::new(mc, fix(7)).expect("a box")))]));
    assert_eq!(boxed.seen, Seen::Fixnum(7));
    let weak = agree(|mc| {
        let target = text(mc, "held");
        let weak = WeakRef::new(mc, (Some(target), HELD), Value::FALSE).expect("a weak reference");
        prim(Intrinsic::WeakUpgrade, vec![Core::Quote(Value::object(mc, weak))])
    });
    // `weak/upgrade` gives a value of its own kind; `agree` checks that both back ends give the same one.
    assert_eq!(weak.seen, Seen::Other("other"));
    let ephemerons = agree(|mc| {
        let key = text(mc, "key");
        let table = GcTable::<Ephemerons>::new_eq(mc).expect("a table");
        table.insert_eq(mc, key, fix(5)).expect("room");
        let made = EphemeronTable::new(mc, Some(table.head())).expect("an ephemeron table");
        prim(Intrinsic::EphemeronTableRef, vec![Core::Quote(Value::object(mc, made)), Core::Quote(key), q(0)])
    });
    assert_eq!(ephemerons.seen, Seen::Fixnum(5));
    let builder = agree(|mc| {
        let builders = Builders(mc);
        let made = builders.make_builder(8).expect("a builder");
        let made = builders.add(made, 0, text(mc, "built"), &mut Free).expect("room").unwrap_or(made);
        prim(Intrinsic::StringBuilderToString, vec![Core::Quote(Value::object(mc, made)), q(5)])
    });
    assert_eq!(builder.seen, Seen::String("built".to_string()));
    let buffer = agree(|mc| {
        let builders = Builders(mc);
        let made = builders.make_buffer(8).expect("a buffer");
        builders.buffer_add(made, text(mc, "buffered"), &mut Free).expect("room");
        prim(Intrinsic::StringBufferToString, vec![Core::Quote(Value::object(mc, made))])
    });
    assert_eq!(buffer.seen, Seen::String("buffered".to_string()));
    let condition = agree(|mc| {
        let failure = mc.frozen(Failure { fault: ragwort_common_core::Fault::Error, operation: None }).expect("room");
        let made = Condition::new(mc, failure, text(mc, "boom"), Value::NULL, Value::FALSE).expect("an error object");
        prim(Intrinsic::ErrorObjectMessage, vec![Core::Quote(Value::object(mc, made))])
    });
    assert_eq!(condition.seen, Seen::String("boom".to_string()));
}

#[test]
fn cyclic_constants_are_made_then_filled() {
    use ragwort_common_core::objects::Box as Boxed;
    use ragwort_common_types::vector::Vectors;

    // A vector that holds itself, and a box that holds a vector that holds the box.
    let vector = agree(|mc| {
        let made = Vectors::new(mc).make(2, Value::FALSE).expect("a vector");
        made.items(mc).set(mc, 1, made.value(mc));
        let quoted = Core::Quote(made.value(mc));
        prim(Intrinsic::Eq, vec![prim(Intrinsic::VectorRef, vec![quoted.clone(), q(1)]), quoted])
    });
    assert_eq!(vector.seen, Seen::Boolean(true));
    let boxed = agree(|mc| {
        let inner = Vectors::new(mc).make(1, Value::FALSE).expect("a vector");
        let made = Boxed::new(mc, inner.value(mc)).expect("a box");
        inner.items(mc).set(mc, 0, Value::object(mc, made));
        let quoted = Core::Quote(Value::object(mc, made));
        prim(Intrinsic::Eq, vec![prim(Intrinsic::VectorRef, vec![prim(Intrinsic::Unbox, vec![quoted.clone()]), q(0)]), quoted])
    });
    assert_eq!(boxed.seen, Seen::Boolean(true));
}

#[test]
fn cycles_through_tables_are_made_then_filled() {
    use ragwort_common_core::objects::EphemeronTable;
    use ragwort_common_types::gc::table::{Ephemerons, Table as GcTable};
    use ragwort_common_types::table::Tables;
    use ragwort_common_types::vector::Vectors;

    // A table that holds itself, mutable and frozen.
    for frozen in [false, true] {
        let table = agree(|mc| {
            let made = Tables::new(mc).make().expect("a table");
            made.set(mc, symbol(mc, "self"), made.value(mc)).expect("room");
            if frozen {
                made.freeze(mc).expect("room");
            }
            let quoted = Core::Quote(made.value(mc));
            prim(Intrinsic::Eq, vec![prim(Intrinsic::TableRef, vec![quoted.clone(), Core::Quote(symbol(mc, "self")), q(0)]), quoted])
        });
        assert_eq!(table.seen, Seen::Boolean(true), "frozen {frozen}");
    }
    // A frozen table that stays frozen after its entries are filled.
    let refused = agree(|mc| {
        let made = Tables::new(mc).make().expect("a table");
        made.set(mc, symbol(mc, "self"), made.value(mc)).expect("room");
        made.freeze(mc).expect("room");
        prim(Intrinsic::TableSet, vec![Core::Quote(made.value(mc)), Core::Quote(symbol(mc, "x")), q(1)])
    });
    assert_eq!(refused.seen, Seen::Raised("immutable"));
    // A table that holds a vector that holds the table, read from both ends, and a key that is the table itself.
    for from_vector in [false, true] {
        let mutual = agree(|mc| {
            let made = Tables::new(mc).make().expect("a table");
            let vector = Vectors::new(mc).make(1, Value::FALSE).expect("a vector");
            vector.items(mc).set(mc, 0, made.value(mc));
            made.set(mc, symbol(mc, "v"), vector.value(mc)).expect("room");
            made.set(mc, made.value(mc), fix(9)).expect("room");
            let table = Core::Quote(made.value(mc));
            if from_vector {
                let quoted = Core::Quote(vector.value(mc));
                let back = prim(Intrinsic::VectorRef, vec![quoted, q(0)]);
                prim(Intrinsic::TableRef, vec![back, table, q(0)])
            } else {
                let through = prim(Intrinsic::TableRef, vec![table.clone(), Core::Quote(symbol(mc, "v")), q(0)]);
                prim(Intrinsic::Eq, vec![prim(Intrinsic::VectorRef, vec![through, q(0)]), table])
            }
        });
        let wanted = if from_vector { Seen::Fixnum(9) } else { Seen::Boolean(true) };
        assert_eq!(mutual.seen, wanted, "from the vector {from_vector}");
    }
    // An ephemeron table whose value is itself.
    let ephemerons = agree(|mc| {
        let key = text(mc, "key");
        let table = GcTable::<Ephemerons>::new_eq(mc).expect("a table");
        let made = EphemeronTable::new(mc, Some(table.head())).expect("an ephemeron table");
        table.insert_eq(mc, key, Value::object(mc, made)).expect("room");
        let quoted = Core::Quote(Value::object(mc, made));
        prim(Intrinsic::Eq, vec![prim(Intrinsic::EphemeronTableRef, vec![quoted.clone(), Core::Quote(key), q(0)]), quoted])
    });
    assert_eq!(ephemerons.seen, Seen::Boolean(true));
}
