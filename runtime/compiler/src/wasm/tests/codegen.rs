//! The code generator against the bytecode VM: each program's result must agree with the VM's, recorded in [`vm_recorded`] before the VM
//! was deleted. The wasm side
//! loads the compiled module as a host does (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18), and drives it through its pauses with a moving
//! collection at each boundary.

use std::sync::atomic::{AtomicU32, Ordering};

use super::*;
use crate::wasm::{Entered, RUNTIME_MODULE, RUNTIME_TABLE, TABLE_MODULE};
use crate::passes::CompilerOptions;
use crate::compiler::NoRuntime;
use crate::passes::{Pipeline, Var, ir};
use ragwort_common_core::kind::Kind;
use crate::front::{Core, Lambda, Place};
use ragwort_common_types::gc::Arena;
use ragwort_common_types::pair::Pair;
use ragwort_common_types::string::{Strings, from_str};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::table::{Shape, Tables};
use ragwort_wasm_layout::{
    FLONUM_MASK, INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, MODULE, ROOTS_BASE, ROOTS_LEN, STATUS_PAUSED, STATUS_RAISED, Support, VECTOR, WASM_CLAUSES,
    WINDOW_BASE, WINDOW_COUNT, WINDOW_DELIMITER, WINDOW_FRAME, WINDOW_MARKS, WINDOW_PAUSE_AT, WINDOW_SP, WINDOW_VALUE, WINDOW_WINDERS,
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

fn values<'gc>(args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(Prim::Values, args, None)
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

/// The wasm side: the runtime and one compiled module, linked in one store.
struct Loaded {
    store: Store<()>,
    runtime: Instance,
    compiled: Instance,
    table: Table,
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
    /// The calls of `gcc_call_target` from compiled code on this thread: the calls that took no inline or direct path.
    static CALL_TARGETS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// The calls of `gc_cons` from compiled code on this thread: the conses that took no inline path.
    static RUNTIME_CONSES: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// The engine and the runtime, compiled once for all the tests.
struct Shared {
    engine: Engine,
    runtime: wasmtime::Module,
}

fn shared() -> &'static Shared {
    static SHARED: std::sync::OnceLock<Shared> = std::sync::OnceLock::new();
    SHARED.get_or_init(|| {
        let mut config = Config::new();
        config.wasm_tail_call(true);
        config.consume_fuel(true);
        let engine = Engine::new(&config).expect("an engine");
        let runtime = wasmtime::Module::new(&engine, crate::wasm::runtime_asset()).expect("the runtime");
        Shared { engine, runtime }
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
        | WasmFeatures::REFERENCE_TYPES
        | WasmFeatures::SIGN_EXTENSION
        | WasmFeatures::SATURATING_FLOAT_TO_INT;
    wasmparser::Validator::new_with_features(features).validate_all(bytes).expect("the module validates with the baseline features");
}

/// The objects that a program's constants are made of, for a copy of them in the runtime of a test: the constants in order,
/// then their parts, each once.
struct Copied<'gc> {
    values: Vec<Value<'gc>>,
    position_of: HashMap<u64, usize>,
}

impl<'gc> Copied<'gc> {
    fn of(mc: &Mutation<'gc>, constants: &[Value<'gc>]) -> Copied<'gc> {
        let mut copied = Copied { values: Vec::new(), position_of: HashMap::new() };
        for constant in constants {
            copied.add(*constant);
        }
        let mut next = 0;
        while next < copied.values.len() {
            for part in Copied::parts(mc, copied.values[next]) {
                copied.add(part);
            }
            next += 1;
        }
        copied
    }

    fn add(&mut self, value: Value<'gc>) {
        if is_object(value.to_bits()) && !self.position_of.contains_key(&value.to_bits()) {
            self.position_of.insert(value.to_bits(), self.values.len());
            self.values.push(value);
        }
    }

    /// Returns the head and the tail of a pair, the items of a vector, and nothing for any other value.
    fn parts(mc: &Mutation<'gc>, value: Value<'gc>) -> Vec<Value<'gc>> {
        if let Some(pair) = Pair::of(value) {
            return vec![pair.head(mc), pair.tail(mc)];
        }
        let mut parts = Vec::new();
        if let Some(vector) = AnyVector::of(value) {
            for index in 0..vector.len(mc) {
                parts.push(vector.get(mc, index).expect("an item"));
            }
        }
        parts
    }
}

impl Loaded {
    fn new<'gc>(mc: &Mutation<'gc>, compiled: &Compiled<'gc>, slice: u64) -> Loaded {
        Loaded::with_heap(mc, compiled, slice, 256 << 20)
    }

    /// Loads as [`Loaded::new`] does, in an arena of `heap` bytes.
    fn with_heap<'gc>(mc: &Mutation<'gc>, compiled: &Compiled<'gc>, slice: u64, heap: i32) -> Loaded {
        validate_baseline(&compiled.bytes);
        let shared = shared();
        let engine = &shared.engine;
        let compiled_module = wasmtime::Module::new(engine, &compiled.bytes).expect("the compiled module compiles");
        let mut store = Store::new(engine, ());
        store.set_fuel(FUEL).expect("fuel");
        let mut linker = Linker::new(engine);
        linker.allow_shadowing(true);
        // These tests run no compiled code from inside the runtime.
        linker.func_wrap("ragwort", "host_link", |_program: i64, _module: i64| -> i32 { -1 }).expect("the import");
        linker.func_wrap("ragwort", "host_call", |_index: i32, _base: i32, _count: i32| -> i32 { -1 }).expect("the import");
        let runtime = linker.instantiate(&mut store, &shared.runtime).expect("the runtime instantiates");
        linker.instance(&mut store, RUNTIME_MODULE, runtime).expect("the runtime links");
        let table = runtime.get_table(&mut store, RUNTIME_TABLE).expect("the runtime's table");
        let table_base = table.grow(&mut store, u64::from(compiled.table_size), Ref::Func(None)).expect("the table grows") as u32;
        linker.define(&store, TABLE_MODULE, "table", table).expect("the table");
        let base_type = wasmtime::GlobalType::new(wasmtime::ValType::I32, Mutability::Const);
        let compiled_base = Global::new(&mut store, base_type, Val::I32(table_base as i32)).expect("a global");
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
        let target = runtime.get_typed_func::<(i64, i32), i32>(&mut store, "gcc_call_target").expect("the export");
        linker
            .func_wrap(RUNTIME_MODULE, "gcc_call_target", move |mut caller: wasmtime::Caller<'_, ()>, procedure: i64, count: i32| {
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
            compiled: compiled_instance,
            table,
            memory,
            error_word: 0,
            window: 0,
            table_base,
            root: compiled.root,
            slice,
        };
        assert_eq!(loaded.call(Which::Runtime, "gch_init", &[Val::I32(heap), Val::I32(8), Val::I64(1)]), 0);
        loaded.error_word = loaded.call(Which::Runtime, "gc_last_error_addr", &[]) as usize;
        loaded.window = loaded.call(Which::Runtime, "gc_stack_window", &[]) as usize;
        assert_eq!(loaded.call(Which::Runtime, "gch_set_work", &[Val::I64(ALLOWANCE as i64)]), 0);
        loaded.load(mc, compiled);
        loaded.next_slice();
        loaded
    }

    /// Loads `compiled`: makes the module and the program vector with its constants, roots the program vector in
    /// slot 0, and runs the module's `init`.
    fn load<'gc>(&mut self, mc: &Mutation<'gc>, compiled: &Compiled<'gc>) {
        // The program vector goes to its root slot first: each value made after it is stored in it before the next call that
        // may collect, so a collection inside the step keeps it. The parts of the constants follow them there.
        let copied = Copied::of(mc, &compiled.constants);
        // This load may move objects, so it comes before the first value that is held here.
        for value in &copied.values {
            if value.downcast::<WasmClauses>(mc).is_some() {
                self.register_clauses();
                break;
            }
        }
        let count = ragwort_wasm_layout::PROGRAM_CONSTANTS + copied.values.len() as u32;
        let program = self.make_vector(count as usize, bits(Value::VOID));
        self.set_root(0, program);
        let slots = compiled.slots.max(initial().len() as u32);
        let undefined = bits(Value::UNDEFINED);
        // Only the runtime makes modules, when it loads one. The code reads variable `i` at the offset of item `i` of a module, so a
        // vector with as many items before the first variable as a module has fields stands for one.
        let module = self.make_vector((MODULE.fields + slots) as usize, undefined);
        for (index, value) in (MODULE.fields..).zip(initial()) {
            self.vector_set(module, index, bits(value));
        }
        self.vector_set(program, ragwort_wasm_layout::PROGRAM_MODULE, module);
        let mut made = vec![false; copied.values.len()];
        for position in 0..copied.values.len() {
            self.copy(mc, program, &copied, &mut made, position);
        }
        assert_eq!(self.call(Which::Compiled, "init", &[Val::I32(0)]), 1, "the stamps match");
    }

    /// Runs the intrinsic `name` on `args`, which it stores at `sp` of the running segment as compiled code does.
    fn intrinsic(&mut self, name: &str, args: &[i64]) -> i64 {
        self.push(args);
        let result = self.call(Which::Runtime, &format!("gci_{name}"), &[Val::I32(args.len() as i32)]);
        assert_ne!(result, SENTINEL, "{name} failed with status {}", self.status());
        result
    }

    /// Pushes `args` on the running segment, which must have room for them. Returns the `sp` from before.
    fn push(&mut self, args: &[i64]) -> u32 {
        let sp_address = self.window + WINDOW_SP as usize;
        let mut word = [0; 4];
        self.memory.read(&self.store, sp_address, &mut word).expect("the window");
        let before = u32::from_le_bytes(word);
        let mut sp = before;
        for arg in args {
            self.memory.write(&mut self.store, sp as usize, &arg.to_le_bytes()).expect("the segment");
            sp += 8;
        }
        self.memory.write(&mut self.store, sp_address, &sp.to_le_bytes()).expect("the window");
        before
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
    /// header and reference get the type of a clause table. The runtime must know that type ([`Loaded::register_clauses`]).
    fn clauses(&mut self, words: &[u64]) -> i64 {
        const _: () = assert!(WASM_CLAUSES.fields == VECTOR.fields);
        let vector = self.make_vector(words.len(), bits(Value::VOID));
        self.write_word(vector, 0, u64::from(WASM_CLAUSES.number) | (words.len() as u64) << LENGTH_SHIFT);
        for (index, word) in words.iter().enumerate() {
            self.write_word(vector, WASM_CLAUSES.items_offset() + 8 * index as u32, *word);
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
        let loaded = self.call(Which::Runtime, "gch_load_module", &[Val::I64(name), Val::I64(source), none, none]);
        assert_eq!(loaded, SENTINEL, "the load fails when the host links its form");
    }

    fn make_vector(&mut self, len: usize, fill: i64) -> i64 {
        self.intrinsic("make-vector", &[(len as i64) << 1, fill])
    }

    fn vector_ref(&mut self, vector: i64, index: usize) -> i64 {
        self.read_word(vector, VECTOR.items_offset() + 8 * index as u32) as i64
    }

    /// Returns the float that `value`, a number but no fixnum, is.
    fn flonum(&mut self, value: i64) -> f64 {
        let word = value as u64;
        if word & FLONUM_MASK == FLONUM_MASK {
            // The word holds the float itself, so any arena can read it.
            return Arena::new(1 << 20, 0).mutate(|mc| Value::from_bits(word).as_flonum(mc)).expect("a flonum");
        }
        f64::from_bits(self.read_word(value, 8))
    }

    /// Returns the word `offset` bytes from the header of `object`. It calls nothing that may collect.
    fn read_word(&mut self, object: i64, offset: u32) -> u64 {
        let address = self.word_address(object, offset);
        let mut word = [0; 8];
        self.memory.read(&self.store, address, &mut word).expect("the object");
        u64::from_le_bytes(word)
    }

    /// Makes a string of `text`.
    fn text(&mut self, text: &str) -> i64 {
        let address = self.call(Which::Runtime, "gch_scratch_reserve", &[Val::I32(text.len() as i32)]) as usize;
        self.memory.write(&mut self.store, address, text.as_bytes()).expect("the scratch buffer");
        self.call(Which::Runtime, "gch_string_from_scratch", &[Val::I32(text.len() as i32)])
    }

    /// Makes a type with the keys of `kind`, all read-only, and its mark for typed code. No program can set the mark yet, so this writes the bit.
    fn table_type<'gc>(&mut self, mc: &Mutation<'gc>, kind: Shape<'gc>) -> i64 {
        let strings = Strings::new(mc);
        let mut fields = bits(Value::NULL);
        for position in (0..kind.len(mc)).rev() {
            let key = kind.key(mc, position).and_then(Symbol::of).expect("a symbol");
            let name = self.text(&ragwort_common_types::string::to_string(&strings, key.name(mc)));
            let key = self.intrinsic("string->symbol", &[name]);
            fields = self.call(Which::Runtime, "gc_cons", &[Val::I64(key), Val::I64(fields)]);
        }
        let name = self.text("type");
        let name = self.intrinsic("string->symbol", &[name]);
        let made = self.intrinsic("make-table-type", &[name, fields, bits(Value::NULL)]);
        if kind.is_checked(mc) {
            let header = self.read_word(made, 0) | u64::from(ragwort_wasm_layout::SHAPE_CHECKED) << ragwort_wasm_layout::HEADER_BITS_SHIFT;
            let address = self.word_address(made, 0);
            self.memory.write(&mut self.store, address, &header.to_le_bytes()).expect("the type");
        }
        made
    }

    /// Returns `value` in the runtime: a value that needs no object as it is, and any other from the program vector, where
    /// [`Loaded::copy`] put it.
    fn copied<'gc>(&mut self, program: i64, copied: &Copied<'gc>, value: Value<'gc>) -> i64 {
        match copied.position_of.get(&value.to_bits()) {
            Some(&position) => {
                let at = ragwort_wasm_layout::PROGRAM_CONSTANTS + position as u32;
                self.vector_ref(program, at as usize)
            }
            None => bits(value),
        }
    }

    /// Copies object `position` of `copied` from the arena that compiled the program to the runtime's, its parts first, and
    /// stores it in the program vector. An object that is a part of itself would never end.
    fn copy<'gc>(&mut self, mc: &Mutation<'gc>, program: i64, copied: &Copied<'gc>, made: &mut [bool], position: usize) {
        if made[position] {
            return;
        }
        let value = copied.values[position];
        let parts = Copied::parts(mc, value);
        for part in &parts {
            if let Some(&position) = copied.position_of.get(&part.to_bits()) {
                self.copy(mc, program, copied, made, position);
            }
        }
        let strings = Strings::new(mc);
        let object = if let Some(string) = strings.string(value) {
            self.text(&ragwort_common_types::string::to_string(&strings, string))
        } else if let Some(symbol) = Symbol::of(value) {
            let name = self.text(&ragwort_common_types::string::to_string(&strings, symbol.name(mc)));
            self.intrinsic("string->symbol", &[name])
        } else if Pair::of(value).is_some() {
            let head = self.copied(program, copied, parts[0]);
            let tail = self.copied(program, copied, parts[1]);
            self.call(Which::Runtime, "gc_cons", &[Val::I64(head), Val::I64(tail)])
        } else if let Some(clauses) = value.downcast::<WasmClauses>(mc) {
            let mut words = Vec::new();
            for word in clauses.items(mc).words() {
                words.push(word.get());
            }
            self.clauses(&words)
        } else if AnyVector::of(value).is_some() {
            let vector = self.make_vector(parts.len(), bits(Value::VOID));
            for (index, part) in (0..).zip(&parts) {
                let item = self.copied(program, copied, *part);
                self.vector_set(vector, index, item);
            }
            self.call(Which::Runtime, "gch_vector_freeze", &[Val::I64(vector)])
        } else if Shape::of(value).is_some_and(|shape| shape.is_root(mc)) {
            self.call(Which::Runtime, "gch_shape_from_scratch", &[Val::I32(0), Val::I32(0)])
        } else if let Some(kind) = Shape::of_type(mc, value) {
            self.table_type(mc, kind)
        } else {
            panic!("these tests copy no constant of this kind")
        };
        made[position] = true;
        self.vector_set(program, ragwort_wasm_layout::PROGRAM_CONSTANTS + position as u32, object);
    }

    fn vector_set(&mut self, vector: i64, index: u32, value: i64) {
        assert_eq!(self.call(Which::Runtime, "gch_vector_set", &[Val::I64(vector), Val::I32(index as i32), Val::I64(value)]), 0);
    }

    fn instance(&self, which: Which) -> Instance {
        match which {
            Which::Runtime => self.runtime,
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
        let left = self.call(Which::Runtime, "gch_work_left", &[]) as u64;
        let at = left.saturating_sub(self.slice);
        self.memory.write(&mut self.store, self.window + WINDOW_PAUSE_AT as usize, &at.to_le_bytes()).expect("the window");
    }

    fn status(&self) -> i32 {
        let mut word = [0; 4];
        self.memory.read(&self.store, self.error_word, &mut word).expect("the last-error word");
        i32::from_le_bytes(word)
    }

    /// Runs the program's body, through its pauses. Returns the result and the count of pauses.
    fn run_root(&mut self) -> (i64, u32) {
        let index = self.table_base + self.root;
        let this = self.call(Which::Runtime, "gcc_make_closure", &[Val::I32(index as i32), Val::I32(0), Val::I32(0)]);
        self.run_closure(this, &[])
    }

    /// Runs the closure `procedure` of the compiled module with `args`, through its pauses.
    fn run_closure(&mut self, procedure: i64, args: &[i64]) -> (i64, u32) {
        let resume = self.call(Which::Runtime, "gcc_support_slot", &[Val::I32(Support::ReturnToHost as i32)]) as u32;
        let before = Entered {
            frame: self.window_word(WINDOW_FRAME) as u32,
            marks: self.window_word(WINDOW_MARKS),
            winders: self.window_word(WINDOW_WINDERS),
            delimiter: self.window_word(WINDOW_DELIMITER) as u32,
        };
        let at = self.window_word(WINDOW_SP) as u32 - self.window_word(WINDOW_BASE) as u32;
        self.push(&before.record(resume).map(|word| word as i64));
        self.push(&[procedure]);
        self.push(args);
        for offset in [WINDOW_FRAME, WINDOW_DELIMITER] {
            self.memory.write(&mut self.store, self.window + offset as usize, &at.to_le_bytes()).expect("the window");
        }
        for (offset, value) in [(WINDOW_MARKS, bits(Value::NULL)), (WINDOW_WINDERS, bits(Value::NULL)), (WINDOW_COUNT, args.len() as i64)] {
            self.memory.write(&mut self.store, self.window + offset as usize, &value.to_le_bytes()).expect("the window");
        }
        let result = self.support_call(Support::EnterCall, procedure, bits(Value::VALUES));
        self.drive(result)
    }

    /// Returns the word at `offset` of the window. A `u32` field is its low half.
    fn window_word(&self, offset: u32) -> u64 {
        let mut word = [0; 8];
        self.memory.read(&self.store, self.window + offset as usize, &mut word).expect("the window");
        u64::from_le_bytes(word)
    }

    /// Calls the support function `which` with two values, as the runtime does.
    fn support_call(&mut self, which: Support, a: i64, b: i64) -> i64 {
        let slot = self.call(Which::Runtime, "gcc_support_slot", &[Val::I32(which as i32)]) as u64;
        let slot = self.table.get(&mut self.store, slot).expect("a slot");
        let entry = slot.unwrap_func().expect("a function").typed::<(i64, i64), i64>(&self.store).expect("an entry");
        entry.call(&mut self.store, (a, b)).unwrap_or_else(|error| panic!("{which:?}: {error:?}"))
    }

    fn drive(&mut self, result: i64) -> (i64, u32) {
        let mut result = result;
        let mut pauses = 0;
        while result == SENTINEL && self.status() == STATUS_PAUSED {
            pauses += 1;
            assert_eq!(self.call(Which::Runtime, "gch_collect_evacuating", &[]), 0);
            self.next_slice();
            result = self.support_call(Support::ContinueRun, 0, 0);
        }
        (result, pauses)
    }

    /// Reads the result of a run.
    fn seen(&mut self, result: i64) -> Seen {
        if result == SENTINEL && self.status() == STATUS_RAISED {
            let mut word = [0; 8];
            self.memory.read(&self.store, self.window + WINDOW_VALUE as usize, &mut word).expect("the window");
            let raised = i64::from_le_bytes(word);
            let kind = self.call(Which::Runtime, "gch_error_kind", &[Val::I64(raised)]);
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
                Seen::Flonum(self.flonum(value))
            }
            Kind::String | Kind::Symbol => {
                let name = if kind == Kind::String {
                    "gch_string_to_scratch"
                } else {
                    "gch_symbol_to_scratch"
                };
                let len = self.call(Which::Runtime, name, &[Val::I64(value)]) as usize;
                let address = self.call(Which::Runtime, "gch_scratch_reserve", &[Val::I32(0)]) as usize;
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
                let head = self.call(Which::Runtime, "gcc_car", &[Val::I64(value)]);
                let tail = self.call(Which::Runtime, "gcc_cdr", &[Val::I64(value)]);
                Seen::Pair(Box::new(self.read(head)), Box::new(self.read(tail)))
            }
            Kind::Vector => {
                let len = self.read_word(value, 0) >> LENGTH_SHIFT;
                let mut items = Vec::new();
                for index in 0..len {
                    let item = self.vector_ref(value, index as usize);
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
    Compiled,
}

fn bits(value: Value<'_>) -> i64 {
    value.to_bits() as i64
}

/// Compiles the program from `build` for both back ends.
fn both<'gc>(mc: &Mutation<'gc>, build: &Core<'gc>) -> (Value<'gc>, Result<Compiled<'gc>, CompileError>) {
    both_with(mc, build, CompilerOptions::DEFAULT)
}

/// Compiles as [`both`] does, with `options` for the wasm back end's shared passes.
fn both_with<'gc>(mc: &Mutation<'gc>, build: &Core<'gc>, options: CompilerOptions) -> (Value<'gc>, Result<Compiled<'gc>, CompileError>) {
    let trees = ragwort_common_alloc::Arena::new();
    let pipeline = Pipeline { runtime: &NoRuntime, options };
    let compiled = pipeline.core_to_l5(mc, &trees, build, &mut ir::Origins::default()).and_then(|mut program| {
        pipeline.optimize_l5(&mut program);
        program.unbox(mc, &trees)?;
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
    /// The calls of `gcc_call_target` in the wasm run.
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
        // Notes change nothing.
        let (_, marked) = both_with(mc, &core.with_properties(), options);
        let marked = marked.expect("properties are ignored");
        assert!(marked.bytes == compiled.bytes, "properties changed the code");
        // Each compile makes its own constants.
        assert_eq!((marked.constants.len(), marked.cells, marked.slots), (compiled.constants.len(), compiled.cells, compiled.slots));
        let name = std::thread::current().name().unwrap_or("?").to_string();
        let index = AGREE_INDEX.with(|cell| {
            let index = cell.get();
            cell.set(index + 1);
            index
        });
        let expected = vm_recorded::vm_recorded(&format!("{name}#{index}"));
        let mut loaded = Loaded::new(mc, &compiled, slice);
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
        let error = compiled.expect_err("the wasm back end refuses it");
        let (_, marked) = both(mc, &core.with_properties());
        assert_eq!(marked.as_ref(), Err(&error));
        error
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

/// The first table of a runtime is one that compiled code allocates. A stress build collects before the second write, which has to find the shape and the
/// value that only the table refers to.
#[test]
fn the_collector_knows_a_table_that_only_compiled_code_has_made() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let writes = vec![(93, set_key(mc, "k0", new_vector())), (94, set_key(mc, "k1", new_vector())), (95, set_key(mc, "k0", q(6)))];
        let read = prim(Intrinsic::VectorLength, vec![prim(Intrinsic::TableRef, vec![slot(0, false), Core::Quote(symbol(mc, "k1")), q(-1)])]);
        let core = with_operands(prim(Intrinsic::MakeTable, vec![]), q(0), let_(writes, read));
        let (_, compiled) = both(mc, &core);
        let mut loaded = Loaded::new(mc, &compiled.expect("it compiles"), SLICE);
        let (result, _) = loaded.run_root();
        assert_eq!(loaded.seen(result), Seen::Fixnum(3));
    });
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
            let mut loaded = Loaded::new(mc, &compiled.expect("it compiles"), SLICE);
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
        let mut loaded = Loaded::new(mc, &compiled, SLICE);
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
        let mut loaded = Loaded::new(mc, &compiled, SLICE);
        let (made, _) = loaded.run_root();
        assert_ne!(made, SENTINEL);
        let (result, pauses) = loaded.run_closure(made, &[bits(fix(5_000))]);
        assert!(pauses > 0);
        let pair = loaded.call(Which::Runtime, "gcc_car", &[Val::I64(result)]);
        assert_eq!(loaded.read(pair), Seen::Fixnum(205_000));
        let inner = loaded.call(Which::Runtime, "gcc_cdr", &[Val::I64(result)]);
        let (captured, _) = loaded.run_closure(inner, &[]);
        assert_eq!(loaded.seen(captured), Seen::Fixnum(41));
    });
}

#[test]
fn module_variables_are_read_written_and_checked() {
    agree(|_| prim(Intrinsic::Add, vec![slot(1, false), slot(2, false)]));
    agree(|_| let_(vec![(1, set_slot(0, q(30)))], prim(Intrinsic::Add, vec![slot(0, true), q(1)])));
    agree(|_| slot(3, true));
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
    use crate::front::Request;

    // Producer returning 3 values consumed by call-with-values (lowers to Inst::Take).
    agree(|_| {
        let producer = lambda(&[], values(vec![q(10), q(20), q(30)]));
        let consumer = lambda(&[1, 2, 3], prim(Intrinsic::Add, vec![var(1), prim(Intrinsic::Mul, vec![var(2), var(3)])]));
        let_(
            vec![(4, set_slot(0, producer))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
        )
    });

    // Producer returning 0 values consumed by 0-arg lambda.
    agree(|_| {
        let producer = lambda(&[], values(vec![]));
        let consumer = lambda(&[], q(77));
        let_(
            vec![(1, set_slot(0, producer))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
        )
    });

    // Mismatched value count (2 values into 1-value context and 3-arg consumer) raises value-count.
    agree(|_| {
        let producer = lambda(&[], values(vec![q(1), q(2)]));
        let_(vec![(1, set_slot(0, producer))], prim(Intrinsic::Add, vec![app(slot(0, false), vec![]), q(1)]))
    });
    agree(|_| {
        let producer = lambda(&[], values(vec![q(1), q(2)]));
        let consumer = lambda(&[1, 2, 3], var(1));
        let_(
            vec![(4, set_slot(0, producer))],
            Core::Intrinsic(Prim::Request(Request::Receive), vec![consumer, lambda(&[], app(slot(0, false), vec![]))], None),
        )
    });

    // Unused multi-value in effect position succeeds.
    agree(|_| let_(vec![(1, values(vec![q(1), q(2)]))], q(99)));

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
        Core::ApplyIntrinsic(Prim::Values, vec![single], None)
    });
    agree(|_| {
        let producer = lambda(
            &[],
            Core::ApplyIntrinsic(
                Prim::Values,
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
    agree(|_| Core::ApplyIntrinsic(Prim::Values, vec![q(7)], None));
}

#[test]
fn apply_agrees_with_the_vm() {
    use crate::front::Request;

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
    use crate::passes::{Cp0Passes, Passes};
    CompilerOptions { passes: Passes::all() - Passes::CONTIFY, cp0: Cp0Passes::all() - Cp0Passes::INLINE - Cp0Passes::WRAPPERS, abort_trials: false, own_inline_limit: None, call_loops: false }
}

/// `(guard (v (#t handler)) body)`.
fn guarded<'gc>(v: u32, body: Core<'gc>, handler: Core<'gc>) -> Core<'gc> {
    Core::Guard(Box::new(crate::front::Guard { var: Var(v), body, handler, traced: false }))
}

/// `(raise value)`.
fn raise<'gc>(value: Core<'gc>) -> Core<'gc> {
    Core::Intrinsic(Prim::Request(crate::front::Request::Raise), vec![value], None)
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
    // A closure through a module variable is unknown, but its arity word matches, so no call asks `gcc_call_target`.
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
        Core::Intrinsic(Prim::Request(crate::front::Request::CallEc), vec![escape], None)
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
        let mut loaded = Loaded::with_heap(mc, &compiled, SLICE, 8 << 20);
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
    use crate::front::Request;
    // `(define (pair x) (values x (+ x 1)))`.
    fn pair<'gc>() -> Core<'gc> {
        lambda(&[61], values(vec![var(61), prim(Intrinsic::Add, vec![var(61), q(1)])]))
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
    use crate::front::Request;
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        // `(define (triple x) (values x (+ x 1) 5))`, taken by a consumer of three, then by one of two. A procedure that is called
        // once would be inlined.
        let triple = lambda(&[61], values(vec![var(61), prim(Intrinsic::Add, vec![var(61), q(1)]), q(5)]));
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
        let mut loaded = Loaded::new(mc, &compiled, SLICE);
        let (result, _) = loaded.run_root();
        assert_eq!(loaded.seen(result), Seen::Raised("arity"));
    });
}

/// A clause of a `case-lambda`.
fn clause<'gc>(params: &[u32], rest: Option<u32>, body: Core<'gc>) -> Lambda<'gc> {
    Lambda { id: lambda_id(), params: params.iter().map(|&v| Var(v)).collect(), optional: 0, rest: rest.map(Var), body: Box::new(body), name: None, at: None }
}

fn case_lambda<'gc>(clauses: Vec<Lambda<'gc>>) -> Core<'gc> {
    Core::CaseLambda(crate::front::CaseLambda { id: lambda_id(), clauses, name: None, at: None })
}

/// [`calls_kept`] without the `split` pass, which would make each clause of a local `case-lambda` a procedure of its own.
fn clauses_kept() -> CompilerOptions {
    CompilerOptions { passes: calls_kept().passes - crate::passes::Passes::SPLIT, ..calls_kept() }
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
fn calls_of_unknown_case_lambdas_find_the_clause_without_the_runtime() {
    // `(case-lambda [(x) (+ x 1)] [(x y) (+ x y)] [(x y z) (raise z)])` in a module variable, whose value no call knows.
    fn stored<'gc>() -> Core<'gc> {
        let raises = Core::Intrinsic(Prim::Request(crate::front::Request::Raise), vec![var(76)], None);
        set_slot(0, case_lambda(vec![
            clause(&[71], None, prim(Intrinsic::Add, vec![var(71), q(1)])),
            clause(&[72, 73], None, prim(Intrinsic::Add, vec![var(72), var(73)])),
            clause(&[74, 75, 76], None, raises),
        ]))
    }
    fn call<'gc>(args: &[i64]) -> Core<'gc> {
        app(slot(0, false), args.iter().map(|&arg| q(arg)).collect())
    }
    /// Runs `body` after the assignment, and returns the result with the number of questions to the runtime.
    fn run(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> (Seen, u32) {
        let arena = Arena::new(1 << 26, 0);
        arena.mutate(|mc| {
            let (_, compiled) = both_with(mc, &build(mc), clauses_kept());
            let compiled = compiled.expect("it compiles");
            let mut loaded = Loaded::new(mc, &compiled, SLICE);
            CALL_TARGETS.with(|calls| calls.set(0));
            let (result, _) = loaded.run_root();
            (loaded.seen(result), CALL_TARGETS.with(std::cell::Cell::get))
        })
    }
    assert_eq!(run(|_| let_(vec![(70, stored())], prim(Intrinsic::Add, vec![call(&[5]), call(&[20, 30])]))), (Seen::Fixnum(56), 0));
    // A tail call, and a raise that the caller's guard catches.
    assert_eq!(run(|_| let_(vec![(70, stored())], call(&[20, 30]))), (Seen::Fixnum(50), 0));
    let caught = run(|_| let_(vec![(70, stored())], guarded(77, prim(Intrinsic::Add, vec![call(&[1, 2, 3]), q(1)]), prim(Intrinsic::Add, vec![var(77), q(100)]))));
    assert_eq!(caught, (Seen::Fixnum(103), 0));
    // The runtime refuses a call that no clause takes.
    assert_eq!(run(|_| let_(vec![(70, stored())], call(&[1, 2, 3, 4]))), (Seen::Raised("arity"), 1));
}

#[test]
fn guards_and_pinned_mutations_agree_with_the_vm() {
    use crate::front::Request;
    use crate::front::{Guard, Place};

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
        let two = lambda(&[], values(vec![q(1), q(2)]));
        let_(
            vec![(1, set_slot(0, two))],
            guard(2, prim(Intrinsic::Add, vec![app(slot(0, false), vec![]), q(1)]), prim(Intrinsic::ErrorObjectKind, vec![var(2)])),
        )
    });

    // Guard catching arity mismatch on `Inst::Take` (2 values into 3-arg consumer).
    agree(|_| {
        let two = lambda(&[], values(vec![q(1), q(2)]));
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
    use crate::front::{MachineOp, Request};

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
        let prod = lambda(&[], values(vec![q(3), q(4), q(5)]));
        let_(
            vec![(1, set_slot(0, prod))],
            Core::Intrinsic(Prim::Request(Request::Collect), vec![slot(0, false)], None),
        )
    });
    agree(|_| {
        let prod = lambda(&[], values(vec![q(3), q(4), q(5)]));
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
fn codegen_under<'gc>(mc: &Mutation<'gc>, build: &Core<'gc>, allowance: Option<u64>) -> (Result<Compiled<'gc>, CompileError>, u64) {
    let trees = ragwort_common_alloc::Arena::new();
    let pipeline = Pipeline { runtime: &NoRuntime, options: CompilerOptions::DEFAULT };
    let mut program = pipeline.core_to_l5(mc, &trees, build, &mut ir::Origins::default()).expect("the shared passes lower it");
    pipeline.optimize_l5(&mut program);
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
        // A small program spends little, so the allowances that hosts give are far from its cost. Most of it is for the bytes of its code.
        let (small, spent) = codegen_under(mc, &sum_to(q(10)), None);
        small.expect("a small program compiles");
        assert!(spent > 0 && spent < 1_500_000, "a small program spent {spent} units");
        let (within, _) = codegen_under(mc, &sum_to(q(10)), Some(10_000_000 * ragwort_common_core::equal::PER_FUEL));
        within.expect("a small program compiles within a host's allowance");

        // A long constant costs no more than a short one, as the program takes it as it is.
        let (short, short_work) = codegen_under(mc, &Core::Quote(long_vector(mc, 1)), None);
        short.expect("a short constant compiles");
        let (long, long_work) = codegen_under(mc, &Core::Quote(long_vector(mc, 100_000)), None);
        long.expect("a long constant compiles");
        assert_eq!(short_work, long_work);

        // A large function costs work for its size: each pass over its blocks, and each byte that the emitter writes.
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
        let pipeline = Pipeline { runtime: &NoRuntime, options: CompilerOptions::DEFAULT };
        let mut program = pipeline.core_to_l5(mc, &trees, &build, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(&mut program);
        let compiled = compile(mc, &program).expect("it compiles");
        assert!(compiled.constants.contains(&vector), "the constant is the quoted value itself");
        let value = compiled.to_value(mc).expect("a program value");
        let kept = ProgramValue::of(mc, value).expect("a program value");
        assert_eq!(kept.bytes(mc).expect("the module").to_vec(mc), compiled.bytes);
        assert_eq!((kept.table_size, kept.root, kept.slots, kept.cells), (compiled.table_size, compiled.root, compiled.slots, compiled.cells));
        assert_eq!(kept.init, None);
        assert_eq!(kept.values.len(mc), compiled.constants.len());
        for (index, constant) in compiled.constants.iter().enumerate() {
            assert_eq!(kept.values.get(mc, index), Some(*constant));
        }
        assert!(ProgramValue::of(mc, vector).is_none(), "another vector is no program value");
        assert!(ProgramValue::of(mc, fix(1)).is_none());
    });
}

#[test]
fn a_builder_writes_each_form_with_its_own_items() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let key = symbol(mc, "k");
        let string = text(mc, "a string constant");
        let builds = [
            sum_to(q(10)),
            let_(vec![(1, lambda(&[7], prim(Intrinsic::Add, vec![var(7), q(1)])))], prim(Intrinsic::IsProcedure, vec![var(1)])),
            with_operands(prim(Intrinsic::MakeTable, vec![]), q(0), prim(Intrinsic::TableRef, vec![slot(0, false), Core::Quote(key), q(3)])),
            Core::Quote(string),
        ];
        let mut builder = Builder::new();
        let mut forms = Vec::new();
        for (index, build) in builds.iter().enumerate() {
            let alone = both(mc, build).1.expect("the form compiles");
            let trees = ragwort_common_alloc::Arena::new();
            let pipeline = Pipeline { runtime: &NoRuntime, options: CompilerOptions::DEFAULT };
            let mut program = pipeline.core_to_l5(mc, &trees, build, &mut ir::Origins::default()).expect("L5");
            pipeline.optimize_l5(&mut program);
            let (form, constants) = builder.add(mc, &program, &format!("init{index}")).expect("the form compiles");
            forms.push((alone, form, constants));
        }
        assert!(forms[2].2.contains(&key) && forms[3].2.contains(&string), "a constant is the quoted object itself");
        let linked = builder.finish();
        validate_baseline(&linked.bytes);
        let mut table = 0;
        for (index, (alone, form, constants)) in forms.iter().enumerate() {
            assert_eq!(form.root, table + alone.root, "form {index}");
            assert_eq!(form.init, format!("init{index}"));
            // Each compile makes site entries of its own. The objects that the form quotes are the same.
            assert_eq!(constants.len(), alone.constants.len());
            for quoted in [key, string] {
                assert_eq!(constants.contains(&quoted), alone.constants.contains(&quoted), "form {index}");
            }
            assert_eq!(form.table_size, alone.table_size);
            assert_eq!((form.slots, form.cells), (alone.slots, alone.cells));
            assert_eq!(&linked.forms[index], form);
            table += alone.table_size;
        }
        assert_eq!(linked.table_size, table);
        assert!(linked.bytes.len() < forms.iter().map(|(alone, _form, _constants)| alone.bytes.len()).sum::<usize>(), "the imports are written once");

        // A form that fails to compile leaves the builder as it was.
        let mut builder = Builder::new();
        let trees = ragwort_common_alloc::Arena::new();
        let pipeline = Pipeline { runtime: &NoRuntime, options: CompilerOptions::DEFAULT };
        let mut program = pipeline.core_to_l5(mc, &trees, &builds[0], &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(&mut program);
        builder.add(mc, &program, "init").expect("the form compiles");
        let mut failing = Builder::new();
        failing.add(mc, &program, "init").expect("the form compiles");
        let refused = live_together(1100);
        let mut program = pipeline.core_to_l5(mc, &trees, &refused, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(&mut program);
        assert_eq!(failing.add(mc, &program, "init1").err(), Some(CompileError::TooLarge));
        assert_eq!(failing.len(), 1);
        assert_eq!(failing.finish(), builder.finish(), "the failed form left nothing behind");
    });
}

/// Merging and optimizing the runtime must not bring in a feature that a host's engine may lack.
#[test]
fn the_runtime_needs_no_feature_beyond_the_baseline() {
    validate_baseline(&crate::wasm::runtime_asset());
}

#[test]
fn the_runtime_keeps_the_support_functions_to_itself() {
    for export in shared().runtime.exports() {
        assert!(!export.name().starts_with("support_"), "{}", export.name());
    }
}

/// The prefix of an export says who calls it: compiled code calls every `gc_` and `gcc_` export of the references, and no other.
#[test]
fn compiled_code_imports_the_exports_with_its_prefixes() {
    let host = include_str!("../../../../../docs/split/host/exports.md");
    let internal = include_str!("../../../../../docs/split/internal/exports-and-intrinsics.md");
    let mut documented = Vec::new();
    for line in host.lines().chain(internal.lines()) {
        let Some((name, _)) = line.strip_prefix("| `").and_then(|row| row.split_once('`')) else { continue };
        if name.starts_with("gcc_") || name.starts_with("gc_") {
            documented.push(name);
        }
    }
    let mut imported = Vec::new();
    for import in Import::ALL {
        imported.push(import.name());
    }
    for control in crate::wasm::Control::ALL {
        imported.push(control.name());
    }
    for extra in Extra::ALL {
        imported.push(extra.name());
    }
    // The support functions, which are generated too, call it.
    imported.push("gcc_support_slot");
    documented.sort_unstable();
    imported.sort_unstable();
    imported.dedup();
    assert_eq!(imported, documented);
}

/// Returns the names of the runtime functions that the module `bytes` imports for intrinsics, and of those that its functions call,
/// in the order of the calls.
fn intrinsics_of(bytes: &[u8]) -> (Vec<String>, Vec<String>) {
    let (mut functions, mut imported, mut called) = (Vec::new(), Vec::new(), Vec::new());
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        match payload.expect("a valid module") {
            wasmparser::Payload::ImportSection(imports) => {
                for import in imports.into_imports() {
                    let import = import.expect("an import");
                    if !matches!(import.ty, wasmparser::TypeRef::Func(_)) {
                        continue;
                    }
                    if import.name.starts_with("gci_") {
                        imported.push(import.name.to_string());
                    }
                    functions.push(import.name.to_string());
                }
            }
            wasmparser::Payload::CodeSectionEntry(body) => {
                for operator in body.get_operators_reader().expect("a body") {
                    let wasmparser::Operator::Call { function_index } = operator.expect("an operator") else { continue };
                    let Some(name) = functions.get(function_index as usize) else { continue };
                    if name.starts_with("gci_") {
                        called.push(name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    (imported, called)
}

#[test]
fn a_module_imports_the_intrinsics_that_its_forms_call_and_no_others() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let builds = [
            prim(Intrinsic::Lcm, vec![slot(0, false), slot(1, false)]),
            prim(Intrinsic::Gcd, vec![slot(0, false), slot(1, false)]),
            prim(Intrinsic::Lcm, vec![slot(1, false), slot(0, false)]),
            prim(Intrinsic::Expt, vec![slot(0, false), slot(1, false)]),
        ];
        let trees = ragwort_common_alloc::Arena::new();
        let pipeline = Pipeline { runtime: &NoRuntime, options: CompilerOptions::DEFAULT };
        let mut builder = Builder::new();
        for (index, build) in builds.iter().enumerate() {
            let mut program = pipeline.core_to_l5(mc, &trees, build, &mut ir::Origins::default()).expect("L5");
            pipeline.optimize_l5(&mut program);
            builder.add(mc, &program, &format!("init{index}")).expect("the form compiles");
        }
        let linked = builder.finish();
        validate_baseline(&linked.bytes);
        let (imported, called) = intrinsics_of(&linked.bytes);
        assert_eq!(imported, ["gci_lcm", "gci_gcd", "gci_expt"], "each once, in the order of the first calls");
        // Later forms add imports, but the calls of the earlier ones still reach the same functions.
        assert_eq!(called, ["gci_lcm", "gci_gcd", "gci_lcm", "gci_expt"]);

        let mut none = Builder::new();
        let mut program = pipeline.core_to_l5(mc, &trees, &q(1), &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(&mut program);
        none.add(mc, &program, "init").expect("the form compiles");
        assert_eq!(intrinsics_of(&none.finish().bytes), (Vec::new(), Vec::new()));
    });
}

/// Returns a program that calls `count` intrinsics on slots, starting with number `skip` of those whose names start with one of a
/// few words, and makes a vector of the results.
fn calls_of<'gc>(skip: usize, count: usize) -> Core<'gc> {
    let mut calls = Vec::new();
    for intrinsic in Intrinsic::ALL {
        let name = intrinsic.name();
        if !["string", "char", "bit", "bytevector", "ephemeron", "symbol", "keyword", "syntax", "table", "exact", "make-string"].iter().any(|word| name.starts_with(word)) {
            continue;
        }
        let required = ragwort_common_core::arity::Shape::of(intrinsic.def().arity).required as usize;
        calls.push(prim(intrinsic, (0..required).map(|index| slot(index as u32, false)).collect()));
    }
    let calls: Vec<Core<'gc>> = calls.into_iter().skip(skip).take(count).collect();
    assert_eq!(calls.len(), count);
    prim(Intrinsic::MakeVectorOf, calls)
}

#[test]
fn a_module_has_room_for_a_fixed_number_of_intrinsics_or_for_its_first_form() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let trees = ragwort_common_alloc::Arena::new();
        let pipeline = Pipeline { runtime: &NoRuntime, options: CompilerOptions::DEFAULT };
        let mut programs = Vec::new();
        for build in [calls_of(0, 60), calls_of(40, 60), calls_of(0, 20), calls_of(0, 118)] {
            let mut program = pipeline.core_to_l5(mc, &trees, &build, &mut ir::Origins::default()).expect("L5");
            pipeline.optimize_l5(&mut program);
            programs.push(program);
        }
        let mut builder = Builder::new();
        builder.add(mc, &programs[0], "init0").expect("the form compiles");
        // Another 40 intrinsics do not fit, and refusing them leaves the module as it was. A form that brings no new ones does.
        assert_eq!(builder.add(mc, &programs[1], "init1").err(), Some(CompileError::TooLarge));
        builder.add(mc, &programs[2], "init1").expect("the form compiles");
        let linked = builder.finish();
        validate_baseline(&linked.bytes);
        assert!((50..=INTRINSIC_ROOM).contains(&intrinsics_of(&linked.bytes).0.len()));

        let mut builder = Builder::new();
        builder.add(mc, &programs[3], "init0").expect("a form alone always has room");
        builder.add(mc, &programs[2], "init1").expect("the form compiles");
        let linked = builder.finish();
        validate_baseline(&linked.bytes);
        assert!(intrinsics_of(&linked.bytes).0.len() > INTRINSIC_ROOM);
    });
}

/// Returns the number of functions that the module `bytes` defines, without the empty ones that stand for unused imports.
fn functions_of(bytes: &[u8]) -> u32 {
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::FunctionSection(functions) = payload.expect("a valid module") {
            let (imported, _called) = intrinsics_of(bytes);
            return functions.count() - (INTRINSIC_ROOM - imported.len()) as u32;
        }
    }
    0
}

#[test]
fn the_forms_of_a_module_share_their_slow_paths() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let trees = ragwort_common_alloc::Arena::new();
        let pipeline = Pipeline { runtime: &NoRuntime, options: CompilerOptions::DEFAULT };
        let added = prim(Intrinsic::Add, vec![slot(0, false), slot(1, false)]);
        let mut program = pipeline.core_to_l5(mc, &trees, &added, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(&mut program);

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
        let refused = prim(Intrinsic::Add, vec![prim(Intrinsic::Add, vec![slot(0, false), slot(1, false)]), live_together(1100)]);
        let mut refused = pipeline.core_to_l5(mc, &trees, &refused, &mut ir::Origins::default()).expect("L5");
        pipeline.optimize_l5(&mut refused);
        let mut failing = Builder::new();
        assert!(failing.add(mc, &refused, "init0").is_err());
        failing.add(mc, &program, "init0").expect("the form compiles");
        assert_eq!(failing.finish(), one);
    });
}

/// Reads and writes of a record, and of a table past the size of a record, call the runtime only to fill the cells of their sites.
#[test]
fn a_read_or_write_of_a_table_calls_the_runtime_only_to_fill_its_cell() {
    for keys in [1, 20] {
        let arena = Arena::new(1 << 26, 0);
        arena.mutate(|mc| {
            let span = SyntaxSpan::default();
            let read = |name: &str| prim(Intrinsic::TableRef, vec![slot(0, false), Core::Quote(symbol(mc, name))]);
            let written = prim(Intrinsic::TableSet, vec![slot(0, false), Core::Quote(symbol(mc, "k0")), var(91)]);
            let next = Core::Continue(Var(90), vec![prim(Intrinsic::Add, vec![read("k0"), q(1)])], span);
            let turns = Core::Loop(
                Var(90),
                vec![(Var(91), q(0))],
                Box::new(when(
                    prim(Intrinsic::NumEq, vec![var(91), q(50)]),
                    Core::Break(Var(90), Box::new(read("k0")), span),
                    let_(vec![(93, written), (94, read("absent"))], next),
                )),
            );
            let added = (0..keys).map(|key| (100 + key, set_key(mc, &format!("k{key}"), q(0)))).collect();
            let core = with_operands(prim(Intrinsic::MakeTable, vec![]), q(0), let_(added, turns));
            let (_, compiled) = both(mc, &core);
            let mut loaded = Loaded::new(mc, &compiled.expect("it compiles"), SLICE);
            HINTED_MISSES.set(0);
            WRITE_MISSES.set(0);
            let (result, _) = loaded.run_root();
            assert_eq!(loaded.seen(result), Seen::Fixnum(49));
            // Each site fills its cell once, and again if a collection changed the epoch.
            let (reads, writes) = (HINTED_MISSES.get(), WRITE_MISSES.get());
            assert!((1..=6).contains(&reads), "{keys} keys: {reads} reads by the runtime");
            // Each key that the table is made with is a write by the runtime too.
            assert!((keys + 1..=keys + 2).contains(&writes), "{keys} keys: {writes} writes by the runtime");
        });
    }
}

/// Returns the read of the key `name` of the table in variable 90.
fn local_read<'gc>(mc: &Mutation<'gc>, name: &str) -> Core<'gc> {
    prim(Intrinsic::TableRef, vec![var(90), Core::Quote(symbol(mc, name))])
}

/// A test for a type does not keep a table that is otherwise only read, so the code makes no table.
#[test]
fn a_local_table_whose_type_is_tested_is_not_made() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let (tables, strings, x) = (Tables::new(mc), Strings::new(mc), symbol(mc, "x"));
        let whole = tables.make_enum(from_str(&strings, "whole").unwrap(), None).unwrap();
        let kind = tables.make_variant(whole, from_str(&strings, "whole:one").unwrap(), &[x]).unwrap();
        let other = tables.make_variant(whole, from_str(&strings, "whole:two").unwrap(), &[x]).unwrap();
        let tests = [(Intrinsic::IsTableOfType, kind), (Intrinsic::IsTableOfType, whole), (Intrinsic::IsTableOfType, other), (Intrinsic::VariantIndex, whole)];
        for (test, tested) in tests {
            let made = prim(Intrinsic::MakeShapedTable, vec![Core::Quote(kind.value(mc)), slot(0, false)]);
            let call = prim(test, vec![var(90), Core::Quote(tested.value(mc))]);
            let (_, compiled) = both(mc, &let_(vec![(90, made)], prim(Intrinsic::Gcd, vec![call, local_read(mc, "x")])));
            let compiled = compiled.expect("it compiles");
            assert_eq!(intrinsics_of(&compiled.bytes), (vec!["gci_gcd".to_string()], vec!["gci_gcd".to_string()]), "{test:?}");
        }
    });
}

/// Typed code makes tables of its own types as fast as others: in place, or not at all if only reads use one. The other operation is never replaced by such code,
/// so it raises.
#[test]
fn only_the_checked_operation_makes_a_table_of_a_checked_type() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let (tables, x) = (Tables::new(mc), symbol(mc, "x"));
        let name = from_str(&Strings::new(mc), "point").unwrap();
        let (checked, plain) = (tables.make_checked_type(name, &[x], 0, None).unwrap(), tables.make_type(name, &[x], 0, None).unwrap());
        for (maker, kind, right) in [
            (Intrinsic::MakeCheckedTable, checked, true),
            (Intrinsic::MakeShapedTable, plain, true),
            (Intrinsic::MakeShapedTable, checked, false),
            (Intrinsic::MakeCheckedTable, plain, false),
        ] {
            let made = || prim(maker, vec![Core::Quote(kind.value(mc)), q(7)]);
            let frozen = || prim(Intrinsic::TableFreeze, vec![made()]);
            for (table, freezes) in [(made(), false), (frozen(), true)] {
                let read = let_(vec![(90, table)], prim(Intrinsic::Gcd, vec![local_read(mc, "x"), q(0)]));
                let (_, compiled) = both(mc, &read);
                let compiled = compiled.expect("it compiles");
                let gone = intrinsics_of(&compiled.bytes).0.iter().all(|name| !name.starts_with("gci_make"));
                assert_eq!(gone, right, "{maker:?}, frozen: {freezes}");
                if freezes && right {
                    continue;
                }
                let mut loaded = Loaded::new(mc, &compiled, SLICE);
                let (result, _) = loaded.run_root();
                let expected = if right {
                    Seen::Fixnum(7)
                } else {
                    Seen::Raised("wrong-type")
                };
                assert_eq!(loaded.seen(result), expected, "{maker:?}, frozen: {freezes}");
            }
            // A table that is returned has to be made.
            let (_, compiled) = both(mc, &prim(Intrinsic::MakeVectorOf, vec![made(), made()]));
            let mut loaded = Loaded::new(mc, &compiled.expect("it compiles"), SLICE);
            let (result, _) = loaded.run_root();
            let seen = loaded.seen(result);
            if right {
                assert_eq!(seen, Seen::Vector(vec![Seen::Other("other"), Seen::Other("other")]));
            } else {
                assert_eq!(seen, Seen::Raised("wrong-type"));
            }
        }
    });
}

/// A table that only reads and writes of its keys use is never made, so the code calls no intrinsic but the one that takes the values.
#[test]
fn a_local_table_that_only_reads_and_writes_use_is_not_made() {
    let arena = Arena::new(1 << 26, 0);
    arena.mutate(|mc| {
        let made = prim(Intrinsic::MakeTableOf, vec![Core::Quote(symbol(mc, "x")), slot(0, false), Core::Quote(symbol(mc, "y")), q(2)]);
        let written = prim(Intrinsic::TableSet, vec![var(90), Core::Quote(symbol(mc, "y")), slot(1, false)]);
        let read = prim(Intrinsic::Gcd, vec![local_read(mc, "x"), local_read(mc, "y"), local_read(mc, "absent")]);
        let (_, compiled) = both(mc, &let_(vec![(90, made)], let_(vec![(91, written)], read)));
        let compiled = compiled.expect("it compiles");
        assert_eq!(intrinsics_of(&compiled.bytes), (vec!["gci_gcd".to_string()], vec!["gci_gcd".to_string()]));
    });
}

/// Compiles and runs the expression from `build`. Returns its value and the number of pauses.
fn seen_and_pauses(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> (Seen, u32) {
    Arena::new(1 << 26, 0).mutate(|mc| {
        let (_, compiled) = both(mc, &build(mc));
        let mut loaded = Loaded::new(mc, &compiled.expect("it compiles"), SLICE);
        let (result, pauses) = loaded.run_root();
        (loaded.seen(result), pauses)
    })
}

#[test]
fn unboxed_fixnum_and_float_loops_pause_and_preserve_edge_cases() {
    // 1. Bounded fixnum loop pausing across slices with unboxed I64 counter + Bool comparison.
    let (seen, pauses) = seen_and_pauses(|_| {
        let span = SyntaxSpan::default();
        Core::Loop(
            Var(1),
            vec![(Var(2), q(0))],
            Box::new(when(
                prim(Intrinsic::Lt, vec![var(2), q(50_000)]),
                Core::Continue(Var(1), vec![prim(Intrinsic::Add, vec![var(2), q(1)])], span),
                Core::Break(Var(1), Box::new(var(2)), span),
            )),
        )
    });
    assert_eq!(seen, Seen::Fixnum(50_000));
    assert!(pauses > 0, "bounded fixnum loop should pause");

    // 2. Fixnum overflow near MAX_FIXNUM must NOT falsely unbox; it must produce a bignum (`(res - MAX_FIXNUM) == 3`).
    let (seen, _) = seen_and_pauses(|_| {
        let span = SyntaxSpan::default();
        Core::Loop(
            Var(1),
            vec![(Var(2), q(Value::MAX_FIXNUM - 2)), (Var(3), q(0))],
            Box::new(when(
                prim(Intrinsic::Lt, vec![var(3), q(5)]),
                Core::Continue(Var(1), vec![prim(Intrinsic::Add, vec![var(2), q(1)]), prim(Intrinsic::Add, vec![var(3), q(1)])], span),
                Core::Break(Var(1), Box::new(prim(Intrinsic::Sub, vec![var(2), q(Value::MAX_FIXNUM)])), span),
            )),
        )
    });
    assert_eq!(seen, Seen::Fixnum(3));

    // 3. Mixed I64 counter + F64 accumulator loop (sum 0..10_000 = 49_995_000.0) pausing across slices.
    let (seen, pauses) = seen_and_pauses(|mc| {
        let span = SyntaxSpan::default();
        let zero_f = Core::Quote(Value::flonum(mc, 0.0).unwrap());
        Core::Loop(
            Var(1),
            vec![(Var(2), q(0)), (Var(3), zero_f)],
            Box::new(when(
                prim(Intrinsic::Lt, vec![var(2), q(10_000)]),
                Core::Continue(
                    Var(1),
                    vec![prim(Intrinsic::Add, vec![var(2), q(1)]), prim(Intrinsic::Add, vec![var(3), var(2)])],
                    span,
                ),
                Core::Break(Var(1), Box::new(var(3)), span),
            )),
        )
    });
    assert_eq!(seen, Seen::Flonum(49_995_000.0));
    assert!(pauses > 0, "mixed float loop should pause");

    // 4. TWO out-of-inline-range F64 loop accumulators (`1e300` and `1e-300`) with frequent pauses + moving GC,
    //    exercising both cross-region `edge()` pre-boxing and the boxing before a pause!
    let (seen, pauses) = seen_and_pauses(|mc| {
        let span = SyntaxSpan::default();
        // Multiply `1e75` by a runtime `1` so cp0 doesn't constant-fold `1e300` into a boxed constant.
        let runtime_one = prim(Intrinsic::VectorLength, vec![prim(Intrinsic::MakeVector, vec![q(1), q(0)])]);
        let base = prim(Intrinsic::Mul, vec![Core::Quote(Value::flonum(mc, 1e75).unwrap()), runtime_one]);
        let one_f = Core::Quote(Value::flonum(mc, 1.0).unwrap());
        let sq = prim(Intrinsic::Mul, vec![var(11), var(11)]);
        let big = prim(Intrinsic::Mul, vec![var(12), var(12)]);
        let tiny = prim(Intrinsic::Div, vec![one_f.clone(), var(10)]);
        let_(
            vec![(11, base)],
            let_(
                vec![(12, sq)],
                let_(
                    vec![(10, big)],
                    Core::Loop(
                        Var(1),
                        vec![(Var(2), q(0)), (Var(3), var(10)), (Var(4), tiny)],
                        Box::new(when(
                            prim(Intrinsic::Lt, vec![var(2), q(15_000)]),
                            Core::Continue(
                                Var(1),
                                vec![
                                    prim(Intrinsic::Add, vec![var(2), q(1)]),
                                    prim(Intrinsic::Mul, vec![var(3), one_f.clone()]),
                                    prim(Intrinsic::Mul, vec![var(4), one_f.clone()]),
                                ],
                                span,
                            ),
                            Core::Break(Var(1), Box::new(prim(Intrinsic::Mul, vec![var(3), var(4)])), span),
                        )),
                    ),
                ),
            ),
        )
    });
    assert_eq!(seen, Seen::Flonum(1.0));
    assert!(pauses > 0, "out-of-range dual-f64 loop should pause");

    // 5. Negative zero, infinities, and NaN through unboxed F64 ops.
    let (seen, _) = seen_and_pauses(|mc| {
        let neg_zero = Core::Quote(Value::flonum(mc, -0.0).unwrap());
        let one_f = Core::Quote(Value::flonum(mc, 1.0).unwrap());
        let zero_f = Core::Quote(Value::flonum(mc, 0.0).unwrap());
        // (/ 1.0 (-0.0 + -0.0)) => -inf.0
        let neg_inf = prim(Intrinsic::Div, vec![one_f, prim(Intrinsic::Add, vec![neg_zero.clone(), neg_zero])]);
        // (0.0 / 0.0) => NaN, (= nan nan) => #f
        let nan = prim(Intrinsic::Div, vec![zero_f.clone(), zero_f]);
        let nan_eq = prim(Intrinsic::NumEq, vec![nan.clone(), nan]);
        prim(Intrinsic::Cons, vec![neg_inf, nan_eq])
    });
    assert_eq!(seen, Seen::Pair(Box::new(Seen::Flonum(f64::NEG_INFINITY)), Box::new(Seen::Boolean(false))));

    // 6. Regression (Problem 1): rotating 10 loop variables where the 10th is a symbol must converge and raise `wrong-type`.
    let (seen, _) = seen_and_pauses(|mc| {
        let span = SyntaxSpan::default();
        let mut init = vec![(Var(1), q(0))];
        for i in 0..9u32 {
            init.push((Var(10 + i), q(0)));
        }
        init.push((Var(19), Core::Quote(symbol(mc, "boom"))));
        let mut next = vec![prim(Intrinsic::Add, vec![var(1), q(1)])];
        for i in 1..10u32 {
            next.push(var(10 + i));
        }
        next.push(var(10));
        Core::Loop(
            Var(0),
            init,
            Box::new(when(
                prim(Intrinsic::Lt, vec![var(1), q(9)]),
                Core::Continue(Var(0), next, span),
                Core::Break(Var(0), Box::new(prim(Intrinsic::Add, vec![var(10), q(1)])), span),
            )),
        )
    });
    assert_eq!(seen, Seen::Raised("wrong-type"));

    // 7. Regression (Problem 2): nested `if` inside a loop whose bound widens to MAX_FIXNUM must NOT keep a stale range.
    let (seen, _) = seen_and_pauses(|_| {
        let span = SyntaxSpan::default();
        Core::Loop(
            Var(0),
            vec![(Var(1), q(0)), (Var(2), q(10)), (Var(3), q(0))],
            Box::new(when(
                prim(Intrinsic::Lt, vec![var(3), q(2)]),
                when(
                    prim(Intrinsic::Lt, vec![var(1), var(2)]),
                    Core::Continue(Var(0), vec![q(Value::MAX_FIXNUM), q(Value::MAX_FIXNUM), prim(Intrinsic::Add, vec![var(3), q(1)])], span),
                    Core::Break(
                        Var(0),
                        Box::new(when(
                            prim(Intrinsic::NumEq, vec![var(3), q(1)]),
                            prim(Intrinsic::Sub, vec![prim(Intrinsic::Add, vec![var(1), q(1)]), q(Value::MAX_FIXNUM)]),
                            q(-1),
                        )),
                        span,
                    ),
                ),
                Core::Break(Var(0), Box::new(q(-2)), span),
            )),
        )
    });
    assert_eq!(seen, Seen::Fixnum(1));

    // 8. Regression (Problem 3): a large function (>32 KiB estimated cost so `Flow::cut` splits it into multiple Wasm regions)
    //    with unboxed `I64` and `F64` values live across the cut must compile, validate, load, and return the exact sum.
    let (seen, _) = Arena::new(1 << 26, 0).mutate(|mc| {
        let runtime_one = prim(Intrinsic::VectorLength, vec![prim(Intrinsic::MakeVector, vec![q(1), q(0)])]);
        let mut fresh = 10u32..;
        let mut cur_i = [0u32; 15];
        let mut cur_f = [0u32; 15];
        let mut init = Vec::new();
        for i in 0..15 {
            cur_i[i] = fresh.next().unwrap();
            cur_f[i] = fresh.next().unwrap();
            init.push((cur_i[i], prim(Intrinsic::BitwiseAnd, vec![var(5), q(7)])));
            init.push((cur_f[i], prim(Intrinsic::Add, vec![Core::Quote(Value::flonum(mc, i as f64).unwrap()), var(5)])));
        }
        let mut steps = Vec::new();
        for step in 0..220usize {
            let slot_i = step % 15;
            let dst = fresh.next().unwrap();
            let rhs = if step % 2 == 0 {
                let prev = cur_i[slot_i];
                cur_i[slot_i] = dst;
                prim(Intrinsic::BitwiseAnd, vec![prim(Intrinsic::Add, vec![var(prev), q(1)]), q(1023)])
            } else {
                let prev = cur_f[slot_i];
                cur_f[slot_i] = dst;
                prim(Intrinsic::Add, vec![var(prev), Core::Quote(Value::flonum(mc, 0.5).unwrap())])
            };
            steps.push((dst, rhs));
        }
        let mut body = Core::Quote(Value::flonum(mc, 0.0).unwrap());
        for i in 0..15 {
            body = prim(Intrinsic::Add, vec![body, var(cur_f[i])]);
            body = prim(Intrinsic::Add, vec![body, var(cur_i[i])]);
        }
        for (dst, rhs) in steps.into_iter().rev() {
            body = let_(vec![(dst, rhs)], body);
        }
        let core = let_(vec![(5, runtime_one)], let_(init, body));
        let (_, compiled) = both(mc, &core);
        let compiled = compiled.expect("large unboxed function compiles across cuts");
        // Verify Flow::cut actually split the function into multiple region functions!
        let mut funcs = 0usize;
        for payload in wasmparser::Parser::new(0).parse_all(&compiled.bytes) {
            if let Ok(wasmparser::Payload::CodeSectionEntry(_)) = payload {
                funcs += 1;
            }
        }
        assert!(funcs >= 6, "expected multiple cut regions, got {funcs} code entries");
        let mut loaded = Loaded::new(mc, &compiled, SLICE);
        let (result, pauses) = loaded.run_root();
        (loaded.seen(result), pauses)
    });
    // 15 fixnums starting at 1 + 110 increments = 125; 15 flonums starting at 1.0..=15.0 (sum 120.0) + 110 * 0.5 (55.0) = 175.0 -> total 300.0.
    assert_eq!(seen, Seen::Flonum(300.0));
}

/// A loop on numbers that the compiler does not know:
/// `(let it ((i 0) (x 1.0)) (if (= i count) x (it (+ i 1) (+ (* x 0.5) factor))))`.
struct HalvingLoop {
    /// The square of a number whose word holds it.
    factor: f64,
    count: usize,
    /// Whether the count is a flonum.
    inexact: bool,
}

impl HalvingLoop {
    /// Returns an expression for `value` that the compiler cannot see through.
    fn hidden<'gc>(value: Core<'gc>) -> Core<'gc> {
        prim(Intrinsic::VectorRef, vec![prim(Intrinsic::MakeVector, vec![q(1), value]), q(0)])
    }

    fn core<'gc>(&self, mc: &Mutation<'gc>) -> Core<'gc> {
        let span = SyntaxSpan::default();
        let mut count = q(self.count as i64);
        if self.inexact {
            count = Core::Quote(Value::flonum(mc, self.count as f64).unwrap());
        }
        let root = Self::hidden(Core::Quote(Value::flonum(mc, self.factor.sqrt()).unwrap()));
        let half = Core::Quote(Value::flonum(mc, 0.5).unwrap());
        let next = prim(Intrinsic::Add, vec![prim(Intrinsic::Mul, vec![var(3), half]), var(10)]);
        let body = when(
            prim(Intrinsic::NumEq, vec![var(2), var(11)]),
            Core::Break(Var(1), Box::new(var(3)), span),
            Core::Continue(Var(1), vec![prim(Intrinsic::Add, vec![var(2), q(1)]), next], span),
        );
        let start = vec![(Var(2), q(0)), (Var(3), Core::Quote(Value::flonum(mc, 1.0).unwrap()))];
        let numbers = vec![(10, prim(Intrinsic::Mul, vec![var(12), var(12)])), (11, Self::hidden(count))];
        let_(vec![(12, root)], let_(numbers, Core::Loop(Var(1), start, Box::new(body))))
    }

    /// Runs the loop and checks its result, and whether it pauses.
    fn check(&self, pauses_expected: bool) {
        let mut expected = 1.0;
        for _ in 0..self.count {
            expected = expected * 0.5 + self.factor;
        }
        Arena::new(1 << 26, 0).mutate(|mc| {
            let (_, compiled) = both(mc, &self.core(mc));
            let mut loaded = Loaded::new(mc, &compiled.expect("it compiles"), SLICE);
            let (result, pauses) = loaded.run_root();
            assert_eq!(pauses > 0, pauses_expected, "{} rounds with {}", self.count, self.factor);
            assert_eq!(loaded.seen(result), Seen::Flonum(expected), "{} rounds with {}", self.count, self.factor);
        });
    }
}

#[test]
fn copies_of_loops_keep_their_unboxed_numbers_through_pauses() {
    HalvingLoop { factor: 0.25, count: 0, inexact: false }.check(false);
    HalvingLoop { factor: 0.25, count: 5, inexact: false }.check(false);
    HalvingLoop { factor: 0.5625, count: 40_000, inexact: false }.check(true);
    // The words of these flonums cannot hold their numbers. In the first loop only `x` grows that large. In the second one the factor is too large as well,
    // so the loop runs as it was.
    HalvingLoop { factor: 2f64.powi(254), count: 40_000, inexact: false }.check(true);
    HalvingLoop { factor: 2f64.powi(400), count: 40_000, inexact: false }.check(true);
    // The test for the end is `=`, so a flonum can be the count.
    HalvingLoop { factor: 0.25, count: 6, inexact: true }.check(false);
}
