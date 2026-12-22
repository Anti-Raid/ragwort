use std::sync::OnceLock;

use ragwort_wasm_engine::layout::{
    BOX, COMPILER_OPTIONS_NO_LIMIT, FIXNUM_MASK, IMMUTABLE_VECTOR, INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, PAIR, STRUCT,
    STRUCT_KIND_OFFSET, TYPE_MASK, TYPE_SHIFT, VALUE_NULL, VALUE_TRUE, VECTOR, WINDOW_BASE, WINDOW_END,
};
use ragwort_wasm_engine::Engine;
use ragwort_wasm_host_old::{HostDispatch, Loaded, WasmHandle, WasmRuntime, WasmSession};
use ragwort_wasm_wasmtime::Wasmtime;

use super::*;
use crate::Kind;
use crate::objects::{self, Pair, Struct, Vector};

type Module = <Wasmtime as Engine>::Module;

/// Fuel enough for every test.
const FUEL: u64 = 1 << 32;

/// Starts the runtime that the tests share the code of: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names.
fn runtime(heap: u32) -> WasmRuntime<Wasmtime> {
    static SHARED: OnceLock<(Wasmtime, Module)> = OnceLock::new();
    let (engine, module) = SHARED.get_or_init(|| {
        let shipped = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");
        let path = std::env::var_os("RAGWORT_TEST_RUNTIME").unwrap_or_else(|| shipped.into());
        let bytes = std::fs::read(&path).unwrap_or_else(|error| panic!("the runtime asset {path:?}: {error}"));
        let engine = Wasmtime::new().expect("the engine starts");
        let module = engine.load(&bytes).expect("the runtime compiles");
        (engine, module)
    });
    WasmRuntime::with_module(engine, module, heap, HostDispatch::NONE).expect("the runtime starts")
}

/// Runs `source` and returns its last value.
fn run(runtime: &mut WasmRuntime<Wasmtime>, source: &str) -> WasmHandle {
    let libraries = runtime.make_libraries().expect("a table of libraries");
    match runtime.load_source("main", &[("main", source)], &libraries, &[], FUEL).expect("the load runs") {
        Loaded::Ran { last, .. } => last,
        Loaded::Raised { message, .. } => panic!("a form raised: {message}"),
        Loaded::Failed { message, .. } => panic!("the source does not load: {message}"),
    }
}

fn host<'s>(session: &'s mut WasmSession<'_, '_, Wasmtime>) -> BaseHost<'s> {
    let addresses = Addresses::read(session.instance()).expect("the addresses");
    BaseHost::new(session.instance(), addresses)
}

/// Returns the value that `handle` holds.
fn held(session: &mut WasmSession<'_, '_, Wasmtime>, handle: &WasmHandle) -> Word {
    use ragwort_embedding_host::host::HostCx;
    Word::from_bits(session.with_cx(|cx| cx.root_value(handle).map(|value| value.bits())).expect("the value"))
}

fn fixnum(number: i64) -> Word {
    Word::from_bits((number as u64) << FIXNUM_MASK.trailing_ones())
}

/// Reads `value`, which must be a `T`.
fn object<T: InlineObj>(value: GcRef<'_>) -> Cells<'_, T> {
    value.view_cells::<T>().expect("sound memory").expect("an object of the type")
}

/// Returns the items of the vector `value`.
fn items(value: GcRef<'_>) -> Vec<Word> {
    let vector = object::<Vector>(value);
    let mut words = Vec::new();
    for index in 0..vector.len() {
        words.push(vector.item(index).expect("an item").word());
    }
    assert!(vector.item(vector.len()).is_none(), "a read past the end");
    words
}

#[test]
fn slots_are_pushed_read_and_popped_in_order() {
    let mut runtime = runtime(16 << 20);
    runtime
        .step(|session| {
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            host.push_args(&[fixnum(1), fixnum(2)]).expect("room");
            host.push_args(&[]).expect("room");
            host.push_args(&[fixnum(3)]).expect("room");
            assert_eq!(host.stack_top(), Ok(start.above(3)));
            for index in 0..3 {
                assert_eq!(host.slot(start.above(index)).expect("a slot").word(), fixnum(i64::from(index) + 1));
            }
            assert_eq!(host.slot(start.above(3)).err(), Some(Fault::OutOfRange));
            host.pop_args(2).expect("two slots");
            assert_eq!(host.stack_top(), Ok(start.above(1)));
            assert_eq!(host.slot(start.above(1)).err(), Some(Fault::OutOfRange));
            host.pop_args(1).expect("one slot");
            assert_eq!(host.pop_args(start.index() + 1), Err(Fault::Malformed));
            assert_eq!(host.stack_top(), Ok(start));
        })
        .expect("a step");
}

#[test]
fn a_push_grows_the_stack_and_keeps_what_is_on_it() {
    let mut runtime = runtime(16 << 20);
    runtime
        .step(|session| {
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            let mut words = Vec::new();
            for number in 0..100_000 {
                words.push(fixnum(number));
            }
            host.push_args(&[fixnum(-7)]).expect("room");
            host.push_args(&words).expect("the stack grows");
            assert_eq!(host.slot(start).expect("a slot").word(), fixnum(-7));
            for index in [0, 1, 50_000, 99_999] {
                assert_eq!(host.slot(start.above(1 + index)).expect("a slot").word(), fixnum(i64::from(index)));
            }
            host.pop_args(100_001).expect("the slots");
            assert_eq!(host.stack_top(), Ok(start));
        })
        .expect("a step");
}

#[test]
fn a_push_past_the_budget_fails_and_pushes_nothing() {
    let mut runtime = runtime(2 << 20);
    runtime
        .step(|session| {
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            assert_eq!(host.push_args(&vec![fixnum(0); 1 << 20]), Err(Fault::OutOfMemory));
            assert_eq!(host.stack_top(), Ok(start));
            host.push_args(&[fixnum(1)]).expect("room for one");
            host.pop_args(1).expect("one slot");
        })
        .expect("a step");
}

#[test]
fn a_collection_keeps_a_pushed_object() {
    let mut runtime = runtime(16 << 20);
    runtime
        .step(|session| {
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            for number in 0..100 {
                let vector = host.call_value(Export::MakeVector, &[50, fixnum(number).bits()]).expect("a vector");
                host.push_args(&[vector]).expect("room");
                // Garbage, which reuses the memory of any vector that the collection freed.
                host.call_value(Export::MakeVector, &[50, VALUE_NULL]).expect("a vector");
                host.call_status(Export::CollectInStep, &[]).expect("a collection");
            }
            for number in 0..100 {
                let vector = host.slot(start.above(number)).expect("a slot");
                assert_eq!(items(vector), vec![fixnum(i64::from(number)); 50]);
            }
            host.pop_args(100).expect("the slots");
        })
        .expect("a step");
}

#[test]
fn objects_are_read_in_place() {
    let mut runtime = runtime(16 << 20);
    let source = "(struct point (x y))
        (rg/intr vector (rg/intr cons 1 2) (rg/intr box 3) (rg/intr vector 4 5 6) '#(7 8) (point 9 #t) (rg/intr vector)
            \"a string of the arena\" 10)";
    let last = run(&mut runtime, source);
    runtime
        .step(|session| {
            let made = held(session, &last);
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            host.push_args(&[made]).expect("room");
            let all = host.view_cells::<Vector>(start).expect("sound memory").expect("a vector");
            assert_eq!(all.len(), 8);
            let mut values = Vec::new();
            for index in 0..all.len() {
                values.push(all.item(index).expect("an item"));
            }
            let pair = object::<Pair>(values[0]);
            assert_eq!((pair.head().word(), pair.tail().word(), pair.length()), (fixnum(1), fixnum(2), 0));
            assert_eq!(object::<objects::Box>(values[1]).value().word(), fixnum(3));
            assert_eq!(items(values[2]), [fixnum(4), fixnum(5), fixnum(6)]);
            assert_eq!(items(values[3]), [fixnum(7), fixnum(8)]);
            let point = object::<Struct>(values[4]);
            assert_eq!((point.len(), point.is_empty()), (2, false));
            assert_eq!(point.item(0).expect("a field").word(), fixnum(9));
            assert_eq!(point.item(1).expect("a field").word(), Word::from_bits(VALUE_TRUE));
            assert!(point.item(2).is_none());
            // The struct's type is a reference of the runtime's own, and holds the number of fields as plain data.
            let kind = point.kind().expect("sound memory").expect("a struct has a type");
            assert_eq!((kind.fields(), kind.len()), (2, 0));
            assert_eq!(items(kind.names()).len(), 2);
            assert!(values[5].view_cells::<Vector>().expect("sound memory").expect("a vector").is_empty());
            for other in [values[0], values[1], values[4], values[6], values[7]] {
                assert!(other.view_cells::<Vector>().expect("sound memory").is_none(), "{other:?} is no vector");
            }
            for other in [values[1], values[2], values[3], values[4], values[6], values[7]] {
                assert!(other.view_cells::<Pair>().expect("sound memory").is_none(), "{other:?} is no pair");
            }
            assert!(host.view_cells::<Struct>(start).expect("sound memory").is_none());
            host.pop_args(1).expect("one slot");
        })
        .expect("a step");
}

/// Sources of values, with the kind of each. Only a host makes a [`Kind::External`], and no program gets a [`Kind::Object`].
const KINDS: [(&str, Kind); 39] = [
    ("1", Kind::Number),
    ("-1", Kind::Number),
    ("1.5", Kind::Number),
    ("1e300", Kind::Number),
    ("(rg/intr expt 2 100)", Kind::Number),
    ("1/2", Kind::Number),
    ("\"\"", Kind::String),
    ("\"short\"", Kind::String),
    ("\"a string that is too long for a value word\"", Kind::String),
    ("(rg/intr cons 1 2)", Kind::Pair),
    ("'()", Kind::Null),
    ("'a", Kind::Symbol),
    ("(rg/intr gensym)", Kind::Symbol),
    ("#t", Kind::Boolean),
    ("#f", Kind::Boolean),
    ("{'a 1}", Kind::Table),
    ("(rg/intr make-table)", Kind::Table),
    ("(rg/intr vector 1)", Kind::Vector),
    ("'#(1 2)", Kind::Vector),
    ("(lambda (x) x)", Kind::Procedure),
    ("(case-lambda [(x) x] [(x y) y])", Kind::Procedure),
    ("(rg/intr call/cc (lambda (k) k))", Kind::Procedure),
    ("'#:k", Kind::Keyword),
    ("#\\a", Kind::Char),
    ("(rg/intr void)", Kind::Void),
    ("#nil", Kind::Nil),
    ("#none", Kind::None),
    ("(point 1)", Kind::Struct),
    ("(rg/intr make-bytevector 1 0)", Kind::Bytevector),
    ("(rg/intr make-error \"message\")", Kind::Error),
    ("(rg/intr make-coroutine (lambda (x) x))", Kind::Coroutine),
    ("(rg/intr box 1)", Kind::Box),
    ("struct:point", Kind::StructType),
    ("(rg/intr string-cursor-start \"abc\")", Kind::StringCursor),
    ("(rg/intr make-string-builder 0)", Kind::StringBuilder),
    ("(rg/intr make-string-buffer 0)", Kind::StringBuffer),
    ("(syntax a)", Kind::Syntax),
    ("(rg/intr make-weak (rg/intr box 1))", Kind::Weak),
    ("(rg/intr make-ephemeron-table)", Kind::EphemeronTable),
];

#[test]
fn a_value_has_the_kind_that_type_of_names() {
    let mut runtime = runtime(16 << 20);
    // A vector for each source: the value, and whether `type-of` gives the expected name.
    let mut source = "(struct point (x))\n(define (same? value name) (rg/intr eq? (rg/intr type-of value) name))\n".to_string();
    source.push_str("(define (row value name) (rg/intr vector value (same? value name)))\n(rg/intr vector");
    for (value, kind) in KINDS {
        source.push_str(&format!("\n  (row {value} '{})", kind.name()));
    }
    source.push(')');
    let last = run(&mut runtime, &source);
    let mut missing = std::collections::HashSet::from(Kind::ALL);
    runtime
        .step(|session| {
            let made = held(session, &last);
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            host.push_args(&[made]).expect("room");
            let rows = host.view_cells::<Vector>(start).expect("sound memory").expect("a vector");
            assert_eq!(rows.len(), KINDS.len());
            for (index, (value, kind)) in KINDS.into_iter().enumerate() {
                let row = object::<Vector>(rows.item(index).expect("a row"));
                assert_eq!(row.item(0).expect("the value").kind(), kind, "{value}");
                assert_eq!(row.item(1).expect("the answer").word(), Word::from_bits(VALUE_TRUE), "type-of {value}");
                missing.remove(&kind);
            }
            host.pop_args(1).expect("one slot");
        })
        .expect("a step");
    assert_eq!(missing, std::collections::HashSet::from([Kind::External, Kind::Object]), "kinds without a source");
}

#[test]
fn a_host_s_own_values_and_the_runtime_s_objects_have_a_kind() {
    use ragwort_common_shared::ExternalKind;
    use ragwort_embedding_host::host::HostCx;
    static KIND: ExternalKind<u32> = ExternalKind::by_identity("number of the host");
    let mut runtime = runtime(16 << 20);
    runtime
        .step(|session| {
            let made = session.with_cx(|cx| {
                let external = cx.external(&KIND, 7, 0)?.bits();
                let name = cx.symbol("x")?;
                let name = cx.symbol_value(name);
                let shape = cx.shape(&[name])?;
                Ok::<_, Fault>([external, cx.shape_value(shape).bits()])
            });
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            host.push_args(&made.expect("two objects").map(Word::from_bits)).expect("room");
            assert_eq!(host.slot(start).expect("a slot").kind(), Kind::External);
            assert_eq!(host.slot(start.above(1)).expect("a slot").kind(), Kind::Object);
            host.pop_args(2).expect("two slots");
        })
        .expect("a step");
}

#[test]
fn a_list_knows_its_length_and_a_table_its_entries() {
    let mut runtime = runtime(16 << 20);
    let last = run(&mut runtime, "(rg/intr vector (rg/intr cons 1 (rg/intr cons 2 '())) {'a 1 'b 2})");
    runtime
        .step(|session| {
            let made = held(session, &last);
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            host.push_args(&[made]).expect("room");
            let all = host.view_cells::<Vector>(start).expect("sound memory").expect("a vector");
            let list = object::<Pair>(all.item(0).expect("the list"));
            assert_eq!((list.length(), object::<Pair>(list.tail()).length()), (2, 1));
            let table = all.item(1).expect("the table");
            let shape = match table.view_cells::<objects::TableRecord>().expect("sound memory") {
                Some(record) => record.shape(),
                None => object::<objects::Table>(table).shape(),
            };
            assert_eq!(shape.expect("sound memory").expect("a literal has a shape").count(), 2);
            host.pop_args(1).expect("one slot");
        })
        .expect("a step");
}

#[test]
fn a_failed_call_gives_the_fault_of_its_status() {
    let mut runtime = runtime(16 << 20);
    runtime
        .step(|session| {
            let mut host = host(session);
            assert_eq!(host.call_value(Export::Car, &[fixnum(1).bits()]), Err(Fault::WrongType));
            let vector = host.call_value(Export::MakeVector, &[2, VALUE_NULL]).expect("a vector").bits();
            assert_eq!(host.call_value(Export::VectorRef, &[vector, 2]), Err(Fault::OutOfRange));
            assert_eq!(host.call_status(Export::VectorSet, &[vector, 2, VALUE_NULL]), Err(Fault::OutOfRange));
            assert_eq!(host.call_status(Export::VectorSet, &[vector, 1, VALUE_NULL]), Ok(0));
        })
        .expect("a step");
}

/// A runtime of plain memory, which a test breaks. Its stack never grows.
struct Broken {
    memory: Vec<u8>,
}

/// Where [`Broken`] keeps its window, its stack of two slots and its heap.
const ADDRESSES: Addresses =
    Addresses { stack_window: 0, alloc_window: 0, root_window: 0, compiler_options: 0, host_text: 0, last_error: 60, heap_base: 128 };
const STACK: u32 = 64;

impl Broken {
    /// Its stack holds a reference to an object of `layout` at the heap base, whose header says that it has `items` items.
    fn new(layout: crate::ObjectType, items: u64) -> Self {
        let mut broken = Self { memory: vec![0; 256] };
        broken.half(WINDOW_BASE, STACK);
        broken.half(WINDOW_END, STACK + 16);
        broken.half(WINDOW_SP, STACK + 8);
        broken.word(STACK, layout.reference_bits());
        broken.word(ADDRESSES.heap_base, items << LENGTH_SHIFT | u64::from(layout.number));
        broken
    }

    fn half(&mut self, address: u32, value: u32) {
        self.write(address, &value.to_le_bytes()).expect("an address in memory");
    }

    fn word(&mut self, address: u32, value: u64) {
        self.write(address, &value.to_le_bytes()).expect("an address in memory");
    }

    /// Reads the object on the stack, and returns whether it is a `T`.
    fn is_a<T: InlineObj>(&mut self) -> Result<bool, Fault> {
        let host = BaseHost::new(self, ADDRESSES);
        Ok(host.view_cells::<T>(Slot::new(0))?.is_some())
    }

    /// Returns the length of the vector on the stack.
    fn len(&mut self) -> Result<Option<usize>, Fault> {
        let host = BaseHost::new(self, ADDRESSES);
        let vector = host.view_cells::<Vector>(Slot::new(0))?;
        Ok(vector.map(|vector| vector.len()))
    }
}

impl Access for Broken {
    fn memory(&self) -> Result<&[u8], Trap> {
        Ok(&self.memory)
    }

    fn memory_mut(&mut self) -> Result<&mut [u8], Trap> {
        Ok(&mut self.memory)
    }

    fn call(&mut self, export: Export, _args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        match export {
            Export::StackGrow => results[0] = 0,
            Export::Collect => return Err(Trap::out_of_fuel("the engine's fuel")),
            _ => return Err(Trap::other("the runtime broke")),
        }
        Ok(())
    }

    fn trapped(&self) -> Option<&str> {
        None
    }
}

#[test]
fn the_runtime_s_records_are_read_in_place() {
    let mut runtime = runtime(16 << 20);
    runtime
        .step(|session| {
            let mut host = host(session);
            let start = host.stack_top().expect("the top");
            // A pair takes four words from the bump-allocation window, or moves the window to other free space.
            let mut moved = 0;
            for number in 0..100 {
                let before = host.view_record::<records::Alloc>().expect("the window");
                let (cursor, end, young) = (before.cursor(), before.end(), before.young());
                assert!(cursor <= end);
                let pair = host.call_value(Export::Cons, &[fixnum(number).bits(), VALUE_NULL]).expect("room");
                let after = host.view_record::<records::Alloc>().expect("the window");
                if end - cursor >= 4 {
                    let at = (pair.bits() >> INDEX_SHIFT & INDEX_MASK) as u32;
                    assert_eq!((at, after.cursor(), after.end(), after.young()), (cursor, cursor + 4, end, young + 32));
                    moved += 1;
                }
            }
            assert!(moved > 50, "only {moved} pairs came from the window");

            host.push_args(&[fixnum(5)]).expect("room");
            let window = host.view_record::<records::Window>().expect("the stack window");
            assert_eq!((window.sp() - window.base()) / 8, start.index() + 1);
            assert!(window.sp() <= window.end());
            host.pop_args(1).expect("one slot");

            let options = host.view_record::<records::CompilerOptions>().expect("the options");
            assert_eq!(options.own_inline_limit(), COMPILER_OPTIONS_NO_LIMIT);
            assert_ne!(options.passes(), 0);

            // The root slots are words of the heap's memory, so the record gives an address inside it.
            let roots = host.view_record::<records::Roots>().expect("the roots");
            assert!(roots.len() > 0 && roots.base() % 8 == 0);
        })
        .expect("a step");
}

#[test]
fn a_record_s_fields_are_at_their_offsets() {
    let mut broken = Broken::new(PAIR, 0);
    // An exchange record of 112 bytes: every word holds its own number.
    for word in 0..14 {
        broken.word(128 + 8 * word, u64::from(word) + 100);
    }
    let host = BaseHost::new(&mut broken, ADDRESSES);
    let exchange = host.view_record_at::<records::HostObjectExchange>(128).expect("the record");
    let result = exchange.result().expect("a part of the record");
    assert_eq!((result.tag(), result.bits(), result.extra(), result.text_len()), (108, 109, 110, 111));
    assert_eq!(exchange.key().expect("a part of the record").tag(), 100);
    assert_eq!((exchange.buffer_address(), exchange.buffer_capacity()), (112, 113));
    let cell = host.view_record_at::<records::HintCell>(128).expect("the record");
    assert_eq!((cell.key().word(), cell.shape(), cell.position()), (Word::from_bits(100), 101, 102));

    // The memory has 256 bytes.
    assert!(host.view_record_at::<records::HostObjectExchange>(144).is_ok());
    assert_eq!(host.view_record_at::<records::HostObjectExchange>(145).err(), Some(Fault::Malformed));
    assert_eq!(host.view_record_at::<records::HostText>(u32::MAX).err(), Some(Fault::Malformed));
}

#[test]
fn an_object_that_breaks_its_layout_is_a_fault() {
    assert_eq!(Broken::new(VECTOR, 15).len(), Ok(Some(15)));
    assert_eq!(Broken::new(VECTOR, 16).len(), Err(Fault::Malformed));
    assert_eq!(Broken::new(VECTOR, u64::from(u32::MAX)).len(), Err(Fault::Malformed));
    assert_eq!(Broken::new(PAIR, 0).is_a::<Pair>(), Ok(true));
    assert_eq!(Broken::new(BOX, 0).is_a::<objects::Box>(), Ok(true));
    // The header is of another type than the reference says.
    for layout in [PAIR, STRUCT, VECTOR, IMMUTABLE_VECTOR] {
        let mut broken = Broken::new(layout, 1);
        broken.word(ADDRESSES.heap_base, 1 << LENGTH_SHIFT | u64::from(layout.number ^ 1) & TYPE_MASK);
        assert_eq!(broken.is_a::<Pair>().and(broken.is_a::<Struct>()).and(broken.is_a::<Vector>()), Err(Fault::Malformed));
    }
    // The object is past the end of memory.
    let mut broken = Broken::new(VECTOR, 0);
    broken.word(STACK, u64::from(VECTOR.number) << TYPE_SHIFT | VECTOR.reference_bits() | INDEX_MASK << INDEX_SHIFT);
    assert_eq!(broken.len(), Err(Fault::Malformed));
}

#[test]
fn a_reference_of_the_runtime_to_an_object_of_another_type_is_a_fault() {
    let mut broken = Broken::new(STRUCT, 0);
    let host = BaseHost::new(&mut broken, ADDRESSES);
    let object = host.view_cells::<Struct>(Slot::new(0)).expect("sound memory").expect("a struct");
    assert!(object.kind().expect("no reference").is_none());
    // Word 4 of the heap is a header of type 0, a boxed flonum.
    broken.word(ADDRESSES.heap_base + STRUCT_KIND_OFFSET, 4);
    let host = BaseHost::new(&mut broken, ADDRESSES);
    let object = host.view_cells::<Struct>(Slot::new(0)).expect("sound memory").expect("a struct");
    assert_eq!(object.kind().err(), Some(Fault::Malformed));
}

#[test]
fn a_broken_stack_window_is_a_fault() {
    for (field, value) in [(WINDOW_SP, STACK - 8), (WINDOW_SP, STACK + 24), (WINDOW_SP, STACK + 4), (WINDOW_BASE, STACK + 16)] {
        let mut broken = Broken::new(PAIR, 0);
        broken.half(field, value);
        let mut host = BaseHost::new(&mut broken, ADDRESSES);
        assert_eq!(host.stack_top(), Err(Fault::Malformed));
        assert_eq!(host.push_args(&[fixnum(1)]), Err(Fault::Malformed));
        assert_eq!(host.pop_args(0), Err(Fault::Malformed));
    }
    // The stack lies past the end of memory.
    let mut broken = Broken::new(PAIR, 0);
    broken.half(WINDOW_BASE, 1 << 20);
    broken.half(WINDOW_SP, (1 << 20) + 8);
    broken.half(WINDOW_END, (1 << 20) + 16);
    let mut host = BaseHost::new(&mut broken, ADDRESSES);
    assert_eq!(host.slot(Slot::new(0)).err(), Some(Fault::Malformed));
    assert_eq!(host.push_args(&[fixnum(1)]), Err(Fault::Malformed));
}

#[test]
fn a_growth_that_gives_no_room_and_a_trap_are_faults() {
    let mut broken = Broken::new(PAIR, 0);
    let mut host = BaseHost::new(&mut broken, ADDRESSES);
    assert_eq!(host.push_args(&[fixnum(1), fixnum(2)]), Err(Fault::Malformed));
    assert_eq!(host.stack_top(), Ok(Slot::new(1)));
    assert_eq!(host.call(Export::Car, &[0]), Err(Fault::Malformed));
    assert_eq!(host.call(Export::Collect, &[]), Err(Fault::OutOfFuel));
}
