use ragwort_wasm_engine::layout::{
    BOX, COMPILER_OPTIONS_NO_LIMIT, IMMUTABLE_VECTOR, INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, PAIR, TABLE_RECORD,
    TABLE_RECORD_SHAPE_OFFSET, TYPE_MASK, TYPE_SHIFT, VALUE_NULL, VALUE_TRUE, VECTOR, WINDOW_BASE, WINDOW_END, WINDOW_SP,
};

use super::*;
use crate::host::Loaded;
use crate::host::base::Kind;
use crate::host::base::objects::{self, Pair, TableRecord, Vector};
use crate::host::support::{fixnum, run, runtime};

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
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.stack_top().expect("the top");
    assert_eq!(host.push_args(&[fixnum(1), fixnum(2)]), Ok(start));
    assert_eq!(host.push_args(&[]), Ok(start.above(2)));
    assert_eq!(host.push_args(&[fixnum(3)]), Ok(start.above(2)));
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
}

#[test]
fn a_call_pushes_its_arguments_and_spends_one_unit_of_work() {
    let mut runtime = runtime(16 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.stack_top().expect("the top");
    // The last call does not fit the stack segment, and growing it costs work of its own.
    let many: Vec<u64> = (0..50_000).map(|number| fixnum(number).bits()).collect();
    for count in [0, 1, 8, many.len()] {
        let work = host.work_left().expect("the work");
        assert_eq!(host.push_call(&many[..count], 1), Ok(start));
        let spent = work - host.work_left().expect("the work");
        if count < many.len() {
            assert_eq!(spent, 1, "{count} arguments");
        } else {
            assert!(spent > 1, "{spent}");
        }
        assert_eq!(host.stack_top(), Ok(start.above(count as u32)));
        for index in 0..count as u32 {
            assert_eq!(host.slot(start.above(index)).expect("a slot").word(), fixnum(i64::from(index)));
        }
        host.pop_to(start).expect("the slots");
    }
    host.spend_work(host.work_left().expect("the work")).expect("the rest");
    assert_eq!(host.push_call(&many[..2], 1), Err(Fault::OutOfFuel));
    assert_eq!(host.enter_call().err(), Some(Fault::OutOfFuel));
    assert_eq!(host.push_call(&many[..2], 0), Ok(start));
    host.pop_to(start).expect("the slots");
    assert_eq!((host.stack_top(), host.work_left()), (Ok(start), Ok(0)));
}

#[test]
fn slots_in_place_are_those_in_use() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let first = host.push_args(&[1, 2, 3].map(fixnum)).expect("room");
    let (_, slots) = host.slots_in_place(first, 3).expect("the slots");
    assert_eq!(slots, [1, 2, 3].map(|number| fixnum(number).bits().to_le_bytes()));
    assert!(host.slots_in_place(first.above(3), 0).expect("no slots").1.is_empty());
    for (first, count) in [(first, 4), (first.above(3), 1), (first, u32::MAX), (Slot::new(u32::MAX), 1)] {
        assert_eq!(host.slots_in_place(first, count).err(), Some(Fault::OutOfRange), "{count} from {first:?}");
    }
}

#[test]
fn a_result_takes_the_place_of_the_slots_of_a_call() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.push_args(&[fixnum(1), fixnum(2), fixnum(3), fixnum(4)]).expect("room");
    let top = start.above(4);
    assert_eq!(host.pop_result(start, top), Err(Fault::OutOfRange));
    assert_eq!(host.pop_result(top.above(1), start), Err(Fault::OutOfRange));
    assert_eq!(host.set_top(top.above(1), fixnum(9)), Err(Fault::OutOfRange));
    assert_eq!(host.move_to_top(start, top), Err(Fault::OutOfRange));
    assert_eq!(host.move_to_top(start.above(2), start), Err(Fault::OutOfRange));
    assert_eq!(host.stack_top(), Ok(top));
    // A result may be below the popped slots, and an empty call pops none.
    assert_eq!((host.pop_result(top, start), host.stack_top()), (Ok(fixnum(1)), Ok(top)));
    assert_eq!((host.pop_result(start.above(2), start.above(3)), host.stack_top()), (Ok(fixnum(4)), Ok(start.above(2))));
    assert_eq!((host.set_top(start.above(2), fixnum(5)), host.stack_top()), (Ok(()), Ok(start.above(3))));
    assert_eq!((host.move_to_top(start.above(1), start.above(2)), host.stack_top()), (Ok(fixnum(5)), Ok(start.above(2))));
    assert_eq!(host.slot(start.above(1)).expect("a slot").word(), fixnum(5));
    assert_eq!((host.set_top(start, fixnum(6)), host.stack_top()), (Ok(()), Ok(start.above(1))));
    assert_eq!(host.slot(start).expect("a slot").word(), fixnum(6));
    // Fills the segment: there is no room above its last slot.
    let mut next = start.above(1);
    while host.set_top(next, fixnum(7)).is_ok() {
        next = next.above(1);
    }
    assert_eq!((host.set_top(next, fixnum(7)), host.stack_top()), (Err(Fault::OutOfRange), Ok(next)));
    assert_eq!(host.push_args(&[fixnum(8)]), Ok(next));
    host.pop_to(start).expect("the slots");
}

#[test]
fn slots_are_read_in_the_order_that_the_host_lists_them() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.push_args(&[fixnum(1), fixnum(2), fixnum(3)]).expect("room");
    let mut words = [fixnum(0); 4];
    let slots = [start.above(2), start, start, start.above(1)];
    assert_eq!((host.read_slots(&slots, &mut words), words), (Ok(()), [3, 1, 1, 2].map(fixnum)));
    assert_eq!(host.read_slots(&[], &mut []), Ok(()));
    assert_eq!(host.read_slots(&[start, start.above(3)], &mut words), Err(Fault::OutOfRange));
    assert_eq!(host.stack_top(), Ok(start.above(3)));
}

#[test]
fn a_push_grows_the_stack_and_keeps_what_is_on_it() {
    let mut runtime = runtime(16 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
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
}

#[test]
fn a_slot_is_pushed_again_and_stays_as_it_is() {
    let mut runtime = runtime(16 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.push_args(&[fixnum(1), fixnum(2)]).expect("room");
    assert_eq!(host.push_slot(start), Ok(start.above(2)));
    for (index, number) in [1, 2, 1].into_iter().enumerate() {
        assert_eq!(host.slot(start.above(index as u32)).expect("a slot").word(), fixnum(number));
    }
    assert_eq!(host.push_slot(start.above(3)), Err(Fault::OutOfRange));
    assert_eq!(host.stack_top(), Ok(start.above(3)));
    // The copies fill the segment, so the stack grows meanwhile.
    for index in 3..50_000 {
        assert_eq!(host.push_slot(start.above(1)), Ok(start.above(index)));
    }
    assert_eq!(host.slot(start.above(49_999)).expect("a slot").word(), fixnum(2));
    host.pop_args(50_000).expect("the slots");
}

#[test]
fn a_push_past_the_budget_fails_and_pushes_nothing() {
    let mut runtime = runtime(2 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.stack_top().expect("the top");
    assert_eq!(host.push_args(&vec![fixnum(0); 1 << 20]), Err(Fault::OutOfMemory));
    assert_eq!(host.stack_top(), Ok(start));
    host.push_args(&[fixnum(1)]).expect("room for one");
    host.pop_args(1).expect("one slot");
}

/// Pushes a vector of `count` times `item`.
fn vector_of(host: &mut BaseHost<'_>, count: u32, item: Word) -> Slot {
    let first = host.push_args(&vec![item; count as usize]).expect("room");
    let vector = host.call_value(Export::Vector, &[u64::from(count)]).expect("a vector").word();
    host.pop_to(first).expect("the items are on the stack");
    host.push_args(&[vector]).expect("room")
}

#[test]
fn a_collection_keeps_a_pushed_object() {
    let mut runtime = runtime(16 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.stack_top().expect("the top");
    for number in 0..100 {
        vector_of(host, 50, fixnum(number));
        // Garbage, which reuses the memory of any vector that the collection freed.
        vector_of(host, 50, Word::from_bits(VALUE_NULL));
        host.pop_args(1).expect("one slot");
        host.call_status(Export::MaybeCollect, &[]).expect("a collection");
    }
    for number in 0..100 {
        let vector = host.slot(start.above(number)).expect("a slot");
        assert_eq!(items(vector), vec![fixnum(i64::from(number)); 50]);
    }
    host.pop_args(100).expect("the slots");
}

#[test]
fn objects_are_read_in_place() {
    let mut runtime = runtime(16 << 20);
    let source = "(define-table-type point (x y))
        (rg/intr vector (rg/intr cons 1 2) (rg/intr box 3) (rg/intr vector 4 5 6) '#(7 8) (point 9 #t) (rg/intr vector)
            \"a string of the arena\" 10)";
    let last = run(&mut runtime, source);
    let mut host = runtime.host().expect("memory");
    let start = host.push_root(&last).expect("room");
    let host = host.base_mut();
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
    let point = object::<TableRecord>(values[4]);
    assert_eq!((point.len(), point.is_empty()), (2, false));
    assert_eq!(point.item(0).expect("a value").word(), fixnum(9));
    assert_eq!(point.item(1).expect("a value").word(), Word::from_bits(VALUE_TRUE));
    assert!(point.item(2).is_none());
    // The table's shape is a reference of the runtime's own, and holds the number of keys as plain data.
    let shape = point.shape().expect("sound memory").expect("a table of a type has a shape");
    assert_eq!(shape.count(), 2);
    assert!(values[5].view_cells::<Vector>().expect("sound memory").expect("a vector").is_empty());
    for other in [values[0], values[1], values[4], values[6], values[7]] {
        assert!(other.view_cells::<Vector>().expect("sound memory").is_none(), "{other:?} is no vector");
    }
    for other in [values[1], values[2], values[3], values[4], values[6], values[7]] {
        assert!(other.view_cells::<Pair>().expect("sound memory").is_none(), "{other:?} is no pair");
    }
    assert!(host.view_cells::<TableRecord>(start).expect("sound memory").is_none());
    host.pop_args(1).expect("one slot");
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
    ("(point 1)", Kind::Table),
    ("(rg/intr make-bytevector 1 0)", Kind::Bytevector),
    ("(rg/intr make-error \"message\")", Kind::Error),
    ("(rg/intr make-coroutine (lambda (x) x))", Kind::Coroutine),
    ("(rg/intr box 1)", Kind::Box),
    ("point-type", Kind::TableType),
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
    let mut source = "(define-table-type point (x))\n(define (same? value name) (rg/intr eq? (rg/intr type-of value) name))\n".to_string();
    source.push_str("(define (row value name) (rg/intr vector value (same? value name)))\n(rg/intr vector");
    for (value, kind) in KINDS {
        source.push_str(&format!("\n  (row {value} '{})", kind.name()));
    }
    source.push(')');
    let last = run(&mut runtime, &source);
    let mut missing = std::collections::HashSet::from(Kind::ALL);
    let mut host = runtime.host().expect("memory");
    let start = host.push_root(&last).expect("room");
    let host = host.base_mut();
    let rows = host.view_cells::<Vector>(start).expect("sound memory").expect("a vector");
    assert_eq!(rows.len(), KINDS.len());
    for (index, (value, kind)) in KINDS.into_iter().enumerate() {
        let row = object::<Vector>(rows.item(index).expect("a row"));
        assert_eq!(row.item(0).expect("the value").kind(), kind, "{value}");
        assert_eq!(row.item(1).expect("the answer").word(), Word::from_bits(VALUE_TRUE), "type-of {value}");
        missing.remove(&kind);
    }
    host.pop_args(1).expect("one slot");
    assert_eq!(missing, std::collections::HashSet::from([Kind::External, Kind::Object]), "kinds without a source");
}

#[test]
fn a_host_s_own_values_and_the_runtime_s_objects_have_a_kind() {
    let mut runtime = runtime(16 << 20);
    let mut host = runtime.host().expect("memory");
    let libraries = host.push_table().expect("room");
    let Loaded::Compiled(chunk) = host.load("module", &[("module", "1")], libraries, &[]).expect("the load runs") else { panic!("the source compiles") };
    // No program gets a module.
    assert_eq!(host.read_root(&chunk.module).expect("the module").kind(), Kind::Object);
    let host = host.base_mut();
    // The kind number and the handle are the host's own.
    let external = host.call_value(Export::MakeExternal, &[1, 7]).expect("room").word();
    let shape = host.call_value(Export::ShapeFromScratch, &[0, 0]).expect("room").word();
    let start = host.push_args(&[external, shape]).expect("room");
    assert_eq!(host.slot(start).expect("a slot").kind(), Kind::External);
    assert_eq!(host.slot(start.above(1)).expect("a slot").kind(), Kind::TableType);
    host.pop_args(2).expect("two slots");
}

#[test]
fn a_list_knows_its_length_and_a_table_its_entries() {
    let mut runtime = runtime(16 << 20);
    let last = run(&mut runtime, "(rg/intr vector (rg/intr cons 1 (rg/intr cons 2 '())) {'a 1 'b 2})");
    let mut host = runtime.host().expect("memory");
    let start = host.push_root(&last).expect("room");
    let host = host.base_mut();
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
}

#[test]
fn a_failed_call_gives_the_fault_of_its_status() {
    let mut runtime = runtime(16 << 20);
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    assert_eq!(host.call_value(Export::TableKeys, &[fixnum(1).bits()]).err(), Some(Fault::WrongType));
    let vector = vector_of(host, 2, Word::from_bits(VALUE_NULL));
    let vector = host.slot(vector).expect("a slot").word().bits();
    assert_eq!(host.call_status(Export::VectorSet, &[vector, 2, VALUE_NULL]), Err(Fault::OutOfRange));
    assert_eq!(host.call_status(Export::VectorSet, &[vector, 1, VALUE_NULL]), Ok(0));
}

/// A runtime of plain memory, which a test breaks. Its stack never grows.
struct Broken {
    memory: Vec<u8>,
}

/// Where [`Broken`] keeps its window, its stack of two slots and its heap.
const ADDRESSES: Addresses =
    Addresses { stack_window: 0, alloc_window: 0, root_window: 0, external_marks: 0, compiler_options: 0, scratch_window: 0, marking: 0, page_records: 0, work: 0, last_error: 60, heap_base: 128 };
const STACK: u32 = 64;

impl Broken {
    /// Its stack holds a reference to an object of `layout` at the heap base, whose header says that it has `items` items.
    fn new(layout: crate::host::base::ObjectType, items: u64) -> Self {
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
        let host = BaseHost::new(self, &ADDRESSES);
        Ok(host.view_cells::<T>(Slot::new(0))?.is_some())
    }

    /// Returns the length of the vector on the stack.
    fn len(&mut self) -> Result<Option<usize>, Fault> {
        let host = BaseHost::new(self, &ADDRESSES);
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
    let mut host = runtime.host().expect("memory");
    let host = host.base_mut();
    let start = host.stack_top().expect("the top");
    // A pair takes three words from the bump-allocation window, or moves the window to other free space.
    let mut moved = 0;
    for number in 0..100 {
        let before = host.view_record::<records::Alloc>().expect("the window");
        let (cursor, end, young) = (before.cursor(), before.end(), before.young());
        assert!(cursor <= end);
        let pair = host.call_value(Export::Cons, &[fixnum(number).bits(), VALUE_NULL]).expect("room").word();
        let after = host.view_record::<records::Alloc>().expect("the window");
        // A collection in the call, as the stress runtime runs, starts `young` again and may move the window.
        if end - cursor >= 3 && after.young() > young {
            let at = (pair.bits() >> INDEX_SHIFT & INDEX_MASK) as u32;
            assert_eq!((at, after.cursor(), after.end(), after.young()), (cursor, cursor + 3, end, young + 24));
            moved += 1;
        }
    }
    assert!(moved > 20, "only {moved} pairs came from the window");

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
}

#[test]
fn a_record_s_fields_are_at_their_offsets() {
    let mut broken = Broken::new(PAIR, 0);
    // Every word holds its own number.
    for word in 0..3 {
        broken.word(128 + 8 * word, u64::from(word) + 100);
    }
    let host = BaseHost::new(&mut broken, &ADDRESSES);
    let cell = host.view_record_at::<records::HintCell>(128).expect("the record");
    assert_eq!((cell.key().word(), cell.shape(), cell.position()), (Word::from_bits(100), 101, 102));

    // The memory has 256 bytes.
    assert!(host.view_record_at::<records::HintCell>(232).is_ok());
    assert_eq!(host.view_record_at::<records::HintCell>(233).err(), Some(Fault::Malformed));
    assert_eq!(host.view_record_at::<records::Scratch>(u32::MAX).err(), Some(Fault::Malformed));
}

#[test]
fn an_object_that_breaks_its_layout_is_a_fault() {
    assert_eq!(Broken::new(VECTOR, 15).len(), Ok(Some(15)));
    assert_eq!(Broken::new(VECTOR, 16).len(), Err(Fault::Malformed));
    assert_eq!(Broken::new(VECTOR, u64::from(u32::MAX)).len(), Err(Fault::Malformed));
    // A pair has no items: the upper half of its header is its length.
    assert_eq!(Broken::new(PAIR, u64::from(u32::MAX)).is_a::<Pair>(), Ok(true));
    assert_eq!(Broken::new(BOX, 0).is_a::<objects::Box>(), Ok(true));
    // The header is of another type than the reference says.
    for layout in [PAIR, TABLE_RECORD, VECTOR, IMMUTABLE_VECTOR] {
        let mut broken = Broken::new(layout, 1);
        broken.word(ADDRESSES.heap_base, 1 << LENGTH_SHIFT | u64::from(layout.number ^ 1) & TYPE_MASK);
        assert_eq!(broken.is_a::<Pair>().and(broken.is_a::<TableRecord>()).and(broken.is_a::<Vector>()), Err(Fault::Malformed));
    }
    // The object is past the end of memory.
    let mut broken = Broken::new(VECTOR, 0);
    broken.word(STACK, u64::from(VECTOR.number) << TYPE_SHIFT | VECTOR.reference_bits() | INDEX_MASK << INDEX_SHIFT);
    assert_eq!(broken.len(), Err(Fault::Malformed));
}

#[test]
fn a_reference_of_the_runtime_to_an_object_of_another_type_is_a_fault() {
    let mut broken = Broken::new(TABLE_RECORD, 0);
    let host = BaseHost::new(&mut broken, &ADDRESSES);
    let object = host.view_cells::<TableRecord>(Slot::new(0)).expect("sound memory").expect("a table");
    assert!(object.shape().expect("no reference").is_none());
    // Word 4 of the heap is a header of type 0, a boxed flonum.
    broken.word(ADDRESSES.heap_base + TABLE_RECORD_SHAPE_OFFSET, 4);
    let host = BaseHost::new(&mut broken, &ADDRESSES);
    let object = host.view_cells::<TableRecord>(Slot::new(0)).expect("sound memory").expect("a table");
    assert_eq!(object.shape().err(), Some(Fault::Malformed));
}

#[test]
fn a_broken_stack_window_is_a_fault() {
    for (field, value) in [(WINDOW_SP, STACK - 8), (WINDOW_SP, STACK + 24), (WINDOW_SP, STACK + 4), (WINDOW_BASE, STACK + 16)] {
        let mut broken = Broken::new(PAIR, 0);
        broken.half(field, value);
        let mut host = BaseHost::new(&mut broken, &ADDRESSES);
        assert_eq!(host.stack_top(), Err(Fault::Malformed));
        assert_eq!(host.push_args(&[fixnum(1)]), Err(Fault::Malformed));
        assert_eq!(host.pop_args(0), Err(Fault::Malformed));
    }
    // The stack lies past the end of memory.
    let mut broken = Broken::new(PAIR, 0);
    broken.half(WINDOW_BASE, 1 << 20);
    broken.half(WINDOW_SP, (1 << 20) + 8);
    broken.half(WINDOW_END, (1 << 20) + 16);
    let mut host = BaseHost::new(&mut broken, &ADDRESSES);
    assert_eq!(host.slot(Slot::new(0)).err(), Some(Fault::Malformed));
    assert_eq!(host.push_args(&[fixnum(1)]), Err(Fault::Malformed));
}

#[test]
fn a_growth_that_gives_no_room_and_a_trap_are_faults() {
    let mut broken = Broken::new(PAIR, 0);
    let mut host = BaseHost::new(&mut broken, &ADDRESSES);
    assert_eq!(host.push_args(&[fixnum(1), fixnum(2)]), Err(Fault::Malformed));
    assert_eq!(host.stack_top(), Ok(Slot::new(1)));
    assert_eq!(host.call(Export::TableKeys, &[0]), Err(Fault::Malformed));
    assert_eq!(host.call(Export::Collect, &[]), Err(Fault::OutOfFuel));
}
