use ragwort_wasm_engine::Trap;
use ragwort_wasm_engine::layout::{
    INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, PAGE, PAIR, RECORD_WORDS, STARTS_OFFSET, VALUE_NULL, VECTOR, WINDOW_BASE, WINDOW_END,
    WINDOW_SP,
};

use super::*;
use crate::host::base::objects::Pair;
use crate::host::base::{Access, Addresses, RootSlot, records};
use crate::host::support::{Ended, fixnum, run, runtime};

/// Passes everything on to a runtime, and records the exports that are called.
struct Watched<'a> {
    access: &'a mut dyn Access,
    calls: Vec<Export>,
}

impl Access for Watched<'_> {
    fn memory(&self) -> Result<&[u8], Trap> {
        self.access.memory()
    }

    fn memory_mut(&mut self) -> Result<&mut [u8], Trap> {
        self.access.memory_mut()
    }

    fn call(&mut self, export: Export, args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        self.calls.push(export);
        self.access.call(export, args, results)
    }

    fn trapped(&self) -> Option<&str> {
        self.access.trapped()
    }
}

/// Returns the head, tail and length of the pair `value`.
fn parts(value: GcRef<'_>) -> (Word, Word, u32) {
    let pair = value.view_cells::<Pair>().expect("sound memory").expect("a pair");
    (pair.head().word(), pair.tail().word(), pair.length())
}

fn free_words(host: &BaseHost<'_>) -> u32 {
    let window = host.view_record::<records::Alloc>().expect("the window");
    window.end() - window.cursor()
}

#[test]
fn a_pair_is_the_one_that_the_runtime_makes() {
    let mut runtime = runtime(16 << 20);
    let improper = run(&mut runtime, "'(1 2 . 3)");
    let proper = run(&mut runtime, "'(1 2 3)");
    let text = run(&mut runtime, "\"a text that is too long to be inline\"");
    let host = runtime.host().expect("memory");
    let mut tails = vec![Word::from_bits(VALUE_NULL), fixnum(3)];
    for root in [&improper, &proper, &text] {
        tails.push(host.read_root(root).expect("the root").word());
    }
    let addresses = Addresses::read(runtime.instance()).expect("the addresses");
    let mut watched = Watched { access: runtime.instance(), calls: Vec::new() };
    let state = State::new(RootSlot::new(0));
    let mut host = Host::new(BaseHost::new(&mut watched, &addresses), &state).expect("memory");
    let head = host.base_mut().push_args(&[fixnum(7)]).expect("room");
    let first = host.base_mut().push_args(&tails).expect("room");
    for (index, length) in [1, 0, 0, 4, 0].into_iter().enumerate() {
        let tail = first.above(index as u32);
        let word = host.base().slot(tail).expect("the tail").word();
        let theirs = host.base_mut().call_push(Export::Cons, &[fixnum(7).bits(), word.bits()]).expect("room");
        assert!(free_words(host.base()) >= 3, "the window has no room for the next pair");
        let before = host.base().view_record::<records::Alloc>().expect("the window");
        let (cursor, young) = (before.cursor(), before.young());
        let ours = host.push_cons(head, tail).expect("room");
        assert_eq!(ours, theirs.above(1));
        let theirs = parts(host.base().slot(theirs).expect("the pair"));
        let ours = host.base().slot(ours).expect("the pair");
        assert_eq!(parts(ours), theirs);
        assert_eq!(theirs.2, length);
        let ours = ours.word();
        let after = host.base().view_record::<records::Alloc>().expect("the window");
        assert_eq!((ours.bits() >> INDEX_SHIFT & INDEX_MASK) as u32, cursor);
        assert_eq!((after.cursor(), after.young()), (cursor + 3, young + 24));
    }
    assert_eq!(watched.calls, [Export::Cons; 5], "only the test calls the export");
}

/// Makes far more pairs than the heap has room for, and keeps a list of every hundredth. Minor and major collections run
/// meanwhile, and free the others.
#[test]
fn pairs_live_through_collections_and_garbage_is_freed() {
    const KEPT: u32 = 5_000;
    let mut runtime = runtime(4 << 20);
    let addresses = Addresses::read(runtime.instance()).expect("the addresses");
    let mut watched = Watched { access: runtime.instance(), calls: Vec::new() };
    let state = State::new(RootSlot::new(0));
    let mut host = Host::new(BaseHost::new(&mut watched, &addresses), &state).expect("memory");
    let empty = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL); 2]).expect("room");
    let list = empty.above(1);
    for number in 0..KEPT {
        let head = host.push_integer(i64::from(number)).expect("room");
        // The inner pair is only reachable from the stack until the outer one refers to it.
        let inner = host.push_cons(head, empty).expect("room");
        host.push_cons(inner, list).expect("room");
        host.base_mut().move_down(list, 1).expect("the list");
        for _ in 0..98 {
            let garbage = host.push_cons(empty, empty).expect("room");
            host.base_mut().pop_to(garbage).expect("the pair");
        }
        if number % 1_000 == 999 {
            host.base_mut().call_status(Export::MaybeCollect, &[]).expect("a collection");
        }
    }
    let mut rest = host.base().slot(list).expect("the list");
    for number in (0..KEPT).rev() {
        let (inner, tail, length) = parts(rest);
        assert_eq!(length, number + 1);
        let inner = parts(host.base().value(inner).expect("memory"));
        assert_eq!(inner, (fixnum(i64::from(number)), Word::from_bits(VALUE_NULL), 1));
        rest = host.base().value(tail).expect("memory");
    }
    assert_eq!(rest.word(), Word::from_bits(VALUE_NULL));
    host.base_mut().pop_to(empty).expect("the list");
    let exported = watched.calls.iter().filter(|export| **export == Export::Cons).count();
    assert!(exported > 0 && exported < 100_000, "{exported} of 500,000 pairs came from the export");
}

#[test]
fn pairs_of_slots_are_pushed() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let one = host.base_mut().push_args(&[fixnum(1), Word::from_bits(VALUE_NULL)]).expect("room");
    let empty = one.above(1);
    let pair = host.push_cons(one, empty).expect("room");
    assert_eq!(pair, one.above(2));
    assert_eq!(host.push_cons(pair, pair), Ok(one.above(3)));
    let below = host.push_cons(one, empty).expect("room");
    assert_eq!(parts(host.base().slot(below).expect("the pair")), (fixnum(1), Word::from_bits(VALUE_NULL), 1));
    host.base_mut().pop_args(1).expect("the pair");
    assert_eq!(host.push_cons(one, one.above(4)), Err(Fault::OutOfRange));
    assert_eq!(host.push_cons(one.above(4), one), Err(Fault::OutOfRange));
    assert_eq!(host.base().stack_top(), Ok(one.above(4)));
    // Garbage of several times the heap: the pairs on the stack live through the collections.
    for _ in 0..500_000 {
        host.push_cons(one, one).expect("room");
        host.base_mut().pop_args(1).expect("the pair");
    }
    host.base_mut().call_status(Export::MaybeCollect, &[]).expect("a collection");
    let shared = host.base().slot(pair).expect("the pair");
    assert_eq!(parts(shared), (fixnum(1), Word::from_bits(VALUE_NULL), 1));
    assert_eq!(parts(host.base().slot(one.above(3)).expect("the pair")), (shared.word(), shared.word(), 2));
    assert_eq!(host.base().slot(one).expect("the number").word(), fixnum(1));
    host.base_mut().pop_args(4).expect("the slots");
}

/// Returns the bits in root slot `root`.
fn root_bits(host: &Host<'_>, root: RootSlot) -> u64 {
    host.base().read_root(root).expect("a root slot").word().bits()
}

#[test]
fn a_root_keeps_its_value_until_it_is_cleared() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let number = host.base_mut().push_args(&[fixnum(7)]).expect("room");
    let pair = host.push_cons(number, number).expect("room");
    let root = host.root_slot(pair).expect("room");
    host.base_mut().pop_args(2).expect("the slots");
    // Garbage of several times the heap.
    for _ in 0..500_000 {
        let garbage = host.push_void().expect("room");
        host.push_cons(garbage, garbage).expect("room");
        host.base_mut().pop_to(garbage).expect("the pair");
    }
    assert_eq!(parts(host.read_root(&root).expect("the root")), (fixnum(7), fixnum(7), 0));
    // A collection between two runs may move the pair.
    runtime.collect().expect("a collection");
    let mut host = runtime.host().expect("memory");
    assert_eq!(parts(host.read_root(&root).expect("the root")), (fixnum(7), fixnum(7), 0));
    let top = host.base().stack_top();
    let pushed = host.push_root(&root);
    assert_eq!(pushed, top);
    let word = host.read_root(&root).expect("the root").word();
    assert_eq!(host.base().slot(pushed.expect("room")).expect("the pair").word(), word);
    host.base_mut().pop_args(1).expect("the pair");
    let slot = host.state.roots().slot(&root).expect("its slot");
    drop(root);
    assert_eq!(root_bits(&host, slot), word.bits(), "a drop alone does not reach the runtime");
    host.clear_roots().expect("memory");
    assert_eq!(root_bits(&host, slot), VALUE_NULL);
}

#[test]
fn a_new_host_clears_the_dropped_roots_and_no_others() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let number = host.base_mut().push_args(&[fixnum(1)]).expect("room");
    let (first, kept, last) = (host.root_slot(number), host.root_slot(number), host.root_slot(number));
    let kept = kept.expect("room");
    let dropped = [first, last].map(|root| host.state.roots().slot(&root.expect("room")).expect("its slot"));
    assert_eq!(dropped.map(|slot| root_bits(&host, slot)), [fixnum(1).bits(); 2]);
    let host = runtime.host().expect("memory");
    assert_eq!(dropped.map(|slot| root_bits(&host, slot)), [VALUE_NULL; 2]);
    assert_eq!(host.read_root(&kept).expect("the root").word(), fixnum(1));
}

#[test]
fn clones_of_a_root_share_its_slot_until_the_last_is_dropped() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let number = host.base_mut().push_args(&[fixnum(1), fixnum(2)]).expect("room");
    // The second round takes the slot again, whose count starts anew.
    for _ in 0..2 {
        let root = host.root_slot(number).expect("room");
        let slot = host.state.roots().slot(&root).expect("its slot");
        let clones = [root.clone(), root.clone()];
        let [first, second] = clones;
        assert_eq!(host.state.roots().slot(&first), Ok(slot));
        // The one that was made first may go first.
        for dropped in [root, second] {
            drop(dropped);
            host.clear_roots().expect("memory");
            assert_eq!(host.read_root(&first).expect("the root").word(), fixnum(1));
            let other = host.root_slot(number.above(1)).expect("room");
            assert_ne!(host.state.roots().slot(&other), Ok(slot));
        }
        drop(first);
        host.clear_roots().expect("memory");
        assert_eq!(root_bits(&host, slot), VALUE_NULL);
        // Two new roots take the two free slots, each once.
        let again = [host.root_slot(number).expect("room"), host.root_slot(number).expect("room")];
        let again = again.each_ref().map(|root| host.state.roots().slot(root).expect("its slot"));
        assert_ne!(again[0], again[1]);
        assert!(again.contains(&slot));
    }
}

#[test]
fn root_slots_are_reused_and_their_table_grows() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let number = host.base_mut().push_args(&[fixnum(0)]).expect("room");
    assert_eq!(host.root_slot(number.above(1)).err(), Some(Fault::OutOfRange));
    let first = host.state.roots().slot(&host.root_slot(number).expect("room"));
    for round in 0..10_000 {
        let root = host.root_slot(number).expect("room");
        assert_eq!(host.state.roots().slot(&root), first);
        drop(root);
        // Reuse works with and without a clear in between.
        if round % 2 == 0 {
            host.clear_roots().expect("memory");
        }
    }
    let before = host.base().root_count().expect("the table");
    let mut held = Vec::new();
    for index in 0..5_000 {
        let slot = host.base_mut().push_args(&[fixnum(index)]).expect("room");
        held.push(host.root_slot(slot).expect("room"));
        host.base_mut().pop_args(1).expect("the number");
    }
    assert!(host.base().root_count().expect("the table") > before);
    for (index, root) in held.iter().enumerate() {
        assert_eq!(host.read_root(root).expect("the root").word(), fixnum(index as i64));
    }
}

#[test]
fn a_root_past_the_budget_fails_and_takes_no_slot() {
    let mut runtime = runtime(2 << 20);
    let mut host = runtime.host().expect("memory");
    let number = host.base_mut().push_args(&[fixnum(3)]).expect("room");
    let mut held = Vec::new();
    let fault = loop {
        match host.root_slot(number) {
            Ok(root) => held.push(root),
            Err(fault) => break fault,
        }
    };
    assert_eq!(fault, Fault::OutOfMemory);
    let count = host.base().root_count().expect("the table");
    assert_eq!(host.state.roots().wanted(), Ok(count + 1));
    held.pop();
    held.push(host.root_slot(number).expect("the slot of the dropped root"));
    assert_eq!(host.base().read_root(RootSlot::new(count)).err(), Some(Fault::OutOfRange));
    assert_eq!(host.base_mut().set_root(RootSlot::new(count), fixnum(1)), Err(Fault::OutOfRange));
}

#[test]
fn a_root_of_another_runtime_is_refused() {
    let mut runtime = runtime(4 << 20);
    let theirs = State::new(RootSlot::new(0));
    let mut host = runtime.host().expect("memory");
    let number = host.base_mut().push_args(&[fixnum(3)]).expect("room");
    let ours = host.root_slot(number).expect("room");
    let addresses = Addresses::read(runtime.instance()).expect("the addresses");
    let mut host = Host::new(BaseHost::new(runtime.instance(), &addresses), &theirs).expect("memory");
    assert_eq!(host.read_root(&ours).err(), Some(Fault::WrongType));
    assert_eq!(host.push_root(&ours), Err(Fault::WrongType));
}

/// A runtime of plain memory, whose exports all return [`Plain::MADE`].
struct Plain {
    memory: Vec<u8>,
    calls: Vec<Export>,
}

impl Plain {
    const MARKING: u32 = 0;
    const WINDOW: u32 = 8;
    const RECORDS: u32 = 64;
    const HEAP: u32 = 4096;
    /// The stack window. The segment of [`Plain::SLOTS`] slots follows it.
    const STACK: u32 = 30 << 10;
    const SEGMENT: u32 = Self::STACK + 256;
    const SLOTS: u32 = 8;
    const MADE: u64 = 12345;

    /// Its allocation window goes from word `cursor` of the heap to word `end`. Its stack has the numbers 1 and 2.
    fn new(cursor: u32, end: u32) -> Self {
        let mut plain = Self { memory: vec![0; 32 << 10], calls: Vec::new() };
        for (offset, address) in [(WINDOW_BASE, 0), (WINDOW_END, 8 * Self::SLOTS), (WINDOW_SP, 16)] {
            plain.write(Self::STACK + offset, &(Self::SEGMENT + address).to_le_bytes()).expect("memory");
        }
        plain.write(Self::SEGMENT, &fixnum(1).bits().to_le_bytes()).expect("memory");
        plain.write(Self::SEGMENT + 8, &fixnum(2).bits().to_le_bytes()).expect("memory");
        plain.write(Self::WINDOW, &cursor.to_le_bytes()).expect("memory");
        plain.write(Self::WINDOW + 4, &end.to_le_bytes()).expect("memory");
        plain.write(Self::WINDOW + 8, &100u32.to_le_bytes()).expect("memory");
        plain
    }

    fn addresses() -> Addresses {
        Addresses::for_tests(Self::STACK, Self::WINDOW, Self::MARKING, Self::RECORDS, Self::HEAP)
    }

    /// Pushes the pair `(1 . 2)`, and returns it.
    fn cons(&mut self) -> Result<Word, Fault> {
        let addresses = Self::addresses();
        let state = State::new(RootSlot::new(0));
        let mut host = Host::new(BaseHost::new(self, &addresses), &state)?;
        let pair = host.push_cons(Slot::new(0), Slot::new(1))?;
        assert_eq!((pair, host.base().stack_top()), (Slot::new(2), Ok(Slot::new(3))));
        Ok(host.base().slot(pair)?.word())
    }

    /// Returns the memory below the stack.
    fn below_stack(&self) -> Vec<u8> {
        self.memory[..Self::STACK as usize].to_vec()
    }

    fn word(&self, address: u32) -> u64 {
        let mut bytes = [0; 8];
        self.read(address, &mut bytes).expect("memory");
        u64::from_le_bytes(bytes)
    }
}

impl Access for Plain {
    fn memory(&self) -> Result<&[u8], Trap> {
        Ok(&self.memory)
    }

    fn memory_mut(&mut self) -> Result<&mut [u8], Trap> {
        Ok(&mut self.memory)
    }

    fn call(&mut self, export: Export, _args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        self.calls.push(export);
        results[0] = Self::MADE;
        Ok(())
    }

    fn trapped(&self) -> Option<&str> {
        None
    }
}

#[test]
fn a_root_that_could_not_be_cleared_is_cleared_later() {
    // The root window of these addresses is at 0: the table's address and its length.
    const TABLE: u32 = 2048;
    let addresses = Plain::addresses();
    let mut plain = Plain::new(0, 0);
    plain.write(0, &TABLE.to_le_bytes()).expect("memory");
    plain.write(TABLE, &fixnum(1).bits().to_le_bytes()).expect("memory");
    let state = State::new(RootSlot::new(0));
    drop(state.roots().take(1).expect("a slot"));
    // The table is empty, so there is no slot to clear.
    assert_eq!(Host::new(BaseHost::new(&mut plain, &addresses), &state).err(), Some(Fault::OutOfRange));
    plain.write(4, &1u32.to_le_bytes()).expect("memory");
    assert!(Host::new(BaseHost::new(&mut plain, &addresses), &state).is_ok());
    assert_eq!(plain.word(TABLE), VALUE_NULL);
}

#[test]
fn a_pair_is_written_where_the_window_is() {
    // The first word of the heap, the last that fits into a page, and one in the middle of the third page.
    for at in [0, PAGE as u32 - 3, 2 * PAGE as u32 + 200] {
        let mut plain = Plain::new(at, at + 3);
        let pair = plain.cons().expect("room");
        assert_eq!(pair.bits(), u64::from(at) << INDEX_SHIFT | PAIR.reference_bits());
        assert!(plain.calls.is_empty());
        let object = Plain::HEAP + 8 * at;
        assert_eq!(plain.word(object), u64::from(PAIR.number));
        assert_eq!([plain.word(object + 8), plain.word(object + 16)], [fixnum(1).bits(), fixnum(2).bits()]);
        let page = at / PAGE as u32;
        let starts = Plain::RECORDS + 8 * (page * RECORD_WORDS as u32 + STARTS_OFFSET as u32 + at % PAGE as u32 / 64);
        assert_eq!(plain.word(starts), 1 << (at % 64));
        assert_eq!(plain.word(Plain::WINDOW), u64::from(at + 3) << 32 | u64::from(at + 3));
        assert_eq!(plain.word(Plain::WINDOW + 8), 124);
    }
}

#[test]
fn a_pair_keeps_the_start_bits_of_its_neighbours() {
    let mut plain = Plain::new(4, 8);
    plain.write(Plain::RECORDS, &0x8000_0000_0000_0001u64.to_le_bytes()).expect("memory");
    plain.cons().expect("room");
    assert_eq!(plain.word(Plain::RECORDS), 0x8000_0000_0000_0011);
}

#[test]
fn the_export_makes_the_pair_when_memory_cannot() {
    // Two free words, none, and a marking collection.
    let mut full = Plain::new(4, 6);
    let mut empty = Plain::new(0, 0);
    let mut marking = Plain::new(4, 100);
    marking.write(Plain::MARKING, &1u64.to_le_bytes()).expect("memory");
    for plain in [&mut full, &mut empty, &mut marking] {
        let before = plain.below_stack();
        assert_eq!(plain.cons(), Ok(Word::from_bits(Plain::MADE)));
        assert_eq!(plain.calls, [Export::Cons]);
        assert!(plain.below_stack() == before, "a pair that the export makes changes nothing here");
    }
}

#[test]
fn an_object_without_room_is_not_pushed_and_changes_nothing() {
    let mut full = Plain::new(4, 6);
    let mut marking = Plain::new(4, 100);
    marking.write(Plain::MARKING, &1u64.to_le_bytes()).expect("memory");
    // The heap has room here, but the stack segment does not.
    let mut deep = Plain::new(4, 100);
    deep.write(Plain::STACK + WINDOW_SP, &(Plain::SEGMENT + 8 * Plain::SLOTS).to_le_bytes()).expect("memory");
    for plain in [&mut full, &mut marking, &mut deep] {
        let before = plain.memory.clone();
        let addresses = Plain::addresses();
        let mut host = BaseHost::new(plain, &addresses);
        assert_eq!(host.stack().expect("memory").push_object::<Pair>([1], &[[1; 8]; 2], &[]), Ok(None));
        assert!(plain.memory == before);
    }
}

#[test]
fn a_broken_window_is_a_fault_and_changes_nothing() {
    // Past the end of memory, and past the end of the address space.
    for cursor in [1 << 20, u32::MAX - 4, u32::MAX] {
        let mut plain = Plain::new(cursor, u32::MAX);
        let before = plain.memory.clone();
        assert_eq!(plain.cons(), Err(Fault::Malformed));
        assert!(plain.memory == before);
    }
}

/// Returns the items of the vector `value`.
fn items(value: GcRef<'_>) -> Vec<Word> {
    let vector = value.view_cells::<objects::Vector>().expect("sound memory").expect("a vector");
    let mut items = Vec::new();
    for index in 0..vector.len() {
        items.push(vector.item(index).expect("an item").word());
    }
    items
}

#[test]
fn boxes_and_vectors_are_the_ones_that_the_runtime_makes() {
    let mut runtime = runtime(16 << 20);
    let addresses = Addresses::read(runtime.instance()).expect("the addresses");
    let mut watched = Watched { access: runtime.instance(), calls: Vec::new() };
    let state = State::new(RootSlot::new(0));
    let mut host = Host::new(BaseHost::new(&mut watched, &addresses), &state).expect("memory");
    let top = host.base().stack_top().expect("the top");
    let heap = host.base_mut().call(Export::HeapBase, &[]).expect("a running runtime");
    let words: Vec<Word> = (0..1_000).map(fixnum).collect();
    for count in [0, 1, 2, 15, 16, 17, 1_000] {
        let words = &words[..count];
        host.base_mut().push_args(words).expect("room");
        let theirs = host.base_mut().call_push(Export::Vector, &[count as u64]).expect("room");
        let first = host.base_mut().push_args(words).expect("room");
        let mut slots = Vec::new();
        for index in 0..count as u32 {
            slots.push(first.above(index));
        }
        let before = host.base().view_record::<records::Alloc>().expect("the window");
        let (cursor, young, room) = (before.cursor(), before.young(), before.end() - before.cursor());
        let ours = host.push_vector(&slots).expect("room");
        assert_eq!(ours, first.above(count as u32));
        assert_eq!(items(host.base().slot(ours).expect("the vector")), words);
        let ours = host.base().slot(ours).expect("the vector").word();
        let theirs = host.base().slot(theirs).expect("the vector").word();
        assert_eq!(items(host.base().value(theirs).expect("memory")), words);
        assert_eq!(header(&host, heap, ours), header(&host, heap, theirs));
        if count <= MAX_INLINE_ITEMS && room > count as u32 {
            let after = host.base().view_record::<records::Alloc>().expect("the window");
            let size = count as u32 + 1;
            assert_eq!((after.cursor(), after.young()), (cursor + size, young + 8 * size));
        }
        host.base_mut().pop_to(top).expect("the vectors");
    }
    let theirs = host.base_mut().call_push(Export::MakeBox, &[fixnum(7).bits()]).expect("room");
    let seven = host.push_integer(7).expect("room");
    let ours = host.push_box(seven).expect("room");
    for made in [theirs, ours] {
        let made = host.base().view_cells::<objects::Box>(made).expect("sound memory").expect("a box");
        assert_eq!(made.value().word(), fixnum(7));
    }
    let made_by_hosts = watched.calls.iter().filter(|export| **export == Export::Vector).count();
    assert!((9..=14).contains(&made_by_hosts), "{made_by_hosts} calls for 7 vectors of the test and 2 long ones");
}

/// Returns the header word of the object `word`, in a heap that starts at `heap`.
fn header(host: &Host<'_>, heap: u64, word: Word) -> u64 {
    host.base().view().expect("memory").word(heap + 8 * (word.bits() >> INDEX_SHIFT & INDEX_MASK)).expect("the header")
}

#[test]
fn boxes_and_vectors_keep_what_they_hold_through_collections() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let text = host.push_string("a text that is too long to be inline").expect("room");
    let boxed = host.push_box(text).expect("room");
    let short = host.push_vector(&[text, boxed]).expect("room");
    let long = host.push_vector(&[short; 40]).expect("room");
    assert_eq!(long, text.above(3));
    assert_eq!(host.push_box(text.above(4)), Err(Fault::OutOfRange));
    assert_eq!(host.push_vector(&[text, text.above(4)]), Err(Fault::OutOfRange));
    // Garbage of several times the heap.
    for _ in 0..50_000 {
        host.push_vector(&[text; 16]).expect("room");
        host.push_vector(&[boxed; 17]).expect("room");
        host.push_box(short).expect("room");
        host.base_mut().pop_args(3).expect("three values");
    }
    host.base_mut().call_status(Export::MaybeCollect, &[]).expect("a collection");
    let word_at = [text, boxed, short].map(|slot| host.base().slot(slot).expect("a value").word());
    assert_eq!(items(host.base().slot(long).expect("a vector")), [word_at[2]; 40]);
    assert_eq!(items(host.base().slot(short).expect("a vector")), word_at[..2]);
    let boxed = host.base().slot(boxed).expect("a box").view_cells::<objects::Box>().expect("sound memory").expect("a box");
    assert_eq!(boxed.value().word(), word_at[0]);
    assert_eq!(host.read_string(text), Ok("a text that is too long to be inline".to_string()));
}

#[test]
fn a_vector_that_does_not_fit_fails_and_leaves_the_stack_alone() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let one = host.push_integer(1).expect("room");
    let slots = vec![one; 450_000];
    assert_eq!(host.push_vector(&slots), Err(Fault::OutOfMemory));
    assert_eq!(host.base().stack_top(), Ok(one.above(1)));
    let vector = host.push_vector(&slots[..100]).expect("room");
    assert_eq!(items(host.base().slot(vector).expect("the vector")).len(), 100);
}

#[test]
fn a_vector_is_written_where_the_window_is() {
    let addresses = Plain::addresses();
    let mut plain = Plain::new(8, 11);
    let mut host = BaseHost::new(&mut plain, &addresses);
    let mut stack = host.stack().expect("memory");
    assert_eq!(stack.push_object::<objects::Vector>([], &[], &[fixnum(1); 3]), Ok(None));
    let vector = stack.push_object::<objects::Vector>([], &[], &[fixnum(5), fixnum(6)]).expect("memory").expect("room");
    let vector = stack.slot(vector).expect("the vector").word();
    assert_eq!(vector.bits(), 8 << INDEX_SHIFT | VECTOR.reference_bits());
    let object = Plain::HEAP + 64;
    assert_eq!(plain.word(object), u64::from(VECTOR.number) | 2 << LENGTH_SHIFT);
    assert_eq!([plain.word(object + 8), plain.word(object + 16)], [fixnum(5).bits(), fixnum(6).bits()]);
    assert_eq!(plain.word(Plain::WINDOW), 11 << 32 | 11);
    assert_eq!(plain.word(Plain::WINDOW + 8), 124);
}

#[test]
fn a_new_host_pops_what_the_last_one_left_on_the_stack() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    assert_eq!(host.base().stack_top(), Ok(Slot::new(0)));
    let number = host.push_integer(1).expect("room");
    host.push_vector(&[number; 3]).expect("room");
    assert_eq!(host.base().stack_top(), Ok(Slot::new(2)));
    let host = runtime.host().expect("memory");
    assert_eq!(host.base().stack_top(), Ok(Slot::new(0)));
    assert_eq!(host.base().slot(number).err(), Some(Fault::OutOfRange));
}

/// The host never asks for a collection here. What it holds on the stack and in a root is read again after runs that may each have
/// moved it. The stress runtime moves everything at every run.
#[test]
fn runs_collect_and_the_stack_and_the_roots_follow() {
    let mut runtime = runtime(4 << 20);
    let churn = run(&mut runtime, "(rg/intr make-vector 4 0) (lambda (kept) (rg/intr make-vector 2000 kept) kept)");
    let mut host = runtime.host().expect("memory");
    let main = host.main_coroutine().expect("room");
    let text = host.push_string("a text that is too long to be inline").expect("room");
    let kept = host.push_cons(text, text).expect("room");
    let root = host.root_slot(kept).expect("room");
    let churn = host.push_root(&churn).expect("room");
    for _ in 0..5_000 {
        let Ok(Ended::Returned(values)) = Ended::call(&mut host, &main, churn, &[kept]) else { panic!("it returns") };
        let argument = host.read_root(&values).expect("the values").view_cells::<Pair>().expect("sound memory").expect("a list").head();
        assert_eq!(argument.word(), host.base().slot(kept).expect("the pair").word());
        assert_eq!(host.read_root(&root).expect("the root").word(), argument.word());
    }
    let collections = host.base().view_record::<records::ExternalMarks>().expect("the record").cycles();
    assert!(collections > 10, "{collections} collections");
    assert_eq!(host.read_string(text), Ok("a text that is too long to be inline".to_string()));
    assert_eq!(parts(host.base().slot(kept).expect("the pair")).0, host.base().slot(text).expect("the text").word());
}

#[test]
fn a_run_after_the_heap_was_full_finds_room_again() {
    let mut runtime = runtime(4 << 20);
    let answer = run(&mut runtime, "(lambda () 42)");
    let mut host = runtime.host().expect("memory");
    let main = host.main_coroutine().expect("room");
    let answer = host.push_root(&answer).expect("room");
    let mut list = host.push_void().expect("room");
    let first = list;
    let full = loop {
        match host.push_cons(list, list) {
            Ok(longer) => list = longer,
            Err(fault) => break fault,
        }
    };
    assert_eq!(full, Fault::OutOfMemory);
    // Nothing can run while the data is alive.
    assert_eq!(Ended::call(&mut host, &main, answer, &[]).err(), Some(Fault::OutOfMemory));
    host.base_mut().pop_to(first).expect("the pairs");
    let ended = Ended::call(&mut host, &main, answer, &[]);
    assert!(matches!(ended, Ok(Ended::Returned(_))), "{ended:?}");
}
