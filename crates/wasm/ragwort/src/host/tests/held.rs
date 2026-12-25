use std::cell::Cell;
use std::rc::Rc;

use crate::host::support::{FUEL, Loader, runtime, stack, start};
use crate::host::{Args, Arity, Failure, HostFunctions, Reply, Resumed, Root, Runtime};

use ragwort_wasm_wasmtime::Wasmtime;

use super::*;

/// Counts how many of it were dropped.
struct Counted {
    number: usize,
    dropped: Rc<Cell<usize>>,
}

impl Drop for Counted {
    fn drop(&mut self) {
        self.dropped.set(self.dropped.get() + 1);
    }
}

fn counted(number: usize, dropped: &Rc<Cell<usize>>) -> Rc<Counted> {
    Rc::new(Counted { number, dropped: Rc::clone(dropped) })
}

/// Pushes an external of a new value, and keeps it in a root.
fn keep(runtime: &mut Runtime<Wasmtime>, number: usize, dropped: &Rc<Cell<usize>>) -> Root {
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    let slot = host.push_external(counted(number, dropped)).unwrap();
    host.root_slot(slot).unwrap()
}

#[test]
fn an_external_gives_its_value_back() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    let value = Rc::new(String::from("ada"));
    let slot = host.push_external(Rc::clone(&value)).unwrap();
    assert!(Rc::ptr_eq(&host.read_external::<Rc<String>>(slot).unwrap(), &value));
    assert_eq!(host.read_external::<Rc<u32>>(slot).err(), Some(Fault::WrongType));
    assert_eq!(host.read_external_id(slot), Err(Fault::WrongType));
    let void = host.push_void().unwrap();
    assert_eq!(host.read_external::<Rc<String>>(void).err(), Some(Fault::WrongType));
    assert_eq!(host.print(slot, crate::host::PrintMode::Write).unwrap(), "#<external>");
}

#[test]
fn an_external_id_holds_a_kind_and_a_number() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    for (kind, number) in [(0, 0), (1, 0), (7, 12), ((1 << 14) - 1, u32::MAX)] {
        let slot = host.push_external_id(kind, number).unwrap();
        assert_eq!(host.read_external_id(slot), Ok((kind, number)));
        assert_eq!(host.read_external::<Rc<String>>(slot).err(), Some(Fault::WrongType));
    }
    // The index 0 is in use, so only the kind is wrong.
    host.push_external(Rc::new(1_u32)).unwrap();
    for kind in [1 << 14, 1 << 15, 1 << 31] {
        assert_eq!(host.push_external_id(kind, 0), Err(Fault::OutOfRange));
    }
}

/// A value lives as long as an external of it can be reached, through collections that move the external too.
#[test]
fn a_collection_drops_the_values_that_nothing_names() {
    let dropped = Rc::new(Cell::new(0));
    let mut runtime = runtime(4 << 20);
    let mut roots = Vec::new();
    for number in 0..200 {
        let root = keep(&mut runtime, number, &dropped);
        if number % 2 == 0 {
            roots.push(root);
        }
    }
    assert_eq!(runtime.externals(), 200);
    runtime.collect().unwrap();
    assert_eq!((dropped.get(), runtime.externals()), (100, 100));
    // New values take the free indexes, and the old ones stay where they are.
    for number in 200..300 {
        roots.push(keep(&mut runtime, number, &dropped));
    }
    runtime.collect().unwrap();
    assert_eq!((dropped.get(), runtime.externals()), (100, 200));
    {
        let mut step = runtime.step().unwrap();
        let mut host = step.host().unwrap();
        for (position, root) in roots.iter().enumerate() {
            let expected = if position < 100 {
                2 * position
            } else {
                100 + position
            };
            let slot = host.push_root(root).unwrap();
            assert_eq!(host.read_external::<Rc<Counted>>(slot).unwrap().number, expected);
        }
    }
    drop(roots);
    runtime.collect().unwrap();
    assert_eq!((dropped.get(), runtime.externals()), (300, 0));
}

/// A collection that a program causes tells the host nothing, so the host looks when a step begins.
#[test]
fn a_new_step_drops_the_values_that_a_collection_freed() {
    let dropped = Rc::new(Cell::new(0));
    let mut runtime = runtime(4 << 20);
    {
        let mut step = runtime.step().unwrap();
        let mut host = step.host().unwrap();
        let slot = host.push_external(counted(1, &dropped)).unwrap();
        host.base_mut().pop_to(slot).unwrap();
        host.base_mut().call_status(Export::Collect, &[]).unwrap();
    }
    assert_eq!((dropped.get(), runtime.externals()), (0, 1));
    drop(runtime.step().unwrap());
    assert_eq!((dropped.get(), runtime.externals()), (1, 0));
}

/// The host looks at no marks while it keeps nothing. So the first value may come after a collection that the host has not noticed.
#[test]
fn the_first_value_after_a_collection_stays() {
    let mut runtime = runtime(4 << 20);
    runtime.collect().unwrap();
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    // The external after this pair is written in linear memory: a new step may have no room there yet.
    let void = host.push_void().unwrap();
    host.push_cons(void, void).unwrap();
    assert!(host.base().has_room::<objects::External>(host.base().view().unwrap(), 0).unwrap());
    let slot = host.push_external(Rc::new(5_u8)).unwrap();
    host.clear_externals().unwrap();
    assert_eq!(*host.read_external::<Rc<u8>>(slot).unwrap(), 5);
}

/// A loop that makes externals and forgets them keeps few of them, although the program itself allocates almost nothing.
#[test]
fn forgotten_externals_are_collected_without_being_asked() {
    let dropped = Rc::new(Cell::new(0));
    let mut runtime = runtime(8 << 20);
    let mut most = 0;
    for number in 0..200_000 {
        let mut step = runtime.step().unwrap();
        let mut host = step.host().unwrap();
        host.push_external(counted(number, &dropped)).unwrap();
        drop(step);
        most = most.max(runtime.externals());
    }
    assert!(most < 20_000, "{most} externals at once");
}

/// The same within one step, where only pushes give the collector a chance.
#[test]
fn a_size_in_the_heap_is_freed_to_make_room() {
    let dropped = Rc::new(Cell::new(0));
    let mut runtime = runtime(8 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    host.set_fuel(FUEL).unwrap();
    for number in 0..100 {
        let slot = host.push_external_sized(counted(number, &dropped), Size::Heap(1 << 20)).unwrap();
        assert_eq!(host.read_external::<Rc<Counted>>(slot).unwrap().number, number);
        host.base_mut().pop_args(1).unwrap();
    }
    assert!(dropped.get() >= 92, "{} dropped", dropped.get());
    // Those that are still on the stack count, and the one too many leaves nothing behind.
    host.clear_externals().unwrap();
    let top = host.base().stack_top().unwrap();
    let mut held = 0;
    let failed = loop {
        match host.push_external_sized(counted(held, &dropped), Size::Heap(1 << 20)) {
            Ok(_) => held += 1,
            Err(fault) => break fault,
        }
    };
    assert_eq!(failed, Fault::OutOfMemory);
    assert!((4..8).contains(&held), "{held} of 1 MB fit in 8");
    assert_eq!(host.state.externals().live(), held);
    host.base_mut().pop_to(top).unwrap();
    host.push_external_sized(counted(0, &dropped), Size::Heap(1 << 20)).unwrap();
}

#[test]
fn a_paced_size_may_pass_the_limit() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    for _ in 0..10 {
        host.push_external_sized(Rc::new(0_u8), Size::Paced(100 << 20)).unwrap();
    }
    assert_eq!(host.push_external_sized(Rc::new(0_u8), Size::Heap(usize::MAX)), Err(Fault::OutOfMemory));
    host.push_external_sized(Rc::new(0_u8), Size::Paced(usize::MAX)).unwrap();
}

/// Returns the first value of a run that returned or yielded, as text.
fn first(host: &mut Host<'_>, values: &Root) -> String {
    let list = host.push_root(values).unwrap();
    let values = host.read_list(list).unwrap();
    let slot = host.push_root(&values[0]).unwrap();
    host.print(slot, crate::host::PrintMode::Write).unwrap()
}

const HANDLERS: &str = "
(require scheme)
(provide sum kept keep! same? twice none)
(define kept #f)
(define keep! (lambda (x) (set! kept x) (external? x)))
(define same? (lambda (a b) (list (eq? a b) (equal? a b) (external-kind a))))
(define sum (lambda (a b c) (+ a (* 10 b) (* 100 c))))
(define twice (lambda (x) (co/yield x) x))
(define none (lambda () 5))
";

#[test]
fn a_host_calls_a_provided_procedure_with_arguments() {
    let mut loader = Loader::scheme(16 << 20);
    let module = loader.add("handlers", HANDLERS);
    let mut step = loader.runtime.step().unwrap();
    let mut host = step.host().unwrap();
    host.set_fuel(FUEL).unwrap();
    assert_eq!(host.push_provided(&module, "missing").unwrap(), None);
    let own = host.new_coroutine().unwrap();
    let main = host.main_coroutine().unwrap();
    for co in [&main, &own] {
        let top = host.base().stack_top().unwrap();
        let sum = host.push_provided(&module, "sum").unwrap().unwrap();
        let args = [host.push_integer(1).unwrap(), host.push_integer(2).unwrap(), host.push_integer(3).unwrap()];
        let Resumed::Returned(values) = host.run_in_coroutine(co, sum, &args).unwrap() else { panic!("sum returns") };
        assert_eq!(first(&mut host, &values), "321");
        let none = host.push_provided(&module, "none").unwrap().unwrap();
        let Resumed::Returned(values) = host.run_in_coroutine(co, none, &[]).unwrap() else { panic!("none returns") };
        assert_eq!(first(&mut host, &values), "5");
        assert!(matches!(host.run_in_coroutine(co, sum, &args[..1]).unwrap(), Resumed::Raised(_)));
        assert_eq!(host.run_in_coroutine(co, args[0], &[]).err(), Some(Fault::WrongType));
        host.base_mut().pop_to(top).unwrap();
    }
    let twice = host.push_provided(&module, "twice").unwrap().unwrap();
    let four = host.push_integer(4).unwrap();
    assert!(matches!(host.run_in_coroutine(&main, twice, &[four]).unwrap(), Resumed::Raised(_)), "the main coroutine cannot yield");
    let Resumed::Yielded(values) = host.run_in_coroutine(&own, twice, &[four]).unwrap() else { panic!("twice yields") };
    assert_eq!(first(&mut host, &values), "4");
    assert!(matches!(host.resume(&own, &[]).unwrap(), Resumed::Returned(_)));
}

/// A program keeps an external, compares it, and gives it back.
#[test]
fn a_program_holds_an_external_of_the_host() {
    let dropped = Rc::new(Cell::new(0));
    let mut loader = Loader::scheme(16 << 20);
    let module = loader.add("handlers", HANDLERS);
    {
        let mut step = loader.runtime.step().unwrap();
        let mut host = step.host().unwrap();
        host.set_fuel(FUEL).unwrap();
        let main = host.main_coroutine().unwrap();
        let keep = host.push_provided(&module, "keep!").unwrap().unwrap();
        let client = host.push_external(counted(5, &dropped)).unwrap();
        let Resumed::Returned(values) = host.run_in_coroutine(&main, keep, &[client]).unwrap() else { panic!("keep! returns") };
        assert_eq!(first(&mut host, &values), "#t");
        let same = host.push_provided(&module, "same?").unwrap().unwrap();
        let (ann, again) = (host.push_external_id(3, 0).unwrap(), host.push_external_id(3, 0).unwrap());
        let Resumed::Returned(values) = host.run_in_coroutine(&main, same, &[ann, again]).unwrap() else { panic!("same? returns") };
        assert_eq!(first(&mut host, &values), "(#f #t 3)");
    }
    loader.runtime.collect().unwrap();
    assert_eq!(dropped.get(), 0);
    let mut step = loader.runtime.step().unwrap();
    let mut host = step.host().unwrap();
    let kept = host.push_provided(&module, "kept").unwrap().unwrap();
    assert_eq!(host.read_external::<Rc<Counted>>(kept).unwrap().number, 5);
}

/// Puts `head` in front of the list at `list`, and leaves the new list in the place of the old one.
fn prepend(host: &mut Host<'_>, head: Slot, list: Slot) -> Result<(), Fault> {
    let longer = host.push_cons(head, list)?;
    let word = host.base().slot(longer)?.word();
    host.base_mut().pop_to(list)?;
    host.base_mut().push_args(&[word])?;
    Ok(())
}

/// Between a full collection and the end of the next one, a bit that is not set says nothing: the collector may not have come to
/// the external yet. The stress runtime runs whole collections inside a step, so there no collection marks between two calls.
#[test]
fn a_collection_that_marks_drops_no_value() {
    if std::env::var_os("RAGWORT_TEST_RUNTIME").is_some() {
        return;
    }
    let source = "
(require scheme)
(provide bury churn)
(define kept #f)
(define bury (lambda (x n) (if (= n 0) (set! kept x) (bury (cons n x) (- n 1)))))
(define old #f)
(define churn (lambda (n made) (if (= n 0) (set! old made) (churn (- n 1) (cons n made)))))
";
    let dropped = Rc::new(Cell::new(0));
    let mut loader = Loader::scheme(32 << 20);
    let module = loader.add("churn", source);
    let mut step = loader.runtime.step().unwrap();
    let mut host = step.host().unwrap();
    host.set_fuel(FUEL).unwrap();
    let main = host.main_coroutine().unwrap();
    let churn = host.push_provided(&module, "churn").unwrap().unwrap();
    // The external is at the end of a long list, so the collector finds it late.
    let bury = host.push_provided(&module, "bury").unwrap().unwrap();
    let args = [host.push_external(counted(5, &dropped)).unwrap(), host.push_integer(200_000).unwrap()];
    assert!(matches!(host.run_in_coroutine(&main, bury, &args).unwrap(), Resumed::Returned(_)));
    host.base_mut().pop_to(bury).unwrap();
    let mut checked = 0;
    let mut cycles = 0;
    for round in 0..200 {
        // The list of the last round is garbage that has survived for a while, which only a full collection frees.
        let count = host.push_integer(20_000 + 500 * round).unwrap();
        let void = host.push_void().unwrap();
        assert!(matches!(host.run_in_coroutine(&main, churn, &[count, void]).unwrap(), Resumed::Returned(_)));
        host.base_mut().pop_to(count).unwrap();
        // The host looks only when a collection has ended since the last time and the next one marks.
        let ended = host.base().view_record::<records::ExternalMarks>().unwrap().cycles();
        if ended != cycles && host.base().marking().unwrap() {
            host.clear_externals().unwrap();
            assert_eq!(dropped.get(), 0, "round {round}");
            cycles = ended;
            checked += 1;
        }
        if checked == 6 {
            break;
        }
    }
    assert_eq!(checked, 6, "a collection marked after another had ended");
}

/// `(token counter)`: returns a new external whose value counts its drop in `counter`.
fn token(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let counter = Rc::clone(&host.read_external::<Rc<Counted>>(args.at(0)?)?.dropped);
    Ok(Reply::Value(host.push_external(counted(1, &counter))?))
}

fn tokens(functions: &mut HostFunctions) {
    functions.define("token", Arity::Exactly(1), stack(token));
}

/// Externals that die young are dropped by minor collections, both inside a step and between steps. No full collection runs: that
/// would drop the old external that nothing names any more. The stress runtime runs full ones all the time.
#[test]
fn values_of_externals_that_die_young_are_dropped_without_a_full_collection() {
    let source = "
(require scheme)
(provide churn)
(define churn (lambda (counter n) (if (= n 0) #t (begin (rg/host token counter) (churn counter (- n 1))))))
";
    let mut loader = Loader::over(start(32 << 20, &[tokens]).unwrap());
    loader.add_scheme();
    let module = loader.add("churn", source);
    let (old, young) = (Rc::new(Cell::new(0)), Rc::new(Cell::new(0)));
    let root = keep(&mut loader.runtime, 0, &old);
    let counter = keep(&mut loader.runtime, 0, &young);
    loader.runtime.collect().unwrap();
    drop(root);
    {
        let mut step = loader.runtime.step().unwrap();
        let mut host = step.host().unwrap();
        host.set_fuel(FUEL).unwrap();
        let main = host.main_coroutine().unwrap();
        let churn = host.push_provided(&module, "churn").unwrap().unwrap();
        let args = [host.push_root(&counter).unwrap(), host.push_integer(100_000).unwrap()];
        assert!(matches!(host.run_in_coroutine(&main, churn, &args).unwrap(), Resumed::Returned(_)));
    }
    let inside = young.get();
    assert!(inside > 60_000, "{inside} of 100,000 values were dropped inside the step");
    let mut most = 0;
    for _ in 0..1_000 {
        let mut step = loader.runtime.step().unwrap();
        let mut host = step.host().unwrap();
        for _ in 0..100 {
            let slot = host.push_external(counted(1, &young)).unwrap();
            host.base_mut().pop_to(slot).unwrap();
        }
        most = most.max(host.state.externals().live());
    }
    let between = young.get() - inside;
    assert!(between > 60_000 && most < 40_000, "{between} of 100,000 values were dropped between steps, {most} were there at once");
    if std::env::var_os("RAGWORT_TEST_RUNTIME").is_none() {
        assert_eq!(old.get(), 0, "a full collection ran");
    }
    loader.runtime.collect().unwrap();
    assert_eq!((old.get(), loader.runtime.externals()), (1, 1));
}

/// An external that finds no room leaves no report of its value.
#[test]
fn a_push_that_fails_takes_its_report_back() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    // The first one makes the room for the marks.
    host.push_external(Rc::new(0_u8)).unwrap();
    let void = host.push_void().unwrap();
    let list = host.push_void().unwrap();
    let full = loop {
        if let Err(fault) = prepend(&mut host, void, list) {
            break fault;
        }
    };
    assert_eq!(full, Fault::OutOfMemory);
    let owed = host.state.externals().held.borrow().owed;
    assert_eq!(host.push_external(Rc::new(0_u8)), Err(Fault::OutOfMemory));
    assert_eq!(host.state.externals().held.borrow().owed, owed);
    assert_eq!(host.state.externals().live(), 1);
}

/// The export and the write in linear memory make the same external, also while a collection marks.
#[test]
fn an_external_made_while_a_collection_marks_keeps_its_index() {
    let dropped = Rc::new(Cell::new(0));
    let mut runtime = runtime(16 << 20);
    {
        let mut step = runtime.step().unwrap();
        let mut host = step.host().unwrap();
        // Live data, so that a cycle takes several slices.
        let mut list = host.push_void().unwrap();
        for _ in 0..100_000 {
            list = host.push_cons(list, list).unwrap();
            let word = host.base().slot(list).unwrap().word();
            host.base_mut().pop_to(list).unwrap();
            list = host.base_mut().push_args(&[word]).unwrap();
        }
        let root = host.root_slot(list).unwrap();
        drop(step);
        let mut roots = vec![root];
        let mut marked = 0;
        for number in 0..400 {
            let mut step = runtime.step().unwrap();
            let mut host = step.host().unwrap();
            marked += usize::from(host.base().marking().unwrap());
            // The size makes cycles start.
            let slot = host.push_external_sized(counted(number, &dropped), Size::Paced(1 << 20)).unwrap();
            roots.push(host.root_slot(slot).unwrap());
        }
        assert!(marked > 10, "{marked} externals were made while a collection marked");
        runtime.collect().unwrap();
        assert_eq!((dropped.get(), runtime.externals()), (0, 400));
        let mut step = runtime.step().unwrap();
        let mut host = step.host().unwrap();
        for (number, root) in roots[1..].iter().enumerate() {
            let slot = host.push_root(root).unwrap();
            assert_eq!(host.read_external::<Rc<Counted>>(slot).unwrap().number, number);
        }
    }
}

/// An external is one word, the header, whether the host writes it or the export makes it.
#[test]
fn an_external_takes_one_word() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().unwrap();
    let mut host = step.host().unwrap();
    let host = host.base_mut();
    let before = host.view_record::<records::Alloc>().unwrap();
    let (cursor, end, young) = (before.cursor(), before.end(), before.young());
    assert!(end - cursor >= 2, "the window has no room");
    let ours = host.make_external(5, 6).unwrap().word();
    let theirs = host.call_value(Export::MakeExternal, &[5, 6]).unwrap().word();
    for made in [ours, theirs] {
        let external = host.value(made).unwrap().view_cells::<objects::External>().unwrap().unwrap();
        assert_eq!((external.kind(), external.number()), (5, 6));
    }
    let after = host.view_record::<records::Alloc>().unwrap();
    // The stress runtime collects in the call.
    if after.young() > young {
        assert_eq!((after.cursor(), after.young()), (cursor + 2, young + 16));
    }
}
