use ragwort_wasm_engine::layout::INDEX_SHIFT;

use crate::host::base::objects::{Box, TableRecord};
use crate::host::base::{Export, GcRef, Kind, Word, records};
use crate::host::support::{Ended, FUEL, Loader, fixnum, runtime};
use crate::host::{Fault, Host, PrintMode, Root, Shape};

/// Returns `count` names of keys.
fn names(count: usize) -> Vec<String> {
    let mut names = Vec::new();
    for number in 0..count {
        names.push(format!("key-{number}"));
    }
    names
}

fn shape(host: &mut Host<'_>, names: &[String]) -> Shape {
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    host.new_shape(&names).expect("a shape")
}

/// Returns what the memory of the table `value` holds: the number of present values, whether it has a table for other keys, and the
/// values.
fn parts(value: GcRef<'_>) -> (u32, bool, Vec<u64>) {
    let table = value.view_cells::<TableRecord>().expect("sound memory").expect("a table with a shape");
    let mut values = Vec::new();
    for position in 0..table.len() {
        values.push(table.item(position).expect("a value").word().bits());
    }
    assert!(table.shape().expect("sound memory").is_some());
    (table.live(), table.own().expect("sound memory").is_some(), values)
}

#[test]
fn a_shaped_table_is_the_one_that_the_runtime_makes() {
    let mut runtime = runtime(16 << 20);
    let mut host = runtime.host().expect("memory");
    let heap = host.base_mut().call(Export::HeapBase, &[]).expect("a running runtime");
    for count in [0, 1, 2, 15, 16, 17, 64] {
        let names = names(count);
        let top = host.base().stack_top();
        let shape = shape(&mut host, &names);
        assert_eq!(host.base().stack_top(), top);
        let mut slots = Vec::new();
        for number in 0..count {
            slots.push(host.push_integer(number as i64).expect("room"));
        }
        for slot in &slots {
            host.base_mut().push_slot(*slot).expect("room");
        }
        let args = [shape_word(&host, &shape).bits(), count as u64];
        let theirs = host.base_mut().call_value(Export::ShapedTable, &args).expect("room").word();
        let theirs = host.base_mut().push_args(&[theirs]).expect("room");
        let before = host.base().view_record::<records::Alloc>().expect("the window");
        let (cursor, young, room) = (before.cursor(), before.young(), before.end() - before.cursor());
        let ours = host.push_shaped_table(&shape, &slots).expect("room");
        assert_eq!(ours, theirs.above(1));
        if count <= 16 && room > 20 {
            let after = host.base().view_record::<records::Alloc>().expect("the window");
            let size = count as u32 + 3;
            assert_eq!((after.cursor(), after.young()), (cursor + size, young + 8 * size));
        }
        let [ours, theirs] = [ours, theirs].map(|slot| host.base().slot(slot).expect("a table"));
        assert_eq!(ours.kind(), Kind::Table);
        assert_eq!(parts(ours), parts(theirs));
        // The header, which has the number of values, the shape and the other table.
        for word in 0..3 {
            let [ours, theirs] = [ours, theirs].map(|table| {
                let address = heap + 8 * (table.word().bits() >> INDEX_SHIFT) + 8 * word;
                host.base().view().expect("memory").word(address).expect("the word")
            });
            assert_eq!(ours, theirs, "word {word} of a table of {count} keys");
        }
        host.base_mut().pop_to(top.expect("the stack")).expect("the slots");
    }
}

/// Returns the word of the shape object of `shape`.
fn shape_word(host: &Host<'_>, shape: &Shape) -> Word {
    host.read_root(&shape.root).expect("the shape").word()
}

/// Calls the procedure `name` of `module` with a table that has the fields `id`, `name` and `roles`, and prints the result.
fn give_user(loader: &mut Loader, module: &Root, name: &str, frozen: bool) -> String {
    let mut host = loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let user = host.new_shape(&["id", "name", "roles"]).expect("a shape");
    let id = host.push_integer(7).expect("room");
    let text = host.push_string("ada lovelace").expect("room");
    let roles = host.push_vector(&[id, id]).expect("room");
    let table = host.push_shaped_table(&user, &[id, text, roles]).expect("room");
    if frozen {
        host.freeze_table(table).expect("a table");
    }
    let procedure = host.push_provided(module, name).expect("the module").expect("the procedure");
    let main = host.main_coroutine().expect("room");
    let value = match Ended::call(&mut host, &main, procedure, &[table]).expect("the call runs") {
        Ended::Returned(values) => {
            let values = host.push_root(&values).expect("room");
            host.read_list(values).expect("the values").remove(0)
        }
        Ended::Raised(raised) => {
            return host.render_raised(&raised).expect("the report").lines().next().unwrap_or_default().to_string();
        }
        _ => panic!("the call neither returned nor raised"),
    };
    let value = host.push_root(&value).expect("room");
    host.print(value, PrintMode::Write).expect("the value prints")
}

#[test]
fn a_program_uses_a_shaped_table_like_its_own() {
    let mut loader = Loader::scheme(32 << 20);
    let module = loader.add(
        "users",
        "(require scheme)
         (provide fields entries same grow shrink count set)
         (define (fields user) (list user.id user.name (table-ref user 'roles) (table-ref user 'age 'none)))
         (define (entries user) (table->vector user))
         (define (same user)
           (define own (table))
           (table-set! own 'id 7)
           (table-set! own 'name \"ada lovelace\")
           (table-set! own 'roles (vector 7 7))
           (list (equal? user own) (equal? own user)))
         (define (grow user)
           (table-set! user 'age 36)
           (table-set! user \"text\" 1)
           (list user.id user.name user.age (table-ref user \"text\") (table-length user)))
         (define (shrink user)
           (table-delete! user 'name)
           (list (table-has? user 'name) (table-length user) user.roles))
         (define (count user)
           (let loop ((n 0) (sum 0))
             (if (= n 1000) sum (loop (+ n 1) (+ sum user.id)))))
         (define (set user)
           (table-set! user 'id 8)
           (list user.id (table-frozen? user)))",
    );
    for (name, expected) in [
        ("fields", "(7 \"ada lovelace\" #(7 7) none)"),
        ("entries", "#(id 7 name \"ada lovelace\" roles #(7 7))"),
        ("same", "(#t #t)"),
        ("grow", "(7 \"ada lovelace\" 36 1 5)"),
        ("shrink", "(#f 2 #(7 7))"),
        ("count", "7000"),
        ("set", "(8 #f)"),
    ] {
        assert_eq!(give_user(&mut loader, &module, name, false), expected, "{name}");
    }
    // A frozen table can be read and not changed. The next table of the same shape can be changed.
    assert_eq!(give_user(&mut loader, &module, "fields", true), "(7 \"ada lovelace\" #(7 7) none)");
    let refused = give_user(&mut loader, &module, "set", true);
    assert!(refused.contains("table-set!") && refused.contains("immutable"), "{refused}");
    assert_eq!(give_user(&mut loader, &module, "set", false), "(8 #f)");
}

#[test]
fn shaped_tables_keep_what_they_hold_through_collections() {
    let mut runtime = runtime(4 << 20);
    let (few, many, table) = {
        let mut host = runtime.host().expect("memory");
        let few = shape(&mut host, &names(3));
        let many = shape(&mut host, &names(40));
        let text = host.push_string("a text that is too long to be inline").expect("room");
        let inner = host.push_shaped_table(&few, &[text; 3]).expect("room");
        let outer = host.push_shaped_table(&many, &[inner; 40]).expect("room");
        // Garbage of several times the heap.
        for _ in 0..30_000 {
            host.push_shaped_table(&few, &[text; 3]).expect("room");
            host.push_shaped_table(&many, &[inner; 40]).expect("room");
            host.base_mut().pop_args(2).expect("two tables");
        }
        host.base_mut().call_status(Export::MaybeCollect, &[]).expect("a collection");
        (few, many, host.root_slot(outer).expect("room"))
    };
    // Between two runs, a collection may move the shapes and the table.
    for _ in 0..3 {
        runtime.collect().expect("a collection");
    }
    let mut host = runtime.host().expect("memory");
    let table = host.push_root(&table).expect("room");
    let printed = host.print(table, PrintMode::Write).expect("the table prints");
    assert_eq!(printed.matches("a text that is too long to be inline").count(), 120, "{printed}");
    let number = host.push_integer(5).expect("room");
    let inner = host.push_shaped_table(&few, &[number; 3]).expect("room");
    assert_eq!(host.print(inner, PrintMode::Write).as_deref(), Ok("#table((key-0 . 5) (key-1 . 5) (key-2 . 5))"));
    let outer = host.push_shaped_table(&many, &[number; 40]).expect("room");
    let (live, ..) = parts(host.base().slot(outer).expect("a table"));
    assert_eq!(live, 40);
}

#[test]
fn a_shape_can_have_keys_of_any_text() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let long = "k".repeat(2_000);
    let top = host.base().stack_top();
    let shape = host.new_shape(&["id", "", "\u{e9}t\u{e9}", &long]).expect("a shape");
    assert_eq!(host.base().stack_top(), top);
    let number = host.push_integer(1).expect("room");
    let table = host.push_shaped_table(&shape, &[number; 4]).expect("room");
    let printed = host.print(table, PrintMode::Display).expect("the table prints");
    assert_eq!(printed, format!("#table((id . 1) ( . 1) (\u{e9}t\u{e9} . 1) ({long} . 1))"));
    // The keys are the symbols that a program uses.
    for key in ["id", "", "\u{e9}t\u{e9}", &long] {
        let key = host.push_symbol(key).expect("room");
        let words = [table, key].map(|slot| host.base().slot(slot).expect("a slot").word().bits());
        assert_eq!(host.base_mut().call_value(Export::TableGet, &words).expect("a key of the shape").word(), fixnum(1));
    }
    let empty = host.new_shape(&[]).expect("a shape");
    assert!(host.push_shaped_table(&empty, &[]).is_ok());
    // A key that is listed twice breaks the contract of `new_shape`, and must not break the runtime.
    assert!(host.new_shape(&["id", "name", "id"]).is_err());
    assert!(host.new_shape(&["id", "name"]).is_ok());
}

#[test]
fn a_shape_lives_as_long_as_its_handles() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let first = shape(&mut host, &names(2));
    // The same keys in the same order are one shape. Another order is another one.
    let second = shape(&mut host, &names(2));
    let other = host.new_shape(&["key-1", "key-0"]).expect("a shape");
    assert_eq!(shape_word(&host, &first), shape_word(&host, &second));
    assert_ne!(shape_word(&host, &first), shape_word(&host, &other));
    let kept = first.clone();
    drop((first, second));
    host.clear_roots().expect("a running runtime");
    host.base_mut().call_status(Export::MaybeCollect, &[]).expect("a collection");
    let number = host.push_integer(1).expect("room");
    let table = host.push_shaped_table(&kept, &[number, number]).expect("room");
    assert_eq!(host.print(table, PrintMode::Write).as_deref(), Ok("#table((key-0 . 1) (key-1 . 1))"));
}

#[test]
fn a_collection_traces_tables_that_only_a_host_wrote() {
    // The runtime makes no table with a shape in this test, so it knows the type only if it registered it at the start.
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let shape = host.new_shape(&["boxed"]).expect("a shape");
    let bottom = host.push_integer(1).expect("room");
    for number in 0..100 {
        let number = host.push_integer(number).expect("room");
        let boxed = host.push_box(number).expect("room");
        let table = host.push_shaped_table(&shape, &[boxed]).expect("room");
        let table = host.base().slot(table).expect("a table").word();
        // Only the table keeps the box alive.
        host.base_mut().pop_to(number).expect("the slots");
        host.base_mut().push_args(&[table]).expect("room");
    }
    host.base_mut().call_status(Export::MaybeCollect, &[]).expect("a collection");
    // Garbage of several times the heap takes the memory of whatever was freed.
    for _ in 0..100_000 {
        host.push_vector(&[bottom; 16]).expect("room");
        host.base_mut().pop_args(1).expect("the vector");
    }
    for number in 0..100 {
        let table = host.base().slot(bottom.above(number + 1)).expect("a table");
        let table = table.view_cells::<TableRecord>().expect("sound memory").expect("a table with a shape");
        let boxed = table.item(0).expect("the value").view_cells::<Box>().expect("sound memory").expect("a box");
        assert_eq!(boxed.value().word(), fixnum(i64::from(number)));
    }
}

#[test]
fn a_refused_shape_or_table_leaves_the_stack_alone() {
    let mut elsewhere = runtime(4 << 20);
    let foreign = {
        let mut host = elsewhere.host().expect("memory");
        shape(&mut host, &names(1))
    };
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let number = host.push_integer(1).expect("room");
    let two = shape(&mut host, &names(2));
    let top = host.base().stack_top();
    let too_many: Vec<String> = names(65);
    let too_many: Vec<&str> = too_many.iter().map(String::as_str).collect();
    assert_eq!(host.new_shape(&too_many).err(), Some(Fault::OutOfRange));
    assert_eq!(host.push_shaped_table(&two, &[number]), Err(Fault::OutOfRange));
    assert_eq!(host.push_shaped_table(&two, &[number; 3]), Err(Fault::OutOfRange));
    assert_eq!(host.push_shaped_table(&two, &[number; 20]), Err(Fault::OutOfRange));
    assert_eq!(host.push_shaped_table(&two, &[number, number.above(1)]), Err(Fault::OutOfRange));
    assert_eq!(host.push_shaped_table(&foreign, &[number]), Err(Fault::WrongType));
    assert_eq!(host.freeze_table(number), Err(Fault::WrongType));
    assert_eq!(host.base().stack_top(), top);
}

#[test]
fn tables_that_fill_the_memory_fail_and_leave_the_runtime_whole() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let few = shape(&mut host, &names(16));
    let bottom = host.push_integer(1).expect("room");
    let mut made = 0;
    let failed = loop {
        match host.push_shaped_table(&few, &[bottom; 16]) {
            Ok(_) => made += 1,
            Err(fault) => break fault,
        }
    };
    assert_eq!(failed, Fault::OutOfMemory);
    assert!(made > 10_000, "{made} tables of 160 bytes in 4 MB");
    host.base_mut().pop_to(bottom.above(1)).expect("the tables");
    host.base_mut().call_status(Export::MaybeCollect, &[]).expect("a collection");
    host.push_shaped_table(&few, &[bottom; 16]).expect("room again");
}

/// Programs read the fields of a table whose host made some of them read-only, and change the others.
#[test]
fn a_host_makes_tables_with_read_only_keys() {
    let mut loader = Loader::scheme(32 << 20);
    let module = loader.add(
        "locked",
        "(require scheme)
         (provide seen)
         (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
         (define (seen user)
           (set! user.name \"grace\")
           (list user.id user.name (table-frozen? user 'id) (table-frozen? user 'name) (table-frozen? user)
                 (kind-of (lambda () (set! user.id 8))) (kind-of (lambda () (table-delete! user 'id)))))",
    );
    // A table that is made in linear memory, and one that the runtime makes.
    for count in [2, 20] {
        let mut host = loader.runtime.host().expect("memory");
        host.set_fuel(FUEL).expect("a running runtime");
        let mut keys = vec!["id".to_string(), "name".to_string()];
        keys.extend(names(count - 2));
        let plain = shape(&mut host, &keys);
        let locked = host.freeze_shape_keys(&plain, &[0]).expect("a shape");
        let again = shape(&mut host, &keys);
        assert_eq!(shape_word(&host, &plain).bits(), shape_word(&host, &again).bits());
        assert_ne!(shape_word(&host, &plain).bits(), shape_word(&host, &locked).bits());
        let value = host.push_integer(7).expect("room");
        let table = host.push_shaped_table(&locked, &vec![value; count]).expect("room");
        let procedure = host.push_provided(&module, "seen").expect("the module").expect("the procedure");
        let main = host.main_coroutine().expect("room");
        let Ended::Returned(values) = Ended::call(&mut host, &main, procedure, &[table]).expect("the call runs") else { panic!("the call returns") };
        let values = host.push_root(&values).expect("room");
        assert_eq!(host.print(values, PrintMode::Write).expect("the value prints"), "((7 \"grace\" #t #f #f immutable immutable))");
    }
}

#[test]
fn read_only_keys_of_a_shape_add_up() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let plain = shape(&mut host, &names(64));
    let first = host.freeze_shape_keys(&plain, &[0]).expect("a shape");
    let both = host.freeze_shape_keys(&first, &[63]).expect("a shape");
    let same = host.freeze_shape_keys(&plain, &[63, 0, 63]).expect("a shape");
    assert_eq!(shape_word(&host, &both).bits(), shape_word(&host, &same).bits());
    let none = host.freeze_shape_keys(&plain, &[]).expect("a shape");
    assert_eq!(shape_word(&host, &none).bits(), shape_word(&host, &plain).bits());
    let top = host.base().stack_top();
    assert_eq!(host.freeze_shape_keys(&plain, &[64]).err(), Some(Fault::OutOfRange));
    let few = shape(&mut host, &names(2));
    assert_eq!(host.freeze_shape_keys(&few, &[1, 2]).err(), Some(Fault::OutOfRange));
    assert_eq!(host.base().stack_top(), top);
}
