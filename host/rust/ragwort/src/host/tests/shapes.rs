use ragwort_wasm_engine::layout::{INDEX_SHIFT, SHAPE_CHECKED, VALUE_TRUE};

use crate::host::base::objects::{Box, TableRecord};
use crate::host::base::{Export, GcRef, Kind, Word, records};
use crate::host::support::{Ended, FUEL, Loader, fixnum, runtime};
use crate::host::{CompilerOptions, Constructors, Fault, Host, Loaded, PrintMode, Root, Shape};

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

/// Returns the first result of the procedure `name` of `module` with `args`.
fn call_with(loader: &mut Loader, module: &Root, name: &str, args: &[&Root]) -> Root {
    let mut host = loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let procedure = host.push_provided(module, name).expect("the module").expect("the procedure");
    let mut slots = Vec::new();
    for arg in args {
        slots.push(host.push_root(arg).expect("room"));
    }
    let main = host.main_coroutine().expect("room");
    match Ended::call(&mut host, &main, procedure, &slots).expect("the call runs") {
        Ended::Returned(values) => {
            let values = host.push_root(&values).expect("room");
            host.read_list(values).expect("the values").remove(0)
        }
        Ended::Raised(raised) => panic!("{}", host.render_raised(&raised).expect("the report")),
        _ => panic!("the call neither returned nor raised"),
    }
}

fn printed(loader: &mut Loader, value: &Root) -> String {
    let mut host = loader.runtime.host().expect("memory");
    let value = host.push_root(value).expect("room");
    host.print(value, PrintMode::Write).expect("the value prints")
}

#[test]
fn a_program_and_a_host_share_a_table_type() {
    share_a_table_type(CompilerOptions::DEFAULT);
    share_a_table_type(CompilerOptions { tier: crate::host::Tier::Bytecode, ..CompilerOptions::DEFAULT });
}

fn share_a_table_type(options: CompilerOptions) {
    let mut loader = Loader::scheme(32 << 20);
    loader.options = options;
    let module = loader.add(
        "messages",
        "(require scheme)
         (provide message-type make describe edit)
         (define-table-type message (id (content #:mutable)))
         (define (make id content) (message id content))
         (define (describe m) (list (message? m) (match m [(message id content) (list id content)]) (equal? m (message m.id m.content))))
         (define (edit m) (set! m.content \"edited\") (guard (e [#t (list m.content (error-object-kind e))]) (set! m.id 1)))",
    );
    let (kind, ours) = {
        let mut host = loader.runtime.host().expect("memory");
        let provided = host.push_provided(&module, "message-type").expect("the module").expect("the type");
        let kind = host.table_type(provided).expect("sound memory").expect("a type");
        let id = host.push_integer(7).expect("room");
        let content = host.push_string("a message of the host").expect("room");
        assert_eq!(host.push_shaped_table(&kind, &[id]), Err(Fault::OutOfRange));
        let ours = host.push_shaped_table(&kind, &[id, content]).expect("room");
        assert_eq!(host.is_of_type(ours, &kind), Ok(true));
        assert_eq!(host.table_type(ours).expect("sound memory").map(|_| ()), None);
        (kind, host.root_slot(ours).expect("room"))
    };
    let described = call_with(&mut loader, &module, "describe", &[&ours]);
    assert_eq!(printed(&mut loader, &described), "(#t (7 \"a message of the host\") #t)");
    let edited = call_with(&mut loader, &module, "edit", &[&ours]);
    assert_eq!(printed(&mut loader, &edited), "(\"edited\" immutable)");
    let theirs = call_with(&mut loader, &module, "make", &[&ours, &ours]);
    let mut host = loader.runtime.host().expect("memory");
    let theirs = host.push_root(&theirs).expect("room");
    assert_eq!(host.is_of_type(theirs, &kind), Ok(true));
}

#[test]
fn a_program_tests_for_a_type_that_the_host_made() {
    test_for_a_type_of_the_host(CompilerOptions::DEFAULT);
    test_for_a_type_of_the_host(CompilerOptions { tier: crate::host::Tier::Bytecode, ..CompilerOptions::DEFAULT });
}

fn test_for_a_type_of_the_host(options: CompilerOptions) {
    let mut loader = Loader::scheme(32 << 20);
    loader.options = options;
    let module = loader.add(
        "events",
        "(require scheme)
         (provide describe)
         (define (describe event kind) (list (table-type? kind) (table-of-type? event kind) (table-of-type? (table 'id 1 'name 2) kind) event.id (table-ref (table-meta event) 'host)
           (guard (e [#t (error-object-kind e)]) event.nam) (guard (e [#t (error-object-kind e)]) (set! event.id 2)) (begin (set! event.name \"new\") event.name)))",
    );
    let (event, kind) = {
        let mut host = loader.runtime.host().expect("memory");
        let meta = host.new_shape(&["host"]).expect("a shape");
        let yes = host.push_boolean(true).expect("room");
        let meta = host.push_shaped_table(&meta, &[yes]).expect("room");
        let kind = host.new_table_type("event", &["id", "name"], &[1], Some(meta)).expect("a type");
        let id = host.push_integer(5).expect("room");
        let event = host.push_shaped_table(&kind, &[id, yes]).expect("room");
        assert_eq!(host.print(event, PrintMode::Write).as_deref(), Ok("#(struct:event 5 #t)"));
        let pushed = host.push_table_type(&kind).expect("room");
        assert_eq!(host.print(pushed, PrintMode::Write).as_deref(), Ok("#<table-type:event>"));
        (host.root_slot(event).expect("room"), host.root_slot(pushed).expect("room"))
    };
    let described = call_with(&mut loader, &module, "describe", &[&event, &kind]);
    assert_eq!(printed(&mut loader, &described), "(#t #t #f 5 #t no-field immutable \"new\")");
}

/// The host reads memory where a program calls `table-of-type?`, so both must agree on every form that a table can have.
#[test]
fn a_host_and_a_program_agree_on_the_type_of_a_value() {
    let mut loader = Loader::scheme(32 << 20);
    let module = loader.add(
        "values",
        "(require scheme)
         (provide kinds all answers)
         (define names '(a b c d e f g h i j k l m n o p q r))
         (enum Shape (Circle radius) Empty)
         (define made (list (make-table-type 'two '(x y) '(x y)) (make-table-type 'two '(x y) '(x y)) (make-table-type 'many names names) (make-table-type 'none '() '())))
         (define kinds (append made (list Shape Shape:Circle-type)))
         (define (make kind)
           (cond ((eq? kind (list-ref kinds 2)) (apply make-typed-table kind names)) ((eq? kind (list-ref kinds 3)) (make-typed-table kind)) (else (make-typed-table kind 1 2))))
         (define (forms kind)
           (define key (if (eq? kind (list-ref kinds 2)) 'c 'x))
           (define keyed (if (eq? kind (list-ref kinds 3)) (make kind) (table-freeze! (make kind) key)))
           (list (make kind) (table-freeze! (make kind)) keyed (table-freeze! (table-copy keyed)) (table-copy (make kind))))
         (define grown (table 'x 1 'y 2))
         (table-set! grown 'z 3)
         (table-delete! grown 'x)
         (define all (append (apply append (map forms made)) kinds
           (list (Shape:Circle 1) (table-freeze! (Shape:Circle 1)) Shape:Empty {'x 1 'y 2} (table-freeze! {'x 1 'y 2}) grown (table 1 2) (make-table) 1 \"text\" 'x '() (list 1) (vector 1) car)))
         (define answers (map (lambda (value) (map (lambda (kind) (table-of-type? value kind)) kinds)) all))",
    );
    let mut host = loader.runtime.host().expect("memory");
    let mut lists = Vec::new();
    for name in ["kinds", "all", "answers"] {
        let list = host.push_provided(&module, name).expect("the module").expect("the list");
        lists.push(host.read_list(list).expect("a list"));
    }
    let mut kinds = Vec::new();
    for kind in &lists[0] {
        let slot = host.push_root(kind).expect("room");
        kinds.push(host.table_type(slot).expect("sound memory").expect("a type"));
    }
    let mut yes = 0;
    for (value, row) in lists[1].iter().zip(&lists[2]) {
        let (value, row) = (host.push_root(value).expect("room"), host.push_root(row).expect("room"));
        for (kind, answer) in kinds.iter().zip(host.read_list(row).expect("a list")) {
            let expected = host.read_root(&answer).expect("the answer").word().bits() == VALUE_TRUE;
            assert_eq!(host.is_of_type(value, kind), Ok(expected), "{}", host.print(value, PrintMode::Write).expect("the value prints"));
            yes += usize::from(expected);
        }
    }
    assert_eq!((yes, lists[1].len()), (25, 41));
    // A shape is no type, so no table is one of it.
    let shape = host.new_shape(&["x", "y"]).expect("a shape");
    let one = host.push_integer(1).expect("room");
    let plain = host.push_shaped_table(&shape, &[one, one]).expect("room");
    assert_eq!(host.is_of_type(plain, &shape), Ok(false));
    let pushed = host.push_table_type(&shape).expect("room");
    assert!(host.table_type(pushed).expect("sound memory").is_none());
}

const LITE: CompilerOptions = CompilerOptions { tier: crate::host::Tier::Bytecode, ..CompilerOptions::DEFAULT };

/// Makes the module `bot/events` of `types` and adds it to the libraries of `loader`.
fn add_types(loader: &mut Loader, types: &[&Shape], constructors: Constructors) -> Root {
    let mut host = loader.runtime.host().expect("memory");
    host.set_compiler_options(&loader.options).expect("the options");
    host.set_fuel(FUEL).expect("a running runtime");
    let events = host.new_type_module("bot/events", types, constructors).expect("the module");
    let libraries = host.push_root(&loader.libraries).expect("room");
    let name = host.push_string("bot/events").expect("room");
    let module = host.push_root(&events).expect("room");
    host.table_set(libraries, name, module).expect("room");
    events
}

/// Returns an enum with a meta table that has the key `source`.
fn new_event(host: &mut Host<'_>) -> Shape {
    let meta = host.new_shape(&["source"]).expect("a shape");
    let source = host.push_string("host").expect("room");
    let meta = host.push_shaped_table(&meta, &[source]).expect("room");
    let top = host.base().stack_top();
    let event = host.new_enum("Event", &[("Message", &["id", "content"]), ("Ready", &[]), ("Left", &["id"])], Some(meta)).expect("an enum");
    assert_eq!(host.base().stack_top(), top);
    event
}

/// Each tier makes the module of the enum, and each uses it. The module also has a type before the enum and one after it.
#[test]
fn programs_match_an_enum_that_the_host_made() {
    for (types, program) in [(CompilerOptions::DEFAULT, CompilerOptions::DEFAULT), (LITE, LITE), (CompilerOptions::DEFAULT, LITE), (LITE, CompilerOptions::DEFAULT)] {
        let mut loader = Loader::scheme(32 << 20);
        loader.options = types;
        let (event, user, channel) = {
            let mut host = loader.runtime.host().expect("memory");
            (new_event(&mut host), host.new_table_type("user", &["name"], &[], None).expect("a type"), host.new_table_type("channel", &["name"], &[], None).expect("a type"))
        };
        let events_module = add_types(&mut loader, &[&user, &event, &channel], Constructors::Provide);
        loader.options = program;
        let module = loader.add("handler", "(require scheme bot/events)
            (provide handle make)
            (define (handle event)
              (list (Event? event) (variant-index event Event)
                    (if (Event? event)
                        (match event
                          [(Event:Left id) (list 'left id (table-ref (table-meta event) 'source))]
                          [Event:Ready 'ready]
                          [(Event:Message id content) (list 'message id content (Event:Message? event))])
                        (match event [(user name) (list 'user name)] [(channel name) (list 'channel name)] [_ 'other]))))
            (define (make id) (list (Event:Message id \"made\") Event:Ready (table-of-type? (Event:Left id) Event:Left-type)))");
        let values = {
            let mut host = loader.runtime.host().expect("memory");
            let id = host.push_integer(7).expect("room");
            let text = host.push_string("hello").expect("room");
            let [message, ready, left] = event.variants() else { panic!("three variants") };
            let made = [(message, &[id, text][..]), (ready, &[]), (left, &[id]), (&user, &[text]), (&channel, &[text])];
            let mut values = Vec::new();
            for (kind, fields) in made {
                let slot = host.push_shaped_table(kind, fields).expect("room");
                assert_eq!(host.is_of_type(slot, &event), Ok(values.len() < 3));
                assert_eq!(host.is_of_type(slot, kind), Ok(true));
                values.push(host.root_slot(slot).expect("room"));
            }
            values.push(host.root_slot(id).expect("room"));
            values
        };
        let expected = ["(#t 0 (message 7 \"hello\" #t))", "(#t 1 ready)", "(#t 2 (left 7 \"host\"))", "(#f #f (user \"hello\"))", "(#f #f (channel \"hello\"))", "(#f #f other)"];
        for (value, expected) in values.iter().zip(expected) {
            let handled = call_with(&mut loader, &module, "handle", &[value]);
            assert_eq!(printed(&mut loader, &handled), expected);
        }
        let made = call_with(&mut loader, &module, "make", &[&values[5]]);
        assert_eq!(printed(&mut loader, &made), "((Event:Message 7 \"made\") Event:Ready #t)");
        // The host finds the enum and the types of the variants in the module too.
        let mut host = loader.runtime.host().expect("memory");
        let ready = host.push_root(&values[1]).expect("room");
        for (name, expected) in [("Event", true), ("Event:Ready-type", true), ("Event:Message-type", false)] {
            let slot = host.push_provided(&events_module, name).expect("the module").expect("the type");
            let kind = host.table_type(slot).expect("sound memory").expect("a type");
            assert_eq!((host.is_of_type(ready, &kind), kind.variants().len()), (Ok(expected), 0), "{name}");
        }
    }
}

/// A shape of `new_shape` and a twin of a type are no types, so both tiers refuse them.
#[test]
fn a_shape_that_is_no_type_has_no_tables() {
    for options in [CompilerOptions::DEFAULT, LITE] {
        let mut loader = Loader::scheme(32 << 20);
        loader.options = options;
        let module = loader.add("handler", "(require scheme)
            (provide test)
            (define (test value kind) (guard (c (#t (error-object-kind c))) (table-of-type? value kind)))");
        let (value, kinds) = {
            let mut host = loader.runtime.host().expect("memory");
            let user = host.new_table_type("user", &["name"], &[0], None).expect("a type");
            let twin = host.freeze_shape_keys(&user, &[0]).expect("a twin");
            let plain = host.new_shape(&["name"]).expect("a shape");
            let name = host.push_string("ann").expect("room");
            let value = host.push_shaped_table(&user, &[name]).expect("room");
            let value = host.root_slot(value).expect("room");
            let mut kinds = Vec::new();
            for kind in [&user, &twin, &plain] {
                let slot = host.push_table_type(kind).expect("room");
                kinds.push(host.root_slot(slot).expect("room"));
            }
            (value, kinds)
        };
        for (kind, expected) in kinds.iter().zip(["#t", "wrong-type", "wrong-type"]) {
            let tested = call_with(&mut loader, &module, "test", &[&value, kind]);
            assert_eq!(printed(&mut loader, &tested), expected);
        }
    }
}

/// The host makes the events, and programs only read and match them.
#[test]
fn a_module_of_types_can_leave_out_the_constructors() {
    for (types, program) in [(CompilerOptions::DEFAULT, CompilerOptions::DEFAULT), (LITE, LITE), (CompilerOptions::DEFAULT, LITE), (LITE, CompilerOptions::DEFAULT)] {
        let mut loader = Loader::scheme(32 << 20);
        loader.options = types;
        let (event, user) = {
            let mut host = loader.runtime.host().expect("memory");
            (new_event(&mut host), host.new_table_type("user", &["name"], &[], None).expect("a type"))
        };
        add_types(&mut loader, &[&event, &user], Constructors::Omit);
        loader.options = program;
        let module = loader.add("handler", "(require scheme bot/events)
            (provide handle make)
            (define (handle value)
              (if (Event? value)
                  (match value [(Event:Message id content) (list id content)] [Event:Ready 'ready] [(Event:Left id) id])
                  (match value [(user name) name])))
            (define (kind-of thunk) (guard (c (#t (error-object-kind c))) (thunk)))
            (define (make value)
              (list (kind-of (lambda () (user \"ann\"))) (kind-of (lambda () (Event:Message 1 2))) (map table-type? (list user Event:Message Event:Left)) (eq? user user-type) Event:Ready))");
        let values = {
            let mut host = loader.runtime.host().expect("memory");
            let text = host.push_string("hello").expect("room");
            let [message, ready, _] = event.variants() else { panic!("three variants") };
            let mut values = Vec::new();
            for (kind, fields) in [(message, &[text, text][..]), (ready, &[]), (&user, &[text])] {
                let slot = host.push_shaped_table(kind, fields).expect("room");
                values.push(host.root_slot(slot).expect("room"));
            }
            values
        };
        for (value, expected) in values.iter().zip(["(\"hello\" \"hello\")", "ready", "\"hello\""]) {
            let handled = call_with(&mut loader, &module, "handle", &[value]);
            assert_eq!(printed(&mut loader, &handled), expected);
        }
        let made = call_with(&mut loader, &module, "make", &[&values[0]]);
        assert_eq!(printed(&mut loader, &made), "(not-procedure not-procedure (#t #t #t) #t Event:Ready)");
    }
}

/// The reason why a program that forgets a variant of the host's enum does not load.
#[test]
fn a_match_must_cover_an_enum_that_the_host_made() {
    let mut loader = Loader::scheme(32 << 20);
    let event = new_event(&mut loader.runtime.host().expect("memory"));
    add_types(&mut loader, &[&event], Constructors::Omit);
    let text = "(require scheme bot/events) (define (f event) (match event [(Event:Message id content) id] [Event:Ready 0]))";
    let mut host = loader.runtime.host().expect("memory");
    let libraries = host.push_root(&loader.libraries).expect("room");
    let Loaded::Failed(error) = host.load("handler", &[("handler", text)], libraries, &[]).expect("a load") else { panic!("a missing variant loaded") };
    let error = host.push_root(&error).expect("room");
    let problem = host.load_problem(error).expect("the problem").to_string();
    assert!(problem.contains("match has no clause for `Event:Left`"), "{problem}");
}

#[test]
fn a_refused_enum_leaves_the_stack_alone() {
    let mut loader = Loader::scheme(32 << 20);
    let mut host = loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let number = host.push_integer(1).expect("room");
    let (event, other) = (new_event(&mut host), new_event(&mut host));
    let top = host.base().stack_top();
    assert_eq!(host.new_enum("Event", &[("Twice", &["a", "a"])], None).err(), Some(Fault::Duplicate));
    assert_eq!(host.new_enum("Event", &[("Wide", &["a"; 65])], None).err(), Some(Fault::OutOfRange));
    assert_eq!(host.new_enum("Event", &[("Message", &["id"])], Some(number)).err(), Some(Fault::WrongType));
    // A variant cannot be given to programs without its enum, since `match` could not tell which ones are missing.
    let [message, ready, left] = event.variants() else { panic!("three variants") };
    assert_eq!(host.new_type_module("types", &[message], Constructors::Provide).err(), Some(Fault::WrongType));
    assert_eq!(host.new_type_module("types", &[&event, message], Constructors::Provide).err(), Some(Fault::WrongType));
    assert_eq!(host.new_type_module("types", &[&event, &event], Constructors::Provide).err(), Some(Fault::Duplicate));
    // `match` jumps by the position of a variant, so a host that pushes them in another order, or those of another enum, is refused.
    for variants in [[ready, message, left], [message, ready, ready], [message, ready, &other.variants()[2]]] {
        let mixed = Shape { variants: variants.map(Shape::clone).into(), ..event.clone() };
        assert_eq!(host.new_type_module("types", &[&mixed], Constructors::Provide).err(), Some(Fault::WrongType));
    }
    let same = host.new_enum("Event", &[("Message", &["id"]), ("Message", &["id"])], None).expect("an enum");
    assert_eq!(host.new_type_module("types", &[&same], Constructors::Provide).err(), Some(Fault::Duplicate));
    assert_eq!(host.base().stack_top(), top);
    assert_eq!(host.new_enum("Nothing", &[], None).err(), Some(Fault::NoVariants));
    assert!(host.new_type_module("types", &[&event], Constructors::Provide).is_ok());
    assert_eq!(host.base().stack_top(), top);
}

/// Makes the module `bot/events` of two types and adds it to the libraries of `loader`. Returns the types `message` and `ready`, and the module.
fn add_events(loader: &mut Loader) -> ([Shape; 2], Root) {
    let mut host = loader.runtime.host().expect("memory");
    host.set_compiler_options(&loader.options).expect("the options");
    host.set_fuel(FUEL).expect("a running runtime");
    let meta = host.new_shape(&["source"]).expect("a shape");
    let source = host.push_string("host").expect("room");
    let meta = host.push_shaped_table(&meta, &[source]).expect("room");
    let message = host.new_table_type("message", &["id", "content"], &[1], Some(meta)).expect("a type");
    let ready = host.new_table_type("ready", &[], &[], None).expect("a type");
    let top = host.base().stack_top();
    let events = host.new_type_module("bot/events", &[&message, &ready], Constructors::Provide).expect("the module");
    assert_eq!(host.base().stack_top(), top);
    let libraries = host.push_root(&loader.libraries).expect("room");
    let name = host.push_string("bot/events").expect("room");
    let module = host.push_root(&events).expect("room");
    host.table_set(libraries, name, module).expect("room");
    ([message, ready], events)
}

const HANDLER: &str = "(provide handle make)
    (define (handle event)
      (match event
        [(message id content) (list 'message id content (message? event) (table-ref (table-meta event) 'source))]
        [(ready) 'ready]
        [_ 'other]))
    (define (make id) (define made (message id \"made\")) (set! made.content \"changed\") made)";

/// Each tier makes the module of types, and each uses it.
#[test]
fn programs_match_types_that_the_host_made() {
    for (types, program) in [(CompilerOptions::DEFAULT, CompilerOptions::DEFAULT), (LITE, LITE), (CompilerOptions::DEFAULT, LITE), (LITE, CompilerOptions::DEFAULT)] {
        let mut loader = Loader::scheme(32 << 20);
        loader.options = types;
        let ([message, ready], events_module) = add_events(&mut loader);
        loader.options = program;
        let module = loader.add("handler", &format!("(require scheme bot/events) {HANDLER}"));
        let events = {
            let mut host = loader.runtime.host().expect("memory");
            let id = host.push_integer(7).expect("room");
            let text = host.push_string("hello").expect("room");
            let first = host.push_shaped_table(&message, &[id, text]).expect("room");
            let second = host.push_shaped_table(&ready, &[]).expect("room");
            [first, second, id].map(|slot| host.root_slot(slot).expect("room"))
        };
        for (event, expected) in events.iter().zip(["(message 7 \"hello\" #t \"host\")", "ready", "other"]) {
            let handled = call_with(&mut loader, &module, "handle", &[event]);
            assert_eq!(printed(&mut loader, &handled), expected);
        }
        let made = call_with(&mut loader, &module, "make", &[&events[2]]);
        assert_eq!(printed(&mut loader, &made), "#(struct:message 7 \"changed\")");
        let mut host = loader.runtime.host().expect("memory");
        let made = host.push_root(&made).expect("room");
        assert_eq!(host.is_of_type(made, &message), Ok(true));
        assert_eq!(host.is_of_type(made, &ready), Ok(false));
        let provided = host.push_provided(&events_module, "message-type").expect("the module").expect("the type");
        assert!(host.table_type(provided).expect("sound memory").is_some());
    }
}

/// The module lives on in the table of libraries, and a later load still knows its types.
#[test]
fn a_module_of_types_survives_collections() {
    let mut loader = Loader::scheme(32 << 20);
    drop(add_events(&mut loader));
    for round in 0..20 {
        loader.runtime.collect().expect("a collection");
        let last = loader.last(&format!("(require scheme bot/events) (match (message {round} 'x) [(message id _) id])"));
        assert_eq!(printed(&mut loader, &last), round.to_string());
    }
}

/// A module that is made again and again leaves nothing behind.
#[test]
fn modules_of_types_that_nothing_uses_are_freed() {
    let mut loader = Loader::scheme(32 << 20);
    loader.options = LITE;
    let mut sizes = Vec::new();
    for round in 0..400 {
        drop(add_events(&mut loader));
        if round % 100 == 99 {
            loader.runtime.collect().expect("a collection");
            loader.runtime.collect().expect("a collection");
            sizes.push(loader.used());
        }
    }
    assert!(sizes[3] < sizes[1] + (32 << 10), "{sizes:?}");
}

#[test]
fn a_refused_module_of_types_leaves_the_stack_alone() {
    let mut runtime = runtime(8 << 20);
    let mut host = runtime.host().expect("memory");
    let plain = host.new_shape(&["a"]).expect("a shape");
    let first = host.new_table_type("same", &["a"], &[], None).expect("a type");
    let second = host.new_table_type("same", &["b"], &[], None).expect("a type");
    let top = host.base().stack_top();
    assert_eq!(host.new_type_module("types", &[&plain], Constructors::Provide).err(), Some(Fault::WrongType));
    assert_eq!(host.new_type_module("types", &[&first, &second], Constructors::Provide).err(), Some(Fault::Duplicate));
    // The type `a?` has the name of the predicate of `a`.
    let clashing = ["a", "a?"].map(|name| host.new_table_type(name, &[], &[], None).expect("a type"));
    assert_eq!(host.new_type_module("types", &[&clashing[0], &clashing[1]], Constructors::Provide).err(), Some(Fault::Duplicate));
    assert_eq!(host.base().stack_top(), top);
    assert!(host.new_type_module("types", &[&second], Constructors::Provide).is_ok());
    assert!(host.new_type_module("none", &[], Constructors::Provide).is_ok());
    assert_eq!(host.base().stack_top(), top);
}

#[test]
fn a_refused_table_type_leaves_the_stack_alone() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let number = host.push_integer(1).expect("room");
    let top = host.base().stack_top();
    let many = names(65);
    let many: Vec<&str> = many.iter().map(String::as_str).collect();
    assert_eq!(host.new_table_type("kind", &many, &[], None).err(), Some(Fault::OutOfRange));
    assert_eq!(host.new_table_type("kind", &["a"], &[1], None).err(), Some(Fault::OutOfRange));
    assert_eq!(host.new_table_type("kind", &["a"], &[0], Some(number)).err(), Some(Fault::WrongType));
    assert_eq!(host.new_table_type("kind", &["a", "a"], &[], None).err(), Some(Fault::Duplicate));
    assert_eq!(host.new_shape(&["a", "b", "a"]).err(), Some(Fault::Duplicate));
    let all: Vec<usize> = (0..64).collect();
    let widest = host.new_table_type("kind", &many[..64], &all, None).expect("a type");
    assert_eq!(host.base().stack_top(), top);
    let table = host.push_shaped_table(&widest, &[number; 64]).expect("room");
    assert_eq!(host.is_of_type(table, &widest), Ok(true));
    assert_eq!(host.is_of_type(number, &widest), Ok(false));
}

#[test]
fn a_table_type_lives_as_long_as_its_handles() {
    let mut runtime = runtime(4 << 20);
    let mut host = runtime.host().expect("memory");
    let kind = host.new_table_type("kind", &["a"], &[], None).expect("a type");
    let kept = kind.clone();
    drop(kind);
    for _ in 0..50 {
        // Types that nothing holds, whose memory a collection takes back.
        for _ in 0..200 {
            host.new_table_type("other", &["a"], &[], None).expect("room");
        }
        host.clear_roots().expect("a running runtime");
        host.base_mut().call_status(Export::Collect, &[]).expect("a collection");
    }
    let number = host.push_integer(1).expect("room");
    let table = host.push_shaped_table(&kept, &[number]).expect("room");
    assert_eq!(host.is_of_type(table, &kept), Ok(true));
    assert_eq!(host.print(table, PrintMode::Write).as_deref(), Ok("#(struct:kind 1)"));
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

/// Marks `kind` as a type of typed code. Only typed code will be able to make such a type, so this writes the bit into its shape.
fn mark_checked(host: &mut Host<'_>, kind: &Shape) {
    let top = host.base().stack_top().expect("a stack");
    let slot = host.push_table_type(kind).expect("room");
    let word = host.base().slot(slot).expect("a slot").word().bits();
    let heap = host.base().addresses().heap_base;
    let address = heap + u32::try_from(word >> INDEX_SHIFT).expect("a word index") * 8;
    let header = host.base().view().expect("memory").word(u64::from(address)).expect("a header");
    // `props` is at bit 17 of the header.
    let header = header | u64::from(SHAPE_CHECKED) << 17;
    host.base_mut().write(address, &header.to_le_bytes()).expect("memory");
    host.base_mut().pop_to(top).expect("the slots");
}

/// Typed code relies on what the fields of its types hold, so no other code can make a table of such a type. It can still read, copy and test one.
#[test]
fn only_typed_code_makes_tables_of_its_types() {
    refuse_a_type_of_typed_code(CompilerOptions::DEFAULT);
    refuse_a_type_of_typed_code(CompilerOptions { tier: crate::host::Tier::Bytecode, ..CompilerOptions::DEFAULT });
}

fn refuse_a_type_of_typed_code(options: CompilerOptions) {
    let mut loader = Loader::scheme(32 << 20);
    loader.options = options;
    let (event, kind) = {
        let mut host = loader.runtime.host().expect("memory");
        let made = host.new_table_type("event", &["id", "name"], &[1], None).expect("a type");
        let one = host.push_integer(1).expect("room");
        let event = host.push_shaped_table(&made, &[one, one]).expect("room");
        mark_checked(&mut host, &made);
        let pushed = host.push_table_type(&made).expect("room");
        let kind = host.table_type(pushed).expect("sound memory").expect("a type");
        let locked = host.freeze_shape_keys(&kind, &[1]).expect("a shape");
        for shape in [&kind, &locked] {
            assert_eq!(host.push_shaped_table(shape, &[one, one]), Err(Fault::WrongType));
        }
        // The export refuses it too, for a host that does not look at the mark.
        host.base_mut().push_slot(one).expect("room");
        host.base_mut().push_slot(one).expect("room");
        let word = host.base().slot(pushed).expect("a slot").word().bits();
        assert_eq!(host.base_mut().call_push(Export::ShapedTable, &[word, 2]), Err(Fault::WrongType));
        (host.root_slot(event).expect("room"), kind)
    };
    add_types(&mut loader, &[&kind], Constructors::Provide);
    let module = loader.add(
        "forge",
        "(require scheme bot/events)
         (provide tries uses)
         (define-syntax try (syntax-rules () [(_ e) (guard (x [#t (error-object-kind x)]) e)]))
         (define (tries kind real)
           (list (try (make-typed-table kind 1 2)) (try (apply make-typed-table kind '(1 2))) (try (rg/intr make-typed-table kind 1 2)) (try (rg/intr/apply make-typed-table kind '(1 2)))
             (try (event 1 2)) (try (apply event '(1 2))) (try (table-ref (event 1 2) 'id)) (try (table-freeze! (event 1 2))) (try (rg/intr make-typed-table event-type 1 2))
             (try (struct-copy event real (id 2)))))
         (define (uses kind real) (list (table-of-type? real kind) (event? (table-copy real)) (event? (table 'id 1 'name 2)) real.id (match real [(event id name) (+ id name)])))",
    );
    let tried = call_with(&mut loader, &module, "tries", &[&kind.root, &event]);
    assert_eq!(printed(&mut loader, &tried), format!("({})", ["wrong-type"; 10].join(" ")));
    let used = call_with(&mut loader, &module, "uses", &[&kind.root, &event]);
    assert_eq!(printed(&mut loader, &used), "(#t #t #f 1 2)");
}
