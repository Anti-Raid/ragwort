//! Tables, vectors and strings that the host keeps, as programs see them.

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

use ragwort_wasm_engine::layout::{
    HOST_OBJECT_OP_TABLE_GET, HOST_OBJECT_OP_TABLE_LEN, HOST_OBJECT_OP_TABLE_SET, HOST_OBJECT_OP_TAKE_TEXT,
    HOST_OBJECT_OP_STRING_TEXT, HOST_OBJECT_OP_VECTOR_GET, STATUS_IMMUTABLE, STATUS_INVALID_ARG, STATUS_TYPE,
};

use super::support::{FUEL, Loader};
use crate::host::base::{Export, Slot};
use crate::host::{
    EXTERNAL_TEXT, ExternalTable, ExternalValue, ExternalVector, Externals, Fault, Host, Loaded, PlainValue, PrintMode, Refused, Resumed, Root,
};

const HEAP: u32 = 48 << 20;

/// What the runtime asked of the host.
#[derive(Default)]
struct Counts {
    reads: RefCell<Vec<String>>,
    listings: Cell<u32>,
    writes: Cell<u32>,
    dropped: Cell<u32>,
}

impl Counts {
    fn read(&self, key: PlainValue<'_>) {
        self.reads.borrow_mut().push(format!("{key:?}"));
    }

    /// Returns the keys that were read since the last call.
    fn reads(&self) -> Vec<String> {
        std::mem::take(&mut self.reads.borrow_mut())
    }

    fn wrote(&self) {
        self.writes.set(self.writes.get() + 1);
    }
}

/// Numbers that programs can change, a long `bio`, and a table `author`.
struct Profile {
    counts: Rc<Counts>,
    fields: Vec<(String, i64)>,
}

impl Profile {
    fn new(counts: &Rc<Counts>) -> Self {
        Self { counts: Rc::clone(counts), fields: vec![("age".to_string(), 30), ("posts".to_string(), 7)] }
    }
}

impl Drop for Profile {
    fn drop(&mut self) {
        self.counts.dropped.set(self.counts.dropped.get() + 1);
    }
}

impl ExternalTable for Profile {
    fn len(&self) -> usize {
        self.fields.len() + 2
    }

    fn get(&self, key: PlainValue<'_>) -> Option<ExternalValue<'_>> {
        self.counts.read(key);
        match key {
            // Longer than the runtime's buffer for text.
            PlainValue::Symbol("bio") => Some("a long bio ".repeat(40).into()),
            PlainValue::Symbol("author") => Some(ExternalValue::Table(Box::new(Author))),
            PlainValue::Symbol(name) => {
                let (_, number) = self.fields.iter().find(|(field, _)| field == name)?;
                Some((*number).into())
            }
            _ => None,
        }
    }

    fn has(&self, key: PlainValue<'_>) -> bool {
        self.keys().contains(&key)
    }

    fn keys(&self) -> Vec<PlainValue<'_>> {
        self.counts.listings.set(self.counts.listings.get() + 1);
        let mut keys = vec![PlainValue::Symbol("bio"), PlainValue::Symbol("author")];
        for (name, _) in &self.fields {
            keys.push(PlainValue::Symbol(name));
        }
        keys
    }

    fn writable(&self) -> bool {
        true
    }

    fn set(&mut self, key: PlainValue<'_>, value: PlainValue<'_>) -> Result<(), Refused> {
        self.counts.wrote();
        let (PlainValue::Symbol(name), PlainValue::Integer(number)) = (key, value) else { return Err(Refused) };
        match self.fields.iter_mut().find(|(field, _)| field == name) {
            Some(field) => field.1 = number,
            None => self.fields.push((name.to_string(), number)),
        }
        Ok(())
    }

    fn delete(&mut self, key: PlainValue<'_>) -> bool {
        self.counts.wrote();
        let before = self.fields.len();
        self.fields.retain(|(field, _)| PlainValue::Symbol(field) != key);
        self.fields.len() < before
    }

    fn clear(&mut self) {
        self.counts.wrote();
        self.fields.clear();
    }
}

/// A table that programs cannot change, and that has only the methods without a default.
struct Author;

impl ExternalTable for Author {
    fn len(&self) -> usize {
        1
    }

    fn get(&self, key: PlainValue<'_>) -> Option<ExternalValue<'_>> {
        if key == PlainValue::Symbol("name") {
            return Some("cy".into());
        }
        None
    }

    fn keys(&self) -> Vec<PlainValue<'_>> {
        vec![PlainValue::Symbol("name")]
    }
}

/// The squares of the indices, with an [`Author`] at index 0. As a table, it has them under integer keys.
struct Squares {
    counts: Rc<Counts>,
    len: usize,
    limit: Option<usize>,
}

impl Squares {
    fn square(&self, number: i64) -> ExternalValue<'static> {
        self.counts.read(PlainValue::Integer(number));
        if number == 0 {
            return ExternalValue::Table(Box::new(Author));
        }
        ExternalValue::Integer(number * number)
    }
}

impl ExternalVector for Squares {
    fn len(&self) -> usize {
        self.len
    }

    fn get(&self, index: usize) -> Option<ExternalValue<'_>> {
        Some(self.square(index as i64))
    }

    fn cache_limit(&self) -> Option<usize> {
        self.limit
    }
}

impl ExternalTable for Squares {
    fn len(&self) -> usize {
        self.len
    }

    fn get(&self, key: PlainValue<'_>) -> Option<ExternalValue<'_>> {
        let PlainValue::Integer(number) = key else { return None };
        Some(self.square(number))
    }

    fn keys(&self) -> Vec<PlainValue<'_>> {
        Vec::new()
    }

    fn cache_limit(&self) -> Option<usize> {
        self.limit
    }
}

/// A vector that lets programs store numbers.
struct Scores {
    counts: Rc<Counts>,
    items: Vec<i64>,
}

impl ExternalVector for Scores {
    fn len(&self) -> usize {
        self.items.len()
    }

    fn get(&self, index: usize) -> Option<ExternalValue<'_>> {
        self.counts.read(PlainValue::Integer(index as i64));
        self.items.get(index).map(|item| ExternalValue::Integer(*item))
    }

    fn writable(&self) -> bool {
        true
    }

    fn set(&mut self, index: usize, value: PlainValue<'_>) -> Result<(), Refused> {
        self.counts.wrote();
        let PlainValue::Integer(number) = value else { return Err(Refused) };
        *self.items.get_mut(index).ok_or(Refused)? = number;
        Ok(())
    }
}

/// One entry of each kind of key, which holds a value of the same kind. Remembers what programs store.
struct Kinds {
    stored: Rc<RefCell<Vec<String>>>,
}

impl Kinds {
    const KEYS: [PlainValue<'static>; 7] = [
        PlainValue::Boolean(true),
        PlainValue::Char('é'),
        PlainValue::Integer(i64::MIN),
        PlainValue::Real(-0.5),
        PlainValue::String("a string that is longer than seven bytes"),
        PlainValue::String(""),
        PlainValue::Symbol("a-symbol"),
    ];
}

impl ExternalTable for Kinds {
    fn len(&self) -> usize {
        Self::KEYS.len()
    }

    fn get(&self, key: PlainValue<'_>) -> Option<ExternalValue<'_>> {
        Some(match key {
            PlainValue::Boolean(boolean) => ExternalValue::Boolean(boolean),
            PlainValue::Char(character) => ExternalValue::Char(character),
            PlainValue::Integer(integer) => ExternalValue::Integer(integer),
            PlainValue::Real(real) => ExternalValue::Real(real),
            PlainValue::String(text) => ExternalValue::String(Cow::Owned(text.to_string())),
            PlainValue::Symbol("nothing") => ExternalValue::None,
            PlainValue::Symbol("void") => ExternalValue::Void,
            PlainValue::Symbol("squares") => {
                ExternalValue::Vector(Box::new(Squares { counts: Rc::default(), len: 5, limit: None }))
            }
            PlainValue::Symbol(name) => ExternalValue::Symbol(Cow::Owned(name.to_string())),
        })
    }

    fn keys(&self) -> Vec<PlainValue<'_>> {
        Self::KEYS.to_vec()
    }

    fn writable(&self) -> bool {
        true
    }

    fn set(&mut self, key: PlainValue<'_>, value: PlainValue<'_>) -> Result<(), Refused> {
        self.stored.borrow_mut().push(format!("{key:?} {value:?}"));
        Ok(())
    }
}

/// A vector that says its data takes this many bytes.
struct Sized(usize, Rc<Counts>);

impl ExternalVector for Sized {
    fn len(&self) -> usize {
        1
    }

    fn get(&self, _: usize) -> Option<ExternalValue<'_>> {
        None
    }

    fn bytes(&self) -> usize {
        self.0
    }
}

impl Drop for Sized {
    fn drop(&mut self) {
        self.1.dropped.set(self.1.dropped.get() + 1);
    }
}

/// Runs programs that see a value of the host as `it`.
struct Programs {
    loader: Loader,
}

impl Programs {
    fn new() -> Self {
        Self { loader: Loader::scheme(HEAP) }
    }

    fn table<T: ExternalTable>(&mut self, table: T) -> Root {
        let mut step = self.loader.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let slot = host.push_external_table(table).expect("room");
        host.root_slot(slot).expect("room")
    }

    fn vector<T: ExternalVector>(&mut self, vector: T) -> Root {
        let mut step = self.loader.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let slot = host.push_external_vector(vector).expect("room");
        host.root_slot(slot).expect("room")
    }

    fn string<T: AsRef<str> + 'static>(&mut self, text: T) -> Root {
        let mut step = self.loader.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let slot = host.push_external_string(text).expect("room");
        host.root_slot(slot).expect("room")
    }

    /// Returns the text of the string `it`, as the host reads it.
    fn text(&mut self, it: &Root) -> String {
        let mut step = self.loader.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let slot = host.push_root(it).expect("room");
        host.read_string(slot).expect("a string")
    }

    /// Runs `body`, and returns its value or the message of what it raised as text.
    fn run(&mut self, it: &Root, body: &str) -> String {
        match self.try_run(it, body).expect("the program runs") {
            Resumed::Returned(values) => self.loader.print(&values, PrintMode::Write),
            Resumed::Yielded(_) | Resumed::HostYielded(_) => panic!("the program yielded twice"),
            Resumed::Raised(raised) => {
                let report = self.loader.report(&raised);
                report.lines().next().unwrap_or_default().to_string()
            }
        }
    }

    /// Runs `body`, in which `it` is the value at `it`.
    fn try_run(&mut self, it: &Root, body: &str) -> Result<Resumed, Fault> {
        let co = {
            let mut step = self.loader.runtime.step().expect("a step");
            step.host().expect("memory").new_coroutine().expect("room")
        };
        let source = format!("(require scheme) (let ((it (co/yield 0))) {body})");
        let loaded = self.loader.load_on("main", &[("main", &source)], &[], &co, FUEL).expect("the load runs");
        match loaded {
            Loaded::Yielded { .. } | Loaded::HostYielded { .. } => {}
            Loaded::Failed(error) => panic!("{}", self.loader.problem(&error)),
            _ => panic!("the program did not ask for its value"),
        }
        let mut step = self.loader.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        host.set_fuel(FUEL).expect("a running runtime");
        host.resume(&co, &[it])
    }
}

#[test]
fn a_program_reads_an_external_table_and_the_runtime_caches_it() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    let table = programs.table(Profile::new(&counts));
    assert!(counts.reads().is_empty());
    let read = programs.run(&table, "(list (table? it) (table-ref it 'age) (table-ref it 'age) (table-length it) (table-has? it 'posts) (table-has? it \"posts\"))");
    assert_eq!(read, "((#t 30 30 4 #t #f))");
    assert_eq!(counts.reads(), ["Symbol(\"age\")"]);
    // A missing key is not cached. The default comes from the program.
    assert_eq!(programs.run(&table, "(list (table-ref it 'gone 1) (table-ref it 'gone 2))"), "((1 2))");
    assert_eq!(counts.reads(), ["Symbol(\"gone\")", "Symbol(\"gone\")"]);
    assert_eq!(programs.run(&table, "(equal? (table-ref it 'bio) (string-append (make-string 0 #\\a) (string-join (vector->list (make-vector 40 \"a long bio \")) \"\")))"), "(#t)");
    assert_eq!(programs.run(&table, "(list (table-ref (table-ref it 'author) 'name) (eq? (table-ref it 'author) (table-ref it 'author)))"), "((\"cy\" #t))");
    assert_eq!(counts.reads(), ["Symbol(\"bio\")", "Symbol(\"author\")"]);
}

#[test]
fn the_writes_of_a_program_reach_the_host() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    let table = programs.table(Profile::new(&counts));
    let keys = programs.run(&table, "(table-set! it 'age 31) (table-set! it 'new 1) (list (table-ref it 'age) (table-keys it) (table-keys it))");
    assert_eq!(keys, "((31 (bio author age posts new) (bio author age posts new)))");
    assert_eq!(counts.writes.get(), 2);
    assert_eq!(programs.run(&table, "(table-delete! it 'age) (list (table-has? it 'age) (table-ref it 'age 0) (table-length it))"), "((#f 0 4))");
    assert_eq!(programs.run(&table, "(table-clear! it) (table-keys it)"), "((bio author))");
    assert_eq!(counts.writes.get(), 4);
    // The host refuses the string. The runtime refuses the list, which no `PlainValue` can hold, and does not ask.
    for (value, writes) in [("\"text\"", 5), ("'(1)", 5)] {
        let refused = programs.run(&table, &format!("(table-set! it 'age {value})"));
        assert!(refused.contains("wrong type"), "{refused}");
        assert_eq!(counts.writes.get(), writes);
    }
    let refused = programs.run(&table, "(table-set! (table-ref it 'author) 'name 1)");
    assert!(refused.contains("immutable"), "{refused}");
}

#[test]
fn a_program_reads_and_writes_an_external_vector() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    let vector = programs.vector(Scores { counts: Rc::clone(&counts), items: vec![3, 5, 8] });
    assert_eq!(programs.run(&vector, "(list (vector? it) (vector-length it) (vector-ref it 1) (vector-ref it 1))"), "((#t 3 5 5))");
    assert_eq!(counts.reads(), ["Integer(1)"]);
    assert_eq!(programs.run(&vector, "(vector-set! it 0 9) (vector-ref it 0)"), "(9)");
    assert_eq!((counts.writes.get(), counts.reads().len()), (1, 0));
    let failed = programs.run(&vector, "(vector-ref it 3)");
    assert!(failed.contains("out of range"), "{failed}");
    let refused = programs.run(&vector, "(vector-set! it 0 'nine)");
    assert!(refused.contains("wrong type"), "{refused}");
    // This one has no item, though its length is 1.
    let broken = programs.vector(Sized(0, Rc::clone(&counts)));
    assert_eq!(programs.run(&broken, "(guard (error (#t (error-object-kind error))) (vector-ref it 0))"), "(out-of-range)");
    let squares = programs.vector(Squares { counts, len: 3, limit: None });
    let refused = programs.run(&squares, "(vector-set! it 0 1)");
    assert!(refused.contains("immutable"), "{refused}");
}

#[test]
fn every_kind_of_value_goes_both_ways() {
    let mut programs = Programs::new();
    let stored = Rc::new(RefCell::new(Vec::new()));
    let table = programs.table(Kinds { stored: Rc::clone(&stored) });
    let keys = "(#t #\\é -9223372036854775808 -0.5 \"a string that is longer than seven bytes\" \"\" a-symbol)";
    assert_eq!(programs.run(&table, "(table-keys it)"), format!("({keys})"));
    assert_eq!(programs.run(&table, "(map (lambda (key) (table-ref it key)) (table-keys it))"), format!("({keys})"));
    let others = programs.run(&table, "(list (none? (table-ref it 'nothing)) (void? (table-ref it 'void)) (vector-ref (table-ref it 'squares) 4))");
    assert_eq!(others, "((#t #t 16))");
    programs.run(&table, "(for-each (lambda (key) (table-set! it key key)) (table-keys it))");
    let mut expected = Vec::new();
    for key in Kinds::KEYS {
        expected.push(format!("{key:?} {key:?}"));
    }
    assert_eq!(*stored.borrow(), expected);
}

#[test]
fn the_cache_limit_is_the_host_s() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    // The reads of 1, 2 and 3, then of 1 and 3 again. The nested table at 0 is cached with any limit.
    let expected = [(Some(0), vec!["1", "2", "3", "1", "3", "0"]), (Some(2), vec!["1", "2", "3", "1", "0"]), (None, vec!["1", "2", "3", "0"])];
    for (limit, numbers) in expected {
        let numbers: Vec<String> = numbers.iter().map(|number| format!("Integer({number})")).collect();
        let table = programs.table(Squares { counts: Rc::clone(&counts), len: 4, limit });
        assert_eq!(programs.run(&table, "(for-each (lambda (key) (table-ref it key)) '(1 2 3 1 3 0 0))"), "(#<void>)");
        assert_eq!(counts.reads(), numbers, "a table with the limit {limit:?}");
        let vector = programs.vector(Squares { counts: Rc::clone(&counts), len: 4, limit });
        assert_eq!(programs.run(&vector, "(for-each (lambda (index) (vector-ref it index)) '(1 2 3 1 3 0 0))"), "(#<void>)");
        assert_eq!(counts.reads(), numbers, "a vector with the limit {limit:?}");
    }
}

#[test]
fn the_host_s_data_is_dropped_after_its_table_is_collected() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    let table = programs.table(Profile::new(&counts));
    programs.run(&table, "(begin (table-ref it 'author) 0)");
    programs.loader.runtime.collect().expect("a collection");
    // The profile, and the author in its cache.
    assert_eq!((programs.loader.runtime.externals(), counts.dropped.get()), (2, 0));
    drop(table);
    programs.loader.runtime.collect().expect("a collection");
    assert_eq!((programs.loader.runtime.externals(), counts.dropped.get()), (0, 1));

    // In a step, the host asks for it. A freed place is used again.
    let mut step = programs.loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    for _ in 0..3 {
        host.make_external_table(Profile::new(&counts)).expect("room");
    }
    host.base_mut().call_status(Export::CollectInStep, &[]).expect("a collection");
    host.clear_externals().expect("a running runtime");
    drop(step);
    programs.loader.runtime.collect().expect("a collection");
    assert_eq!((programs.loader.runtime.externals(), counts.dropped.get()), (0, 4));
}

/// A text that counts how often it is read, and that a test can change.
struct Page {
    text: Rc<RefCell<&'static str>>,
    counts: Rc<Counts>,
}

impl AsRef<str> for Page {
    fn as_ref(&self) -> &str {
        self.counts.wrote();
        *self.text.borrow()
    }
}

impl Drop for Page {
    fn drop(&mut self) {
        self.counts.dropped.set(self.counts.dropped.get() + 1);
    }
}

const ASCII: &str = "The quick brown fox jumps over the lazy dog, and then it does the same thing once more for the other dog. After that, both of them sleep.";
const MIXED: &str = "Zwölf Boxkämpfer jagen Viktor quer über den großen Sylter Deich – und dann noch einmal zurück. Danach trinken alle Tee und erzählen von früher. 🥊🥊";

#[test]
fn a_program_reads_an_external_string_when_it_needs_the_characters() {
    let mut programs = Programs::new();
    for text in [ASCII, MIXED] {
        let counts = Rc::new(Counts::default());
        let page = programs.string(Page { text: Rc::new(RefCell::new(text)), counts: Rc::clone(&counts) });
        // Making it reads the text once, for its length.
        assert_eq!(counts.writes.get(), 1);
        let lengths = format!("(({} {} #t #t))", text.chars().count(), text.len());
        let asked = "(list (string-length it) (string-byte-length it) (string? it) (eq? it (vector-ref (vector it) 0)))";
        assert_eq!(programs.run(&page, asked), lengths);
        assert_eq!(counts.writes.get(), 1);
        // The runtime takes the text once.
        let source = format!("(list (equal? it \"{text}\") (string-append (string-upcase (substring it 0 3)) \"!\") (string-contains? it \"dog\"))");
        let first: String = text.chars().take(3).collect();
        let found = if text.contains("dog") { "#t" } else { "#f" };
        assert_eq!(programs.run(&page, &source), format!("((#t \"{}!\" {found}))", first.to_uppercase()));
        assert_eq!(programs.run(&page, "(string-ref it 1)"), format!("(#\\{})", text.chars().nth(1).expect("a character")));
        assert_eq!(counts.writes.get(), 2);
        // It is an equal key to a string of the arena with this text.
        assert_eq!(programs.run(&page, &format!("(table-ref (table it 5) \"{text}\")")), "(5)");
    }
}

#[test]
fn the_host_reads_its_own_text_without_the_runtime() {
    let mut programs = Programs::new();
    let text: Rc<str> = MIXED.into();
    let page = programs.string(Rc::clone(&text));
    assert_eq!(programs.text(&page), MIXED);
    assert_eq!(Rc::strong_count(&text), 2);
    // A part of it that a program made, of a text whose parts share it.
    let counts = Rc::new(Counts::default());
    let page = programs.string(Page { text: Rc::new(RefCell::new(ASCII)), counts: Rc::clone(&counts) });
    let Ok(Resumed::Returned(parts)) = programs.try_run(&page, "(substring it 4 90)") else { panic!("no value") };
    let before = counts.writes.get();
    let mut step = programs.loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    let parts = host.push_root(&parts).expect("room");
    for _ in 0..2 {
        assert_eq!(host.read_strings(parts).expect("strings"), [&ASCII[4..90]]);
    }
    // The host read its own text each time. The runtime would have asked for it once.
    assert_eq!(counts.writes.get(), before + 2);
}

#[test]
fn a_short_text_is_copied_at_once() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    for text in ["", "short", &ASCII[..EXTERNAL_TEXT - 1]] {
        let page = programs.string(Page { text: Rc::new(RefCell::new(text)), counts: Rc::clone(&counts) });
        assert_eq!(programs.loader.runtime.externals(), 0);
        assert_eq!(programs.text(&page), text);
    }
    assert_eq!(counts.dropped.get(), 3);
    programs.string(&ASCII[..EXTERNAL_TEXT]);
    assert_eq!(programs.loader.runtime.externals(), 1);
}

#[test]
fn the_text_is_dropped_after_its_last_part_is_collected() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    let page = programs.string(Page { text: Rc::new(RefCell::new(ASCII)), counts: Rc::clone(&counts) });
    programs.loader.runtime.collect().expect("a collection");
    assert_eq!((programs.loader.runtime.externals(), counts.dropped.get()), (1, 0));
    assert_eq!(programs.text(&page), ASCII);
    drop(page);
    programs.loader.runtime.collect().expect("a collection");
    assert_eq!((programs.loader.runtime.externals(), counts.dropped.get()), (0, 1));
    // One that the arena has no room for goes too.
    let mut step = programs.loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    assert_eq!(host.push_external_string("x".repeat(HEAP as usize)), Err(Fault::OutOfMemory));
    host.clear_externals().expect("a running runtime");
    drop(step);
    assert_eq!(programs.loader.runtime.externals(), 0);
}

/// The embedder broke the contract. The run fails, and the runtime goes on.
#[test]
fn a_text_that_changed_fails_the_run_that_reads_it() {
    let mut programs = Programs::new();
    for changed in ["shorter", MIXED] {
        let text = Rc::new(RefCell::new(ASCII));
        let page = programs.string(Page { text: Rc::clone(&text), counts: Rc::default() });
        *text.borrow_mut() = changed;
        assert_eq!(programs.try_run(&page, "(string-upcase it)").err(), Some(Fault::Malformed));
        assert_eq!(programs.run(&page, "(string-length it)"), format!("({})", ASCII.len()));
    }
}

#[test]
fn an_external_object_that_cannot_be_made_is_dropped() {
    let mut programs = Programs::new();
    let counts = Rc::new(Counts::default());
    let mut step = programs.loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    let top = host.base().stack_top();
    let too_large = host.push_external_vector(Sized(HEAP as usize, Rc::clone(&counts)));
    assert_eq!(too_large, Err(Fault::OutOfMemory));
    host.clear_externals().expect("a running runtime");
    assert_eq!(counts.dropped.get(), 1);
    // This number does not even reach the runtime.
    assert_eq!(host.push_external_vector(Sized(usize::MAX, Rc::clone(&counts))), Err(Fault::OutOfMemory));
    assert_eq!(counts.dropped.get(), 2);
    assert_eq!(host.base().stack_top(), top);
    let made: Result<Slot, Fault> = host.push_external_vector(Sized(1 << 20, counts));
    assert!(made.is_ok());
}

#[test]
fn a_question_that_makes_no_sense_gets_an_error() {
    let externals = Externals::default();
    let mut memory = vec![0; 256];
    let wrong_type = -i64::from(STATUS_TYPE);
    let invalid = -i64::from(STATUS_INVALID_ARG);
    for handle in [0, 1, 1 << 63, u64::MAX] {
        assert_eq!(externals.ask(&mut memory, HOST_OBJECT_OP_TABLE_LEN, handle, 0), wrong_type);
    }
    let mut programs = Programs::new();
    let table = programs.table(Author);
    let handle = {
        let mut step = programs.loader.runtime.step().expect("a step");
        let host: Host<'_> = step.host().expect("memory");
        assert!(host.read_root(&table).is_ok());
        // The first object of a runtime.
        let handle = 1 << 63;
        assert_eq!(host.externals.ask(&mut memory, HOST_OBJECT_OP_TABLE_LEN, handle, 0), 1);
        assert_eq!(host.externals.ask(&mut memory, HOST_OBJECT_OP_VECTOR_GET, handle, 0), wrong_type);
        // The key item has the tag of void, which is no key. The record is past the end of memory, then partly so.
        for exchange in [0, 256, 200, u32::MAX] {
            assert_eq!(host.externals.ask(&mut memory, HOST_OBJECT_OP_TABLE_GET, handle, exchange), invalid);
        }
        assert_eq!(host.externals.ask(&mut memory, HOST_OBJECT_OP_TAKE_TEXT, handle, u32::MAX), invalid);
        assert_eq!(host.externals.ask(&mut memory, HOST_OBJECT_OP_STRING_TEXT, handle, 0), wrong_type);
        assert_eq!(host.externals.ask(&mut memory, 99, handle, 0), invalid);
        handle
    };
    // The author is read-only, whatever is asked.
    let mut step = programs.loader.runtime.step().expect("a step");
    let host = step.host().expect("memory");
    assert_eq!(host.externals.ask(&mut memory, HOST_OBJECT_OP_TABLE_SET, handle, 0), -i64::from(STATUS_IMMUTABLE));
}
