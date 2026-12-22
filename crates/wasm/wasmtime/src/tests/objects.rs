//! The typed values of `WasmCx`, and the tables and vectors that the host keeps, on the wasm runtime under wasmtime. A program
//! reaches a host object through the runtime's exports, and the runtime caches what it reads, as the VM does: the counts show
//! it.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use ragwort_embedding_host::Fault;
use ragwort_embedding_host::host::{AsStr, AsTable, AsVector, HostCx, HostOut, HostTable, HostText, HostVector, Key, Kept, Refused};
use ragwort_wasm_host_old::layout::VALUE_NULL;
use ragwort_wasm_host_old::{HostDispatch, WasmCx, WasmHandle, WasmRuntime};

use super::*;


/// The status of a table read that found no entry.
const ERR_NOT_FOUND: u64 = 7;

fn runtime() -> WasmRuntime<Wasmtime> {
    test_runtime(16 << 20, HostDispatch::NONE)
}

/// Calls `export` of the runtime, outside any step, and returns its result.
fn export(runtime: &mut WasmRuntime<Wasmtime>, export: Export, args: &[u64]) -> u64 {
    let mut results = [0];
    runtime.instance().call(export, args, &mut results).expect("the export returns");
    results[0]
}

/// Returns the address of the runtime's last-error word. Read it before the call whose status matters: this export is a
/// call too, and clears the word.
fn error_word(runtime: &mut WasmRuntime<Wasmtime>) -> u32 {
    export(runtime, Export::LastErrorAddr, &[]) as u32
}

/// Reads the last-error word at `address`: the status of the last export call.
fn last_error(runtime: &mut WasmRuntime<Wasmtime>, address: u32) -> u64 {
    let mut word = [0; 4];
    runtime.instance().read(address, &mut word).expect("the word is in memory");
    i64::from(i32::from_le_bytes(word)) as u64
}

/// Runs `body` with a context in a step of `runtime`. What it returns outlives the step, so it holds no values: bits, or
/// handles.
fn in_step<R>(runtime: &mut WasmRuntime<Wasmtime>, body: impl FnOnce(&mut WasmCx<'_, '_>) -> Result<R, Fault>) -> R {
    runtime.step(|session| session.with_cx(body)).expect("a step").expect("the step's work")
}

/// What the host's objects saw.
#[derive(Default)]
struct Counts {
    reads: Cell<usize>,
    writes: Cell<usize>,
    listings: Cell<usize>,
    /// The keys that reads asked for, in order.
    asked: RefCell<Vec<String>>,
}

impl Counts {
    fn read(&self, key: Key<'_>) {
        self.reads.set(self.reads.get() + 1);
        if let Key::Symbol(name) = key {
            self.asked.borrow_mut().push(name.to_string());
        }
    }
}

/// A profile: numbers under symbol keys, a long `bio`, and a nested `author` table. Programs can set and delete its numbers.
struct Profile {
    counts: Rc<Counts>,
    fields: Vec<(String, i64)>,
}

/// The author of a profile, a read-only table.
struct Author;

/// The text of a profile's bio: longer than the runtime's buffer for result text, so it is taken in a second step.
fn bio() -> String {
    "a long bio ".repeat(40)
}

impl HostTable for Profile {
    fn writable(&self) -> bool {
        true
    }

    fn len(&self) -> usize {
        self.fields.len() + 2
    }

    fn has(&self, key: Key<'_>) -> bool {
        match key {
            Key::Symbol("bio" | "author") => true,
            Key::Symbol(name) => self.fields.iter().any(|(field, _)| field == name),
            _ => false,
        }
    }

    fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
        self.counts.read(key);
        match key {
            Key::Symbol("bio") => out.string(&bio()),
            Key::Symbol("author") => out.table(Box::new(Author), 0),
            Key::Symbol(name) => {
                let Some(&(_, number)) = self.fields.iter().find(|(field, _)| field == name) else { return false };
                out.integer(number);
            }
            _ => return false,
        }
        true
    }

    fn keys(&self) -> Vec<Key<'_>> {
        self.counts.listings.set(self.counts.listings.get() + 1);
        let mut keys = Vec::new();
        for (name, _) in &self.fields {
            keys.push(Key::Symbol(name));
        }
        keys.extend([Key::Symbol("bio"), Key::Symbol("author")]);
        keys
    }

    fn set(&mut self, key: Key<'_>, value: Key<'_>) -> Result<(), Refused> {
        self.counts.writes.set(self.counts.writes.get() + 1);
        let (Key::Symbol(name), Key::Integer(number)) = (key, value) else { return Err(Refused) };
        match self.fields.iter_mut().find(|(field, _)| field == name) {
            Some(field) => field.1 = number,
            None => self.fields.push((name.to_string(), number)),
        }
        Ok(())
    }

    fn delete(&mut self, key: Key<'_>) -> bool {
        self.counts.writes.set(self.counts.writes.get() + 1);
        let before = self.fields.len();
        self.fields.retain(|(field, _)| Key::Symbol(field) != key);
        self.fields.len() < before
    }
}

impl HostTable for Author {
    fn len(&self) -> usize {
        1
    }

    fn has(&self, key: Key<'_>) -> bool {
        key == Key::Symbol("name")
    }

    fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
        if key != Key::Symbol("name") {
            return false;
        }
        out.string("cy");
        true
    }

    fn keys(&self) -> Vec<Key<'_>> {
        vec![Key::Symbol("name")]
    }
}

/// Scores that programs can change.
struct Scores {
    counts: Rc<Counts>,
    items: Vec<i64>,
}

impl HostVector for Scores {
    fn writable(&self) -> bool {
        true
    }

    fn len(&self) -> usize {
        self.items.len()
    }

    fn get(&self, index: usize, out: &mut dyn HostOut) {
        self.counts.reads.set(self.counts.reads.get() + 1);
        out.integer(self.items[index]);
    }

    fn set(&mut self, index: usize, value: Key<'_>) -> Result<(), Refused> {
        self.counts.writes.set(self.counts.writes.get() + 1);
        let Key::Integer(number) = value else { return Err(Refused) };
        self.items[index] = number;
        Ok(())
    }
}

/// Returns the bits of the symbol `name`.
fn symbol(cx: &mut WasmCx<'_, '_>, name: &str) -> Result<u64, Fault> {
    let made = cx.symbol(name)?;
    Ok(cx.symbol_value(made).bits())
}

/// A program reads a host table through the runtime's exports. The runtime caches each value it reads, as the VM does, so the
/// host sees each key once; a key that is never read is never asked, and nothing is copied when the table is made.
#[test]
fn the_runtime_caches_what_it_reads_of_a_host_table() {
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    let profile = Profile { counts: Rc::clone(&counts), fields: vec![("age".to_string(), 30), ("posts".to_string(), 7)] };
    let (table, age, posts, missing, bio_key, author_key, name) = in_step(&mut runtime, |cx| {
        let table = cx.external_table(profile, None, 0)?;
        let keys = (symbol(cx, "age")?, symbol(cx, "posts")?, symbol(cx, "missing")?, symbol(cx, "bio")?, symbol(cx, "author")?, symbol(cx, "name")?);
        Ok((cx.table_value(table).bits(), keys.0, keys.1, keys.2, keys.3, keys.4, keys.5))
    });
    assert_eq!(counts.reads.get(), 0);

    assert_eq!(export(&mut runtime, Export::TableGet, &[table, age]), fixnum(30));
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, age]), fixnum(30));
    assert_eq!(*counts.asked.borrow(), ["age"]);
    assert_eq!(export(&mut runtime, Export::TableLen, &[table]), 4);
    // `has` asks whether the key is there, and reads no value.
    assert_eq!(export(&mut runtime, Export::TableHas, &[table, posts]), 1);
    // A miss is not cached: the host is asked each time.
    let word = error_word(&mut runtime);
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, missing]), 1);
    assert_eq!(last_error(&mut runtime, word), ERR_NOT_FOUND);
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, missing]), 1);
    assert_eq!(*counts.asked.borrow(), ["age", "missing", "missing"]);

    let bio = export(&mut runtime, Export::TableGet, &[table, bio_key]);
    let author = export(&mut runtime, Export::TableGet, &[table, author_key]);
    // A nested table is cached too, so a second read gives the same table.
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, author_key]), author);
    let author_name = export(&mut runtime, Export::TableGet, &[author, name]);
    let (bio, author_name) = in_step(&mut runtime, |cx| {
        let bio = cx.as_str(cx.value_from_bits(bio)).ok_or(Fault::WrongType)?;
        let author_name = cx.as_str(cx.value_from_bits(author_name)).ok_or(Fault::WrongType)?;
        Ok((cx.str_text(bio)?, cx.str_text(author_name)?))
    });
    assert_eq!(bio, self::bio());
    assert_eq!(author_name, "cy");
    assert_eq!(*counts.asked.borrow(), ["age", "missing", "missing", "bio", "author"]);
    assert_eq!(runtime.state().borrow().externals(), 2);
    runtime.collect().expect("a collection");
    assert_eq!(runtime.state().borrow().externals(), 0);
}

/// Writes through the runtime reach the host, and later reads see them: a set caches the written value, and a delete drops the
/// cached one. The keys are listed once until a write.
#[test]
fn writes_to_a_host_table_reach_the_host() {
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    let profile = Profile { counts: Rc::clone(&counts), fields: vec![("age".to_string(), 30)] };
    let (table, age, text) = in_step(&mut runtime, |cx| {
        let table = cx.external_table(profile, None, 0)?;
        let text = cx.string("thirty")?;
        Ok((cx.table_value(table).bits(), symbol(cx, "age")?, cx.str_value(text).bits()))
    });
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, age]), fixnum(30));
    assert_eq!(export(&mut runtime, Export::TableSet, &[table, age, fixnum(31)]), 0);
    assert_eq!(counts.writes.get(), 1);
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, age]), fixnum(31));
    assert_eq!(counts.reads.get(), 1);
    // A value that a key cannot say is refused before the host sees it, and one the host refuses is refused after: both as a
    // wrong type, as on the VM.
    assert_eq!(export(&mut runtime, Export::TableSet, &[table, age, VALUE_NULL]) as i64, -3);
    assert_eq!(counts.writes.get(), 1);
    assert_eq!(export(&mut runtime, Export::TableSet, &[table, age, text]) as i64, -3);
    assert_eq!(counts.writes.get(), 2);
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, age]), fixnum(31));

    export(&mut runtime, Export::TableKeys, &[table]);
    export(&mut runtime, Export::TableKeys, &[table]);
    assert_eq!(counts.listings.get(), 1);
    assert_eq!(export(&mut runtime, Export::TableDelete, &[table, age]), 1);
    assert_eq!(counts.writes.get(), 3);
    let word = error_word(&mut runtime);
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, age]), 1);
    assert_eq!(last_error(&mut runtime, word), ERR_NOT_FOUND);
    export(&mut runtime, Export::TableKeys, &[table]);
    assert_eq!(counts.listings.get(), 2);
}

/// A program reads and sets a host vector through the runtime's exports. Each item is read from the host once.
#[test]
fn the_runtime_caches_what_it_reads_of_a_host_vector() {
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    let scores = Scores { counts: Rc::clone(&counts), items: vec![3, 5] };
    let vector = in_step(&mut runtime, |cx| {
        let vector = cx.external_vector(scores, 0)?;
        Ok(cx.vector_value(vector).bits())
    });
    assert_eq!(export(&mut runtime, Export::VectorLen, &[vector]), 2);
    assert_eq!(export(&mut runtime, Export::VectorRef, &[vector, 1]), fixnum(5));
    assert_eq!(export(&mut runtime, Export::VectorRef, &[vector, 1]), fixnum(5));
    assert_eq!(counts.reads.get(), 1);
    assert_eq!(export(&mut runtime, Export::VectorSet, &[vector, 0, fixnum(9)]), 0);
    assert_eq!(export(&mut runtime, Export::VectorRef, &[vector, 0]), fixnum(9));
    assert_eq!((counts.reads.get(), counts.writes.get()), (1, 1));
    let word = error_word(&mut runtime);
    assert_eq!(export(&mut runtime, Export::VectorRef, &[vector, 2]), 1);
    assert_eq!(last_error(&mut runtime, word), 4);
}

/// A host call reads the host's objects through the runtime too, so it shares the cache that programs fill.
#[test]
fn a_host_call_reads_host_objects_through_the_cache() {
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    let profile = Profile { counts: Rc::clone(&counts), fields: vec![("age".to_string(), 30)] };
    let scores = Scores { counts: Rc::clone(&counts), items: vec![3, 5] };
    let (age, set, keys, score, again) = in_step(&mut runtime, |cx| {
        let table = cx.external_table(profile, None, 0)?;
        let vector = cx.external_vector(scores, 0)?;
        // Read back from its value, as a host call reads an argument.
        let table = cx.as_table(cx.table_value(table)).ok_or(Fault::WrongType)?;
        let key = symbol(cx, "age")?;
        let key = cx.value_from_bits(key);
        let age = cx.table_get(table, key)?.and_then(|value| cx.as_integer(value));
        let thirty_one = cx.integer(31)?;
        cx.table_set(table, key, thirty_one)?;
        let set = cx.table_get(table, key)?.and_then(|value| cx.as_integer(value));
        let keys = cx.table_keys(table)?.len();
        let score = cx.vector_ref(vector, 1)?;
        let again = cx.vector_ref(vector, 1)?;
        Ok((age, set, keys, cx.as_integer(score), cx.as_integer(again)))
    });
    assert_eq!((age, set, keys, score, again), (Some(30), Some(31), 3, Some(5), Some(5)));
    // The reads: `age` once, `bio` and `author` when the keys are listed with their values, and item 1 once.
    assert_eq!((counts.reads.get(), counts.writes.get(), counts.listings.get()), (4, 1, 1));
}

/// The typed values of the wasm context: each operation, and the checks that tell the types apart.
#[test]
fn typed_values_work_on_wasm() {
    let mut runtime = runtime();
    in_step(&mut runtime, |cx| {
        let name = cx.symbol("hello")?;
        assert_eq!(cx.symbol_text(name)?, "hello");
        let name_value = cx.symbol_value(name);
        assert!(cx.as_symbol(name_value).is_some() && cx.as_str(name_value).is_none());

        let text = cx.string("héllo")?;
        assert_eq!((cx.str_len(text)?, cx.str_byte_len(text)?, cx.str_text(text)?), (5, 6, "héllo".to_string()));
        let text_value = cx.str_value(text);
        assert!(cx.as_table(text_value).is_none() && cx.as_vector(text_value).is_none() && cx.as_shape(text_value).is_none());

        let (one, two) = (cx.value_from_bits(fixnum(1)), cx.value_from_bits(fixnum(2)));
        let table = cx.table(&[(name_value, one)])?;
        cx.table_set(table, text_value, two)?;
        assert_eq!(cx.table_len(table)?, 2);
        assert_eq!(cx.table_get(table, text_value)?, Some(two));
        assert_eq!(cx.table_get(table, one)?, None);
        assert_eq!(cx.table_keys(table)?, [name_value, text_value]);

        let shape = cx.shape(&[name_value, text_value])?;
        let shape_value = cx.shape_value(shape);
        assert!(cx.as_shape(shape_value).is_some());
        let shaped = cx.shaped_table(shape, &[two, one])?;
        assert_eq!((cx.table_get(shaped, name_value)?, cx.table_get(shaped, text_value)?), (Some(two), Some(one)));
        assert_eq!(cx.shape(&[name_value, name_value]).err(), Some(Fault::WrongType));

        let vector = cx.vector(&[one, two])?;
        assert_eq!((cx.vector_len(vector)?, cx.vector_ref(vector, 1)?), (2, two));
        assert_eq!(cx.vector_ref(vector, 2).err(), Some(Fault::OutOfRange));
        assert_eq!(cx.vector_items(vector)?, [one, two]);
        Ok(())
    });
}

/// A string kept with a typed handle stays in the runtime across steps and a collection: the handle gives back the same string,
/// and its text is copied only when it is read.
#[test]
fn a_kept_string_comes_back_as_a_string() {
    let mut runtime = runtime();
    let (kept, table): (Kept<WasmHandle, AsStr>, Kept<WasmHandle, AsTable>) = in_step(&mut runtime, |cx| {
        let text = cx.string("kept, not copied")?;
        let table = cx.table(&[])?;
        Ok((cx.handle(text)?, cx.handle(table)?))
    });
    runtime.collect().expect("a collection");
    let (len, text, entries) = in_step(&mut runtime, |cx| {
        let text = cx.handle_value(&kept)?;
        let table = cx.handle_value(&table)?;
        Ok((cx.str_len(text)?, cx.str_text(text)?, cx.table_len(table)?))
    });
    assert_eq!((len, text.as_str(), entries), (16, "kept, not copied", 0));
}

/// Squares under integer keys, and an `Author` table under `-1`. `limit` is the table's cache limit.
struct Squared {
    counts: Rc<Counts>,
    limit: Option<usize>,
}

impl HostTable for Squared {
    fn len(&self) -> usize {
        0
    }

    fn has(&self, key: Key<'_>) -> bool {
        matches!(key, Key::Integer(_))
    }

    fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
        let Key::Integer(number) = key else { return false };
        self.counts.read(key);
        if number == -1 {
            out.table(Box::new(Author), 0);
        } else {
            out.integer(number.wrapping_mul(number));
        }
        true
    }

    fn keys(&self) -> Vec<Key<'_>> {
        Vec::new()
    }

    fn cache_limit(&self) -> Option<usize> {
        self.limit
    }
}

/// The squares of `len` indices, with an `Author` table at index 0. `limit` is the vector's cache limit.
struct SquaredItems {
    counts: Rc<Counts>,
    len: usize,
    limit: Option<usize>,
}

impl HostVector for SquaredItems {
    fn len(&self) -> usize {
        self.len
    }

    fn get(&self, index: usize, out: &mut dyn HostOut) {
        self.counts.reads.set(self.counts.reads.get() + 1);
        if index == 0 {
            out.table(Box::new(Author), 0);
        } else {
            out.integer((index * index) as i64);
        }
    }

    fn cache_limit(&self) -> Option<usize> {
        self.limit
    }
}

/// Makes a `Squared` table and a `SquaredItems` vector of `len` items in `runtime`, both with the cache limit `limit`.
fn squared(runtime: &mut WasmRuntime<Wasmtime>, counts: &Rc<Counts>, len: usize, limit: Option<usize>) -> (u64, u64) {
    in_step(runtime, |cx| {
        let table = cx.external_table(Squared { counts: Rc::clone(counts), limit }, None, 0)?;
        let vector = cx.external_vector(SquaredItems { counts: Rc::clone(counts), len, limit }, 0)?;
        Ok((cx.table_value(table).bits(), cx.vector_value(vector).bits()))
    })
}

/// The runtime caches at most the limit of plain values of a host table or vector, as the VM does. Past the limit, each new one
/// pushes out the oldest, which the host is asked for again. A nested table is always kept, so it stays the same object.
#[test]
fn the_runtime_caches_at_most_the_limit_of_a_host_object() {
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    let (table, vector) = squared(&mut runtime, &counts, 1000, Some(4));
    let nested = export(&mut runtime, Export::TableGet, &[table, fixnum(-1)]);
    for number in 0..100 {
        assert_eq!(export(&mut runtime, Export::TableGet, &[table, fixnum(number)]), fixnum(number * number));
    }
    assert_eq!(counts.reads.get(), 101);
    for number in 96..100 {
        export(&mut runtime, Export::TableGet, &[table, fixnum(number)]);
    }
    assert_eq!(counts.reads.get(), 101);
    // Key 95 was pushed out, so the host is asked again.
    export(&mut runtime, Export::TableGet, &[table, fixnum(95)]);
    assert_eq!(counts.reads.get(), 102);
    assert_eq!((export(&mut runtime, Export::TableGet, &[table, fixnum(-1)]), counts.reads.get()), (nested, 102));

    let nested = export(&mut runtime, Export::VectorRef, &[vector, 0]);
    for index in 1..100 {
        export(&mut runtime, Export::VectorRef, &[vector, index]);
    }
    assert_eq!(counts.reads.get(), 202);
    for index in 96..100 {
        export(&mut runtime, Export::VectorRef, &[vector, index]);
    }
    assert_eq!(counts.reads.get(), 202);
    assert_eq!(export(&mut runtime, Export::VectorRef, &[vector, 95]), fixnum(95 * 95));
    assert_eq!(counts.reads.get(), 203);
    assert_eq!((export(&mut runtime, Export::VectorRef, &[vector, 0]), counts.reads.get()), (nested, 203));
}

/// A limit of `0` caches no plain value, so the host is asked on every read. A nested table is still kept.
#[test]
fn a_host_object_with_a_limit_of_zero_is_asked_every_time() {
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    let (table, vector) = squared(&mut runtime, &counts, 3, Some(0));
    export(&mut runtime, Export::TableGet, &[table, fixnum(3)]);
    export(&mut runtime, Export::TableGet, &[table, fixnum(3)]);
    export(&mut runtime, Export::VectorRef, &[vector, 2]);
    export(&mut runtime, Export::VectorRef, &[vector, 2]);
    assert_eq!(counts.reads.get(), 4);
    let nested = export(&mut runtime, Export::TableGet, &[table, fixnum(-1)]);
    assert_eq!((export(&mut runtime, Export::TableGet, &[table, fixnum(-1)]), counts.reads.get()), (nested, 5));
    let nested = export(&mut runtime, Export::VectorRef, &[vector, 0]);
    assert_eq!((export(&mut runtime, Export::VectorRef, &[vector, 0]), counts.reads.get()), (nested, 6));
}

/// A program reads 200,000 distinct keys of a host table and items of a host vector in an arena of 8 MB, with a collection after
/// every 10,000. The cache holds at most the default limit, so the arena never runs out; without a limit the cache would not fit.
#[test]
fn the_cache_of_a_host_object_fits_a_small_arena() {
    let mut runtime = test_runtime(8 << 20, HostDispatch::NONE);
    let counts = Rc::new(Counts::default());
    let limit = Author.cache_limit();
    let (table, vector): (Kept<WasmHandle, AsTable>, Kept<WasmHandle, AsVector>) = in_step(&mut runtime, |cx| {
        let table = cx.external_table(Squared { counts: Rc::clone(&counts), limit }, None, 0)?;
        let vector = cx.external_vector(SquaredItems { counts: Rc::clone(&counts), len: 200_000, limit }, 0)?;
        Ok((cx.handle(table)?, cx.handle(vector)?))
    });
    for start in (1..200_000).step_by(10_000) {
        // A collection can move the objects, so their bits are read again after each one.
        let (table, vector) = in_step(&mut runtime, |cx| {
            let table = cx.handle_value(&table)?;
            let vector = cx.handle_value(&vector)?;
            Ok((cx.table_value(table).bits(), cx.vector_value(vector).bits()))
        });
        for number in start..(start + 10_000).min(200_000) {
            assert_eq!(export(&mut runtime, Export::TableGet, &[table, fixnum(number)]), fixnum(number * number), "key {number}");
            assert_eq!(export(&mut runtime, Export::VectorRef, &[vector, number as u64]), fixnum(number * number), "item {number}");
        }
        runtime.collect().expect("a collection");
    }
    assert_eq!(counts.reads.get(), 2 * 199_999);
}

/// The status of a host text that is not what the host said it was.
const ERR_INVALID_ARG: u64 = 6;

/// The status of an export whose work allowance ran out.
const ERR_OUT_OF_WORK: u64 = 8;

/// The host's text of a host string, which counts its reads.
#[derive(Clone)]
struct Counted {
    text: Rc<str>,
    reads: Rc<Cell<usize>>,
}

impl HostText for Counted {
    fn text(&self) -> &str {
        self.reads.set(self.reads.get() + 1);
        &self.text
    }
}

/// Makes a string of `text` in a step of `runtime` and returns its bits, with the count of the text's reads.
fn host_string(runtime: &mut WasmRuntime<Wasmtime>, text: &str) -> (u64, Rc<Cell<usize>>) {
    let reads = Rc::new(Cell::new(0));
    let counted = Counted { text: text.into(), reads: Rc::clone(&reads) };
    let string = in_step(runtime, |cx| {
        let made = cx.external_string(counted)?;
        Ok(cx.str_value(made).bits())
    });
    (string, reads)
}

/// The runtime reads a host string's text only for an operation on its characters, and then once: the lengths, storing it and
/// reading it back read none of it, and hashing it as a key reads it.
#[test]
fn the_runtime_reads_a_host_string_once_when_it_needs_the_characters() {
    let mut runtime = runtime();
    let (string, reads) = host_string(&mut runtime, &"x".repeat(100));
    // Making the string counts its characters on the host.
    assert_eq!(reads.get(), 1);
    assert_eq!(export(&mut runtime, Export::StringLen, &[string]), 100);
    assert_eq!(export(&mut runtime, Export::StringByteLen, &[string]), 100);
    let table = export(&mut runtime, Export::MakeTable, &[]);
    assert_eq!(export(&mut runtime, Export::TableSet, &[table, fixnum(1), string]), 0);
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, fixnum(1)]), string);
    assert_eq!(reads.get(), 1);

    assert_eq!(export(&mut runtime, Export::TableSet, &[table, string, fixnum(2)]), 0);
    assert_eq!(reads.get(), 2);
    assert_eq!(export(&mut runtime, Export::TableGet, &[table, string]), fixnum(2));
    assert_eq!(export(&mut runtime, Export::StringToScratch, &[string]), 100);
    assert_eq!(reads.get(), 2);
}

/// A host call gets the host's own text back with no read into the runtime. A short text is copied at once, so it has no host
/// text.
#[test]
fn a_host_call_gets_its_text_back_without_a_read() {
    let mut runtime = runtime();
    let (string, reads) = host_string(&mut runtime, &"y".repeat(80));
    let (range, text) = in_step(&mut runtime, |cx| {
        let string = cx.as_str(cx.value_from_bits(string)).ok_or(Fault::WrongType)?;
        let (_, range) = cx.host_text::<Counted>(string).ok_or(Fault::WrongType)?;
        Ok((range, cx.str_text(string)?))
    });
    assert_eq!((range, text.len()), (0..80, 80));
    // `host_text` read nothing, and `str_text` read the text on the host.
    assert_eq!(reads.get(), 2);
    // The runtime had not read it: the first operation on its characters does.
    let table = export(&mut runtime, Export::MakeTable, &[]);
    assert_eq!(export(&mut runtime, Export::TableSet, &[table, string, fixnum(1)]), 0);
    assert_eq!(reads.get(), 3);

    let (short, _) = host_string(&mut runtime, "short");
    let back = in_step(&mut runtime, |cx| {
        let short = cx.as_str(cx.value_from_bits(short)).ok_or(Fault::WrongType)?;
        Ok(cx.host_text::<Counted>(short).is_some())
    });
    assert!(!back);
}

/// A collected host string gives its handle back, and the host drops the text.
#[test]
fn a_collected_host_string_gives_its_handle_back() {
    let mut runtime = runtime();
    let (_, reads) = host_string(&mut runtime, &"z".repeat(100));
    assert_eq!(runtime.state().borrow().externals(), 1);
    runtime.collect().expect("a collection");
    assert_eq!(runtime.state().borrow().externals(), 0);
    assert_eq!(Rc::strong_count(&reads), 1);
}

/// The arena counts a host string's bytes when it is made, and reading the text costs work by its length.
#[test]
fn a_host_string_counts_its_bytes_and_its_read_costs_work() {
    let mut small = test_runtime(1 << 20, HostDispatch::NONE);
    let refused = in_step(&mut small, |cx| Ok(cx.external_string("w".repeat(2 << 20)).err()));
    assert_eq!(refused, Some(Fault::OutOfMemory));
    small.collect().expect("a collection");
    assert_eq!(small.state().borrow().externals(), 0);

    let mut runtime = runtime();
    let (string, _) = host_string(&mut runtime, &"v".repeat(100_000));
    let table = export(&mut runtime, Export::MakeTable, &[]);
    assert_eq!(export(&mut runtime, Export::SetWork, &[1_000]), 0);
    let word = error_word(&mut runtime);
    assert_ne!(export(&mut runtime, Export::TableSet, &[table, string, fixnum(1)]), 0);
    assert_eq!(last_error(&mut runtime, word), ERR_OUT_OF_WORK);
}

/// Host text that changes after the string is made.
struct Changing {
    first: String,
    later: String,
    calls: Cell<usize>,
}

impl HostText for Changing {
    fn text(&self) -> &str {
        self.calls.set(self.calls.get() + 1);
        if self.calls.get() == 1 {
            return &self.first;
        }
        &self.later
    }
}

/// A host text whose length or character count differs from what the host gave fails the operation that reads it, and every
/// later one that reads it, and the string keeps the lengths it had.
#[test]
fn a_host_text_that_changed_fails_the_read() {
    let changes = [("a".repeat(100), "a".repeat(80)), ("a".repeat(100), "a".repeat(120)), ("a".repeat(100), "\u{e9}".repeat(50))];
    for (first, later) in changes {
        let mut runtime = runtime();
        let text = Changing { first, later, calls: Cell::new(0) };
        let string = in_step(&mut runtime, |cx| {
            let made = cx.external_string(text)?;
            Ok(cx.str_value(made).bits())
        });
        let table = export(&mut runtime, Export::MakeTable, &[]);
        let word = error_word(&mut runtime);
        assert_ne!(export(&mut runtime, Export::TableSet, &[table, string, fixnum(1)]), 0);
        assert_eq!(last_error(&mut runtime, word), ERR_INVALID_ARG);
        // The read is not tried again.
        assert_eq!(export(&mut runtime, Export::StringToScratch, &[string]) as i32, -(ERR_INVALID_ARG as i32));
        assert_eq!(export(&mut runtime, Export::StringLen, &[string]), 100);
        assert_eq!(export(&mut runtime, Export::StringByteLen, &[string]), 100);
    }
}

/// The same text under every key, and a count of the writes. `limit` is the table's cache limit.
struct Archive {
    counts: Rc<Counts>,
    text: String,
    limit: Option<usize>,
}

impl HostTable for Archive {
    fn writable(&self) -> bool {
        true
    }

    fn len(&self) -> usize {
        0
    }

    fn has(&self, _: Key<'_>) -> bool {
        true
    }

    fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
        self.counts.read(key);
        out.string(&self.text);
        true
    }

    fn keys(&self) -> Vec<Key<'_>> {
        Vec::new()
    }

    fn set(&mut self, _: Key<'_>, _: Key<'_>) -> Result<(), Refused> {
        self.counts.writes.set(self.counts.writes.get() + 1);
        Ok(())
    }

    fn cache_limit(&self) -> Option<usize> {
        self.limit
    }
}

/// The runtime learns the length of a host text only from the answer. If garbage leaves no room for it, the runtime frees the
/// garbage and asks once more.
#[test]
fn a_large_host_text_fits_once_garbage_is_freed() {
    const ROUNDS: usize = 20;
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    in_step(&mut runtime, |cx| {
        let archive = cx.external_table(Archive { counts: Rc::clone(&counts), text: "a".repeat(3 << 20), limit: Some(0) }, None, 0)?;
        let archive = cx.table_value(archive);
        for _ in 0..ROUNDS {
            // Nothing holds the text after its round.
            cx.scope(&mut (), &[archive], |cx, _, carried| {
                let table = cx.as_table(carried[0]).ok_or(Fault::WrongType)?;
                let text = cx.table_get(table, cx.value_from_bits(fixnum(1)))?.and_then(|text| cx.as_str(text)).ok_or(Fault::WrongType)?;
                assert_eq!(cx.str_byte_len(text)?, 3 << 20);
                Ok(cx.void())
            })?;
        }
        Ok(())
    });
    // A stress build collects so often that no read runs out of memory.
    if std::env::var_os("RAGWORT_STRESS_EVERY").is_none() {
        assert!(counts.reads.get() > ROUNDS, "no read ran out of memory, so the test shows nothing");
    }
    assert!(counts.reads.get() <= 2 * ROUNDS);
}

/// A write that runs out of memory after the host stored the value fails. The host does not see it again.
#[test]
fn a_write_to_the_host_is_never_repeated() {
    let mut runtime = runtime();
    let counts = Rc::new(Counts::default());
    let mut tried = 0;
    let failed = runtime.step(|session| {
        session.with_cx(|cx| {
            let archive = cx.external_table(Archive { counts: Rc::clone(&counts), text: String::new(), limit: None }, None, 0)?;
            // The runtime caches every value written, so the cache grows until it does not fit.
            for number in 0..2_000_000 {
                tried += 1;
                let key = cx.value_from_bits(fixnum(number));
                cx.table_set(archive, key, key)?;
                assert_eq!(counts.writes.get(), tried);
            }
            Ok::<(), Fault>(())
        })
    });
    assert!(!matches!(failed, Ok(Ok(()))), "no write ran out of memory, so the test shows nothing");
    assert_eq!(counts.writes.get(), tried);
}
