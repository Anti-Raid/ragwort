//! The host's direct reads of the runtime's memory under wasmtime: each agrees with the export that gives the same answer, and
//! broken memory gives a fault, never a panic. See `ABI.md`, section 4.14.

use ragwort_common_core::Fault;
use ragwort_common_core::host::{HostCx, HostOut, HostTable, Key};
use ragwort_common_types::gc::Value;
use ragwort_common_types::layout::{INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, PAIR, TYPE_MASK, VECTOR};
use ragwort_wasm_host::{HostDispatch, WasmCx, WasmRuntime, WasmSession};

use super::*;

const RUNTIME: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");

/// The status of an index past the end.
const ERR_OUT_OF_BOUNDS: i64 = 4;
/// The status of a table read that found no entry.
const ERR_NOT_FOUND: i64 = 7;

fn runtime() -> WasmRuntime<Wasmtime> {
    let engine = Wasmtime::new().expect("the engine starts");
    let bytes = std::fs::read(RUNTIME).expect("the runtime asset: build it with scripts/build-wasm-gc.sh");
    WasmRuntime::new(&engine, &bytes, 16 << 20, HostDispatch::NONE).expect("the runtime starts")
}

/// A host table of two fixed values, which the runtime caches as it reads them.
struct Fixed;

impl HostTable for Fixed {
    fn len(&self) -> usize {
        2
    }

    fn has(&self, key: Key<'_>) -> bool {
        matches!(key, Key::Symbol("x" | "y"))
    }

    fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
        match key {
            Key::Symbol("x") => out.integer(1),
            Key::Symbol("y") => out.string("a value of a host table"),
            _ => return false,
        }
        true
    }

    fn keys(&self) -> Vec<Key<'_>> {
        vec![Key::Symbol("x"), Key::Symbol("y")]
    }
}

/// The values that the drift test reads, as bits.
struct Made {
    values: Vec<u64>,
    strings: Vec<u64>,
    vectors: Vec<u64>,
    lists: Vec<u64>,
    tables: Vec<u64>,
    keys: Vec<u64>,
}

/// Makes values of every kind that the host reads directly, and some that it does not.
fn make(cx: &mut WasmCx<'_, '_>) -> Result<Made, Fault> {
    let mut strings = Vec::new();
    for text in ["", "short", "a flat string of the arena", "\u{e9}t\u{e9} \u{1f600}", &"long ".repeat(40), &"\u{e9}".repeat(3000)] {
        let string = cx.string(text)?;
        strings.push(cx.str_value(string).bits());
    }
    for text in ["a string of the host's text, long enough not to be copied in", &"\u{e9}\u{1f600}".repeat(50)] {
        let string = cx.external_string(text.to_string())?;
        strings.push(cx.str_value(string).bits());
    }
    let mut keys = Vec::new();
    for name in ["x", "y", "z", "absent"] {
        let symbol = cx.symbol(name)?;
        keys.push(cx.symbol_value(symbol).bits());
    }
    for number in [1, 2, 1 << 40] {
        keys.push(cx.integer(number)?.bits());
    }
    keys.push(strings[1]);
    let first = Value::fixnum(1).ok_or(Fault::Malformed)?.to_bits();
    let item = cx.value_from_bits(strings[2]);
    let one = cx.value_from_bits(first);
    let void = cx.void();
    let mut vectors = Vec::new();
    for items in [vec![], vec![one], vec![item, void, one]] {
        let vector = cx.vector(&items)?;
        vectors.push(cx.vector_value(vector).bits());
    }
    let mut lists = Vec::new();
    let nested = cx.list(&[one, item])?;
    for items in [vec![], vec![one], vec![item, nested, void]] {
        lists.push(cx.list(&items)?.bits());
    }
    let pair = cx.list(&[one])?;
    lists.push(pair.bits());

    let x = cx.value_from_bits(keys[0]);
    let y = cx.value_from_bits(keys[1]);
    let z = cx.value_from_bits(keys[2]);
    let mut tables = Vec::new();
    // Symbol keys give a table with a shape, number keys one without.
    let shaped = cx.table(&[(x, one), (y, item)])?;
    tables.push(cx.table_value(shaped).bits());
    let two = cx.value_from_bits(keys[5]);
    let big = cx.value_from_bits(keys[6]);
    let hashed = cx.table(&[(one, item), (two, void), (big, one)])?;
    tables.push(cx.table_value(hashed).bits());
    let shape = cx.shape(&[x, y, z])?;
    let record = cx.shaped_table(shape, &[one, item, void])?;
    tables.push(cx.table_value(record).bits());
    let hosted = cx.external_table(Fixed, None, 0)?;
    tables.push(cx.table_value(hosted).bits());
    let with_string_key = cx.table(&[(item, one)])?;
    tables.push(cx.table_value(with_string_key).bits());

    let mut values = vec![first, Value::FALSE.to_bits(), Value::NULL.to_bits(), cx.shape_value(shape).bits()];
    for real in [1.5, 1e300, -1e-300, f64::INFINITY] {
        values.push(cx.real(real)?.bits());
    }
    values.extend(&strings);
    values.extend(&vectors);
    values.extend(&lists);
    values.extend(&tables);
    Ok(Made { values, strings, vectors, lists, tables, keys })
}

/// Calls `export` with `args` in the step and returns its result and the status in the last-error word.
fn call(session: &mut WasmSession<'_, '_, Wasmtime>, export: Export, args: &[u64]) -> (u64, i64) {
    let instance = session.instance();
    let mut results = [0];
    instance.call(Export::LastErrorAddr, &[], &mut results).expect("the export returns");
    let error_word = results[0] as u32;
    instance.call(export, args, &mut results).expect("the export returns");
    let mut word = [0; 4];
    instance.read(error_word, &mut word).expect("the last-error word");
    (results[0], i64::from(i32::from_le_bytes(word)))
}

/// Reads `len` bytes of the scratch buffer.
fn scratch(session: &mut WasmSession<'_, '_, Wasmtime>, len: u64) -> Vec<u8> {
    let (address, _) = call(session, Export::ScratchReserve, &[0]);
    let mut bytes = vec![0; len as usize];
    session.instance().read(address as u32, &mut bytes).expect("the scratch buffer");
    bytes
}

/// The items of the list `list` as the exports give them, or `None` if it is no proper list.
fn exported_items(session: &mut WasmSession<'_, '_, Wasmtime>, list: u64) -> Option<Vec<u64>> {
    let mut items = Vec::new();
    let mut rest = list;
    while rest != Value::NULL.to_bits() {
        let (head, status) = call(session, Export::Car, &[rest]);
        if status != 0 {
            return None;
        }
        items.push(head);
        rest = call(session, Export::Cdr, &[rest]).0;
    }
    Some(items)
}

/// Every read that the host makes in memory agrees with the export that gives the same answer, for values of every kind, and
/// table reads agree before and after their cell is filled.
#[test]
fn every_direct_read_agrees_with_its_export() {
    let mut runtime = runtime();
    runtime
        .step(|session| {
            let made = session.with_cx(make).expect("the values");
            for &value in &made.values {
                let direct = session.with_cx(|cx| (cx.as_shape(cx.value_from_bits(value)).is_some(), cx.as_real(cx.value_from_bits(value))));
                let (shape, _) = call(session, Export::IsShape, &[value]);
                assert_eq!(direct.0, shape == 1, "shape of {value:#x}");
                // A fixnum is read from its bits, and `gc_as_flonum` takes only flonums.
                let fixnum = session.with_cx(|cx| cx.as_integer(cx.value_from_bits(value)).is_some());
                if direct.1.is_some() && !fixnum {
                    let (real, status) = call(session, Export::AsFlonum, &[value]);
                    assert_eq!((direct.1.map(f64::to_bits), status), (Some(real), 0), "flonum of {value:#x}");
                }
            }
            for &string in &made.strings {
                let direct = session.with_cx(|cx| {
                    let text = cx.as_str(cx.value_from_bits(string)).ok_or(Fault::WrongType)?;
                    let range = cx.host_text::<String>(text).map(|(_, range)| range);
                    Ok::<_, Fault>((cx.str_len(text)?, cx.str_byte_len(text)?, cx.str_text(text)?, range))
                });
                let (len, byte_len, text, range) = direct.expect("the direct reads");
                assert_eq!(call(session, Export::StringLen, &[string]), (len as u64, 0));
                assert_eq!(call(session, Export::StringByteLen, &[string]), (byte_len as u64, 0));
                let (copied, _) = call(session, Export::StringToScratch, &[string]);
                assert_eq!(String::from_utf8(scratch(session, copied)).expect("UTF-8"), text);
                let (handle, _) = call(session, Export::StringHostText, &[string]);
                let (area, _) = call(session, Export::HostTextAddr, &[]);
                let mut words = [0; 8];
                session.instance().read(area as u32, &mut words).expect("the area");
                let start = u32::from_le_bytes([words[0], words[1], words[2], words[3]]) as usize;
                let part = u32::from_le_bytes([words[4], words[5], words[6], words[7]]) as usize;
                let exported = if handle == 0 {
                    None
                } else {
                    Some(start..start + part)
                };
                assert_eq!(range, exported, "host text of {text:?}");
            }
            for &vector in &made.vectors {
                let len = session.with_cx(|cx| {
                    let typed = cx.as_vector(cx.value_from_bits(vector)).ok_or(Fault::WrongType)?;
                    cx.vector_len(typed)
                });
                let len = len.expect("a length");
                assert_eq!(call(session, Export::VectorLen, &[vector]), (len as u64, 0));
                for index in 0..=len {
                    let direct = session.with_cx(|cx| {
                        let typed = cx.as_vector(cx.value_from_bits(vector)).ok_or(Fault::WrongType)?;
                        cx.vector_ref(typed, index).map(|item| item.bits())
                    });
                    let (item, status) = call(session, Export::VectorRef, &[vector, index as u64]);
                    if status == ERR_OUT_OF_BOUNDS {
                        assert_eq!(direct, Err(Fault::OutOfRange));
                    } else {
                        assert_eq!((direct, status), (Ok(item), 0));
                    }
                }
            }
            for &list in &made.lists {
                let direct = session.with_cx(|cx| cx.list_items(cx.value_from_bits(list)));
                let direct = direct.expect("the items").map(|items| items.iter().map(|item| item.bits()).collect::<Vec<_>>());
                assert_eq!(direct, exported_items(session, list));
            }
            // Each read runs three times: the first fills the cell, and the others read through it.
            for &table in &made.tables {
                for &key in made.keys.iter().chain(&made.strings[..3]) {
                    for _ in 0..3 {
                        let direct = session.with_cx(|cx| {
                            let typed = cx.as_table(cx.value_from_bits(table)).ok_or(Fault::WrongType)?;
                            cx.table_get(typed, cx.value_from_bits(key)).map(|found| found.map(|value| value.bits()))
                        });
                        let (value, status) = call(session, Export::TableGet, &[table, key]);
                        let exported = if status == ERR_NOT_FOUND {
                            None
                        } else {
                            assert_eq!(status, 0);
                            Some(value)
                        };
                        assert_eq!(direct.expect("a read"), exported, "table {table:#x}, key {key:#x}");
                    }
                }
            }
        })
        .expect("a step");
}

/// Returns the byte address of the header of the object `bits` refers to.
fn header(session: &mut WasmSession<'_, '_, Wasmtime>, bits: u64) -> u32 {
    let (heap_base, _) = call(session, Export::HeapBase, &[]);
    heap_base as u32 + ((bits >> INDEX_SHIFT & INDEX_MASK) as u32) * 8
}

fn read_word(session: &mut WasmSession<'_, '_, Wasmtime>, address: u32) -> u64 {
    let mut word = [0; 8];
    session.instance().read(address, &mut word).expect("a word");
    u64::from_le_bytes(word)
}

fn write_word(session: &mut WasmSession<'_, '_, Wasmtime>, address: u32, word: u64) {
    session.instance().write(address, &word.to_le_bytes()).expect("a word");
}

/// A reference past the end of memory, a header of another type and a length past the end of memory give
/// [`Fault::Malformed`]: the host reads broken memory without a panic.
#[test]
fn corrupted_words_give_a_fault_not_a_panic() {
    let mut runtime = runtime();
    runtime
        .step(|session| {
            let (vector, string) = session
                .with_cx(|cx| {
                    let one = cx.integer(1)?;
                    let vector = cx.vector(&[one, one])?;
                    let string = cx.string("a flat string of the arena")?;
                    Ok::<_, Fault>((cx.vector_value(vector).bits(), cx.str_value(string).bits()))
                })
                .expect("the values");
            // A pair whose index is past the end of memory.
            let far = INDEX_MASK << INDEX_SHIFT | PAIR.reference_bits();
            assert_eq!(session.with_cx(|cx| cx.list_items(cx.value_from_bits(far))), Err(Fault::Malformed));

            let vector_header = header(session, vector);
            let saved = read_word(session, vector_header);
            // The header says pair: the reference says vector.
            write_word(session, vector_header, saved & !TYPE_MASK | u64::from(PAIR.number));
            let read = session.with_cx(|cx| {
                let typed = cx.as_vector(cx.value_from_bits(vector)).ok_or(Fault::WrongType)?;
                cx.vector_ref(typed, 0)
            });
            assert_eq!(read.map(|item| item.bits()), Err(Fault::Malformed));
            // A length past the end of memory.
            write_word(session, vector_header, u64::from(u32::MAX) << LENGTH_SHIFT | u64::from(VECTOR.number));
            let read = session.with_cx(|cx| {
                let typed = cx.as_vector(cx.value_from_bits(vector)).ok_or(Fault::WrongType)?;
                cx.vector_ref(typed, (u32::MAX - 1) as usize)
            });
            assert_eq!(read.map(|item| item.bits()), Err(Fault::Malformed));
            // A length whose last item is past the end of memory, at an address that fits a `u32`.
            write_word(session, vector_header, 1 << 28 << LENGTH_SHIFT | u64::from(VECTOR.number));
            let read = session.with_cx(|cx| {
                let typed = cx.as_vector(cx.value_from_bits(vector)).ok_or(Fault::WrongType)?;
                cx.vector_ref(typed, (1 << 28) - 1)
            });
            assert_eq!(read.map(|item| item.bits()), Err(Fault::Malformed));
            write_word(session, vector_header, saved);

            let string_header = header(session, string);
            let saved = read_word(session, string_header);
            write_word(session, string_header, saved | u64::from(u32::MAX) << LENGTH_SHIFT);
            let read = session.with_cx(|cx| cx.as_string(cx.value_from_bits(string)));
            assert_eq!(read, Err(Fault::Malformed));
            write_word(session, string_header, saved);
        })
        .expect("a step");
}
