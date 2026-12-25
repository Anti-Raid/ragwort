use ragwort_common_types::bytevector::Bytevectors;
use ragwort_common_types::external::ExternalRefs;
use ragwort_common_types::gc::Arena;
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::{SyntaxMeta, SyntaxSpan};
use ragwort_common_types::table::Tables;
use ragwort_common_types::vector::Vectors;
use ragwort_common_intrinsics::{CommonBackend, Intrinsic};

use super::*;

fn with<R>(f: impl for<'gc> FnOnce(&Mutation<'gc>) -> R) -> R {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| f(mc))
}

fn number<'gc>(mc: &Mutation<'gc>, text: &str) -> Value<'gc> {
    Complexes(&Nums::new(mc)).parse(text).unwrap().unwrap().value()
}

fn symbol<'gc>(mc: &Mutation<'gc>, name: &str) -> Value<'gc> {
    let symbols = Symbols::of_arena(mc).unwrap();
    symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc)
}

fn text<'gc>(mc: &Mutation<'gc>, s: &str) -> Value<'gc> {
    string::from_str(&Strings::new(mc), s).unwrap().value()
}

fn write<'gc>(mc: &Mutation<'gc>, v: Value<'gc>) -> String {
    to_string_with(mc, NoCode, v, Mode::Write, usize::MAX).unwrap()
}

fn display<'gc>(mc: &Mutation<'gc>, v: Value<'gc>) -> String {
    to_string_with(mc, NoCode, v, Mode::Display, usize::MAX).unwrap()
}

#[test]
fn numbers_are_written_as_they_read() {
    with(|mc| {
        for n in ["0", "-7", "123456789012345678901234567890", "1/3", "-5/2", "1.0", "-0.0", "0.1", "1e300", "1e-7", "+inf.0", "-inf.0", "+nan.0", "1+2i", "1/2-3/4i", "+2.0i", "1.5-inf.0i"] {
            assert_eq!(write(mc, number(mc, n)), n);
        }
        assert_eq!(write(mc, number(mc, "#x1F")), "31");
    });
}

#[test]
fn strings_and_characters_are_escaped_only_by_write() {
    with(|mc| {
        let s = text(mc, "say \"hi\"\\\n\t\x01é");
        assert_eq!(write(mc, s), r#""say \"hi\"\\\n\t\x1;é""#);
        assert_eq!(display(mc, s), "say \"hi\"\\\n\t\x01é");
        let chars: Vec<_> = ['a', ' ', '\n', '\0', 'λ', '\u{85}'].iter().map(|&c| write(mc, Value::char(c))).collect();
        assert_eq!(chars, ["#\\a", "#\\space", "#\\newline", "#\\null", "#\\λ", "#\\x85"]);
        assert_eq!(display(mc, Value::char('λ')), "λ");
        // Invisible characters are written as hex escapes. Emoji sequences keep their joiners and variation selectors.
        let s = text(mc, "a\u{200b}b\u{feff}\u{10ffff}👨\u{200d}👩❤\u{fe0f}");
        assert_eq!(write(mc, s), "\"a\\x200b;b\\xfeff;\\x10ffff;👨\u{200d}👩❤\u{fe0f}\"");
        let chars: Vec<_> = ['\u{200b}', '\u{200d}', '\u{fe0f}', '\u{10ffff}', '\u{3000}', '🦀'].iter().map(|&c| write(mc, Value::char(c))).collect();
        assert_eq!(chars, ["#\\x200b", "#\\x200d", "#\\xfe0f", "#\\x10ffff", "#\\x3000", "#\\🦀"]);
    });
}

/// The text between escapes is copied as blocks, so escapes at the start, at the end and next to each other must keep their place.
#[test]
fn text_around_escapes_is_kept() {
    with(|mc| {
        let plain = "héllo 日本 😀 ".repeat(100);
        assert_eq!(write(mc, text(mc, &plain)), format!("\"{plain}\""));
        assert_eq!(display(mc, text(mc, &plain)), plain);
        let escaped = format!("\n{plain}\"\\{plain}\u{200b}é\t");
        assert_eq!(write(mc, text(mc, &escaped)), format!("\"\\n{plain}\\\"\\\\{plain}\\x200b;é\\t\""));
        assert_eq!(display(mc, text(mc, &escaped)), escaped);
        assert_eq!(write(mc, symbol(mc, "a b|é")), "|a b\\|é|");
        // The limit counts bytes, and a character that crosses it is not split.
        for limit in 0..6 {
            assert_eq!(to_string_with(mc, NoCode, text(mc, "日本"), Mode::Display, limit), Err(PrintError::TooLong));
        }
        assert_eq!(to_string_with(mc, NoCode, text(mc, "日本"), Mode::Display, 6).unwrap(), "日本");
    });
}

#[test]
fn symbols_that_would_read_otherwise_are_quoted() {
    with(|mc| {
        let names = ["hello", "Hello", "+", "...", "->x", "+inf.0x", "a\\b", "", "a b", "1+", "+i", "-inf.0", "#foo", ".", "a|b", "(x)", "tab\t", "a.b", "a."];
        let written: Vec<_> = names.iter().map(|name| write(mc, symbol(mc, name))).collect();
        assert_eq!(
            written,
            ["hello", "Hello", "+", "...", "->x", "+inf.0x", "a\\b", "||", "|a b|", "|1+|", "|+i|", "|-inf.0|", "|#foo|", "|.|", "|a\\|b|", "|(x)|", "|tab\\t|", "|a.b|", "a."]
        );
        assert_eq!(display(mc, symbol(mc, "a b")), "a b");
    });
}

#[test]
fn lists_vectors_and_bytevectors_nest() {
    with(|mc| {
        let pairs = Pairs::new(mc);
        let vector = Vectors::new(mc).immutable_from_slice(&[number(mc, "4"), text(mc, "x")]).unwrap().value(mc);
        let dotted = pairs.cons(number(mc, "2"), number(mc, "3")).unwrap().value(mc);
        let bytes = Bytevectors::new(mc).immutable_from_slice(&[1, 255]).unwrap().value(mc);
        let empty = Vectors::new(mc).immutable_from_slice(&[]).unwrap().value(mc);
        let list = pairs.list(&[number(mc, "1"), dotted, vector, bytes, empty, Value::NULL, Value::TRUE, Value::FALSE, Value::VOID]).unwrap();
        assert_eq!(write(mc, list), r#"(1 (2 . 3) #(4 "x") #u8(1 255) #() () #t #f #<void>)"#);
        assert_eq!(display(mc, list), "(1 (2 . 3) #(4 x) #u8(1 255) #() () #t #f #<void>)");
    });
}

fn run<'gc>(mc: &Mutation<'gc>, op: Intrinsic, args: &[Value<'gc>]) -> Value<'gc> {
    op.run_outside::<CommonBackend>(mc, args, &mut ragwort_common_core::Fuel { run: u64::MAX, rest: 0 }).unwrap()
}

/// Makes a struct type without a supertype.
fn struct_type<'gc>(mc: &Mutation<'gc>, name: &str, fields: Value<'gc>, field_flags: Value<'gc>, flags: &str) -> Value<'gc> {
    let made = Structs(mc).make_type(symbol(mc, name), Value::FALSE, fields, field_flags, number(mc, flags), Value::FALSE).unwrap();
    Value::object(mc, made)
}

#[test]
fn structs_are_written_with_their_fields() {
    with(|mc| {
        let pairs = Pairs::new(mc);
        let (fields, mutable) = (pairs.list(&[symbol(mc, "x"), symbol(mc, "y")]).unwrap(), pairs.list(&[number(mc, "1"), number(mc, "1")]).unwrap());
        let point = struct_type(mc, "point", fields, mutable, "0");
        let unit = struct_type(mc, "unit", Value::NULL, Value::NULL, "0");
        let p = run(mc, Intrinsic::MakeStruct, &[point, number(mc, "1"), text(mc, "two")]);
        let nested = run(mc, Intrinsic::MakeStruct, &[point, p, run(mc, Intrinsic::MakeStruct, &[unit])]);
        assert_eq!(write(mc, nested), r#"#(struct:point #(struct:point 1 "two") #(struct:unit))"#);
        assert_eq!(display(mc, p), "#(struct:point 1 two)");
        // A struct that contains itself is labelled, as a vector is.
        run(mc, Intrinsic::StructSet, &[p, point, number(mc, "1"), p]);
        assert_eq!(write(mc, p), "#0=#(struct:point 1 #0#)");
        // A struct of an identity-eq type is written the same way.
        let session = struct_type(mc, "session", fields, mutable, "1");
        let s = run(mc, Intrinsic::MakeStruct, &[session, text(mc, "tok"), number(mc, "7")]);
        assert_eq!(write(mc, pairs.list(&[s, point, session]).unwrap()), r#"(#(struct:session "tok" 7) #<struct-type:point> #<struct-type:session>)"#);
    });
}

#[test]
fn deep_nesting_prints_without_recursion() {
    with(|mc| {
        let pairs = Pairs::new(mc);
        let mut v = Value::NULL;
        for _ in 0..100_000 {
            v = pairs.cons(v, Value::NULL).unwrap().value(mc);
        }
        assert_eq!(write(mc, v), format!("{}(){}", "(".repeat(100_000), ")".repeat(100_000)));
    });
}

#[test]
fn cycles_are_labelled_and_shared_data_only_if_asked() {
    with(|mc| {
        let (pairs, vectors) = (Pairs::new(mc), Vectors::new(mc));
        let cyclic = vectors.make(2, number(mc, "1")).unwrap();
        cyclic.items(mc).set(mc, 1, cyclic.value(mc));
        assert_eq!(write(mc, cyclic.value(mc)), "#0=#(1 #0#)");
        assert_eq!(display(mc, cyclic.value(mc)), "#0=#(1 #0#)");
        // A list forms a cycle through a vector. The vector gets the label, because it is the only
        // mutable part of the cycle.
        let inner = vectors.make(1, Value::NULL).unwrap();
        let list = pairs.list(&[number(mc, "1"), inner.value(mc)]).unwrap();
        inner.items(mc).set(mc, 0, list);
        assert_eq!(write(mc, list), "(1 #0=#((1 #0#)))");
        // Each later occurrence of a labelled vector is written as its label, on whatever path it is reached.
        let twice_cyclic = pairs.list(&[cyclic.value(mc), cyclic.value(mc)]).unwrap();
        assert_eq!(write(mc, twice_cyclic), "(#0=#(1 #0#) #0#)");
        let shared = pairs.list(&[number(mc, "1")]).unwrap();
        let twice = pairs.list(&[shared, shared, cyclic.value(mc)]).unwrap();
        assert_eq!(write(mc, twice), "((1) (1) #0=#(1 #0#))");
        // A shared list tail is written in full each time, so the text reads back.
        let tail = pairs.list(&[number(mc, "2")]).unwrap();
        let both = pairs.list(&[pairs.cons(number(mc, "1"), tail).unwrap().value(mc), tail]).unwrap();
        assert_eq!(write(mc, both), "((1 2) (2))");
    });
}

#[test]
fn output_stops_at_the_limit() {
    with(|mc| {
        let pairs = Pairs::new(mc);
        // The data is shared without a cycle, so `write` would write it in full each time: 2^64 leaves.
        let mut v = number(mc, "1");
        for _ in 0..64 {
            v = pairs.list(&[v, v]).unwrap();
        }
        let mut out = String::from("> ");
        assert_eq!(print_with(mc, NoCode, v, Mode::Write, 1000, &mut out), Err(PrintError::TooLong));
        assert_eq!(out, "> ");
        // A labelled vector is walked only once, on whatever path it is reached.
        let big = Vectors::new(mc).make(100, pairs.list(&[number(mc, "7")]).unwrap()).unwrap();
        big.items(mc).set(mc, 0, big.value(mc));
        let mut many = big.value(mc);
        for _ in 0..10 {
            many = pairs.list(&[many, many]).unwrap();
        }
        assert!(to_string_with(mc, NoCode, many, Mode::Write, 20_000).unwrap().ends_with("#0#) (#0# #0#))))))))))"));
        // The walk can succeed and the text can still be too long.
        let long = text(mc, &"x".repeat(2000));
        assert_eq!(to_string_with(mc, NoCode, pairs.list(&[long]).unwrap(), Mode::Display, 1000), Err(PrintError::TooLong));
        assert_eq!(to_string_with(mc, NoCode, number(mc, "12345"), Mode::Write, 4), Err(PrintError::TooLong));
        assert_eq!(to_string_with(mc, NoCode, number(mc, "12345"), Mode::Write, 5).unwrap(), "12345");
        // A single long string or bytevector is cut off just past the limit. It is not written in full first.
        let huge = text(mc, &"y".repeat(100_000));
        let bytes = Bytevectors::new(mc).immutable_from_slice(&[7; 100_000]).unwrap().value(mc);
        for (value, mode) in [(huge, Mode::Write), (huge, Mode::Display), (bytes, Mode::Write)] {
            let mut out = String::new();
            assert_eq!(print_with(mc, NoCode, value, mode, 50, &mut out), Err(PrintError::TooLong));
            assert!(out.len() > 50 && out.len() < 200, "{}", out.len());
        }
        assert_eq!(to_string_with(mc, NoCode, text(mc, "abc"), Mode::Display, 3).unwrap(), "abc");
        assert_eq!(to_string_with(mc, NoCode, text(mc, "abc"), Mode::Write, 5).unwrap(), "\"abc\"");
        assert_eq!(to_string_with(mc, NoCode, text(mc, "abcd"), Mode::Display, 3), Err(PrintError::TooLong));
        // The walk that finds cycles stops at the limit too.
        let mut wide = Value::NULL;
        for _ in 0..500 {
            wide = pairs.cons(pairs.list(&[number(mc, "1")]).unwrap(), wide).unwrap().value(mc);
        }
        assert_eq!(to_string_with(mc, NoCode, wide, Mode::Write, 100), Err(PrintError::TooLong));
        assert!(to_string_with(mc, NoCode, wide, Mode::Write, 10_000).is_ok());
    });
}

#[test]
fn syntax_is_written_as_its_datum_once() {
    with(|mc| {
        fn node<'gc>(mc: &Mutation<'gc>, datum: Value<'gc>, kind: SyntaxKind) -> Value<'gc> {
            let meta = Some(SyntaxMeta::new(mc, kind, None, None).unwrap());
            Syntax::new(mc, datum, SyntaxSpan::default(), meta).unwrap().value(mc)
        }
        let a = node(mc, symbol(mc, "a"), SyntaxKind::Identifier);
        let quoted = node(mc, node(mc, symbol(mc, "b"), SyntaxKind::Identifier), SyntaxKind::Abbreviation(Abbreviation::Quote));
        let list = node(mc, Pairs::new(mc).list(&[a, quoted, node(mc, number(mc, "1"), SyntaxKind::Literal)]).unwrap(), SyntaxKind::List);
        assert_eq!(write(mc, list), "#<syntax (a 'b 1)>");
        assert_eq!(write(mc, Pairs::new(mc).list(&[a, a]).unwrap()), "(#<syntax a> #<syntax a>)");
    });
}

#[test]
fn tables_are_written_with_their_entries_in_order() {
    with(|mc| {
        let tables = Tables::new(mc);
        let table = tables.make().unwrap();
        assert_eq!(write(mc, table.value(mc)), "#table()");
        let entries = [(symbol(mc, "name"), text(mc, "ragwort")), (text(mc, "id"), number(mc, "7")), (number(mc, "2"), Pairs::new(mc).list(&[Value::TRUE, Value::char('x')]).unwrap())];
        for (key, value) in entries {
            table.set(mc, key, value).unwrap();
        }
        assert_eq!(write(mc, table.value(mc)), r#"#table((name . "ragwort") ("id" . 7) (2 . (#t #\x)))"#);
        assert_eq!(display(mc, table.value(mc)), "#table((name . ragwort) (id . 7) (2 . (#t x)))");
        // A removed entry is not written, wherever it was in the table.
        table.delete(mc, text(mc, "id")).unwrap();
        assert_eq!(write(mc, table.value(mc)), r#"#table((name . "ragwort") (2 . (#t #\x)))"#);
        table.delete(mc, symbol(mc, "name")).unwrap();
        table.delete(mc, number(mc, "2")).unwrap();
        assert_eq!(write(mc, table.value(mc)), "#table()");
        // A table can contain itself as a value or as a key, and tables can nest.
        let (outer, inner) = (tables.make().unwrap(), tables.make().unwrap());
        inner.set(mc, symbol(mc, "up"), outer.value(mc)).unwrap();
        outer.set(mc, symbol(mc, "in"), inner.value(mc)).unwrap();
        outer.set(mc, outer.value(mc), Value::NULL).unwrap();
        assert_eq!(write(mc, outer.value(mc)), "#0=#table((in . #table((up . #0#))) (#0# . ()))");
    });
}

#[test]
fn external_refs_and_undefined_print_as_what_they_are() {
    with(|mc| {
        let external = ExternalRefs::new(mc).make(1, 5).unwrap().value(mc);
        let list = Pairs::new(mc).list(&[external, Value::UNDEFINED]).unwrap();
        assert_eq!(write(mc, list), "(#<external> #<undefined>)");
        let nothing = Pairs::new(mc).list(&[Value::NIL, Value::NONE, Value::FALSE, Value::NULL]).unwrap();
        assert_eq!((write(mc, nothing), display(mc, nothing)), ("(#nil #none #f ())".into(), "(#nil #none #f ())".into()));
    });
}

#[test]
fn variants_are_written_as_they_are_made() {
    with(|mc| {
        let value_field = Pairs::new(mc).list(&[symbol(mc, "value")]).unwrap();
        let (_, made) = Structs(mc).make_enum(symbol(mc, "Option"), &[(symbol(mc, "None"), Value::NULL), (symbol(mc, "Some"), value_field)], false).unwrap();
        let none = Value::object(mc, Structs(mc).make(made[0], std::iter::empty()).unwrap());
        let some = Value::object(mc, Structs(mc).make(made[1], std::iter::once(text(mc, "a"))).unwrap());
        let nested = Value::object(mc, Structs(mc).make(made[1], std::iter::once(some)).unwrap());
        assert_eq!(write(mc, none), "None");
        assert_eq!(write(mc, some), "(Some \"a\")");
        assert_eq!(display(mc, some), "(Some a)");
        assert_eq!(write(mc, Pairs::new(mc).list(&[nested, none]).unwrap()), "((Some (Some \"a\")) None)");
    });
}

#[test]
fn a_long_list_takes_no_table_of_its_own() {
    let arena = Arena::new(1 << 24, 0);
    arena.set_outside_limit(1 << 20);
    arena.mutate(|mc| {
        let pairs = Pairs::new(mc);
        let mut list = Value::NULL;
        for _ in 0..200_000 {
            list = pairs.cons(Value::TRUE, list).unwrap().value(mc);
        }
        assert_eq!(write(mc, list).len(), 3 * 200_000 + 1);
    });
}

/// Returns what printing `COUNT` nested pairs or vectors gives with `outside` bytes for tables and text of at most `limit` bytes.
fn print_nested(vectors: bool, outside: usize, limit: usize) -> Result<usize, PrintError> {
    let arena = Arena::new(1 << 25, 0);
    arena.set_outside_limit(outside);
    arena.mutate(|mc| {
        let mut nested = Value::NULL;
        for _ in 0..100_000 {
            if vectors {
                nested = Vectors::new(mc).make(1, nested).unwrap().value(mc);
            } else {
                nested = Pairs::new(mc).cons(nested, Value::NULL).unwrap().value(mc);
            }
        }
        to_string_with(mc, NoCode, nested, Mode::Write, limit).map(|text| text.len())
    })
}

#[test]
fn each_table_of_a_print_has_its_own_check() {
    let full = Err(PrintError::Arena(Error::OutOfMemory));
    // The path of the walk fills up before the walk has counted too many pairs.
    assert_eq!(print_nested(false, 1 << 16, 50_000), full);
    // The path has room for all the vectors that the walk may count, and the table of vectors on the path has not.
    assert_eq!(print_nested(true, 1_800_000, 60_000), full);
    // The walk has room, and the pieces that are still to be written have not.
    assert_eq!(print_nested(false, 4 << 20, usize::MAX), full);
    assert_eq!(print_nested(false, 1 << 24, usize::MAX), Ok(200_002));
}

#[test]
fn the_tables_of_a_print_are_limited() {
    const COUNT: usize = 100_000;
    for outside in [1 << 16, 1 << 24] {
        let arena = Arena::new(1 << 25, 0);
        arena.set_outside_limit(outside);
        arena.mutate(|mc| {
            let (pairs, vectors) = (Pairs::new(mc), Vectors::new(mc));
            let (mut nested, mut vector, mut cyclic) = (Value::NULL, Value::NULL, Value::NULL);
            for _ in 0..COUNT {
                nested = pairs.cons(nested, Value::NULL).unwrap().value(mc);
                vector = vectors.make(1, vector).unwrap().value(mc);
                let own = vectors.make(1, Value::NULL).unwrap();
                own.items(mc).set(mc, 0, own.value(mc));
                cyclic = pairs.cons(own.value(mc), cyclic).unwrap().value(mc);
            }
            for (name, data) in [("pairs", nested), ("vectors", vector), ("cycles", cyclic)] {
                let printed = to_string_with(mc, NoCode, data, Mode::Write, usize::MAX);
                if outside == 1 << 16 {
                    assert_eq!(printed, Err(PrintError::Arena(Error::OutOfMemory)), "{name}");
                } else {
                    assert!(printed.unwrap().len() > COUNT, "{name}");
                }
            }
        });
    }
}
