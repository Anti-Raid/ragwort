use ragwort_common_types::gc::Arena;
use ragwort_common_types::bytevector::Bytevectors;
use ragwort_common_types::pair::Pair;
use ragwort_common_types::syntax::SyntaxLocation;

use super::*;

/// Creates an arena for a test. Root 0 holds the symbol table, and root 1 is free for the test to use.
fn arena() -> Arena {
    let arena = Arena::new(64 << 20, 2);
    arena.mutate(|mc| mc.set_root(0, Symbols::with_seed(mc, 1).unwrap().value(mc)));
    arena
}

fn symbols<'gc>(mc: &Mutation<'gc>) -> Symbols<'gc> {
    Symbols::of(mc.root(0)).unwrap()
}

/// Returns `node` written as text, without the `#<syntax ...>` wrapper.
fn show<'gc>(mc: &Mutation<'gc>, node: Syntax<'gc>) -> String {
    let written = ragwort_printer_scheme::to_string_with(mc, ragwort_printer_scheme::NoCode, node.value(mc), ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap();
    written.strip_prefix("#<syntax ").and_then(|s| s.strip_suffix('>')).unwrap().to_string()
}

/// Reads every datum in `text` and returns each one written back as text, or returns the read error.
fn read(text: &str) -> Result<Vec<String>, ReadError> {
    let arena = arena();
    arena.mutate(|mc| {
        let session = SyntaxSession::new(mc, text).unwrap();
        Ok(read_all(mc, symbols(mc), &session)?.into_iter().map(|node| show(mc, node)).collect())
    })
}

fn error(text: &str) -> (ErrorKind, u32, u32) {
    let e = read(text).unwrap_err();
    (e.kind, e.start, e.end)
}

#[test]
fn reads_lists_quotes_and_dotted_tails() {
    assert_eq!(read("(a b . c)").unwrap(), ["(a b . c)"]);
    assert_eq!(read("[a (b) ()]").unwrap(), ["(a (b) ())"]);
    assert_eq!(read("'(a 'b) 'c ''d").unwrap(), ["'(a 'b)", "'c", "''d"]);
    assert_eq!(read("(lambda (x . rest) [f x . rest])").unwrap(), ["(lambda (x . rest) (f x . rest))"]);
    assert_eq!(read("(a . 'b) (a . (b c))").unwrap(), ["(a . 'b)", "(a . (b c))"]);
    assert_eq!(read("  ; nothing\n").unwrap(), Vec::<String>::new());
    assert_eq!(read("a;comment\nb\t(c)d").unwrap(), ["a", "b", "(c)", "d"]);
}

#[test]
fn identifiers_take_everything_up_to_a_delimiter() {
    let names = ["+", "-", "...", "->", "set!", "a.", "λx", "list->vector", "a#b"];
    assert_eq!(read(&names.join(" ")).unwrap(), names);
    // A name with dots inside it reads as a dot form.
    assert_eq!(read("a.b x.y.z").unwrap(), ["(rg/intr table-ref a 'b)", "(rg/intr table-ref (rg/intr table-ref x 'y) 'z)"]);
    assert_eq!(read("a'b(c)d[e]").unwrap(), ["a", "'b", "(c)", "d", "(e)"]);
}

#[test]
fn keywords_read_back_as_themselves() {
    assert_eq!(read("#:when (f #:x 1) #:a-b?").unwrap(), ["#:when", "(f #:x 1)", "#:a-b?"]);
    assert_eq!(read("#!fold-case #:When").unwrap(), ["#:when"]);
    assert_eq!(read("#:|two words| #:|k|").unwrap(), ["#:|two words|", "#:k"]);
    assert_eq!(error("(#: x)"), (ErrorKind::Unsupported, 1, 3));
    let arena = arena();
    arena.mutate(|mc| {
        let session = SyntaxSession::new(mc, "#:k #:k k").unwrap();
        let nodes = read_all(mc, symbols(mc), &session).unwrap();
        assert_eq!(nodes[0].datum(mc), nodes[1].datum(mc));
        assert_ne!(nodes[0].datum(mc), nodes[2].datum(mc));
        assert_eq!(nodes[0].kind(mc), Some(SyntaxKind::Literal));
    });
}

#[test]
fn identifiers_are_interned() {
    let arena = arena();
    arena
        .mutate(|mc| {
            let session = SyntaxSession::new(mc, "(a a b) a").unwrap();
            let nodes = read_all(mc, symbols(mc), &session).unwrap();
            let pairs = Pairs::new(mc);
            let heads: Vec<Value> = pairs.elements(nodes[0].datum(mc)).map(|v| Syntax::of(v).unwrap().datum(mc)).collect();
            assert_eq!(heads[0], heads[1]);
            assert_ne!(heads[0], heads[2]);
            assert_eq!(nodes[1].datum(mc), heads[0]);
            let strings = Strings::new(mc);
            assert_eq!(nodes[1].datum(mc), symbols(mc).intern_str(&strings, "a").unwrap().value(mc));
        });
}

#[test]
fn spans_cover_each_datum() {
    let arena = arena();
    arena
        .mutate(|mc| {
            let session = SyntaxSession::new(mc, "foo\n  '(a [b] . c)").unwrap();
            let nodes = read_all(mc, symbols(mc), &session).unwrap();
            fn span<'gc>(mc: &Mutation<'gc>, node: Syntax<'gc>) -> (u32, u32) {
                (node.span(mc).start(), node.span(mc).end())
            }
            assert_eq!(span(mc, nodes[0]), (0, 3));
            assert_eq!(span(mc, nodes[1]), (6, 18));
            assert_eq!(nodes[1].span(mc).location(mc), Some(SyntaxLocation { line: 2, column: 3 }));
            let list = Syntax::of(nodes[1].datum(mc)).unwrap();
            assert_eq!(span(mc, list), (7, 18));
            let pairs = Pairs::new(mc);
            let items: Vec<_> = pairs.elements(list.datum(mc)).map(|v| span(mc, Syntax::of(v).unwrap())).collect();
            assert_eq!(items, [(8, 9), (10, 13)]);
            let mut elements = pairs.elements(list.datum(mc));
            elements.by_ref().for_each(drop);
            let tail = elements.rest();
            assert_eq!(span(mc, Syntax::of(tail).unwrap()), (16, 17));
        });
}

#[test]
fn malformed_text_is_an_error_where_it_goes_wrong() {
    assert_eq!(error(")"), (ErrorKind::UnexpectedClose, 0, 1));
    assert_eq!(error("(a]"), (ErrorKind::Mismatched { open: 0 }, 2, 3));
    assert_eq!(error("[a)"), (ErrorKind::Mismatched { open: 0 }, 2, 3));
    assert_eq!(error("(a (b)"), (ErrorKind::Unclosed, 0, 1));
    assert_eq!(error("((a)"), (ErrorKind::Unclosed, 0, 1));
    assert_eq!(error("'"), (ErrorKind::EmptyQuote, 0, 1));
    assert_eq!(error("(a ')"), (ErrorKind::EmptyQuote, 3, 4));
    assert_eq!(error("."), (ErrorKind::BadDot, 0, 1));
    assert_eq!(error("(. a)"), (ErrorKind::BadDot, 1, 2));
    assert_eq!(error("(a .)"), (ErrorKind::BadDot, 3, 4));
    assert_eq!(error("(a . b c)"), (ErrorKind::BadDot, 7, 8));
    assert_eq!(error("(a . b . c)"), (ErrorKind::BadDot, 7, 8));
    assert_eq!(error("'. a"), (ErrorKind::BadDot, 1, 2));
    for (text, start, end) in [("#&a", 0, 3), ("#!eof", 0, 5)] {
        assert_eq!(error(text), (ErrorKind::Unsupported, start, end), "{text}");
    }
    assert_eq!(error("#(a . b)"), (ErrorKind::BadDot, 4, 5));
    assert_eq!(error("#;"), (ErrorKind::EmptyQuote, 0, 2));
    assert_eq!(error("`"), (ErrorKind::EmptyQuote, 0, 1));
    assert_eq!(error("#| a |# #| b"), (ErrorKind::Unclosed, 8, 10));
    for (text, start, end) in [("1x", 0, 2), ("(a 1/0)", 3, 6), ("#xZZ", 0, 4), ("-1.5.2", 0, 6), ("1e", 0, 2), ("#e#e1", 0, 5)] {
        assert_eq!(error(text), (ErrorKind::BadNumber, start, end), "{text}");
    }
    assert_eq!(error(r"#\foo"), (ErrorKind::BadChar, 0, 5));
    assert_eq!(error(r"#\xZZ"), (ErrorKind::BadChar, 0, 5));
    assert_eq!(error("\"abc"), (ErrorKind::Unclosed, 0, 1));
    assert_eq!(error(r#""a\qb""#), (ErrorKind::BadEscape, 2, 4));
    assert_eq!(error(r#""\x41""#), (ErrorKind::BadEscape, 1, 5));
}

#[test]
fn reads_booleans_numbers_strings_and_characters() {
    assert_eq!(read("#t #f #true #false").unwrap(), ["#t", "#f", "#t", "#f"]);
    assert_eq!(read("#nil #none (#nil . #none) #(#none) '#nil").unwrap(), ["#nil", "#none", "(#nil . #none)", "#(#none)", "'#nil"]);
    let numbers = "42 -5 +7 0 1/2 -6/4 #x-ff #XFF #b101 #o17 #d10 1.5 -.5 .5 1e3 1.5E-1 #e1.5 #e1e2 #i1/2 #x#e10 +inf.0 -inf.0";
    let read_as = [
        "42", "-5", "7", "0", "1/2", "-3/2", "-255", "255", "5", "15", "10", "1.5", "-0.5", "0.5", "1000.0", "0.15", "3/2",
        "100", "0.5", "16", "+inf.0", "-inf.0",
    ];
    assert_eq!(read(numbers).unwrap(), read_as);
    let big = "123456789012345678901234567890 -1/123456789012345678901";
    assert_eq!(read(big).unwrap(), ["123456789012345678901234567890", "-1/123456789012345678901"]);
    assert_eq!(read("+nan.0").unwrap(), ["+nan.0"]);
    assert_eq!(read("+ - ... +a -> a1 1+").unwrap_err().kind, ErrorKind::BadNumber);
    assert_eq!(read("+ - ... +a -> a1").unwrap(), ["+", "-", "...", "+a", "->", "a1"]);
    let strings = "\"a\\nb\" \"\\x41;\\t\" \"q\\\"\\\\\" \"λ\" \"line \\   \n       continued\" \"\"";
    assert_eq!(read(strings).unwrap(), [r#""a\nb""#, r#""A\t""#, r#""q\"\\""#, r#""λ""#, r#""line continued""#, r#""""#]);
    let chars = r"#\a #\space #\newline #\x41 #\λ #\( #\) #\x #\nul";
    assert_eq!(read(chars).unwrap(), ["#\\a", "#\\space", "#\\newline", "#\\A", "#\\λ", "#\\(", "#\\)", "#\\x", "#\\null"]);
}

#[test]
fn reads_the_keys_and_values_of_a_table_between_braces() {
    assert_eq!(read("{a 1 \"b\" {c 2}} {}").unwrap(), ["#table(a 1 \"b\" #table(c 2))", "#table()"]);
    // A brace closes a brace only, and a table has no tail.
    assert_eq!(error("{a 1)"), (ErrorKind::Mismatched { open: 0 }, 4, 5));
    assert_eq!(error("(a 1}"), (ErrorKind::Mismatched { open: 0 }, 4, 5));
    assert_eq!(error("{a . 1}"), (ErrorKind::BadDot, 3, 4));
    assert_eq!(error("}"), (ErrorKind::UnexpectedClose, 0, 1));
}

#[test]
fn reads_vectors_quasiquotes_and_comments() {
    assert_eq!(read("#(a 1 (b #(c))) #()").unwrap(), ["#(a 1 (b #(c)))", "#()"]);
    assert_eq!(read("`(a ,b ,@c) ,,d").unwrap(), ["`(a ,b ,@c)", ",,d"]);
    assert_eq!(read("#'x #'(a b) #`(a #,b #,@c) #,#'d").unwrap(), ["#'x", "#'(a b)", "#`(a #,b #,@c)", "#,#'d"]);
    assert_eq!(read("a #| x #| nested |# y |# b").unwrap(), ["a", "b"]);
    assert_eq!(read("(a #;b c) #;(d e) f '#;g h #; #;i j k").unwrap(), ["(a c)", "f", "'h", "k"]);
}

#[test]
fn an_error_ends_the_text() {
    let arena = arena();
    arena
        .mutate(|mc| {
            let session = SyntaxSession::new(mc, "a ) b").unwrap();
            let mut reader = Reader::new(mc, symbols(mc), &session).unwrap();
            assert!(reader.next().unwrap().is_ok());
            assert_eq!(reader.next().unwrap().unwrap_err().kind, ErrorKind::UnexpectedClose);
            assert!(reader.next().is_none());
        });
}

#[test]
fn text_that_isnt_utf8_is_an_error() {
    let arena = arena();
    arena
        .mutate(|mc| {
            let session = SyntaxSession::new(mc, b"(a \xff)").unwrap();
            let e = Reader::new(mc, symbols(mc), &session).err().unwrap();
            assert_eq!((e.kind, e.start, e.end), (ErrorKind::InvalidUtf8, 3, 4));
        });
}

/// Reads nesting far deeper than the native stack of a recursive reader would allow.
#[test]
fn deep_nesting_reads_without_recursion() {
    const DEPTH: usize = 200_000;
    let text = format!("{}x{}", "(".repeat(DEPTH), ")".repeat(DEPTH));
    let arena = arena();
    arena
        .mutate(|mc| {
            let session = SyntaxSession::new(mc, &text).unwrap();
            let nodes = read_all(mc, symbols(mc), &session).unwrap();
            let mut node = nodes[0];
            for _ in 0..DEPTH {
                assert_eq!(node.kind(mc), Some(SyntaxKind::List));
                node = Syntax::of(Pair::of(node.datum(mc)).unwrap().head(mc)).unwrap();
            }
            assert_eq!(node.kind(mc), Some(SyntaxKind::Identifier));
        });
}

/// Returns the datum of the first item of the list node `list`.
fn first<'gc>(mc: &Mutation<'gc>, list: Syntax<'gc>) -> Value<'gc> {
    Syntax::of(Pair::of(list.datum(mc)).unwrap().head(mc)).unwrap().datum(mc)
}

/// Syntax nodes keep their data alive and correct through collections that move objects.
#[test]
fn read_syntax_survives_collection() {
    let mut arena = arena();
    let session = arena
        .mutate(|mc| {
            let session = SyntaxSession::new(mc, "(define (f x . rest) '[x rest])").unwrap();
            let node = read_all(mc, symbols(mc), &session).unwrap()[0];
            mc.set_root(1, node.value(mc));
            session
        });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.collect();
    arena
        .mutate(|mc| {
            let node = Syntax::of(mc.root(1)).unwrap();
            assert_eq!(show(mc, node), "(define (f x . rest) '(x rest))");
            let strings = Strings::new(mc);
            let again = read_all(mc, symbols(mc), &session).unwrap()[0];
            assert_eq!(first(mc, node), first(mc, again));
            assert_eq!(first(mc, node), symbols(mc).intern_str(&strings, "define").unwrap().value(mc));
        });
}

/// R7RS ignores case everywhere except in identifiers and character names.
#[test]
fn booleans_prefixes_and_infinities_ignore_case() {
    assert_eq!(read("#T #TRUE #False #X1A #E1.5 1E2").unwrap(), ["#t", "#t", "#f", "26", "3/2", "100.0"]);
    assert_eq!(read("+INF.0 -Inf.0 +NaN.0").unwrap(), ["+inf.0", "-inf.0", "+nan.0"]);
    assert_eq!(error(r"#\SPACE"), (ErrorKind::BadChar, 0, 7));
}

/// A line continuation is a `\`, then spaces or tabs, then one line ending of any kind, then more spaces or tabs.
#[test]
fn line_continuations_take_one_line_ending() {
    for ending in ["\n", "\r\n", "\r"] {
        let text = format!("\"a\\  {ending}\t  b\"");
        assert_eq!(read(&text).unwrap(), [r#""ab""#], "{ending:?}");
    }
    assert_eq!(read("\"a\\\n\nb\"").unwrap(), [r#""a\nb""#]);
    assert_eq!(read("\"a\\\r\n\r\nb\"").unwrap(), [r#""a\r\nb""#]);
    // The first `\r` is the line ending, so the `\r\n` after it stays in the string.
    assert_eq!(read("\"a\\ \r \r\nb\"").unwrap(), [r#""a\r\nb""#]);
    assert_eq!(error("\"a\\  b\""), (ErrorKind::BadEscape, 2, 4));
    assert_eq!(error("\"a\\  "), (ErrorKind::Unclosed, 0, 1));
}

#[test]
fn a_dangling_prefix_is_an_error_across_all_of_it() {
    assert_eq!(error("(a ,@)"), (ErrorKind::EmptyQuote, 3, 5));
    assert_eq!(error("(a #,@)"), (ErrorKind::EmptyQuote, 3, 6));
    assert_eq!(error("#'"), (ErrorKind::EmptyQuote, 0, 2));
    assert_eq!(error("(a #;)"), (ErrorKind::EmptyQuote, 3, 5));
    assert_eq!(error(",@"), (ErrorKind::EmptyQuote, 0, 2));
    assert_eq!(error("(a . #;b)"), (ErrorKind::BadDot, 3, 4));
}

#[test]
fn reads_complex_numbers() {
    let numbers = "1+2i 1-2i +i -i 1+i 3/4-1/2i +2i -2.5i #e1.5+2i #x10+ai 1e2+1e1i #i1+2i 1@0 +inf.0i -nan.0+i";
    let read_as = [
        "1+2i", "1-2i", "+1i", "-1i", "1+1i", "3/4-1/2i", "+2i", "-2.5i", "3/2+2i", "16+10i", "100.0+10.0i", "1.0+2.0i",
        // Polar form is computed with floats. An inexact part makes the other part inexact, as in Racket.
        "1.0", "+inf.0i", "+nan.0+1.0i",
    ];
    assert_eq!(read(numbers).unwrap(), read_as);
    // A token that starts as only a number can but is not a number is an error. `+inf.0x` and `+in` are identifiers.
    assert_eq!(read("+inf.0x +in +ix").unwrap(), ["+inf.0x", "+in", "+ix"]);
    for (text, end) in [("1+2", 3), ("2i", 2), ("1+2j", 4), ("1@", 2), ("1e+2i", 5), ("1+2i+3i", 7)] {
        assert_eq!(error(text), (ErrorKind::BadNumber, 0, end), "{text}");
    }
}

#[test]
fn reads_quoted_identifiers() {
    assert_eq!(read(r"|foo bar| || |a\x41;\|\\| |(x)| a|b|c").unwrap(), ["|foo bar|", "||", r"|aA\|\\|", "|(x)|", "a", "b", "c"]);
    assert_eq!(error("|abc"), (ErrorKind::Unclosed, 0, 1));
    assert_eq!(error(r"|a\qb|"), (ErrorKind::BadEscape, 2, 4));
    // Line continuations are only for strings.
    assert_eq!(error("|a\\\nb|"), (ErrorKind::BadEscape, 2, 4));
    let arena = arena();
    arena.mutate(|mc| {
        let session = SyntaxSession::new(mc, "|abc| abc").unwrap();
        let nodes = read_all(mc, symbols(mc), &session).unwrap();
        assert_eq!(nodes[0].datum(mc), nodes[1].datum(mc));
        assert_eq!(nodes[0].kind(mc), Some(SyntaxKind::Identifier));
    });
}

#[test]
fn reads_bytevectors() {
    assert_eq!(read("#u8(1 2 255) #U8() #u8(#xff 0)").unwrap(), ["#u8(1 2 255)", "#u8()", "#u8(255 0)"]);
    assert_eq!(error("#u8(1 256)"), (ErrorKind::BadByte, 6, 9));
    assert_eq!(error("#u8(1 -1)"), (ErrorKind::BadByte, 6, 8));
    assert_eq!(error("#u8(a)"), (ErrorKind::BadByte, 4, 5));
    assert_eq!(error("#u8(1.0)"), (ErrorKind::BadByte, 4, 7));
    assert_eq!(error("#u8((1))"), (ErrorKind::BadByte, 4, 7));
    assert_eq!(error("#u8(1 . 2)"), (ErrorKind::BadDot, 6, 7));
    assert_eq!(error("#u8(1 2"), (ErrorKind::Unclosed, 0, 1));
    let arena = arena();
    arena.mutate(|mc| {
        let session = SyntaxSession::new(mc, "#u8(7)").unwrap();
        let node = read_all(mc, symbols(mc), &session).unwrap()[0];
        assert_eq!(node.kind(mc), Some(SyntaxKind::Literal));
        assert!(!Bytevectors::new(mc).bytevector(node.datum(mc)).unwrap().is_mutable());
    });
}

#[test]
fn datum_labels_are_not_read() {
    // A label would let a short text stand for an exponentially big datum.
    assert_eq!(error("(#0=(a b) #0#)"), (ErrorKind::Unsupported, 1, 4));
    assert_eq!(error("#1#"), (ErrorKind::Unsupported, 0, 3));
}

#[test]
fn fold_case_lowers_identifiers_and_character_names() {
    let text = r"#!fold-case ABC Straße |XyZ| #\SPACE #\A #T #!no-fold-case ABC";
    assert_eq!(read(text).unwrap(), ["abc", "straße", "XyZ", "#\\space", "#\\A", "#t", "ABC"]);
    assert_eq!(read("#!FOLD-CASE A").unwrap(), ["a"]);
}

#[test]
fn reads_interpolated_strings_as_their_pieces() {
    let text = r#"#~"a {x} b" #~"{(f 1)}{y}" #~"{{plain}}" #~"""#;
    assert_eq!(read(text).unwrap(), [r#"#~("a " x " b")"#, "#~((f 1) y)", r#""{plain}""#, r#""""#]);
    // A hole holds one datum of any kind, even a table or another interpolated string. Spaces and comments may surround it.
    let text = r#"#~"{ {a 1} } {#~"in {x}"} { #;skip y }""#;
    assert_eq!(read(text).unwrap(), [r#"#~(#table(a 1) " " #~("in " x) " " y)"#]);
    arena().mutate(|mc| {
        let session = SyntaxSession::new(mc, r#"(g #~"a {x}")"#).unwrap();
        let [node] = read_all(mc, symbols(mc), &session).unwrap()[..] else { panic!("one datum") };
        let string = Pairs::new(mc).elements(node.datum(mc)).nth(1).and_then(Syntax::of).unwrap();
        assert_eq!((string.span(mc).start(), string.span(mc).end()), (3, 12));
    });
}

#[test]
fn a_hole_holds_exactly_one_datum() {
    assert_eq!(error(r#"#~"a {} b""#), (ErrorKind::EmptyHole, 6, 7));
    assert_eq!(error(r#"#~"{x y}""#), (ErrorKind::UnclosedHole, 6, 7));
    assert_eq!(error(r#"#~"{x)""#), (ErrorKind::UnclosedHole, 5, 6));
    assert_eq!(error(r#"#~"{)""#), (ErrorKind::Mismatched { open: 0 }, 4, 5));
    assert_eq!(error(r#"#~"a } b""#), (ErrorKind::LoneBrace, 5, 6));
    assert_eq!(error(r#"#~"{x"#), (ErrorKind::Unclosed, 0, 3));
    assert_eq!(error(r#"#~"{x}"#), (ErrorKind::Unclosed, 0, 3));
}

#[test]
fn a_property_is_a_part_of_what_it_is_on() {
    let text = r##"#^(type Int) n #^"Text." n (a . #^(k) b) #^(k) #;skip b #^ #;skip (k) b"##;
    assert_eq!(read(text).unwrap(), ["n", "n", "(a . b)", "b", "b"]);
    let text = r##"#^(type Int) (f x) #^"Text." 5 #^(k) 'x #^(k) #^(j) #(1) #^(k) a.b"##;
    assert_eq!(read(text).unwrap(), ["(f x)", "5", "'x", "#(1)", "(rg/intr table-ref a 'b)"]);
    arena().mutate(|mc| {
        let session = SyntaxSession::new(mc, r##"  #^(type Int) #^"Text." n"##).unwrap();
        let [node] = read_all(mc, symbols(mc), &session).unwrap()[..] else { panic!("one datum") };
        assert_eq!(node.kind(mc), Some(SyntaxKind::Identifier));
        assert_eq!((node.span(mc).start(), node.span(mc).end()), (25, 26));
        let properties: Vec<_> = Pairs::new(mc).elements(node.properties(mc)).filter_map(Syntax::of).map(|property| show(mc, property)).collect();
        assert_eq!(properties, ["(type Int)", "(doc \"Text.\")"]);
        for (text, kind) in [("(f x)", SyntaxKind::List), ("#(1)", SyntaxKind::Vector), ("5", SyntaxKind::Literal), ("'x", SyntaxKind::Abbreviation(Abbreviation::Quote))] {
            let session = SyntaxSession::new(mc, format!("#^(k) {text}")).unwrap();
            let [node] = read_all(mc, symbols(mc), &session).unwrap()[..] else { panic!("one datum") };
            assert_eq!((node.kind(mc), node.span(mc).start()), (Some(kind), 6), "{text}");
            assert_eq!(Pairs::new(mc).elements(node.properties(mc)).filter_map(Syntax::of).map(|property| show(mc, property)).collect::<Vec<_>>(), ["(k)"], "{text}");
        }
    });
}

#[test]
fn a_property_is_a_text_or_a_key_with_at_most_one_datum() {
    for (text, start, end) in [("#^k x", 2, 3), ("#^5 x", 2, 3), ("#^() x", 2, 4), ("#^(1) x", 2, 5), ("#^(a b c) x", 2, 9), ("#^(a . b) x", 2, 9), ("#^'k x", 2, 4), ("#^#(a) x", 2, 6), ("(#^#^(a) b c)", 9, 10)] {
        assert_eq!(error(text), (ErrorKind::BadProperty, start, end), "{text}");
    }
    for (text, start, end) in [("#^", 0, 2), ("#^(a)", 0, 2), ("(b #^(a))", 3, 5), ("(#^)", 1, 3), ("#^\"a\" #;b", 0, 2)] {
        assert_eq!(error(text), (ErrorKind::EmptyQuote, start, end), "{text}");
    }
    let deep = format!("{}x", "#^(a) #;(b) ".repeat(1_000));
    assert_eq!(read(&deep).unwrap(), ["x"]);
}
