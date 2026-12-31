use super::*;

fn tokens(text: &str) -> Result<Vec<Token<'_>>, LexError> {
    Lexer::new(text).map(|l| l.map(|l| l.token)).collect()
}

fn error(text: &str) -> (ErrorKind, usize, usize) {
    let e = tokens(text).unwrap_err();
    (e.kind, e.start, e.end)
}

#[test]
fn brackets_prefixes_and_atoms_are_tokens() {
    use Token::*;
    fn id(name: &str) -> Token<'_> {
        Identifier(Cow::Borrowed(name))
    }
    assert_eq!(
        tokens("(a [b] . c) 'x `y ,z ,@w #'s #`t #,u #,@v #(1) #u8(2) #;q #^n #t #false #\\a #\\space").unwrap(),
        [
            Open(Bracket::Round), id("a"), Open(Bracket::Square), id("b"), Close(Bracket::Square), Dot, id("c"), Close(Bracket::Round),
            Prefix(super::Prefix::Quote), id("x"), Prefix(super::Prefix::Quasiquote), id("y"), Prefix(super::Prefix::Unquote), id("z"),
            Prefix(super::Prefix::UnquoteSplicing), id("w"), Prefix(super::Prefix::Syntax), id("s"), Prefix(super::Prefix::Quasisyntax), id("t"),
            Prefix(super::Prefix::Unsyntax), id("u"), Prefix(super::Prefix::UnsyntaxSplicing), id("v"),
            OpenVector, Number("1"), Close(Bracket::Round), OpenBytevector, Number("2"), Close(Bracket::Round),
            DatumComment, id("q"), Property, id("n"), Boolean(true), Boolean(false), Char('a'), Char(' '),
        ]
    );
    // A brace is a bracket of its own, and it ends a name as the others do.
    assert_eq!(tokens("{a}b").unwrap(), [Open(Bracket::Curly), id("a"), Close(Bracket::Curly), id("b")]);
}

#[test]
fn nil_and_none_are_tokens_of_their_own() {
    use Token::*;
    assert_eq!(tokens("#nil #none #NIL #None (#nil)").unwrap(), [Nil, NoneValue, Nil, NoneValue, Open(Bracket::Round), Nil, Close(Bracket::Round)]);
    // A longer name that starts with `#nil` or `#none` is neither token.
    assert!(tokens("#nile").is_err() && tokens("#nones").is_err());
    assert_eq!(tokens("nil none").unwrap(), [Identifier(Cow::Borrowed("nil")), Identifier(Cow::Borrowed("none"))]);
}

#[test]
fn spans_cover_each_token() {
    let spans: Vec<_> = Lexer::new(" (ab \"c d\" ; x\n #| y |# #\\x41)").map(|l| l.map(|l| (l.start, l.end)).unwrap()).collect();
    assert_eq!(spans, [(1, 2), (2, 4), (5, 10), (24, 29), (29, 30)]);
}

#[test]
fn numbers_and_what_might_be_are_told_apart() {
    assert_eq!(tokens("12 -3.5 .5 #x1F #e1.2").unwrap(), [Token::Number("12"), Token::Number("-3.5"), Token::Number(".5"), Token::Number("#x1F"), Token::Number("#e1.2")]);
    fn or(text: &str) -> Token<'_> {
        Token::NumberOr { text, name: Cow::Borrowed(text) }
    }
    assert_eq!(tokens("+i -inf.0 +nan.0x + - ...").unwrap(), [or("+i"), or("-inf.0"), or("+nan.0x"), Token::Identifier("+".into()), Token::Identifier("-".into()), Token::Identifier("...".into())]);
}

#[test]
fn names_with_dots_inside_are_dotted() {
    fn id(text: &str) -> Token<'_> {
        Token::Identifier(Cow::Borrowed(text))
    }
    assert_eq!(tokens("a.b user.profile.name").unwrap(), [Token::Dotted("a.b".into()), Token::Dotted("user.profile.name".into())]);
    // An empty part, a number or a quoted name is not split.
    assert_eq!(tokens("... a. .a a..b |a.b| 1.5").unwrap(), [id("..."), id("a."), id(".a"), id("a..b"), id("a.b"), Token::Number("1.5")]);
}

#[test]
fn strings_and_quoted_names_borrow_unless_escaped() {
    let [Token::String(Cow::Borrowed("plain")), Token::String(Cow::Owned(escaped)), Token::Identifier(Cow::Borrowed("a b"))] = &tokens(r#""plain" "x\ty\x41;" |a b|"#).unwrap()[..] else {
        panic!("tokens")
    };
    assert_eq!(escaped, "x\tyA");
    assert_eq!(tokens("\"a\\\n   b\"").unwrap(), [Token::String("ab".into())]);
}

#[test]
fn fold_case_lowers_names_till_it_ends() {
    let names: Vec<_> = tokens("Ab #!fold-case Cd #\\SPACE |Ef| +INF.0 #!no-fold-case Gh").unwrap();
    assert_eq!(
        names,
        [
            Token::Identifier("Ab".into()),
            Token::Identifier("cd".into()),
            Token::Char(' '),
            Token::Identifier("Ef".into()),
            Token::NumberOr { text: "+INF.0", name: "+inf.0".into() },
            Token::Identifier("Gh".into()),
        ]
    );
}

#[test]
fn malformed_tokens_are_errors_where_they_go_wrong() {
    assert_eq!(error("\"abc"), (ErrorKind::Unclosed, 0, 1));
    assert_eq!(error("x #| a #| b |#"), (ErrorKind::Unclosed, 2, 4));
    assert_eq!(error("#!other"), (ErrorKind::Unsupported, 0, 7));
    assert_eq!(error("#\\nope"), (ErrorKind::BadChar, 0, 6));
    assert_eq!(error(r#""\q""#), (ErrorKind::BadEscape, 1, 3));
    // Datum labels are not supported.
    assert_eq!(error("#0=a"), (ErrorKind::Unsupported, 0, 4));
    assert_eq!(error("#0#"), (ErrorKind::Unsupported, 0, 3));
}

#[test]
fn an_interpolated_string_is_read_in_pieces() {
    let mut lexer = Lexer::new(r#"#~"a {x} b{{c}}\n" y"#);
    assert_eq!(lexer.next_token().unwrap().unwrap().token, Token::OpenInterpolation);
    assert_eq!(lexer.piece(0).unwrap(), Piece { text: Cow::Borrowed("a "), end: PieceEnd::Hole });
    assert_eq!(lexer.next_token().unwrap().unwrap().token, Token::Identifier(Cow::Borrowed("x")));
    assert_eq!(lexer.next_token().unwrap().unwrap().token, Token::Close(Bracket::Curly));
    // Doubled braces stand for one brace, and escapes are decoded as in a string.
    assert_eq!(lexer.piece(0).unwrap(), Piece { text: Cow::Owned(" b{c}\n".to_string()), end: PieceEnd::Close });
    assert_eq!(lexer.next_token().unwrap().unwrap().token, Token::Identifier(Cow::Borrowed("y")));
    // `#f"x"` is false and then a string, as in R7RS. A `#~` that no `"` follows is not a token.
    assert_eq!(tokens(r#"#f"x""#).unwrap(), [Token::Boolean(false), Token::String(Cow::Borrowed("x"))]);
    assert_eq!(error("#~ x"), (ErrorKind::Unsupported, 0, 2));
}

#[test]
fn a_lone_brace_or_a_missing_quote_in_an_interpolated_string_is_an_error() {
    for (text, want) in [(r#"#~"a } b""#, (ErrorKind::LoneBrace, 5, 6)), (r#"#~"a }"#, (ErrorKind::LoneBrace, 5, 6)), (r#"#~"abc"#, (ErrorKind::Unclosed, 0, 3))] {
        let mut lexer = Lexer::new(text);
        lexer.next_token().unwrap();
        let error = lexer.piece(0).unwrap_err();
        assert_eq!((error.kind, error.start, error.end), want, "{text}");
    }
}
