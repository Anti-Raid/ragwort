//! Tests of modules as data: the expanded code of a module, with the types that are written in it.

use super::*;

/// Expands `text`, a module that sees the libraries, and returns its data as text.
fn data_of(repl: &mut Repl, text: &str) -> Result<Result<String, LoadProblem>, Fault> {
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    repl.runtime.expand_source("main", &[("main.rg", text)], &repl.libraries, &implicit, LOAD_FUEL)
}

/// Returns what the entry named `name` of a module's data holds, as text.
fn entry<'t>(data: &'t str, name: &str) -> &'t str {
    let start = data.find(&format!("({name}")).expect("the entry") + name.len() + 1;
    let mut depth = 0;
    for (at, letter) in data[start..].char_indices() {
        match letter {
            '(' => depth += 1,
            ')' if depth == 0 => return data[start..start + at].trim_start(),
            ')' => depth -= 1,
            _ => {}
        }
    }
    panic!("the entry has no end: {data}")
}

/// Returns `text` without places: each `(file start end)` that is the second item of an expression becomes `@`, as does `#f` there.
fn without_places(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(" (") {
        let (before, after) = rest.split_at(at);
        let end = after.find(')').expect("a list ends");
        out.push_str(before);
        let numbers: Vec<&str> = after[2..end].split(' ').collect();
        if numbers.len() == 3 && numbers.iter().all(|number| number.parse::<u32>().is_ok()) {
            out.push_str(" @");
            rest = &after[end + 1..];
        } else {
            out.push_str(" (");
            rest = &after[2..];
        }
    }
    out + rest
}

#[test]
fn code_as_data() {
    let mut repl = arena();
    for (text, forms) in [
        ("(define x 5)", "(define 0 (quote @ 5))"),
        ("(define x 5) (define (f) (set! x 6) x)", "(define 0 (quote @ 5)) (define 1 (lambda @ (0 () #f (let #f (((0 #f ()) (set-variable @ 0 (quote @ 6)))) (variable @ 0)))))"),
        ("(lambda (a [b a] . c) (set! a b))", "(expression (lambda @ (0 (((0 a ())) ((1 b ()) (local @ 0))) (2 c ()) (set-local @ 0 (local @ 1)))))"),
        ("(case-lambda ((a) a) (b b))", "(expression (case-lambda @ (0 (((0 a ()))) #f (local @ 0)) (1 () (1 b ()) (local @ 1))))"),
        ("(letrec ((f (lambda () (f)))) f)", "(expression (letrec @ (((0 f ()) (lambda @ (0 () #f (call @ (local @ 0)))))) (local @ 0)))"),
        ("(rg/intr + 1 2.5)", "(expression (primitive @ intrinsic + (quote @ 1) (quote @ 2.5)))"),
        ("(rg/loop l ((i 0)) (if (rg/intr < i 9) (rg/continue l 1) (rg/break l i)))", "(expression (property @ (macro rg/loop) (loop @ 0 (((1 i ()) (quote @ 0))) (if @ (primitive @ intrinsic < (local @ 1) (quote @ 9)) (property @ (macro rg/continue) (continue @ 0 (quote @ 1))) (property @ (macro rg/break) (break @ 0 (local @ 1)))))))"),
        ("(rg/block b (rg/break b 1))", "(expression (property @ (macro rg/block) (block @ 0 (property @ (macro rg/break) (break @ 0 (quote @ 1))))))"),
        ("(rg/danger 1)", "(expression (property @ (macro rg/danger) (property @ (danger) (quote @ 1))))"),
        ("(rg/unsafe 1 2)", "(expression (property @ (macro rg/unsafe) (property @ (unsafe) (if @ (quote #f #t) (quote @ 1) (quote @ 2)))))"),
        ("'(a #(1 \"s\" #\\x) . #nil)", "(expression (quote @ (a #(1 \"s\" #\\x) . #nil)))"),
        ("(car '(1))", "(expression (call @ (import #f scheme/list 0 car) (quote @ (1))))"),
        ("", ""),
    ] {
        let data = data_of(&mut repl, text).expect("no limit stops it").expect("it expands");
        let found = without_places(entry(&data, "forms"));
        let found = match found.find("scheme/list ") {
            // The slot of a library's variable changes with the library.
            Some(at) => format!("{}0{}", &found[..at + 12], found[at + 12..].trim_start_matches(|digit: char| digit.is_ascii_digit())),
            None => found,
        };
        assert_eq!(found, forms, "{text}");
    }
}

#[test]
fn properties_as_data() {
    let mut repl = arena();
    for (text, name, expected) in [
        ("#^\"Text.\" (define (f #^(a b) x) #^(c) x)", "forms", "(define 0 (lambda @ (0 (((0 x ((a b))))) #f (property @ (c) (local @ 0)))))"),
        ("#^\"Text.\" (define x 5) #^(a car) (define #^(b x) y 5)", "variables", "(x ((doc \"Text.\")) #f) (y ((a #(car scheme/list 0)) (b #(x #t 0))) #f)"),
        ("(struct #^(a) p (#^\"Text.\" x [#^(b) y #:mutable] [#^(c) #^(d) z #:mutable]) #:no-constructor)", "types",
            "(table p 1 0 2 #f ((x ((doc \"Text.\")) #f) (y ((b)) #t) (z ((c) (d)) #t)))"),
        ("(enum E (#^(a) V #^(b) x) #^(c) U)", "types", "(enum E 0 0 1 #f ()) (variant E:V 3 2 4 #t ((x ((b)) #f))) (variant E:U 6 5 7 #t ())"),
        ("(enum #^(d) E (#^(a) V #^(b) x) #^(c) U)", "variables",
            "(E ((d)) #f) (E? () #f) (E:V-type () #f) (E:V ((a)) #f) (E:V? () #f) (E:U-type () #f) (E:U ((c)) #f) (E:U? () #f)"),
        ("(define x 1) (define-syntax-rule (m) 1) (provide (rename-out [x y]) m car)", "provide", "(variable y 0) (syntax m) (import car scheme/list 0 car)"),
    ] {
        assert_eq!(found(&mut repl, text, name), expected, "{text}");
    }
}

/// What the macros of `scheme/typed` leave.
#[test]
fn types_as_data() {
    let mut repl = arena();
    for (text, name, expected) in [
        ("(define: (f [n Int] [m (List Int) '()] . r) -> (-> (Int) Int?) n)", "forms",
            "(define 0 (lambda @ (0 (((0 n ((type Int)))) ((1 m ((type (List Int)))) (quote @ ()))) (2 r ()) (property @ (type (-> (Int) (? Int))) (let @ () (local @ 0))))))"),
        ("(define: (f) (let (([a Int] 1) (b 2)) (the Int a)))", "forms",
            "(define 0 (lambda @ (0 () #f (property @ (macro let) (let @ (((0 a ((type Int))) (quote @ 1)) ((1 b ()) (quote @ 2))) (property @ (macro the) (property @ (type Int) (local @ 0))))))))"),
        ("(define (f) (define: [x Int] 1) (typed-lambda ([y Int]) x))", "forms",
            "(define 0 (lambda @ (1 () #f (letrec #f (((0 x ((typed) (type Int))) (quote @ 1))) (property @ (macro typed-lambda) (property @ (typed) (lambda @ (0 (((1 y ((type Int))))) #f (local @ 0)))))))))"),
        // A type can name what comes later, and itself.
        ("(define: [a B] #nil) (struct: B ([b B?] [c (List A) #:mutable]))", "variables",
            "(a ((typed) (type #(B #t 2))) #f) (B-type () #f) (B ((fields ((b (? #(B #t 2))) (c (List A) #:mutable)))) #f) (B? () #f)"),
        ("(define: [a B] #nil) (struct: B ([b B?] [c (List A) #:mutable]))", "types", "(table B 2 1 3 #t ((b () #f) (c () #t)))"),
        ("(enum: E (A [x Int] [e E]) B)", "variables",
            "(E () #f) (E? () #f) (E:A-type () #f) (E:A ((fields ((x Int) (e #(E #t 0))))) #f) (E:A? () #f) (E:B-type () #f) (E:B ((fields ())) #f) (E:B? () #f)"),
        // A name that is a variable is no name of the type system.
        ("(define: (f [a Int]) (let ((Int 1)) (the Int a)))", "forms",
            "(define 0 (lambda @ (0 (((0 a ((type Int))))) #f (property @ (macro let) (let @ (((1 Int ()) (quote @ 1))) (property @ (macro the) (property @ (type #(Int #f #f)) (local @ 0))))))))"),
    ] {
        assert_eq!(found(&mut repl, &format!("(require scheme/typed) {text}"), name), expected, "{text}");
    }
}

/// Returns an entry of the data of `text` without places. The slot of a library's variable, which changes with the library, is 0.
fn found(repl: &mut Repl, text: &str, name: &str) -> String {
    let data = data_of(repl, text).expect("no limit stops it").unwrap_or_else(|problem| panic!("{text}: {problem}"));
    let mut found = without_places(entry(&data, name)).replace(" (main () #f)", "");
    if let Some(at) = found.find("scheme/list ") {
        found = format!("{}0{}", &found[..at + 12], found[at + 12..].trim_start_matches(|digit: char| digit.is_ascii_digit()));
    }
    found
}

#[test]
fn places_are_exact() {
    let mut repl = arena();
    // The parts of a macro use keep their places, and what the macro adds has the place of the use.
    let text = "(define-syntax-rule (twice x) (+ x 1)) (twice 7) (and 1 'a)";
    let data = data_of(&mut repl, text).expect("no limit stops it").expect("it expands");
    let forms = entry(&data, "forms");
    assert_eq!((&text[39..48], &text[46..47], &text[49..59], &text[56..58]), ("(twice 7)", "7", "(and 1 'a)", "'a"));
    assert!(forms.starts_with("(expression (property (0 39 48) (macro twice) (call (0 39 48) (import"), "{forms}");
    assert!(forms.contains("(quote (0 46 47) 7)"), "{forms}");
    assert!(forms.contains("(quote (0 56 58) a)"), "{forms}");
    assert_eq!(entry(&data, "files"), "\"main.rg\"");
}

#[test]
fn expanding_runs_no_form() {
    let mut repl = arena();
    // The forms would raise or loop forever.
    let text = "(car 5) (define (f) (f)) (f) (define-syntax now (lambda (stx) #'5)) (now)";
    let data = data_of(&mut repl, text).expect("no limit stops it").expect("it expands");
    assert!(data.contains("(quote (0 68 73) 5)"), "{data}");
    // The same runtime still loads and runs code.
    assert_eq!(eval_in(&mut repl, "(require scheme/typed) (define: (f [n Int]) -> Int (+ n 1)) (f 2)"), Ok(Ok("3".into())));
}

#[test]
fn every_library_expands() {
    let mut repl = arena();
    for (name, source) in ragwort::host::modules::MODULES {
        let expanded = repl.runtime.expand_source(name, &[(name, source)], &repl.libraries, &[], LOAD_FUEL).expect("no limit stops it");
        let data = expanded.unwrap_or_else(|problem| panic!("{name}: {problem}"));
        assert_eq!(entry(&data, "module"), name);
    }
}

#[test]
fn problems_and_limits() {
    let mut repl = arena();
    let problem = data_of(&mut repl, "(define x 1)\n(define (f) nope)").expect("no limit stops it").expect_err("an unknown name");
    assert_eq!(problem.to_string(), "main.rg:2:13: undefined identifier");
    // Deeply nested code and types.
    let depth = 20_000;
    let deep = format!("(define x {}1{})", "(car ".repeat(depth), ")".repeat(depth));
    assert!(data_of(&mut repl, &deep).is_ok_and(|data| data.is_ok()));
    let deep = format!("#^(type {}Int{}) (define x 1)", "(List ".repeat(depth), ")".repeat(depth));
    assert!(data_of(&mut repl, &deep).is_ok_and(|data| data.is_ok()));
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    let wide = format!("(define x '({}))", "1 ".repeat(1000));
    assert_eq!(repl.runtime.expand_source("main", &[("main.rg", &wide)], &repl.libraries, &implicit, 10), Err(Fault::OutOfFuel));
}
