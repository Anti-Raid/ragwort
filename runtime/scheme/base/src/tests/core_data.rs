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
        ("(define x 5) (define (f) (set! x 6) x)", "(define 0 (quote @ 5)) (define 1 (lambda @ (0 () #f #f (let #f (((0 #f #f) (set-variable @ 0 (quote @ 6)))) (variable @ 0)))))"),
        ("(lambda (a [b a] . c) (set! a b))", "(expression (lambda @ (0 (((0 a #f)) ((1 b #f) (local @ 0))) (2 c #f) #f (set-local @ 0 (local @ 1)))))"),
        ("(case-lambda ((a) a) (b b))", "(expression (case-lambda @ (0 (((0 a #f))) #f #f (local @ 0)) (1 () (1 b #f) #f (local @ 1))))"),
        ("(letrec ((f (lambda () (f)))) f)", "(expression (letrec @ (((0 f #f) (lambda @ (0 () #f #f (call @ (local @ 0)))))) (local @ 0)))"),
        ("(rg/intr + 1 2.5)", "(expression (primitive @ intrinsic + (quote @ 1) (quote @ 2.5)))"),
        ("(rg/loop l ((i 0)) (if (rg/intr < i 9) (rg/continue l 1) (rg/break l i)))", "(expression (loop @ 0 (((1 i #f) (quote @ 0))) (if @ (primitive @ intrinsic < (local @ 1) (quote @ 9)) (continue @ 0 (quote @ 1)) (break @ 0 (local @ 1)))))"),
        ("(rg/block b (rg/break b 1))", "(expression (block @ 0 (break @ 0 (quote @ 1))))"),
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
fn types_as_data() {
    let mut repl = arena();
    for (text, name, expected) in [
        ("(define: (f [n Int] [m (List Int) '()] . r) -> (-> (Int) Int) n)", "forms",
            "(define 0 (typed @ (lambda @ (0 (((0 n Int)) ((1 m (List Int)) (quote @ ()))) (2 r #f) (-> (Int) Int) (local @ 0)))))"),
        ("(define: (f) (let (([a Int] 1) (b 2)) (the Int a)))", "forms",
            "(define 0 (typed @ (lambda @ (0 () #f #f (let @ (((0 a Int) (quote @ 1)) ((1 b #f) (quote @ 2))) (the @ Int (local @ 0)))))))"),
        ("(define: (f) (let loop (([i Int] 0)) (loop i)))", "forms",
            "(define 0 (typed @ (lambda @ (1 () #f #f (call @ (letrec @ (((0 loop #f) (lambda @ (0 (((1 i Int))) #f #f (call @ (local @ 0) (local @ 1)))))) (local @ 0)) (quote @ 0))))))"),
        // Only the code inside is typed.
        ("(define (f) (define: [x Int] 1) (typed-lambda ([y Int]) x))", "forms",
            "(define 0 (lambda @ (1 () #f #f (letrec #f (((0 x Int) (typed @ (quote @ 1)))) (typed @ (lambda @ (0 (((1 y Int))) #f #f (local @ 0))))))))"),
        // A type can name what comes later, and itself.
        ("(define: [a B] #nil) (struct: B ([b B?] [c (List A) #:mutable]))", "variables", "(a #(B #t 2) #f) (B-type #f #f) (B #f #f) (B? #f #f)"),
        ("(define: [a B] #nil) (struct: B ([b B?] [c (List A) #:mutable]))", "types", "(table B 2 1 3 #t ((b (? #(B #t 2)) #f) (c (List A) #t)))"),
        ("(struct p (x (y #:mutable)) #:no-constructor)", "types", "(table p 1 0 2 #f ((x #f #f) (y #f #t)))"),
        ("(enum E (V a) U)", "types", "(enum E 0 0 1 #f ()) (variant E:V 3 2 4 #t ((a #f #f))) (variant E:U 6 5 7 #t ())"),
        ("(define x 1) (define-syntax-rule (m) 1) (provide (rename-out [x y]) m car)", "provide", "(variable y 0) (syntax m) (import car scheme/list 0 car)"),
        // A name that is a variable is no name of the type system.
        ("(define: (f [a Int]) (let ((Int 1)) (the Int a)))", "forms",
            "(define 0 (typed @ (lambda @ (0 (((0 a Int))) #f #f (let @ (((1 Int #f) (quote @ 1))) (the @ #(Int #f #f) (local @ 0)))))))"),
    ] {
        let data = data_of(&mut repl, text).expect("no limit stops it").unwrap_or_else(|problem| panic!("{text}: {problem}"));
        let mut found = without_places(entry(&data, name));
        if let Some(at) = found.find("scheme/list ") {
            found = format!("{}0{}", &found[..at + 12], found[at + 12..].trim_start_matches(|digit: char| digit.is_ascii_digit()));
        }
        assert_eq!(found, expected, "{text}");
    }
}

#[test]
fn places_are_exact() {
    let mut repl = arena();
    // The parts of a macro use keep their places, and what the macro adds has the place of the use.
    let text = "(define-syntax-rule (twice x) (+ x 1)) (twice 7) (and 1 'a)";
    let data = data_of(&mut repl, text).expect("no limit stops it").expect("it expands");
    let forms = entry(&data, "forms");
    assert_eq!((&text[39..48], &text[46..47], &text[49..59], &text[56..58]), ("(twice 7)", "7", "(and 1 'a)", "'a"));
    assert!(forms.starts_with("(expression (call (0 39 48) (import"), "{forms}");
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
    assert_eq!(eval_in(&mut repl, "(define: (f [n Int]) -> Int (+ n 1)) (f 2)"), Ok(Ok("3".into())));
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
    let deep = format!("(define: [x {}Int{}] 1)", "(List ".repeat(depth), ")".repeat(depth));
    assert!(data_of(&mut repl, &deep).is_ok_and(|data| data.is_ok()));
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    let wide = format!("(define x '({}))", "1 ".repeat(1000));
    assert_eq!(repl.runtime.expand_source("main", &[("main.rg", &wide)], &repl.libraries, &implicit, 10), Err(Fault::OutOfFuel));
}
