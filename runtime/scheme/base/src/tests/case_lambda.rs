use ragwort::host::CompilerOptions;

use super::*;

/// Runs the forms of `text` and returns the displayed form of the value that one of them raises.
pub(super) fn raised(text: &str) -> String {
    displayed(text)
}

#[test]
fn a_call_runs_the_first_clause_that_takes_its_arguments() {
    let f = "(define f (case-lambda [() 'none] [(a) (list 'one a)] [(a b c) (list 'three a b c)] [(a b . more) (list 'more a b more)]))";
    assert_eq!(eval(&format!("{f} (list (f) (f 1) (f 1 2) (f 1 2 3) (f 1 2 3 4) (f 1 2 3 4 5))")), "(none (one 1) (more 1 2 ()) (three 1 2 3) (more 1 2 (3 4)) (more 1 2 (3 4 5)))");
    // An earlier clause wins where two clauses take the same number.
    let first = "(define f (case-lambda [(a . more) (list 'rest a more)] [(a b) (list 'two a b)] [args 'any]))";
    assert_eq!(eval(&format!("{first} (list (f) (f 1) (f 1 2) (f 1 2 3))")), "(any (rest 1 ()) (rest 1 (2)) (rest 1 (2 3)))");
    // A procedure with one clause, and one that only has a rest parameter.
    assert_eq!(eval("(list ((case-lambda [(a b) (+ a b)]) 1 2) ((case-lambda [args args]) 1 2 3) ((case-lambda [args args])))"), "(3 (1 2 3) ())");
    // The arguments can come from a list, and a clause can call the procedure again.
    let sum = "(define sum (case-lambda [(xs) (sum xs 0)] [(xs acc) (if (null? xs) acc (sum (cdr xs) (+ acc (car xs))))]))";
    assert_eq!(eval(&format!("{f} {sum} (list (apply f '(1 2 3 4)) (apply f 1 '(2 3)) (apply f '()) (sum '(1 2 3 4)) (map f '(1 2) '(3 4)))")), "((more 1 2 (3 4)) (three 1 2 3) none 10 ((more 1 3 ()) (more 2 4 ())))");
}

#[test]
fn library_procedures_with_optional_arguments_take_every_number_of_them() {
    // The vector keeps each procedure unknown to the compiler, so the call picks a clause as it runs.
    let cases = [
        ("substring", "\"abcdef\" 2", "\"cdef\""),
        ("substring", "\"abcdef\" 2 4", "\"cd\""),
        ("string->list", "\"abc\"", "(#\\a #\\b #\\c)"),
        ("string->list", "\"abc\" 1", "(#\\b #\\c)"),
        ("string->list", "\"abc\" 1 2", "(#\\b)"),
        ("string->vector", "\"abc\"", "#(#\\a #\\b #\\c)"),
        ("string->vector", "\"abc\" 1", "#(#\\b #\\c)"),
        ("string->vector", "\"abc\" 1 2", "#(#\\b)"),
        ("vector->string", "(vector #\\a #\\b #\\c)", "\"abc\""),
        ("vector->string", "(vector #\\a #\\b #\\c) 1", "\"bc\""),
        ("vector->string", "(vector #\\a #\\b #\\c) 1 2", "\"b\""),
        ("string-join", "'(\"a\" \"b\")", "\"a b\""),
        ("string-join", "'(\"a\" \"b\") \"-\"", "\"a-b\""),
        ("string-length", "(make-string 3)", "3"),
        ("make-string", "3 #\\x", "\"xxx\""),
        ("string-find", "\"abab\" \"b\"", "1"),
        ("string-find", "\"abab\" \"b\" 2", "3"),
        ("string-find-last", "\"abab\" \"b\"", "3"),
        ("string-find-last", "\"abab\" \"b\" 3", "1"),
        ("string-find-cursor", "\"abab\" \"z\"", "#f"),
        ("string-find-cursor", "\"abab\" \"z\" 2", "#f"),
        ("string-find-last-cursor", "\"abab\" \"z\"", "#f"),
        ("string-find-last-cursor", "\"abab\" \"z\" 2", "#f"),
        ("number->string", "255", "\"255\""),
        ("number->string", "255 16", "\"ff\""),
        ("string->number", "\"11\"", "11"),
        ("string->number", "\"11\" 2", "3"),
        ("log", "1", "0"),
        ("log", "8.0 2.0", "3.0"),
        ("atan", "0", "0"),
        ("atan", "0.0 1.0", "0.0"),
        ("vector-length", "(make-vector 2)", "2"),
        ("make-vector", "2 7", "#(7 7)"),
        ("bytevector-length", "(make-bytevector 2)", "2"),
        ("make-bytevector", "2 7", "#u8(7 7)"),
        ("bytevector-copy", "(make-bytevector 3 1)", "#u8(1 1 1)"),
        ("bytevector-copy", "(make-bytevector 3 1) 1", "#u8(1 1)"),
        ("bytevector-copy", "(make-bytevector 3 1) 1 2", "#u8(1)"),
        ("string->utf8", "\"AB\"", "#u8(65 66)"),
        ("string->utf8", "\"AB\" 1", "#u8(66)"),
        ("string->utf8", "\"ABC\" 1 2", "#u8(66)"),
        ("utf8->string", "(string->utf8 \"ABC\")", "\"ABC\""),
        ("utf8->string", "(string->utf8 \"ABC\") 1", "\"BC\""),
        ("utf8->string", "(string->utf8 \"ABC\") 1 2", "\"B\""),
        ("make-table", "", "#table()"),
        ("make-table", "4", "#table()"),
    ];
    for (name, arguments, expected) in cases {
        assert_eq!(eval(&format!("((vector-ref (vector {name}) 0) {arguments})")), expected, "{name} {arguments}");
        assert_eq!(eval(&format!("({name} {arguments})")), expected, "{name} {arguments}, called directly");
    }
    // Too many arguments are the procedure's own error, for a direct call and for an unknown one.
    for call in ["(substring \"abc\" 1 2 3)", "((vector-ref (vector substring) 0) \"abc\" 1 2 3)"] {
        assert_eq!(raised(call), "substring: wrong number of arguments (expected 2 or 3, got 4)");
    }
    assert_eq!(raised("(make-table 1 2)"), "make-table: wrong number of arguments (expected 0 or 1, got 2)");
}

#[test]
fn clauses_share_the_variables_around_them() {
    // Each call of `counter` makes one procedure. Its clauses read and set the same `n`.
    let counter = "(define (counter n) (case-lambda [() n] [(by) (set! n (+ n by)) n] [(by times) (set! n (+ n (* by times))) n]))
                   (define c (counter 10))
                   (define d (counter 0))";
    assert_eq!(eval(&format!("{counter} (list (c) (c 1) (c 2 3) (c) (d) (procedure? c))")), "(10 11 17 17 0 #t)");
    // A body has definitions of its own, and a deep loop through a clause does not grow the stack.
    let looping = "(define count (case-lambda [(n) (count n 0)] [(n acc) (define next (+ acc 1)) (if (= n 0) acc (count (- n 1) next))]))";
    assert_eq!(eval(&format!("{looping} (count 300000)")), "300000");
    // A coroutine's body and a handler can be such procedures.
    let coroutine = "(define co (make-coroutine (case-lambda [() 'none] [(a) (co/yield (list 'got a)) 'done])))
                     (list (co/resume co 5) (co/resume co) (let/ec k (call-with-exception-handler (case-lambda [(e) (k (list 'handled e))] [(e more) 'no]) (lambda () (raise 'oops)))))";
    assert_eq!(eval(coroutine), "((got 5) done (handled oops))");
}

#[test]
fn a_call_that_no_clause_takes_is_an_arity_error() {
    let f = "(define f (case-lambda [(a) a] [(a b c) c]))";
    assert_eq!(raised(&format!("{f} (f 1 2)")), "f: wrong number of arguments (expected 1 or 3, got 2)");
    assert_eq!(raised(&format!("{f} (f)")), "f: wrong number of arguments (expected 1 or 3, got 0)");
    assert_eq!(raised(&format!("{f} (f 1 2 3 4)")), "f: wrong number of arguments (expected 1 or 3, got 4)");
    assert_eq!(raised(&format!("{f} (apply f '(1 2))")), "f: wrong number of arguments (expected 1 or 3, got 2)");
    assert_eq!(raised(&format!("{f} (apply f 1 2 '(3 4))")), "f: wrong number of arguments (expected 1 or 3, got 4)");
    let rest = "(define g (case-lambda [() 0] [(a b) b] [(a b c d . more) more]))";
    assert_eq!(raised(&format!("{rest} (g 1)")), "g: wrong number of arguments (expected 0, 2 or at least 4, got 1)");
    assert_eq!(raised(&format!("{rest} (g 1 2 3)")), "g: wrong number of arguments (expected 0, 2 or at least 4, got 3)");
    assert_eq!(eval(&format!("{rest} (list (g) (g 1 2) (g 1 2 3 4) (g 1 2 3 4 5))")), "(0 2 () (5))");
    // A call that the compiler could resolve itself is refused in the same way.
    assert_eq!(raised("((case-lambda [(a) a] [(a b c) c]) 1 2)"), "wrong number of arguments (expected 1 or 3, got 2)");
    assert_eq!(raised("(let ((h (case-lambda [(a) a] [(a b c) c]))) (h 1 2))"), "h: wrong number of arguments (expected 1 or 3, got 2)");
    // The clauses that reach the largest number in a row are reported as "at least".
    assert_eq!(raised("(define k (case-lambda [(a b) a] [(a b c . more) more])) (k 1)"), "k: wrong number of arguments (expected at least 2, got 1)");
}

/// Compiled code looks for the clause itself. It must pick the one that the runtime and bytecode pick, for a call that goes on with the result, a tail call and
/// a call in a guard.
#[test]
fn a_call_of_an_unknown_procedure_runs_the_same_clause_on_both_tiers() {
    let text = "
        (define procedures (list
          (cons 'plain (case-lambda [(a) (list 'one a)] [(a b) (list 'two a b)] [(a b c d e f) (list 'six a f)]))
          (cons 'rest-first (case-lambda [(a . more) (list 'rest a more)] [(a b) 'never] [() 'none]))
          (cons 'rest-later (case-lambda [(a b c) (list 'three c)] [(a b . more) (list 'more b more)] [(a b c d) 'never] [(a) (list 'one a)]))
          (cons 'only-rest (case-lambda [all (list 'all all)]))
          (cons 'long (case-lambda [(a b c d e f g) (list 'seven g)] [(a b) (list 'two b)]))
          (cons 'many (case-lambda [(a b c d e f g h) 8] [(a b c d e f g h i) 9] [(a b c d e f g h i j) 10] [(a b c d e f g h i j k) 11] [(a b c d e f g h i j k l) 12]
                                   [() 'none] [(a b c d e f) 'six] [(a b c d e) 'five] [(a) (list 'ninth a)] [(a b . more) (list 'tenth more)]))
          (cons 'captures (let ((n 10)) (case-lambda [() n] [(by) (set! n (+ n by)) n] [(a b) (list n a b)])))
          (cons 'raises (case-lambda [(a) (raise (list 'raised a))] [(a b) (car a)] [(a b c) (values a b c)] [() (values)]))
          (cons 'calls (case-lambda [(a) (list (call list a) a)] [(a b) (call (lambda (x) (list x a)) b)]))))
        (define call #f)
        (set! call (lambda (f x) (f x)))
        (define (kind e) (if (error-object? e) (error-object-kind e) e))
        (define made
          (list (lambda (f) (cons 'ran (f))) (lambda (f) (cons 'ran (f 1))) (lambda (f) (cons 'ran (f 1 2))) (lambda (f) (cons 'ran (f 1 2 3)))
                (lambda (f) (cons 'ran (f 1 2 3 4))) (lambda (f) (cons 'ran (f 1 2 3 4 5 6))) (lambda (f) (cons 'ran (f 1 2 3 4 5 6 7)))))
        (define tail
          (list (lambda (f) (f)) (lambda (f) (f 1)) (lambda (f) (f 1 2)) (lambda (f) (f 1 2 3)) (lambda (f) (f 1 2 3 4)) (lambda (f) (f 1 2 3 4 5 6))
                (lambda (f) (f 1 2 3 4 5 6 7))))
        (define guarded
          (list (lambda (f) (guard (e (#t (list 'in (kind e)))) (cons 'ran (f 1)))) (lambda (f) (guard (e (#t (list 'in (kind e)))) (cons 'ran (f 1 2))))))
        (define (try caller f) (guard (e (#t (list 'caught (kind e)))) (call-with-values (lambda () (caller f)) list)))
        (map (lambda (named) (cons (car named) (map (lambda (callers) (map (lambda (caller) (try caller (cdr named))) callers)) (list made tail guarded)))) procedures)";
    let written = lite::on_both(text);
    for expected in [
        "(plain ((caught arity) ((ran one 1)) ((ran two 1 2)) (caught arity) (caught arity) ((ran six 1 6)) (caught arity))",
        "(rest-first (((ran . none)) ((ran rest 1 ())) ((ran rest 1 (2)))",
        "(rest-later ((caught arity) ((ran one 1)) ((ran more 2 ())) ((ran three 3)) ((ran more 2 (3 4)))",
        "(long ((caught arity) (caught arity) ((ran two 2)) (caught arity) (caught arity) (caught arity) ((ran seven 7)))",
        "(many (((ran . none)) ((ran ninth 1)) ((ran tenth ())) ((ran tenth (3)))",
        "(raises ((caught value-count) (caught (raised 1)) (caught wrong-type) (caught value-count)",
        "(() (caught (raised 1)) (caught wrong-type) (1 2 3)",
        "(((in (raised 1))) ((in wrong-type))))",
    ] {
        assert!(written.contains(expected), "{expected}\n{written}");
    }
}

/// Compiled code calls a top-level procedure of its module directly if no code assigns the variable. `BIG` is code that is too long to be inlined.
#[test]
fn calls_of_top_level_procedures_find_what_the_variable_holds() {
    let text = "
        (define (kind thunk) (guard (e (#t (if (error-object? e) (list (error-object-kind e) (error-object-message e)) (list 'raised e)))) (thunk)))
        ; Defined before and after its caller, and called with too few and too many arguments.
        (define (early x) BIG)
        (define (caller x) (list (early x) (late x) (kind (lambda () (early))) (kind (lambda () (late x x)))))
        (define (late x) (+ 1 BIG))
        ; Assigned by a later form, in a procedure that runs later still.
        (define (changed x) BIG)
        (define (calls-changed x) (list (changed x)))
        (define (change!) (set! changed (lambda (x) (list 'new x))))
        ; Clauses, optional and rest parameters, and more than six parameters.
        (define clauses (case-lambda ((x) BIG) ((x y) (list 'two BIG y)) ((x y z . more) (list 'more BIG more))))
        (define (optional x (y (list 'default x))) (list BIG y))
        (define (seven a b c d e f x) (list a b c d e f BIG))
        (define (shapes) (list (clauses 1) (clauses 1 2) (clauses 1 2 3) (clauses 1 2 3 4) (kind (lambda () (clauses))) (optional 1) (optional 1 2) (seven 1 2 3 4 5 6 7)))
        ; Recursion, also between two procedures, and in tail position.
        (define (sum n x) (if (= n 0) x (+ BIG (sum (- n 1) x))))
        (define (ev? n x) (if (= n 0) (list #t BIG) (od? (- n 1) x)))
        (define (od? n x) (if (= n 0) (list #f BIG) (ev? (- n 1) x)))
        ; Several values, a raise from inside, and a procedure that the form makes around a variable.
        (define (two x) (values x BIG))
        (define (fails x) (if (> BIG 0) (raise (list 'bad x)) x))
        (define counter (let ((n 10)) (lambda (x) (set! n (+ n 1)) (list n BIG))))
        (define (uses x) (list (call-with-values (lambda () (two x)) list) (kind (lambda () (+ 1 (fails x)))) (kind (lambda () (+ 1 (two x)))) (counter x) (counter x)))
        ; One that is not always the same procedure, and one that is no procedure.
        (define either (if (pair? (list 1)) (lambda (x) (list 'first BIG)) (lambda (x) (list 'second BIG))))
        (define nothing (list 1))
        (define (others x) (list (either x) (kind (lambda () (nothing x)))))
        (define before (list (calls-changed 1) (caller 1)))
        (change!)
        (list before (calls-changed 1) (shapes) (sum 100 2) (ev? 10001 3) (ev? 10000 3) (uses 4) (others 5))".replace("BIG", BIG);
    let arity = "(arity \"wrong number of arguments\")";
    let expected = format!(
        "(((2) (2 3 {arity} {arity})) ((new 1)) (2 (two 2 2) (more 2 ()) (more 2 (4)) {arity} (2 (default 1)) (2 2) (1 2 3 4 5 6 8)) 302 (#f 4) (#t 4) \
         ((4 5) (raised (bad 4)) (value-count \"wrong number of values\") (11 5) (12 5)) ((first 6) (not-procedure \"not a procedure\")))"
    );
    assert_eq!(lite::on_both(&text), expected);
    // A call that runs before the definition.
    let early = format!("(define (caller x) (late x)) (define found (guard (e (#t (error-object-kind e))) (caller 1))) (define (late x) {BIG}) (list found (caller 1))");
    assert_eq!(lite::on_both(&early), "(unbound 2)");
    // A procedure that calls itself finds what the variable holds by then.
    let recursive = format!("(define (self n x) (if (= n 0) (list 'old {BIG}) (self (- n 1) x))) (define old self) (define before (old 2 1)) (set! self (lambda (n x) (list 'new n))) (list before (old 2 1))");
    assert_eq!(lite::on_both(&recursive), "((old 2) (new 1))");
    // Without inlining of its own procedures, a module's forms compile before it is known that a later one assigns the variable.
    let assigned = format!("(define (f x) {BIG}) (define (caller x) (list (f x))) (define before (caller 1)) (set! f (lambda (x) 'new)) (list before (caller 1))");
    let options = CompilerOptions { own_inline_limit: Some(0), ..CompilerOptions::DEFAULT };
    assert_eq!(lite::written(&mut arena(), "main", &assigned, &options), "((2) (new))");
    assert_eq!(lite::on_both(&assigned), "((2) (new))");
}

/// Small procedures that call each other, in each position and at each depth. A raise or a fault at the end shows the same calls in its trace on both tiers.
#[test]
fn small_procedures_that_call_each_other_agree_on_both_tiers() {
    let ends = ["(list BIG)", "(raise (list 'bad BIG))", "(car BIG)", "(vector-ref (vector 1) BIG)", "(values x BIG)", "(error \"bad\" BIG)"];
    let calls = ["(NEXT x)", "(let ((more (NEXT (+ x 1))))\n (list BIG more))", "(if (> BIG 5)\n (NEXT x)\n (cons BIG (NEXT 7)))"];
    let mut programs = Vec::new();
    for end in ends {
        for first in calls {
            for second in calls {
                for third in calls {
                    // Each chain is a module of its own: only procedures in the same Wasm module call each other natively.
                    let mut text = format!(
                        "(define (try thunk) (guard (e (#t (if (error-object? e) (list (error-object-kind e) (error-object-irritants e) (error-object-traceback e)) (list 'raised e))))
                           (call-with-values thunk list)))\n(define (p0 x)\n {end})\n"
                    );
                    for (depth, call) in [first, second, third].into_iter().enumerate() {
                        text.push_str(&format!("(define (p{} x)\n {})\n", depth + 1, call.replace("NEXT", &format!("p{depth}"))));
                    }
                    text.push_str("(define (run x)\n (list\n (p3 x)\n BIG))\n(list (try (lambda () (run 1))) (try (lambda () (run 7))) (try (lambda () (p3 1))) (try (lambda () (p3 7))))");
                    programs.push(text.replace("BIG", BIG));
                }
            }
        }
    }
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    let written = lite::each_on_both(&programs).join("\n");
    assert!(written.contains("(p0 \"main0\"") || written.contains("(...tail calls...)"), "{written}");
}

/// A native procedure leaves out an optional parameter of the one that it calls, and ends in a call of one that returns several values.
#[test]
fn native_procedures_fill_in_optional_parameters() {
    let text = "(define (optional x (y 'none) (z (list 'default x))) (list BIG y z))
        (define (one x) (optional BIG)) (define (two x) (list (optional x 2) BIG)) (define (several x) (values x BIG)) (define (passes x) (several BIG))
        ; Only tail calls in two native procedures call `inner`.
        (define (local y) (define (inner x (z 'none)) (list BIG z)) (define (last x) (let ((more BIG)) (inner (+ more BIG)))) (define (other x) (let ((more BIG)) (inner (- more 1))))
          (list (last y) (last (+ y 1)) (other y) (other (+ y 1))))
        (define (run x) (list (one x) (two x) (call-with-values (lambda () (passes x)) list) (local x)))
        (run 1)".replace("BIG", BIG);
    assert_eq!(lite::on_both(&text), "((3 none (default 2)) ((2 2 (default 1)) 2) (2 3) ((5 none) (7 none) (2 none) (3 none)))");
}

/// The code between the two groups of procedures fills a Wasm module, so the second group calls into another one. It finds the same results, errors and traces.
#[test]
fn procedures_call_each_other_across_wasm_modules() {
    let mut text = String::from(
        "(define (try thunk) (guard (e (#t (if (error-object? e) (list (error-object-kind e) (error-object-irritants e) (error-object-traceback e)) (list 'raised e)))) (call-with-values thunk list)))
        (define (gives x) BIG)
        (define (fails x) (if (> BIG 5) (car BIG) BIG))
        (define (raises x) (if (> BIG 5) (raise (list 'bad BIG)) BIG))
        (define (several x) (values x BIG))
        (define (optional x (y 'none)) (list BIG y))
        (define counter (let ((n 10)) (lambda (x) (set! n (+ n 1)) (list n BIG))))
        (define (changed x) BIG)\n",
    );
    for index in 0..100 {
        text.push_str(&format!("(define (between{index} x) (list (gives x) (fails x) (raises x) (several x) (optional x) (counter x) (changed x) BIG BIG))\n"));
    }
    text.push_str(
        "(define (calls x)\n (let ((more (+ (gives x) (fails x) (raises x))))\n (list more BIG)))
        (define (ends x)\n (if (> BIG 1)\n (fails BIG)\n BIG))
        (define (ends-raises x)\n (let ((more BIG))\n (raises more)))
        (define (takes x)\n (call-with-values (lambda () (several x)) (lambda (a b) (list b a BIG))))
        (define (others x)\n (list (optional x) (optional x 2) (counter x) (counter x) (changed x) (try (lambda () (list (gives)))) (try (lambda () (list (gives x x))))))
        ; These are not native themselves, as they call `changed`.
        (define (passes-on x)
 (let ((more (changed x)))
 (gives (if (pair? more) 1 x))))
        (define (passes-on-fails x)
 (let ((more (changed x)))
 (fails (if (pair? more) 1 x))))
        (set! changed (lambda (x) 'new))
        (define (run x) (list (try (lambda () (calls x))) (try (lambda () (list (calls x)))) (try (lambda () (list (ends x)))) (try (lambda () (list (ends-raises x)))) (takes x) (others x) (try (lambda () (passes-on x))) (try (lambda () (list (passes-on-fails x))))))
        (list (run 1) (run 7))",
    );
    let written = lite::on_both(&text.replace("BIG", BIG));
    assert!(written.starts_with("((((6 2)) (((6 2))) ((3)) ((3)) (2 1 2)"), "{written}");
    assert!(written.contains("(fails \"main\" 3) (#f \"(...tail calls...)\" #f)"), "{written}");
}

/// Each body is that of a procedure that is not inlined, on a line of its own. Its error names that line on both tiers.
#[test]
fn errors_at_the_end_of_a_procedure_and_of_its_calls_name_it_in_the_trace() {
    let bodies = [
        "(error \"bad\" x)",
        "(if (> BIG 0) (error \"bad\" BIG) 1)",
        "(let ((y (car (list x)))) (many y) (error \"bad\" y))",
        "(begin (spin x) (car x))",
        "(cons BIG (spin x))",
        "(let ((y (spin x))) (list BIG y))",
        "(cons BIG (spin-on x))",
        "(call-with-values (lambda () (spin x)) (lambda (a b c) (list a BIG)))",
        "(guard (e ((symbol? e) 1)) (list (spin x)))",
        "(guard (e ((symbol? e) 1)) (error \"bad\" x))",
        "(cons BIG (many x))",
    ];
    let mut programs = Vec::new();
    for body in bodies {
        programs.push(
            format!(
                "(define many #f) (set! many (lambda (x) (values x x)))
                (define (spin x) (if (> x 100) (values x BIG) (spin (+ x 1))))
                (define (spin-on x) (if (> x 100) (many x) (spin-on (+ x 1))))
                (define f #f)
                (set! f (lambda (x)
                  {body}))
                (define (show x) (guard (e (#t (map (lambda (call) (list (car call) (car (cddr call)))) (error-object-traceback e))))
                  (list (f x))))
                (show 1)"
            )
            .replace("BIG", BIG),
        );
    }
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    for (written, body) in lite::each_on_both(&programs).iter().zip(bodies) {
        assert!(written.contains("(f 6) (show 8)"), "{body}: {written}");
    }
}

/// A continuation that goes back into the definition stores another closure of the same code. Its callers use the variables of the new one.
#[test]
fn a_definition_that_runs_again_gives_its_callers_the_new_closure() {
    let text = format!(
        "(define again #f) (define turns 0)
         (define made (let ((n (call/cc (lambda (k) (set! again k) 1)))) (lambda (x) (list n {BIG}))))
         (define (caller x) (list 'called (made x)))
         (define first (caller 1))
         (set! turns (+ turns 1))
         (if (< turns 3) (again (* turns 10)) #f)
         (list first turns)"
    );
    // A continuation ends with its form, so the forms after the definition do not run again.
    assert_eq!(lite::on_both(&text), lite::on_both(&text.replace("(define (caller x) (list 'called (made x)))", "(define caller #f) (set! caller (lambda (x) (list 'called (made x))))")));
}

/// Code for a procedure of one parameter `x` that no pass inlines. It gives `x + 1`.
const BIG: &str = "(let ((a (+ x 1))) (let ((b (if (< a 5) (* a 3) (- a 2)))) (let ((c (if (< b 9) (+ b a) (- b a)))) (let ((d (if (= c 7) (* c 2) (+ c 1)))) (let ((e (if (< d a) (+ d b) (- d c)))) (if (< e 0) (- 0 e) (+ e x)))))))";

/// A module whose code fills several Wasm modules. A procedure is called directly only from the one that it is in.
#[test]
fn procedures_of_a_large_module_call_each_other() {
    let mut text = String::new();
    for index in 0..600 {
        let next = if index == 0 { "x".to_string() } else { format!("(p{} x)", index - 1) };
        text.push_str(&format!("(define (p{index} x) (let ((more {next})) (+ more {BIG})))\n"));
    }
    text.push_str("(list (p599 1) (p0 1) (p300 1))");
    assert_eq!(lite::on_both(&text), "(1201 3 603)");
}

/// Compiled code makes the list of a rest parameter and fills in optional ones itself. Each procedure gives a list of its parameters.
#[test]
fn every_shape_of_parameters_takes_every_number_of_arguments() {
    let mut procedures = String::new();
    let mut expected = Vec::new();
    for required in 0..=7 {
        for optional in 0..=7 - required {
            for rest in [false, true] {
                let names: Vec<String> = (0..required).map(|index| format!("r{index}")).collect();
                let options: Vec<String> = (0..optional).map(|index| format!("o{index}")).collect();
                let mut params = names.join(" ");
                for option in &options {
                    params.push_str(&format!(" ({option} '{option})"));
                }
                let mut given = names.clone();
                given.extend(options.iter().cloned());
                if rest {
                    params.push_str(if required + optional == 0 { "" } else { " . rest" });
                    given.push("rest".to_string());
                }
                let params = if rest && required + optional == 0 { "rest".to_string() } else { format!("({params})") };
                let body = format!("(list {})", given.join(" "));
                // As a procedure of its own, and as the second clause of one whose first clause takes eight arguments.
                procedures.push_str(&format!("(add! (lambda {params} {body}))"));
                if optional == 0 {
                    procedures.push_str(&format!("(add! (case-lambda ((a b c d e f g h) 'eight) ({params} {body})))"));
                }
                for copy in 0..if optional == 0 { 2 } else { 1 } {
                    let mut results = Vec::new();
                    for count in 0..=8usize {
                        let fits = count >= required && (rest || count <= required + optional);
                        let mut items: Vec<String> = (0..count.min(required + optional)).map(|index| (index + 1).to_string()).collect();
                        items.extend(options.iter().skip(count.saturating_sub(required)).cloned());
                        if rest {
                            let listed: Vec<String> = (required + optional..count).map(|index| (index + 1).to_string()).collect();
                            items.push(format!("({})", listed.join(" ")));
                        }
                        results.push(match (copy, count, fits) {
                            (1, 8, _) => "eight".to_string(),
                            (_, _, true) => format!("({})", items.join(" ")),
                            _ => "arity".to_string(),
                        });
                    }
                    expected.push(format!("({})", results.join(" ")));
                }
            }
        }
    }
    let mut calls = String::new();
    let mut arguments = String::new();
    for count in 0..=8 {
        calls.push_str(&format!("(tried (lambda () (let ((result (f{arguments}))) result)))"));
        arguments.push_str(&format!(" {}", count + 1));
    }
    let text = format!(
        "(define procedures '()) (define (add! f) (set! procedures (cons f procedures)))
         (define (tried thunk) (guard (e (#t (error-object-kind e))) (thunk)))
         {procedures}
         (map (lambda (f) (list {calls})) (reverse procedures))"
    );
    assert_eq!(lite::on_both(&text), format!("({})", expected.join(" ")));
}

/// A collection in the middle of a call finds the arguments that are not in the list yet, and the part of the list that is made.
#[test]
fn arguments_live_through_collections_while_their_list_is_made() {
    let text = "(define f #f) (set! f (lambda (first . rest) (cons first rest)))
        (define (fresh n) (list n (number->string n)))
        (define (go n wrong) (if (= n 0) wrong (let ((all (f (fresh n) (fresh 1) (fresh 2) (fresh 3) (fresh 4) (fresh 5))))
          (go (- n 1) (if (equal? all (list (fresh n) '(1 \"1\") '(2 \"2\") '(3 \"3\") '(4 \"4\") '(5 \"5\"))) wrong (+ wrong 1))))))
        (go 30000 0)";
    assert_eq!(lite::written(&mut arena_of(6 << 20), "main", text, &CompilerOptions::DEFAULT), "0");
}

/// These procedures have a clause for two arguments, so that a call through a variable makes no list.
#[test]
fn arithmetic_through_a_variable_gives_what_a_direct_call_gives() {
    let mut directly = String::new();
    let mut unknown = String::new();
    let cases = [
        ("+ - * / = < > <= >= bitwise-and bitwise-ior bitwise-xor", ["1 2", "2 1", "2 2", "2.5 1", "1 'a", "'a 1", "1", "", "3 2 1", "1 2 3 'a"].as_slice()),
        ("string=? string<? string>? string<=? string>=? string-append", ["\"a\" \"b\"", "\"b\" \"b\"", "\"a\" 1", "1 \"a\"", "\"a\"", "", "\"a\" \"b\" \"c\""].as_slice()),
        ("append", ["'(1) '(2)", "'() 5", "5 '(1)", "'(1 . 2) '(3)", "'(1)", "", "'(1) '(2) '(3)"].as_slice()),
    ];
    for (names, arguments) in cases {
        for name in names.split(' ') {
            for arguments in arguments {
                directly.push_str(&format!("(try (lambda () ({name} {arguments})))\n"));
                unknown.push_str(&format!("(try (lambda () ((vector-ref (vector {name}) 0) {arguments})))\n"));
            }
        }
    }
    let text = |calls: &str| {
        format!("(define (try thunk) (guard (e (#t (list (error-object-kind e) (error-object-message e) (error-object-irritants e)))) (thunk))) (define (id x) x) (list {})", calls.replace("(vector-ref (vector ", "(vector-ref (id (vector ").replace(") 0)", ")) 0)"))
    };
    assert_eq!(lite::on_both(&text(&unknown)), lite::on_both(&text(&directly)));
}

#[test]
fn a_later_clause_runs_in_a_frame_of_its_own() {
    // A traceback names the procedure and the line in the clause that ran.
    let text = "(define f (case-lambda\n  [(a) (+ 1 (car a))]\n  [(a b)\n   (+ 1 (car b))]))\n(define fs (vector f)) (define (outer x) (+ 1 ((vector-ref fs 0) 1 x)))\n(guard (e (#t (error-object-traceback e)))\n  (outer 5))";
    // `outer` is inlined into the guard's body, and its entry has the line of its own code. `f` is called from a vector, so it is
    // not inlined.
    assert_eq!(eval(text), "((f \"main\" 4) (outer \"main\" 5) (#f \"main\" 7))");
    // The body of a coroutine runs the clause that takes the arguments of its first resume.
    let body = "(define body (case-lambda [() 'none] [(a) (list 'one a (co/yield a))] [(a b) 'two]))";
    let resumed = format!("{body} (define co (make-coroutine body)) (list (co/resume co 5) (co/resume co 6) (co/resume (make-coroutine body)))");
    assert_eq!(eval(&resumed), "(5 (one 5 6) none)");
}

/// `debug/info` reads the frame of a later clause.
#[test]
#[ignore = "wasm: debug/info counts levels differently around inlined procedures and apply"]
fn debug_info_reads_the_frame_of_a_later_clause() {
    let info = "(define g (case-lambda [(a) 0] [(a b) (call-with-values (lambda () (debug/info 2 \"nl\")) list)]))
                (define call #f)
                (set! call (lambda (f . a) (let ((r (apply f a))) r)))";
    assert_eq!(eval(&format!("{info} (call g 1 2)")), "(\"g\" 1)");
}

#[test]
#[ignore = "wasm: the arity error of a case-lambda without clauses has no procedure name"]
fn a_case_lambda_without_clauses_refuses_every_call() {
    assert_eq!(eval("(procedure? (case-lambda))"), "#t");
    assert_eq!(raised("((case-lambda))"), "wrong number of arguments (takes no number of arguments, got 0)");
    assert_eq!(raised("(define none (case-lambda)) (none 1)"), "none: wrong number of arguments (takes no number of arguments, got 1)");
    assert_eq!(raised("(define none (case-lambda)) (apply none '(1 2))"), "none: wrong number of arguments (takes no number of arguments, got 2)");
    assert_eq!(eval("(define none (case-lambda)) (guard (e (#t (error-object-kind e))) (none))"), "arity");
}

#[test]
fn a_case_lambda_that_is_not_one_is_reported() {
    assert_eq!(error("(case-lambda [(a)])"), (ExpandErrorKind::BadSyntax, "[(a)]"));
    assert_eq!(error("(case-lambda [(a) a] 5)"), (ExpandErrorKind::BadSyntax, "5"));
    // A clause takes plain parameters and a rest parameter, and no default. A keyword is no parameter at all.
    assert_eq!(error("(case-lambda [(a [b 1]) a])"), (ExpandErrorKind::BadSyntax, "[(a [b 1]) a]"));
    assert_eq!(error("(case-lambda [(a #:k k) a])"), (ExpandErrorKind::BadSyntax, "#:k"));
    assert_eq!(error("(case-lambda [(a a) a])"), (ExpandErrorKind::Duplicate, "a"));
}

/// Returns `count` parameter names, `p1` to `p{count}`, and the same number of arguments, `1` to `count`.
fn many(count: usize) -> (String, String) {
    let names: Vec<String> = (1..=count).map(|index| format!("p{index}")).collect();
    let numbers: Vec<String> = (1..=count).map(|index| index.to_string()).collect();
    (names.join(" "), numbers.join(" "))
}

#[test]
fn clauses_have_any_number_of_parameters() {
    // The widest clause that still gets a register for each parameter, next to a clause with none. Every number between them is refused.
    let (sixteen, numbers) = many(16);
    let spread = format!("(define f (case-lambda [() 'none] [({sixteen}) (list p1 p16)]))");
    assert_eq!(eval(&format!("{spread} (list (f) (f {numbers}))")), "(none (1 16))");
    for count in [1, 2, 8, 15, 17] {
        let message = format!("f: wrong number of arguments (expected 0 or 16, got {count})");
        assert_eq!(raised(&format!("{spread} (f {})", many(count).1)), message);
    }
    // A wider clause does not fit the registers. Its arguments past the registers come as a list.
    let (twenty, numbers) = many(20);
    let wide = format!("(define g (case-lambda [(a) (list 'one a)] [({twenty}) (list p1 p17 p20)] [(a b c . more) (list 'more c more)]))");
    assert_eq!(eval(&format!("{wide} (list (g 1) (g {numbers}) (g 1 2 3) (g 1 2 3 4 5) (apply g '(7)))")), "((one 1) (1 17 20) (more 3 ()) (more 3 (4 5)) (one 7))");
    assert_eq!(eval(&format!("{wide} (g {} 21 22)", numbers)), "(more 3 (4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22))");
    // Its arity error lists the numbers that it takes, as for any procedure.
    assert_eq!(raised(&format!("{wide} (g 1 2)")), "g: wrong number of arguments (expected 1 or at least 3, got 2)");
    assert_eq!(raised(&format!("{wide} (g)")), "g: wrong number of arguments (expected 1 or at least 3, got 0)");
    // A wide procedure with a rest clause and with captured variables.
    let (thirty, numbers) = many(30);
    let captured = format!("(define (make base) (case-lambda [({thirty} . more) (list base p30 more)] [() base]))
                            (define h (make 'kept))");
    assert_eq!(eval(&format!("{captured} (list (h) (h {numbers}) (h {numbers} 31))")), "(kept (kept 30 ()) (kept 30 (31)))");
    // The procedure was made by a call, so it has no name of its own.
    assert_eq!(raised(&format!("{captured} (h 1 2 3)")), "wrong number of arguments (expected 0 or at least 30, got 3)");
}

#[test]
fn local_case_procedures_run_the_clause_of_each_call() {
    // An internal definition that calls itself, a `let` binding, and a group whose members call each other.
    let defined = "(define (total items) (define sum (case-lambda [(xs) (sum xs 0)] [(xs acc) (if (null? xs) acc (sum (cdr xs) (+ acc (car xs))))])) (sum items))";
    assert_eq!(eval(&format!("{defined} (total '(1 2 3 4))")), "10");
    let bound = "(let ([f (case-lambda [() 'none] [(a) (list 'one a)] [(a . more) (list 'more a more)])]) (list (f) (f 1) (f 1 2) (f 1 2 3)))";
    assert_eq!(eval(bound), "(none (one 1) (more 1 (2)) (more 1 (2 3)))");
    let group = "(letrec ([even (case-lambda [(n) (even n 'yes)] [(n tag) (if (= n 0) tag (odd (- n 1) tag))])]
                          [odd (lambda (n tag) (if (= n 0) 'no (even (- n 1) tag)))])
                   (list (even 10) (even 7) (even 4 'sure)))";
    assert_eq!(eval(group), "(yes no sure)");
    // A deep loop through a local clause does not grow the stack, and a refused count is still an arity error.
    assert_eq!(eval("(let loop ([n 300000]) (define count (case-lambda [(n) (count n 0)] [(n acc) (if (= n 0) acc (count (- n 1) (+ acc 1)))])) (count n))"), "300000");
    assert!(raised("(let ([f (case-lambda [(a) a] [(a b) b])]) (f 1 2 3))").contains("expected 1 or 2"), "{}", raised("(let ([f (case-lambda [(a) a] [(a b) b])]) (f 1 2 3))"));
}

#[test]
fn a_value_that_the_compiler_moves_to_tail_position_must_still_be_one() {
    // The compiler replaces each expression by a part of it, which then ends the procedure. There `values` could return any number.
    for moved in ["(car (cons (values 1 2) 3))", "(car (cons (values) 3))", "(let ((x (values 1 2))) x)", "(let ((x (values))) x)", "(let* ((x (values 1 2)) (y x)) y)"] {
        assert_eq!(raised(&format!("(call-with-values (lambda () {moved}) list)")), "wrong number of values", "{moved}");
    }
    assert_eq!(eval("(call-with-values (lambda () (car (cons (values 1) 3))) list)"), "(1)");
    assert_eq!(eval("(call-with-values (lambda () (let ((x (values 1))) x)) list)"), "(1)");
    // The failure happens inside the guard, so the compiler must keep the guard.
    assert_eq!(eval("(list (guard (e (#t (error-object-kind e))) (car (cons (values 1 2) 3))))"), "(value-count)");
}
