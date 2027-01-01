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
