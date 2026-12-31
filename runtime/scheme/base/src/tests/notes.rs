//! Tests of notes: `rg/note` changes nothing at run time, and `syntax-note` gives macros what the source says about a name.

use super::modules::module_in;
use super::*;

/// A macro that gives a note on a name as a datum.
const NOTE_OF: &str = "(define-syntax note-of (lambda (stx) (syntax-case stx () [(_ id key) (let ((note (syntax-note #'id (syntax->datum #'key)))) #`(quote #,note))])))";

fn noted(text: &str) -> String {
    eval(&format!("(require scheme/typed) {NOTE_OF} {text}"))
}

#[test]
fn notes_do_not_change_what_code_does() {
    for (text, result) in [
        ("(rg/note (a) 5)", "5"),
        ("(rg/note (a b) (rg/note (c (d . e)) (+ 1 2)))", "3"),
        ("(rg/note (a) (define x 5)) x", "5"),
        ("(rg/note (a) (begin (define x 5) (define (f) x))) (f)", "5"),
        ("(rg/note (a) (define-table-type p (x))) (p? (p 1))", "#t"),
        ("(rg/note (a) (define-syntax-rule (m) 7)) (m)", "7"),
        ("(define (f) (rg/note (a) (define x 5)) (rg/note (b) (set! x 6)) (rg/note (c) x)) (f)", "6"),
        // A note on a jump, on a tail call and on a call that returns several values.
        ("(let loop ((i 0)) (rg/note (a) (if (< i 100000) (rg/note (b) (loop (+ i 1))) i)))", "100000"),
        ("(rg/loop l ((i 0)) (rg/note (a) (if (= i 9) (rg/note (b) (rg/break l i)) (rg/note (c) (rg/continue l (+ i 1))))))", "9"),
        ("(call-with-values (lambda () (rg/note (a) (values 1 2))) list)", "(1 2)"),
        ("(define (f x) (rg/note (a) (case-lambda ((y) (list x y)) (z z)))) ((f 1) 2)", "(1 2)"),
        // Notes on names that a form introduces.
        ("(define (f #^(a) x [#^(b) y 2] [#^\"Text.\" z (+ y 1)] . #^\"Text.\" r) (list x y z r)) (list (f 1) (f 1 5 6 7))", "((1 2 3 ()) (1 5 6 (7)))"),
        ("(define (f . #^(a) r) r) (define g (lambda #^(a) r r)) (list (f 1) (g 2))", "((1) (2))"),
        ("(let ([#^(a) x 1] [#^\"Text.\" y 2]) (letrec ([#^(a) f (lambda () (+ x y))]) (let* ([#^(a) z (f)]) z)))", "3"),
        ("(let loop ([#^\"Text.\" i 0]) (if (< i 5) (loop (+ i 1)) i))", "5"),
        ("(let #^(a) loop ((i 0)) (if (< i 5) (loop (+ i 1)) i))", "5"),
        ("(do ((#^(a) i 0 (+ i 1))) ((= i 3) i))", "3"),
        ("(let-values ([(#^(a) x #^(b) y) (values 1 2)]) (list x y))", "(1 2)"),
        ("(match '(1 2) [(list #^(a) x _) x])", "1"),
        ("(guard (#^(a) e [#t e]) (raise 5))", "5"),
        ("(map (case-lambda ((#^(a) x) x) ((x y) y)) '(1 2))", "(1 2)"),
        ("(struct #^\"Text.\" p (#^\"Text.\" x [#^(a) y #:mutable])) (let ((q (p 1 2))) (set! q.y 5) (list q.x q.y (p? q)))", "(1 5 #t)"),
        ("(enum #^\"Text.\" E (#^\"Text.\" V #^(a) x) #^(a) U) (map (lambda (e) (match e [(E:V x) x] [E:U 'u])) (list (E:V 3) E:U))", "(3 u)"),
        ("#^\"Text.\" #^\"More.\" (+ 1 2)", "3"),
        ("#^(a) (define #^(b) x 5) #^(c) x", "5"),
        // `~` is an ordinary name, and quoted code has no notes on names.
        ("(define (~ a b) (- a b)) (~ 5 3)", "2"),
        ("'(#^(k) a #^(k) (a b) #^\"Text.\" 5)", "(a (rg/note (k) (a b)) (rg/note (doc \"Text.\") 5))"),
        // Nothing evaluates a note.
        ("(rg/note (a (car 5 nope)) 1)", "1"),
    ] {
        assert_eq!(eval(text), result, "{text}");
    }
    for text in ["(rg/note a 1)", "(rg/note (1) 1)", "(rg/note (a 1 2) 1)", "(rg/note () 1)", "(rg/note (a))", "(rg/note (a) 1 2)", "(rg/note 5 (define x 1))", "(let ((rg/note (a) x)) 1)"] {
        assert_eq!(error(text).0, ExpandErrorKind::BadSyntax, "{text}");
    }
    for text in ["(lambda (#^(a) [x 1]) 1)", "(define (f #^\"Text.\" [x 1]) 1)", "(let ([#^(a) (x) 1]) 1)", "(struct p (#^(a) [x #:mutable]))", "(lambda ((rg/note (a) x)) 1)"] {
        assert_eq!(error(text).0, ExpandErrorKind::MisplacedNote, "{text}");
    }
    assert_eq!(error("(list (rg/note (a) (define x 1)))").0, ExpandErrorKind::Definition);
}

#[test]
fn macros_see_types() {
    for (text, result) in [
        ("(define: [x Int] 1) (note-of x type)", "Int"),
        ("(define: (f [n Int] [s String]) -> (List Int) '()) (note-of f type)", "(-> (Int String) (List Int))"),
        ("(define: (f [n Int]) -> Any (note-of n type)) (f 1)", "Int"),
        ("(define: (f [n Int] [m String 5]) -> Any (list (note-of n type) (note-of m type))) (f 1)", "(Int String)"),
        ("(define: (f) (let (([a Int?] 1) (b 2)) (list (note-of a type) (note-of b type)))) (f)", "((? Int) #f)"),
        ("(define: (f) (let* (([a Int] 1) ([b (List Int)] '())) (list (note-of a type) (note-of b type)))) (f)", "(Int (List Int))"),
        ("(define: (f) (letrec (([g (-> () Int)] (lambda () 1))) (note-of g type))) (f)", "(-> () Int)"),
        ("(define: (f) (let loop (([i Int] 0)) (note-of i type))) (f)", "Int"),
        ("(define: (f) (define: (g [k Int]) -> Int k) (define: [m Float] 1.0) (list (note-of g type) (note-of m type))) (f)", "((-> (Int) Int) Float)"),
        ("(struct: P ([x Int] [y P? #:mutable])) (list (note-of P fields) (note-of P? fields) (note-of P type))", "(((x Int) (y (? P) #:mutable)) #f #f)"),
        // Only what is written: not a result that is missing, an unannotated variable or code without types.
        ("(define: (f [n Int]) n) (define: y 5) (define z 5) (list (note-of f type) (note-of y type) (note-of z type) (note-of car type))", "(#f #f #f #f)"),
        // The inner variable hides the outer one and its type.
        ("(define: (f [n Int]) -> Any (let ((n 1)) (note-of n type))) (f 1)", "#f"),
    ] {
        assert_eq!(noted(text), result, "{text}");
    }
}

#[test]
fn macros_see_and_leave_notes() {
    for (text, result) in [
        ("(rg/note (doc \"Adds.\") (define (add a b) (+ a b))) (note-of add doc)", "\"Adds.\""),
        ("#^\"Adds.\" (define (add #^\"One.\" a b) (note-of a doc)) (list (note-of add doc) (add 1 2))", "(\"Adds.\" \"One.\")"),
        ("#^\"A point.\" (struct point (x y)) (note-of point doc)", "\"A point.\""),
        ("(define #^\"Five.\" x 5) (define (f . #^(a 1) r) (note-of r a)) (list (note-of x doc) (f))", "(\"Five.\" 1)"),
        ("(enum E (#^\"Text.\" V x) U) (list (note-of E:V doc) (note-of E:U doc))", "(\"Text.\" #f)"),
        ("(define: (f [#^\"One.\" n Int] [#^\"Two.\" m Int 5]) -> Any (list (note-of n doc) (note-of n type) (note-of m doc) (note-of m type))) (f 1 2)", "(\"One.\" Int \"Two.\" Int)"),
        ("(rg/note (pure) (define x 1)) (list (note-of x pure) (note-of x other))", "(#t #f)"),
        ("(rg/note (a 1) (rg/note (b 2) (begin (define x 1) (define y 1)))) (define z 1) (list (note-of x a) (note-of y b) (note-of z a))", "(1 2 #f)"),
        // The outermost note counts, on a form and on a name.
        ("#^(a 1) #^(a 2) (define #^(a 3) x 1) (define #^(a 4) #^(a 5) y 1) (list (note-of x a) (note-of y a))", "(1 4)"),
        ("(define (f) #^(a 1) #^(a 2) (define #^(a 3) x 1) (note-of x a)) (f)", "1"),
        ("(define (f) (rg/note (a 1) (define x 1)) (define y 1) (list (note-of x a) (note-of y a))) (f)", "(1 #f)"),
        ("(rg/note (k v) (struct: P ([x Int]))) (list (note-of P k) (note-of P? k) (note-of P fields))", "(v v ((x Int)))"),
        // A macro leaves a note, and another one reads it.
        ("(define-syntax-rule (define/doc text name value) (rg/note (doc text) (define name value))) (define/doc \"five\" x 5) (list x (note-of x doc))", "(5 \"five\")"),
        // A later form can ask about a name that a macro saw before the name had its note.
        ("(define (f) (note-of x a)) (rg/note (a 1) (define x 1)) (f)", "1"),
        // The type can go into the code that a macro makes, where its names mean what they meant.
        ("(define-syntax copy-of (lambda (stx) (syntax-case stx () [(_ id) #`(the #,(syntax-note #'id 'type) id)]))) (define: [x Int] 4) (copy-of x)", "4"),
        ("(struct: P ([x Int] [y String])) (define-syntax fields->list (lambda (stx) (syntax-case stx () [(_ type value) (with-syntax ([((name _) ...) (syntax-note #'type 'fields)]) #'(list (table-ref value 'name) ...))])))
          (fields->list P (P 1 \"a\"))", "(1 \"a\")"),
    ] {
        assert_eq!(noted(text), result, "{text}");
    }
    for text in ["(syntax-note 5 'type)", "(syntax-note #'x 5)", "(syntax-note #'(x) 'type)"] {
        assert!(uncaught(text).contains("syntax-note: wrong type"), "{text}");
    }
}

/// A macro sees a name with notes as a plain name, and can ask the name itself for them.
#[test]
fn macros_see_names_and_not_notes() {
    let own = "(define-syntax own (lambda (stx) (syntax-case stx () [(_ id key) (identifier? #'id) (let ((note (syntax-note #'id (syntax->datum #'key)))) #`(quote #,note))])))";
    for (text, result) in [
        ("(own #^(a 1) x a)", "1"),
        ("(own #^(a) x a)", "#t"),
        ("(own #^(a 1) x b)", "#f"),
        ("(own #^(a 1) #^(a 2) x a)", "1"),
        // The notes on the name come before those on its variable.
        ("(let ([#^(a 1) x 5]) (list (own x a) (own #^(a 2) x a) (own #^(b 2) x a)))", "(1 2 1)"),
        ("(define-syntax-rule (my-lambda (name ...) body) (lambda (name ...) body)) ((my-lambda (#^(a 1) x #^(a 2) y) (list (own x a) (own y a))) 0 0)", "(1 2)"),
        ("(define-syntax-rule (literal? x) (own x a)) (literal? #^(a 1) y)", "1"),
        ("(define-syntax f (lambda (stx) (syntax-case stx (else) [(_ else) #'1] [(_ x) #'2]))) (f #^(a) else)", "1"),
    ] {
        assert_eq!(eval(&format!("{own} {text}")), result, "{text}");
    }
}

/// `#^` in a template, where the note, the name or both can come from pattern variables.
#[test]
fn templates_make_notes() {
    for (text, result) in [
        ("(define-syntax-rule (def text name value) (define #^(doc text) name value)) (def \"five\" x 5) (list x (note-of x doc))", "(5 \"five\")"),
        ("(define-syntax-rule (def name value) (define #^(a 1) name value)) (def x 5) (note-of x a)", "1"),
        // The variable stands for a list, so the note goes around it.
        ("(define-syntax-rule (m text form) #^(doc text) form) (m \"five\" (define x 5)) (m \"six\" (+ 1 2)) (note-of x doc)", "\"five\""),
        ("(define-syntax-rule (f [name note] ...) (lambda (#^(a note) name ...) (list (note-of name a) ...))) ((f [x 1] [y 2] [z 3]) 0 0 0)", "(1 2 3)"),
        ("(define-syntax-rule (f name note ...) (let ([#^(a (note ...)) name 5]) (note-of name a))) (f x 1 2)", "(1 2)"),
        ("(define-syntax-rule (f key) (let ([#^(key 1) x 5]) (note-of x a))) (f a)", "1"),
        ("(define-syntax-rule (f name) (let ([#^(a 1) #^(b 2) name 5]) (list (note-of name a) (note-of name b)))) (f #^(c) x)", "(1 2)"),
        ("(define-syntax-rule (f name) (let ([#^(b 2) name 5]) (list (note-of name a) (note-of name b)))) (f #^(a 1) x)", "(1 2)"),
        // A name of the template itself.
        ("(define-syntax-rule (f) (let ([#^(a 1) x 5]) (note-of x a))) (f)", "1"),
        ("(define-syntax-rule (f v) (let ([#^(a v) x 5]) (note-of x a))) (f 1)", "1"),
        // The same with the expressions of a `quasisyntax`.
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ name) #`(let ([#^(a #,(+ 1 2)) #,#'name 5]) (note-of name a))]))) (f x)", "3"),
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ form) #`#^(a 1) #^(b #,#'2) #,#'form]))) (f (define x 5)) (list (note-of x a) (note-of x b))", "(1 2)"),
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ name) (with-syntax ([n (syntax-with-note #'name 'a 1)]) #'(let ([n 5]) (note-of name a)))]))) (f x)", "1"),
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ form) (syntax-with-note (syntax-with-note #'form 'a 1) 'b #t)]))) (f (define x 5)) (list (note-of x a) (note-of x b))", "(1 #t)"),
        // The symbols of a datum mean what they mean at the name.
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ name) (syntax-note (syntax-with-note #'name 'a 'car) 'a)]))) ((f x) '(1 2))", "1"),
        ("(define-syntax-rule (f name) #^(a 1) name) (define x 5) (f x)", "5"),
    ] {
        assert_eq!(noted(text), result, "{text}");
    }
    for text in ["(syntax-with-note #'x 5 1)", "(syntax-with-note 5 'a 1)", "(syntax-with-note 'x 'a 1)"] {
        assert!(uncaught(text).contains("syntax-with-note: wrong type"), "{text}");
    }
    // The template makes a list that is no note.
    assert_eq!(error("(define-syntax-rule (f k ...) (lambda (#^(k ...) x) 1)) (f a b c)").0, ExpandErrorKind::BadSyntax);
}

/// A name in the note on a parameter can be an earlier parameter. In a `let` it is a name around the `let`, as in the values.
#[test]
fn names_in_notes_mean_what_they_mean_there() {
    let value_of = "(define-syntax value-of (lambda (stx) (syntax-case stx () [(_ id) (syntax-note #'id 'a)])))";
    for (text, result) in [
        ("(define n 1) ((lambda (n #^(a n) x) (value-of x)) 2 0)", "2"),
        ("(define n 1) (let ([n 2] [#^(a n) x 0]) (value-of x))", "1"),
        ("(define n 1) (let ([#^(a n) n 2]) (value-of n))", "1"),
        ("(define n 1) (letrec ([#^(a n) x 0] [n 2]) (value-of x))", "2"),
        ("(define n 1) (define #^(a n) x 0) (define (f n) (value-of x)) (f 2)", "1"),
        // The name comes from the macro, so it means what it means at the macro.
        ("(define n 1) (define-syntax-rule (f name body) ((lambda (#^(a n) name) body) 0)) (let ([n 2]) (f x (value-of x)))", "1"),
    ] {
        assert_eq!(eval(&format!("{value_of} {text}")), result, "{text}");
    }
}

#[test]
fn notes_go_with_what_a_module_provides() {
    let mut repl = arena();
    let library = "(require scheme/typed) (provide (rename-out [f g]) x hidden-type P)
        (struct: P ([x Int])) (struct: Secret ([x Int]))
        (define: (f [p P]) -> Int 1) (rg/note (doc \"text\") (define x 1)) (define: (hidden-type [s Secret]) -> Int 1)";
    assert!(matches!(module_in(&mut repl, "typed", library), Ok(Ok(_))));
    let ask = |text: &str| format!("(require typed scheme/typed) {NOTE_OF} {text}");
    let text = ask("(list (note-of g type) (note-of x doc) (note-of P fields) (note-of hidden-type type))");
    assert_eq!(eval_in(&mut repl, &text), Ok(Ok("((-> (P) Int) \"text\" ((x Int)) (-> (Secret) Int))".into())));
    // The name in a type means the struct of the other module, if that provides it.
    let first = "(define-syntax first-type (lambda (stx) (syntax-case stx () [(_ id) (syntax-case (syntax-note #'id 'type) () [(_ (type) _) #'type])])))";
    assert_eq!(eval_in(&mut repl, &ask(&format!("{first} (let ((P 5)) (table-ref ((first-type g) 3) 'x))"))), Ok(Ok("3".into())));
    assert!(eval_in(&mut repl, &ask(&format!("{first} (first-type hidden-type)"))).is_err());
    // A module that passes a name on passes its notes on too.
    assert!(matches!(module_in(&mut repl, "between", "(require typed) (provide (all-from-out typed))"), Ok(Ok(_))));
    let text = format!("(require between) {NOTE_OF} (note-of x doc)");
    assert_eq!(eval_in(&mut repl, &text), Ok(Ok("\"text\"".into())));
}

/// Identifiers are still told apart as before.
#[test]
fn notes_do_not_change_which_identifiers_are_the_same() {
    let same = "(define-syntax same? (lambda (stx) (syntax-case stx () [(_ a b) (if (free-identifier=? #'a #'b) #'#t #'#f)])))";
    for (text, result) in [
        ("(define: (f [a Int] [b Int]) (list (same? a a) (same? a b) (same? a car))) (f 1 2)", "(#t #f #f)"),
        ("(define: [x Int] 1) (define: [y Int] 1) (list (same? x x) (same? x y))", "(#t #f)"),
        ("(define: (f [a Int]) (let ((b 1)) (list (same? a b) (let (([a Int] 2)) (same? a a))))) (f 1)", "(#f #t)"),
    ] {
        assert_eq!(eval(&format!("(require scheme/typed) {same} {text}")), result, "{text}");
    }
}

#[test]
fn a_flood_of_notes_ends() {
    let mut repl = arena();
    let many = format!("{}{}{}", "(rg/note (a) ".repeat(5_000), "(define x 1)", ")".repeat(5_000));
    assert!(eval_in(&mut repl, &many).is_ok());
    let mut definitions = String::new();
    for number in 0..3_000 {
        definitions.push_str(&format!("(define z{number} 1) "));
    }
    // Each note goes to each definition. A limit stops that, and the runtime still works.
    let wide = format!("{}(begin {}){}", "(rg/note (a) ".repeat(3_000), definitions, ")".repeat(3_000));
    assert!(matches!(eval_in(&mut repl, &wide), Ok(Err(Fault::OutOfMemory))), "a flood is stopped");
    // Each note copies the list of those after it, so a limit stops this too.
    let one = format!("(define {}x 1)", "#^(a) ".repeat(20_000));
    assert!(matches!(eval_in(&mut repl, &one), Err(_) | Ok(Err(Fault::OutOfMemory))), "a flood on one name is stopped");
    assert_eq!(eval_in(&mut repl, &format!("(define {}x 1) x", "#^(a) ".repeat(500))), Ok(Ok("1".into())));
    let deep = format!("(rg/note (a {}1{}) (define y 1)) y", "(b ".repeat(20_000), ")".repeat(20_000));
    assert_eq!(eval_in(&mut repl, &deep), Ok(Ok("1".into())));
}
