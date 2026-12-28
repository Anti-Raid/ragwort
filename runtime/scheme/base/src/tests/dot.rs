//! Tests of dotted names, which the reader writes as calls of `table-ref`: reading and setting keys of tables.

use super::*;

#[test]
fn a_dot_reads_the_keys_of_tables() {
    assert_eq!(eval("(define t {'a 1 'b {'c 2}}) (list t.a t.b.c)"), "(1 2)");
    // A key that the table does not have reads as #nil. A key that holds #none is there.
    assert_eq!(eval("(define t {'a #none}) (list t.a t.missing)"), "(#none #nil)");
    assert_eq!(eval("(define t {'a 1}) (set! t.a 5) (set! t.b 6) (list t.a t.b)"), "(5 6)");
    assert_eq!(eval("(define t {'inner {'x 1}}) (set! t.inner.x 2) t.inner.x"), "2");
}

#[test]
fn a_dot_does_not_depend_on_the_names_of_the_module() {
    assert_eq!(eval("(define (table-ref t key) 'other) (define t {'a 1}) (set! t.a (+ t.a 1)) (let ((table-set! 5)) (list t.a (table-ref t 'a)))"), "(2 other)");
}

#[test]
fn a_dot_works_in_macros() {
    let text = "(define-syntax bump! (syntax-rules () ((_ place) (set! place (+ place 1))))) (define-syntax name-of (syntax-rules () ((_ x) x.name)))
        (define t {'n {'m 1} 'name \"ann\"}) (bump! t.n.m) (list t.n.m (name-of t))";
    assert_eq!(eval(text), "(2 \"ann\")");
}

#[test]
fn set_takes_a_read_of_one_key() {
    // The reader writes the first form for `t.a`.
    assert_eq!(eval("(define t {'a 1}) (set! (rg/intr table-ref t 'a) 2) t.a"), "2");
    assert_eq!(error("(define t {'a 1}) (set! (rg/intr table-ref t 'a 0) 2)").0, ExpandErrorKind::BadSyntax);
    assert_eq!(error("(define t (vector 1)) (set! (rg/intr vector-ref t 0) 2)").0, ExpandErrorKind::BadSyntax);
    assert_eq!(error("(define t {'a 1}) (set! (table-ref t 'a) 2)").0, ExpandErrorKind::BadSyntax);
    assert_eq!(error("(define (f x y z) x) (define t {'a 1}) (set! (f table-ref t 'a) 2)").0, ExpandErrorKind::BadSyntax);
}

#[test]
fn a_dot_on_a_table_finds_keys_that_change() {
    let text = "(define t {'a 1}) (define (get) t.b) (define before (get)) (set! t.b 2) (define after (get)) (set! t.b #none) (list before after (get))";
    assert_eq!(eval(text), "(#nil 2 #none)");
}

#[test]
fn a_dotted_name_cannot_be_bound() {
    let forms = [
        "(define a.b 1)", "(define (a.b x) x)", "(define ((a.b x) y) x)", "(let () (define a.b 1) 5)", "(define (f a.b) 1)", "(lambda a.b 1)", "(lambda (x a.b) 1)", "(lambda ((x 1) a.b) 1)",
        "(define-table-type a.b (x))", "(struct p (a.b))", "(enum a.b C)", "(enum E a.b)", "(enum E (a.b x))", "(enum E (C a.b))",
    ];
    for text in forms {
        assert_eq!(error(text), (ExpandErrorKind::DottedName, "a.b"), "{text}");
    }
    assert_eq!(ExpandErrorKind::DottedName.to_string(), "a name cannot contain a dot");
    // Four parameters are no dotted name.
    assert_eq!(eval("(define (f intr table-ref a [b 4]) (list intr table-ref a b)) (f 1 2 3)"), "(1 2 3 4)");
}
