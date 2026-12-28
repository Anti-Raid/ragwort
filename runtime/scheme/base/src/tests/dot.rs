//! Tests of `rg/dot`: reading and setting keys of tables.

use super::*;

#[test]
fn a_dot_reads_the_keys_of_tables() {
    assert_eq!(eval("(define t {'a 1 'b {'c 2}}) (list (rg/dot t a) (rg/dot t b c))"), "(1 2)");
    // A key that the table does not have reads as #nil. A key that holds #none is there.
    assert_eq!(eval("(define t {'a #none}) (list (rg/dot t a) (rg/dot t missing))"), "(#none #nil)");
    assert_eq!(eval("(define t {'a 1}) (set! (rg/dot t a) 5) (set! (rg/dot t b) 6) (list (rg/dot t a) (rg/dot t b))"), "(5 6)");
    assert_eq!(eval("(define t {'inner {'x 1}}) (set! (rg/dot t inner x) 2) (rg/dot t inner x)"), "2");
    // The object can be any expression.
    assert_eq!(eval("(define (make) {'name \"ann\"}) (rg/dot (make) name)"), "\"ann\"");
}

#[test]
fn a_dot_takes_identifiers_as_names() {
    assert_eq!(error("(rg/dot t)"), (ExpandErrorKind::BadSyntax, "(rg/dot t)"));
    assert_eq!(error("(define t 1) (rg/dot t 2)"), (ExpandErrorKind::BadSyntax, "2"));
}

#[test]
fn a_dot_on_a_table_finds_keys_that_change() {
    let text = "(define t {'a 1}) (define (get) t.b) (define before (get)) (set! t.b 2) (define after (get)) (set! t.b #none) (list before after (get))";
    assert_eq!(eval(text), "(#nil 2 #none)");
}
