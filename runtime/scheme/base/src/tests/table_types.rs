//! Tests of table types: `define-table-type`, the procedures that make types at run time, and patterns over types. Each program runs on both tiers.

use super::lite::on_both;
use super::modules::module_in;
use super::*;

const POINT: &str = "(define-table-type point (x (y #:mutable)))
                     (define-syntax kind-of (syntax-rules () ((_ e) (guard (c (#t (error-object-kind c))) e))))";

/// Runs `text` after the definition of `point` and of `kind-of`, which gives the kind of the error that an expression raises.
fn point(text: &str) -> String {
    on_both(&format!("{POINT} {text}"))
}

#[test]
fn a_type_defines_its_constructor_and_predicate() {
    assert_eq!(point("(define p (point 1 2)) (list p p.x p.y (point? p) (point? {'x 1 'y 2}) (point? 5) (table? p) (table-type? point-type) (table-type? p))"), "(#(struct:point 1 2) 1 2 #t #f #f #t #t #f)");
    assert_eq!(point("(map point '(1 2) '(3 4))"), "(#(struct:point 1 3) #(struct:point 2 4))");
    assert_eq!(point("(map point? (list (point 1 2) 5))"), "(#t #f)");
    assert_eq!(point("(let ((make point)) (kind-of (make 1)))"), "arity");
    assert_eq!(on_both("(define-table-type none ()) (list (none) (none? (none)))"), "(#(struct:none) #t)");
    assert_eq!(point("point-type"), "#<table-type:point>");
}

#[test]
fn the_keys_of_a_typed_table_are_fixed() {
    assert_eq!(point("(define p (point 1 2)) (set! p.y 5) (table-set! p 'y (+ p.y 1)) p"), "#(struct:point 1 6)");
    let refused = "(define p (point 1 2)) (define (key) (string->symbol \"z\"))
        (list (kind-of (set! p.x 5)) (kind-of (set! p.z 5)) (kind-of (table-set! p (key) 5)) (kind-of (table-delete! p 'y)) (kind-of (table-clear! p))
              (kind-of (table-set-meta! p {})) p)";
    assert_eq!(point(refused), "(immutable no-field no-field immutable immutable immutable #(struct:point 1 2))");
    // An absent key is an error, unless the read has a default.
    let absent = "(define p (point 1 2)) (define (key) (string->symbol \"z\"))
        (list (kind-of p.z) (kind-of (table-ref p 'z)) (kind-of (table-ref p (key))) (table-ref p 'z 7) (table-ref p (key) #nil) (table-has? p 'z) (table-has? p 'x))";
    assert_eq!(point(absent), "(no-field no-field no-field 7 #nil #f #t)");
}

#[test]
fn a_table_without_a_type_gives_nil_for_an_absent_key() {
    let text = "(define-syntax kind-of (syntax-rules () ((_ e) (guard (c (#t (error-object-kind c))) e))))
        (define (key) (string->symbol \"z\"))
        (define t {'a 1}) (define big (make-table)) (for-each (lambda (n) (table-set! big n n)) '(1 2 3))
        (define sealed {'a 1}) (table-seal! sealed)
        (define strict {'a 1}) (table-strict! strict)
        (list t.z (table-ref t 'z) (table-ref t (key)) (table-ref big 9) (table-ref {'a 1} 'z) (table-ref (table) (key)) (table-ref t 'z #f)
              sealed.z (table-ref sealed 'z) (table-ref sealed (key)) (kind-of strict.z) (kind-of (table-ref strict (key))) (table-ref strict 'z 0)
              (let/tbl (a z (w 'w 3)) t (list a z w)))";
    assert_eq!(on_both(text), "(#nil #nil #nil #nil #nil #nil #f #nil #nil #nil no-field no-field 0 (1 #nil 3))");
}

#[test]
fn a_frozen_or_copied_table_keeps_its_type() {
    let text = "(define p (point 1 2)) (define q (table-copy p)) (table-freeze! p) (define half (point 3 4)) (table-freeze! half 'y)
        (list (map point? (list p q half (table-copy p))) (kind-of (set! p.y 5)) (kind-of (set! half.y 5)) (begin (set! q.y 5) q) p.y half.x (table-frozen? p) (table-frozen? q)
              (match p [(point x y) (+ x y)]))";
    assert_eq!(point(text), "((#t #t #t #t) immutable immutable #(struct:point 1 5) 2 3 #t #f 3)");
}

#[test]
fn tables_of_one_type_are_equal_by_their_fields() {
    let text = "(define-table-type other (x (y #:mutable)))
        (define frozen (point 1 2)) (table-freeze! frozen)
        (list (equal? (point 1 2) (point 1 2)) (equal? (point 1 2) (point 1 3)) (equal? (point 1 2) (other 1 2)) (equal? (point 1 2) {'x 1 'y 2}) (equal? {'x 1 'y 2} (point 1 2))
              (equal? (point 1 2) frozen) (eq? (point 1 2) (point 1 2)))";
    assert_eq!(point(text), "(#t #f #f #f #f #t #f)");
}

/// The name is the type then, so that a module can give its own constructor another name. Patterns use the name as before.
#[test]
fn a_type_can_be_without_a_constructor() {
    let mut arena = arena();
    let users = "(provide (table-type-out user) new-user) (define-table-type user (name (age #:mutable)) #:no-constructor)
        (define (new-user name) (if (string? name) (make-typed-table user name 0) (error \"new-user: no name\")))";
    module_in(&mut arena, "users", users).unwrap().unwrap();
    let text = "(require users) (define-syntax kind-of (syntax-rules () ((_ e) (guard (c (#t (error-object-kind c))) e))))
        (define u (new-user \"ann\")) (set! u.age 7)
        (list u (user? u) (match u [(user name age) (list name age)]) (eq? user user-type) (struct-copy user u (age 9)) (kind-of (user \"bob\" 1)) (kind-of (new-user 5)))";
    assert_eq!(module_in(&mut arena, "main", text).unwrap().unwrap(), "(#(struct:user \"ann\" 7) #t (\"ann\" 7) #t #(struct:user \"ann\" 9) not-procedure error)");
}

/// The compiler knows what the constructor and the predicate do, but a call that runs too early still fails.
#[test]
fn a_type_is_not_used_before_its_definition() {
    let define = "(define-table-type early (x y))";
    for used in ["(early 1 2)", "(early? 5)", "((lambda () (early 1 2)))"] {
        assert_eq!(on_both(&format!("(define made {used}) {define} made")), "error: undefined variable", "{used}");
        assert_eq!(on_both(&format!("(define (make) {used}) (define made (make)) {define} made")), "error: undefined variable", "{used}");
    }
    assert_eq!(on_both(&format!("(define (make) (early 1 2)) {define} (make)")), "#(struct:early 1 2)");
    // The call fails before its arguments run, as the call of an ordinary procedure does.
    for define in [define, "(define (early x y) x)"] {
        let text = format!("(define noted 'nothing) (define (note v) (set! noted v) v) (define caught (guard (c (#t #t)) (early (note 1) 2) #f)) {define} (list caught noted)");
        assert_eq!(on_both(&text), "(#t nothing)", "{define}");
    }
}

/// A value that has to be compared by its parts does not end the comparison of the fields after it.
#[test]
fn fields_after_a_nested_value_are_compared() {
    let text = "(define (all . values) (map (lambda (other) (equal? (point (list 1 2) 3) other)) values))
        (define (plain . values) (map (lambda (other) (equal? {'x (list 1 2) 'y 3} other)) values))
        (list (all (point (list 1 2) 3) (point (list 1 2) 4) (point (list 1 3) 3)) (plain {'x (list 1 2) 'y 3} {'x (list 1 2) 'y 4} {'x (list 1 3) 'y 3})
              (equal? (point (point (list 1) 2) 3) (point (point (list 1) 2) 4)) (equal? (point (point (list 1) 2) 3) (point (point (list 1) 4) 3)))";
    assert_eq!(point(text), "((#t #f #f) (#t #f #f) #f #f)");
}

/// Tables of one shape are compared by position and others by key. Both must give what a comparison written in Scheme gives.
#[test]
fn equal_tables_have_the_same_type_and_entries_whatever_their_form() {
    let text = "(define-table-type other (x (y #:mutable)))
        (define (grown . keys) (define t (make-table)) (for-each (lambda (key) (table-set! t key 1)) keys) t)
        (define (without t key) (table-delete! t key) t)
        (define tables
          (list {'x 1 'y 2} (table-freeze! {'x 1 'y 2}) (table-freeze! {'x 1 'y 2} 'x) (table-freeze! (table-freeze! {'x 1 'y 2} 'y)) (table-seal! {'x 1 'y 2}) (table-strict! {'x 1 'y 2})
                {'y 2 'x 1} {'x 1} {'y 2} {'x 1 'y 3} (without {'x 1 'y 2 'z 3} 'z) (without {'x 1 'y 2} 'x) (without {'x 1 'y 2} 'y) (grown 'x 'y) (grown 'x) (without (grown 'x 'y) 'y)
                (table 1 2) (table 1.0 2) (make-table) (without {'x 1} 'x) {'x {'x 1 'y (list 2 \"text\")}} {'x {'x 1 'y (list 2 (string-append \"te\" \"xt\"))}} {'x {'x 1 'y (list 3)}}
                (point 1 2) (table-freeze! (point 1 2)) (table-freeze! (point 1 2) 'y) (point 1 3) (point {'x 1} 2) (point {'x 1} 2) (other 1 2) (table-copy (other 1 2))))
        (define (every? keep? items) (or (null? items) (and (keep? (car items)) (every? keep? (cdr items)))))
        (define (same? a b)
          (and (= (table-length a) (table-length b)) (eq? (point? a) (point? b)) (eq? (other? a) (other? b))
               (every? (lambda (key) (and (table-has? b key) (equal-value? (table-ref a key) (table-ref b key)))) (table-keys a))))
        (define (equal-value? a b) (if (and (table? a) (table? b)) (same? a b) (equal? a b)))
        (define wrong '())
        (define yes 0)
        (for-each (lambda (a) (for-each (lambda (b)
                    (if (equal? a b) (set! yes (+ yes 1)))
                    (if (not (eq? (equal? a b) (same? a b))) (set! wrong (cons (list a b) wrong)))) tables)) tables)
        (list wrong (> yes (length tables)) (< yes 200))";
    assert_eq!(point(text), "(() #t #t)");
}

#[test]
fn a_type_can_be_made_at_run_time() {
    let text = "(define-syntax kind-of (syntax-rules () ((_ e) (guard (c (#t (error-object-kind c))) e))))
        (define pair-type (make-table-type 'two '(a b) '(b))) (define twin (make-table-type 'two '(a b) '(b)))
        (define t (make-typed-table pair-type 1 2)) (set! t.b 3)
        (define m (make-typed-table (make-table-type 'm '(a) '() {'who \"meta\"}) 1))
        (list t (table-of-type? t pair-type) (table-of-type? t twin) (table-of-type? 5 twin) (kind-of (set! t.a 1)) (kind-of (make-typed-table pair-type 1)) (kind-of (make-typed-table pair-type 1 2 3))
              (kind-of (make-typed-table {} 1)) (kind-of (table-of-type? t t)) (table-ref (table-meta m) 'who))";
    assert_eq!(on_both(text), "(#(struct:two 1 3) #t #f #f immutable arity arity wrong-type wrong-type \"meta\")");
    let refused = "(define-syntax kind-of (syntax-rules () ((_ e) (guard (c (#t (error-object-kind c))) e))))
        (define (names count) (let loop ((n 0) (all '())) (if (= n count) all (loop (+ n 1) (cons (string->symbol (string-append \"k\" (number->string n))) all)))))
        (list (table-type? (make-table-type 'most (names 64) (names 64))) (kind-of (make-table-type 'many (names 65) '())) (kind-of (make-table-type 'x '(a a) '())) (kind-of (make-table-type 'x '(a) '(b)))
              (kind-of (make-table-type 'x '(1) '())) (kind-of (make-table-type \"x\" '(a) '())) (kind-of (make-table-type 'x 'a '())) (kind-of (make-table-type 'x '(a) '() 5)))";
    assert_eq!(on_both(refused), "(#t out-of-range out-of-range no-field wrong-type wrong-type wrong-type wrong-type)");
}

#[test]
fn patterns_name_types() {
    let text = "(define-table-type circle (r)) (define-table-type nothing ())
        (define (area s) (match s [(circle r) (* r r)] [(point x 0) (list 'flat x)] [(point x y) (* x y)] [(nothing) 'none] [_ 'other]))
        (list (map area (list (circle 3) (point 4 0) (point 2 5) (nothing) {'r 3} 5)) (match (point 1 2) [(point all ...) all]) (match (list (point 1 2) (point 3 4)) [(list (point x _) ...) x])
              (match (point (circle 1) 2) [(point (circle r) y) (list r y)]))";
    assert_eq!(point(text), "((9 (flat 4) 10 none other other) (1 2) (1 3) (1 2))");
    assert_eq!(error("(define-table-type point (x y)) (match 1 [(point x) x])"), (ExpandErrorKind::BadSyntax, "(point x)"));
    assert_eq!(error("(define (p) 1) (match 1 [(p x) x])"), (ExpandErrorKind::BadSyntax, "(p x)"));
}

#[test]
fn a_type_can_have_a_meta_table() {
    let text = "(define base {'greet (lambda () \"hello\")}) (define-table-type user (name) #:mutable #:meta base)
        (define u (user \"ann\")) (define frozen (user \"bob\")) (table-freeze! frozen) (set! u.name \"eve\")
        (list u.name (eq? (table-meta u) base) (eq? (table-meta frozen) base) ((table-ref (table-meta u) 'greet)))";
    assert_eq!(on_both(text), "(\"eve\" #t #t \"hello\")");
}

#[test]
fn a_malformed_type_is_refused() {
    for (text, place) in [
        ("(define-table-type point)", "(define-table-type point)"),
        ("(define-table-type 5 (x))", "5"),
        ("(define-table-type point x)", "x"),
        ("(define-table-type point ((x #:private)))", "(x #:private)"),
        ("(define-table-type point (x) #:sealed)", "#:sealed"),
        ("(define-table-type point (x) #:meta)", "#:meta"),
        ("(define-table-type point (x) #:no-constructor #:no-constructor)", "#:no-constructor"),
    ] {
        assert_eq!(error(text), (ExpandErrorKind::BadSyntax, place), "{text}");
    }
    assert_eq!(error("(define-table-type point (x x))"), (ExpandErrorKind::Duplicate, "x"));
    assert_eq!(error("(define (f) (define-table-type point (x)) 1)"), (ExpandErrorKind::Definition, "(define-table-type point (x))"));
    assert_eq!(error("(define-table-type point (x)) (set! point 1)").0, ExpandErrorKind::Immutable);
}

#[test]
fn modules_share_types() {
    let mut arena = arena();
    module_in(&mut arena, "lib", "(provide (table-type-out point) shift) (define-table-type point (x (y #:mutable))) (define (shift p) (point (+ p.x 1) p.y))").unwrap().unwrap();
    let text = "(require lib) (define p (shift (point 1 2))) (set! p.y 7) (list p (point? p) (table-of-type? p point-type) (match p [(point x y) (+ x y)]) (map point '(1) '(2)))";
    assert_eq!(module_in(&mut arena, "main", text).unwrap().unwrap(), "(#(struct:point 2 7) #t #t 9 (#(struct:point 1 2)))");
    // The constructor alone brings its fields to a pattern.
    assert_eq!(module_in(&mut arena, "other", "(require (only-in lib point)) (match (point 1 2) [(point x y) (+ x y)])").unwrap().unwrap(), "3");
}

#[test]
fn a_macro_keeps_the_type_that_it_defines_to_itself() {
    let text = "(define-syntax define-box (syntax-rules () ((_ make get) (begin (define-table-type cell (value)) (define (make v) (cell v)) (define (get c) c.value)))))
        (define-box one get-one) (define-box two get-two)
        (list (get-one (one 1)) (get-two (two 2)) (equal? (one 1) (two 1)))";
    assert_eq!(on_both(text), "(1 2 #f)");
}

#[test]
fn a_use_before_the_definition_is_an_error() {
    assert_eq!(eval_in(&mut arena(), "(define p (point 1)) (define-table-type point (x))").unwrap(), Err(Fault::Unbound));
    assert_eq!(on_both("(define (make) (point 1)) (define-table-type point (x)) (make)"), "#(struct:point 1)");
}

#[test]
fn types_that_nothing_uses_are_freed() {
    // Each round makes a type, a table and two sites' worth of lookups. The heap would not hold all of them.
    let text = "(define (read t) t.a) (define (round n) (if (= n 0) 'done (let* ((kind (make-table-type 'k '(a b c d e f g h) '())) (t (make-typed-table kind n 2 3 4 5 6 7 8))) (if (= (read t) n) (round (- n 1)) (list 'wrong n (read t))))))
        (round 60000)";
    assert_eq!(on_both(text), "done");
}
