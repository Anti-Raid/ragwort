//! Tests of `rg/dot`: reading and setting fields of tables and structs, and private fields.

use super::modules::module_in;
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
fn a_dot_reads_and_sets_the_fields_of_structs() {
    assert_eq!(eval("(struct point (x (y #:mutable))) (define p (point 1 2)) (set! (rg/dot p y) 3) (list (rg/dot p x) (rg/dot p y))"), "(1 3)");
    assert_eq!(eval("(struct point (x y)) (struct point3 point (z)) (define p (point3 1 2 3)) (list (rg/dot p x) (rg/dot p z))"), "(1 3)");
    // Structs and tables mix in one chain.
    assert_eq!(eval("(struct user (profile)) (rg/dot (user {'name \"ann\"}) profile name)"), "\"ann\"");
    assert_eq!(eval_in(&mut arena(), "(struct point (x y)) (set! (rg/dot (point 1 2) x) 5)").unwrap(), Err(Fault::Immutable));
    assert_eq!(eval_in(&mut arena(), "(struct point (x y)) (rg/dot (point 1 2) z)").unwrap(), Err(Fault::NoField));
    assert_eq!(eval_in(&mut arena(), "(rg/dot 5 x)").unwrap(), Err(Fault::WrongType));
}

#[test]
fn a_failed_dot_names_the_object_and_the_field() {
    let text = "(struct point (x y)) (guard (e (#t (list (error-object-kind e) (length (error-object-irritants e)) (cadr (error-object-irritants e))))) (rg/dot (point 1 2) z))";
    assert_eq!(eval(text), "(no-field 3 z)");
}

#[test]
fn a_dot_takes_identifiers_as_names() {
    assert_eq!(error("(rg/dot t)"), (ExpandErrorKind::BadSyntax, "(rg/dot t)"));
    assert_eq!(error("(define t 1) (rg/dot t 2)"), (ExpandErrorKind::BadSyntax, "2"));
}

#[test]
fn private_fields_are_read_only_in_their_module() {
    assert_eq!(eval("(struct user (name (token #:private))) (rg/dot (user \"ann\" \"secret\") token)"), "\"secret\"");
    let mut arena = arena();
    let lib = "(provide (struct-out user) (struct-out admin) make-user make-admin peek)
               (struct user (name (token #:private #:mutable)))
               (struct admin user ((level #:private)))
               (define (make-user name) (user name \"secret\"))
               (define (make-admin name) (admin name \"secret\" 9))
               (define (peek u) (list (rg/dot u token)))";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    let mut eval = |text: &str| module_in(&mut arena, "main", text).unwrap();
    assert_eq!(eval("(require lib) (rg/dot (make-user \"ann\") name)"), Ok("\"ann\"".into()));
    assert_eq!(eval("(require lib) (rg/dot (make-user \"ann\") token)"), Err(Fault::NoField));
    assert_eq!(eval("(require lib) (set! (rg/dot (make-user \"ann\") token) 1)"), Err(Fault::NoField));
    // The module's own procedures still read the field.
    assert_eq!(eval("(require lib) (peek (make-user \"ann\"))"), Ok("(\"secret\")".into()));
    assert_eq!(eval("(require lib) (rg/dot (make-admin \"ann\") level)"), Err(Fault::NoField));
}

#[test]
fn a_subtype_cannot_declare_a_field_of_its_supertypes() {
    assert_eq!(error("(struct a (x)) (struct b a (y x))"), (ExpandErrorKind::InheritedField, "x"));
    assert_eq!(error("(struct a (x)) (struct b a (y)) (struct c b (z (x #:mutable)))"), (ExpandErrorKind::InheritedField, "x"));
    assert_eq!(error("(struct a ((x #:private))) (struct b a (x))"), (ExpandErrorKind::InheritedField, "x"));
    assert_eq!(eval("(struct a (x)) (struct b a (y)) (struct c a (y)) (list (rg/dot (b 1 2) y) (rg/dot (c 1 3) y))"), "(2 3)");
    let mut arena = arena();
    module_in(&mut arena, "lib", "(provide (struct-out a)) (struct a (x y))").unwrap().unwrap();
    let refused = module_in(&mut arena, "main", "(require lib) (struct b a (y))");
    assert!(matches!(refused, Err(Error::Expand(ExpandError { kind: ExpandErrorKind::InheritedField, .. }))), "{refused:?}");
}

#[test]
fn a_struct_with_private_fields_is_provided_without_its_constructor() {
    let mut arena = arena();
    let lib = "(provide (struct-out user) (struct-out point) make-user)
               (struct user (name (token #:private)))
               (struct point (x y))
               (define (make-user name) (user name \"secret\"))";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    // Another module cannot fill in the private field: not with the constructor, not with `struct-copy` and not through a subtype.
    for text in ["(user \"ann\" \"forged\")", "user", "(struct-copy user (make-user \"ann\") [name \"bob\"])"] {
        let refused = module_in(&mut arena, "main", &format!("(require lib) {text}"));
        assert!(matches!(refused, Err(Error::Expand(ExpandError { kind: ExpandErrorKind::NoConstructor, .. }))), "{text}: {refused:?}");
    }
    let subtype = module_in(&mut arena, "main", "(require lib) (struct guest user (visits))");
    assert!(matches!(subtype, Err(Error::Expand(_))), "{subtype:?}");
    // The type test, the public accessors and `match` still work. A struct without private fields keeps its constructor.
    let used = "(require lib) (define u (make-user \"ann\")) (list (user? u) (user-name u) (match u [(user n) n]) (point 1 2))";
    assert_eq!(module_in(&mut arena, "main", used).unwrap(), Ok("(#t \"ann\" \"ann\" #(struct:point 1 2))".into()));
}

#[test]
fn a_dotted_name_reads_as_a_dot() {
    assert_eq!(eval("(define t {'a {'b 1}}) (list t.a.b (rg/dot t a b))"), "(1 1)");
    assert_eq!(eval("(define t {'a {'b 1}}) (set! t.a.b 2) t.a.b"), "2");
    assert_eq!(eval("(struct point (x (y #:mutable))) (define p (point 1 2)) (set! p.y 5) (list p.x p.y)"), "(1 5)");
    // Quoted data is read in the same way. A symbol with a dot is written between bars, so it reads back as itself.
    assert_eq!(eval("'a.b"), "(rg/dot a b)");
    assert_eq!(eval("(list '|a.b| (string->symbol \"x.y\"))"), "(|a.b| |x.y|)");
    assert_eq!(eval("(define (f ...) 1) '..."), "...");
    // An error in a part points at that part.
    assert_eq!(error("(list nope.x)"), (ExpandErrorKind::Unbound, "nope"));
}

#[test]
fn one_dot_reads_many_kinds_of_objects() {
    // The field is at another index in each type, and there are more types than a hint remembers.
    let types = "(struct a (x)) (struct b (y x)) (struct c (y z x)) (struct d (w y z x)) (struct e (v w y z x))";
    let read = "(define (get o) o.x) (define all (list (a 1) (b 0 2) {'x 3} (c 0 0 4) (d 0 0 0 5) (e 0 0 0 0 6) {'y 0 'x 7}))";
    assert_eq!(eval(&format!("{types} {read} (list (map get all) (map get all) (map get (reverse all)))")), "((1 2 3 4 5 6 7) (1 2 3 4 5 6 7) (7 6 5 4 3 2 1))");
    let write = "(struct p ((x #:mutable))) (struct q ((y #:mutable) (x #:mutable)))
                 (define (put! o v) (set! o.x v)) (define all (list (p 0) (q 0 0) {'x 0}))
                 (for-each (lambda (o) (put! o 1)) all) (for-each (lambda (o) (put! o 2)) all)";
    assert_eq!(eval(&format!("{write} (map (lambda (o) o.x) all)")), "(2 2 2)");
    // A write that once succeeded on a mutable field still checks a type whose field is immutable.
    let mixed = "(struct m ((x #:mutable))) (struct i (x)) (define (put! o) (set! o.x 9))";
    assert_eq!(eval_in(&mut arena(), &format!("{mixed} (put! (m 1)) (put! (i 1))")).unwrap(), Err(Fault::Immutable));
}

#[test]
fn a_dot_on_a_table_finds_keys_that_change() {
    let text = "(define t {'a 1}) (define (get) t.b) (define before (get)) (set! t.b 2) (define after (get)) (set! t.b #none) (list before after (get))";
    assert_eq!(eval(text), "(#nil 2 #none)");
}

#[test]
fn private_fields_are_hidden_from_reflection_and_the_printer() {
    let user = "(struct user (name (token #:private) (age #:mutable)))";
    assert_eq!(eval(&format!("{user} (user \"ann\" \"secret\" 3)")), "#(struct:user \"ann\" 3)");
    assert_eq!(eval("(struct key ((secret #:private))) (key 1)"), "#(struct:key)");
    let reflect = format!("{user} (list (struct-fields struct:user) (struct->list (user \"ann\" \"secret\" 3)) (struct-field-mutable? struct:user 1))");
    assert_eq!(eval(&reflect), "((name age) (\"ann\" 3) #t)");
    assert_eq!(eval_in(&mut arena(), &format!("{user} (struct-field-mutable? struct:user 2)")).unwrap(), Err(Fault::OutOfRange));
}

#[test]
fn patterns_outside_the_module_skip_private_fields() {
    let mut arena = arena();
    let lib = "(provide (struct-out user) (struct-out admin) name-of make-user make-admin)
               (struct user (name (token #:private) age))
               (struct admin user ((level #:private) rank))
               (define (make-user name age) (user name \"secret\" age))
               (define (make-admin name age rank) (admin name \"s\" age 9 rank))
               (define (name-of u) (match u [(user n t a) (list n t a)]))";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    let mut eval = |text: &str| module_in(&mut arena, "main", text).unwrap();
    // The defining module's patterns list every field.
    assert_eq!(eval("(require lib) (name-of (make-user \"ann\" 3))"), Ok("(\"ann\" \"secret\" 3)".into()));
    assert_eq!(eval("(require lib) (match (make-user \"ann\" 3) [(user n a) (list n a)])"), Ok("(\"ann\" 3)".into()));
    assert_eq!(eval("(require lib) (match (make-admin \"ann\" 3 2) [(admin n a r) (list n a r)])"), Ok("(\"ann\" 3 2)".into()));
    assert_eq!(eval("(require lib) (match (make-admin \"ann\" 3 2) [(admin n rest ...) (list n rest)])"), Ok("(\"ann\" (3 2))".into()));
}

#[test]
fn a_dot_on_a_known_type_reads_the_same_field() {
    // A test for a type that can have subtypes does not fix the type.
    assert_eq!(eval("(struct a (x)) (struct b a (y)) (define (f v) (if (a? v) v.x 0)) (list (f (a 1)) (f (b 1 2)))"), "(1 1)");
    assert_eq!(eval("(struct s (x) #:sealed) (define (f v) (if (s? v) v.x 0)) (list (f (s 3)) (f 4))"), "(3 0)");
    assert_eq!(eval("(struct p (x (y #:mutable))) (define (f a b) (let ((v (p a b))) (set! v.y (+ v.x v.y)) v.y)) (f 1 2)"), "3");
    let mut arena = arena();
    module_in(&mut arena, "lib", "(provide (struct-out user) make-user) (struct user (name (token #:private))) (define (make-user) (user \"ann\" \"secret\"))").unwrap().unwrap();
    // The type of `u` can be known after inlining, and its private field is still hidden from this module.
    let hidden = module_in(&mut arena, "main", "(require lib) (define (f) (let ((u (make-user))) u.token)) (f)").unwrap();
    assert_eq!(hidden, Err(Fault::NoField));
}

#[test]
fn struct_out_leaves_out_the_procedures_of_private_fields() {
    let mut arena = arena();
    let lib = "(provide (struct-out user) (struct-out shown) set-shown-token! make-user make-shown)
               (struct user (name (token #:private #:mutable)))
               (struct shown ((token #:private #:mutable)))
               (define (make-user name) (user name \"secret\"))
               (define (make-shown) (shown 1))";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    for hidden in ["user-token", "set-user-token!"] {
        let refused = module_in(&mut arena, "main", &format!("(require lib) {hidden}"));
        assert!(matches!(refused, Err(Error::Expand(ExpandError { kind: ExpandErrorKind::Unbound, .. }))), "{hidden}");
    }
    assert_eq!(module_in(&mut arena, "main", "(require lib) (user-name (make-user \"ann\"))").unwrap(), Ok("\"ann\"".into()));
    // A procedure that the module provides by name is exported.
    assert_eq!(module_in(&mut arena, "main", "(require lib) (define s (make-shown)) (set-shown-token! s 2) (struct->list s)").unwrap(), Ok("()".into()));
}
