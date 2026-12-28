//! Tests of `struct`, `enum`, `struct-copy` and `define-datatype`, which are forms over table types. The programs run on both tiers.

use super::lite::on_both;
use super::modules::module_in;
use super::*;
use crate::ExpandErrorKind::{BadSyntax, Definition, Duplicate, Immutable, MissingVariant, Unbound};
use module::WarningKind::{CapitalizedVariable, UncheckedMatch, UnreachableClause};

const SHAPES: &str = "(enum Shape (Circle radius) (Rect width height) Empty)
                      (define-syntax kind-of (syntax-rules () ((_ e) (guard (c (#t (error-object-kind c))) e))))";

/// Runs `text` after the definition of `Shape` and of `kind-of`, which gives the kind of the error that an expression raises.
fn shapes(text: &str) -> String {
    on_both(&format!("{SHAPES} {text}"))
}

/// Returns why `text` does not expand after the definition of `Shape`.
fn refused(text: &str) -> (ExpandErrorKind, String) {
    let text = format!("{SHAPES} {text}");
    let (kind, place) = error(&text);
    (kind, place.to_string())
}

/// Returns the warnings for `text` after the definition of `Shape`.
fn warned(text: &str) -> Vec<(module::WarningKind, String)> {
    warnings_of(&format!("{SHAPES} {text}"))
}

/// The error kind of a `match` that has no clause for `names`.
fn missing(names: &str) -> ExpandErrorKind {
    MissingVariant { missing: names.into() }
}

#[test]
fn a_struct_is_a_table_type() {
    let text = "(struct point (x (y #:mutable))) (define p (point 1 2)) (set! p.y 5)
                (list p p.x (point? p) (table-of-type? p point-type) (match p [(point x y) (+ x y)]))";
    assert_eq!(on_both(text), "(#(struct:point 1 5) 1 #t #t 6)");
    assert_eq!(error("(struct point (x)) (point-x (point 1))"), (Unbound, "point-x"));
    assert_eq!(error("(struct point (x)) (struct more point (y))"), (BadSyntax, "point"));
}

#[test]
fn struct_copy_replaces_the_fields_that_are_given() {
    let text = "(struct point (x (y #:mutable) z)) (define p (point 1 2 3)) (define-syntax kind-of (syntax-rules () ((_ e) (guard (c (#t (error-object-kind c))) e))))
                (define q (struct-copy point p (z 9) (x 7)))
                (list q p (point? q) (struct-copy point p) (eq? (struct-copy point p) p) (kind-of (struct-copy point 5 (x 1))) (kind-of (struct-copy point {'x 1 'y 2 'z 3} (x 1) (y 2) (z 3))))";
    assert_eq!(on_both(text), "(#(struct:point 7 2 9) #(struct:point 1 2 3) #t #(struct:point 1 2 3) #f wrong-type wrong-type)");
    // The source comes first, then the values in the order in which they are written, each once.
    let order = "(struct point (x y)) (define log '()) (define (note v) (set! log (cons v log)) v)
                 (define q (struct-copy point (begin (note 'source) (point 1 2)) (y (note 'y)) (x (note 'x)))) (list q (reverse log))";
    assert_eq!(on_both(order), "(#(struct:point x y) (source y x))");
    let point = "(struct point (x y)) (define p (point 1 2))";
    assert_eq!(error(&format!("{point} (struct-copy point p (z 1))")), (BadSyntax, "z"));
    assert_eq!(error(&format!("{point} (struct-copy point p (x 1) (x 2))")), (Duplicate, "x"));
    assert_eq!(error(&format!("{point} (struct-copy p p (x 1))")), (BadSyntax, "p"));
    assert_eq!(refused("(struct-copy Shape (Shape:Circle 1))"), (BadSyntax, "Shape".into()));
    assert_eq!(refused("(struct-copy Shape:Empty Shape:Empty)"), (BadSyntax, "Shape:Empty".into()));
    assert_eq!(shapes("(struct-copy Shape:Rect (Shape:Rect 1 2) (height 5))"), "(Shape:Rect 1 5)");
}

#[test]
fn enums_make_variants_that_match_by_name() {
    let area = "(define (area s) (match s [(Shape:Circle r) (* 3 r r)] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))";
    assert_eq!(shapes(&format!("{area} (list (area (Shape:Circle 2)) (area (Shape:Rect 2 5)) (area Shape:Empty))")), "(12 10 0)");
    assert_eq!(shapes("(list (Shape:Circle 1) Shape:Empty (Shape:Rect \"a\" #\\b))"), "((Shape:Circle 1) Shape:Empty (Shape:Rect \"a\" #\\b))");
    let checks = "(define c (Shape:Circle 7)) (list (Shape? Shape:Empty) (Shape? c) (Shape? 5) (Shape? {'radius 1}) (Shape:Circle? c) (Shape:Rect? c) c.radius (equal? c (Shape:Circle 7)) (Shape:Empty? Shape:Empty))";
    assert_eq!(shapes(checks), "(#t #t #f #f #t #f 7 #t #t)");
    // `(Shape:Empty)` matches the variant too, and `(var Name)` binds a variable.
    assert_eq!(shapes("(list (match Shape:Empty [(Shape:Empty) 1] [_ 2]) (match 5 [(var Thing) Thing]))"), "(1 5)");
    // An `or` of variants covers them all.
    assert_eq!(shapes("(match (Shape:Rect 1 2) [(or (Shape:Circle _) (Shape:Rect _ _)) 'round-or-flat] [Shape:Empty 'none])"), "round-or-flat");
    // A variant's fields are immutable, and its names are bound for good.
    assert_eq!(shapes("(define c (Shape:Circle 1)) (list (kind-of (set! c.radius 2)) (kind-of (table-set! Shape:Empty 'x 1)) (kind-of Shape:Empty.x))"), "(immutable no-field no-field)");
    for name in ["Shape", "Shape?", "Shape:Empty", "Shape:Circle", "Shape:Circle?", "Shape:Circle-type"] {
        assert_eq!(refused(&format!("(set! {name} 1)")), (Immutable, name.into()));
    }
    // Only the names with the enum's prefix are defined.
    assert_eq!(refused("(Circle 1)"), (Unbound, "Circle".into()));
    assert_eq!(refused("Empty"), (Unbound, "Empty".into()));
}

#[test]
fn an_enum_is_a_type_without_tables_of_its_own() {
    let text = "(define frozen (Shape:Circle 1)) (table-freeze! frozen)
                (define (is v kind) (table-of-type? v kind))
                (list Shape Shape:Circle-type (table-type? Shape) (table-type? Shape:Empty) (map (lambda (v) (is v Shape)) (list (Shape:Rect 1 2) Shape:Empty frozen (table-copy Shape:Empty) {} Shape))
                      (is Shape:Empty Shape:Empty-type) (is Shape:Empty Shape:Circle-type) (is frozen Shape:Circle-type) (kind-of (make-typed-table Shape)) (let ((make make-typed-table)) (kind-of (make Shape))))";
    assert_eq!(shapes(text), "(#<table-type:Shape> #<table-type:Shape:Circle> #t #f (#t #t #t #t #f #f) #t #f #t wrong-type wrong-type)");
    // Two enums share nothing, also with the same names.
    let other = "(define-syntax make (syntax-rules () ((_ is one) (begin (enum Shape Empty) (define (is v) (Shape? v)) (define one Shape:Empty))))) (make first? first) (make second? second)
                 (list (first? first) (first? second) (second? second) (equal? first second) (equal? first first))";
    assert_eq!(on_both(other), "(#t #f #t #f #t)");
}

#[test]
fn an_enum_can_have_a_meta_table() {
    let text = "(define runs 0) (define base {'name \"shape\"}) (enum Shape (Circle radius) Empty #:meta (begin (set! runs (+ runs 1)) base))
                (list runs (eq? (table-meta (Shape:Circle 1)) base) (eq? (table-meta Shape:Empty) base))";
    assert_eq!(on_both(text), "(1 #t #t)");
}

#[test]
fn matches_over_enums_pick_clauses_by_variant() {
    // Clauses of one variant are tried in order. When they all fail, the clauses after the variants are tried.
    let describe = "(define (describe s) (match s
        [(Shape:Circle 0) 'dot]
        [(Shape:Rect w h) #:when (= w h) 'square]
        [(Shape:Circle r) (=> next) (if (> r 9) (next) 'circle)]
        [(Shape:Rect _ _) 'rect]
        [Shape:Empty 'empty]
        [(Shape:Circle _) 'big]
        [5 'five]
        [_ 'other]))";
    let all = "(list (Shape:Circle 0) (Shape:Circle 3) (Shape:Circle 10) (Shape:Rect 2 2) (Shape:Rect 2 3) Shape:Empty 5 'x (vector 1))";
    assert_eq!(shapes(&format!("{describe} (map describe {all})")), "(dot circle big square rect empty five other other)");
    let late = "(define (late s) (match s [(Shape:Circle _) 'circle] [(Shape:Rect _ _) 'rect] [Shape:Empty 'empty] [5 'five] [(Shape:Circle 1) 'late] [_ 'other]))";
    assert_eq!(shapes(&format!("{late} (map late (list (Shape:Circle 1) Shape:Empty 5 #f))")), "(circle empty five other)");
    // A value that is not of the enum, and no clause after the variants, is a match error.
    assert_eq!(shapes("(rg/guard e (match 5 [(Shape:Circle _) 1] [(Shape:Rect _ _) 2] [Shape:Empty 3]) e)"), r#"#<error "match: no matching clause for" 5>"#);
    // A variant known while the code is compiled picks its clauses. An arm knows the variant, so a match inside it does too.
    let known = "(list (match (Shape:Circle 3) [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0])
                       (match (Shape:Rect 2 5) [(Shape:Circle r) r] [(Shape:Rect w h) #:when (> w h) w] [Shape:Empty 0] [_ 'other])
                       (let ([s (Shape:Rect 4 1)]) (match s [(Shape:Circle r) r] [(Shape:Rect w h) (match s [(Shape:Rect _ h) h] [_ 'no])] [Shape:Empty 0])))";
    assert_eq!(shapes(known), "(3 other 1)");
}

/// Returns an enum `Big` with the variants `V0`, `V1` and so on. Each third one has no field, and the others one or two.
fn big(count: usize) -> String {
    let mut text = "(enum Big".to_string();
    for number in 0..count {
        text.push_str(&match number % 3 {
            0 => format!(" V{number}"),
            1 => format!(" (V{number} x)"),
            _ => format!(" (V{number} x y)"),
        });
    }
    text + ")"
}

/// Returns the pattern of variant `number` of [`big`], and an expression that makes one. The fields have the number as their sum.
fn big_variant(number: usize) -> (String, String, &'static str) {
    match number % 3 {
        0 => (format!("Big:V{number}"), format!("Big:V{number}"), "0"),
        1 => (format!("(Big:V{number} a)"), format!("(Big:V{number} {number})"), "a"),
        _ => (format!("(Big:V{number} a b)"), format!("(Big:V{number} {} 1)", number - 1), "(+ a b)"),
    }
}

#[test]
fn a_match_jumps_to_the_clause_of_each_variant() {
    // The clauses are in another order than the variants. All of them, the last few and every tenth: a table that is full, one with gaps, and too many gaps.
    for (count, clauses) in [(5, (0..5).rev().collect::<Vec<_>>()), (200, (0..200).rev().collect()), (60, vec![59, 7, 58]), (200, vec![199, 7, 198]), (200, (0..200).step_by(10).collect())] {
        let (mut text, mut lists, mut expected) = (big(count), String::new(), Vec::new());
        text.push_str(" (define (f v) (match v");
        for &number in &clauses {
            let (pattern, _, sum) = big_variant(number);
            text.push_str(&format!(" [{pattern} (list {number} {sum})]"));
        }
        text.push_str(" [_ 'other]))");
        for number in 0..count {
            let (_, value, _) = big_variant(number);
            // One call with an argument for each value would need more registers than a function has on the lite tier.
            lists.push_str(&format!(" (define pair{number} (list {value} (table-freeze! (table-copy {value}))))"));
            let result = if !clauses.contains(&number) {
                "other".to_string()
            } else if number % 3 == 0 {
                format!("({number} 0)")
            } else {
                format!("({number} {number})")
            };
            expected.extend([result.clone(), result]);
        }
        let mut all = "'()".to_string();
        for number in (0..count).step_by(20).rev() {
            let pairs: Vec<_> = (number..count.min(number + 20)).map(|number| format!("pair{number}")).collect();
            all = format!("(append {} {all})", pairs.join(" "));
        }
        let expected = format!("(({}) (other other other other other))", expected.join(" "));
        assert_eq!(on_both(&format!("(enum Other A B C (D x)) {text} {lists} (list (map f {all}) (map f (list Other:A Other:C (Other:D 1) {{'x 1}} 5)))")), expected);
    }
}

#[test]
fn a_variant_has_a_number() {
    // With the enum as a constant, and with one that the compiler does not know.
    let text = "(define samples (list (Shape:Circle 1) (Shape:Rect 1 2) Shape:Empty (table-freeze! (Shape:Rect 1 2)) {} 5 Shape))
                (define (all kind) (map (lambda (v) (variant-index v kind)) samples))
                (list (map (lambda (v) (variant-index v Shape)) samples) (all Shape) (let ((s (Shape:Rect 1 2))) (variant-index s Shape)))";
    assert_eq!(shapes(text), "((0 1 2 1 #f #f #f) (0 1 2 1 #f #f #f) 1)");
    // Only an enum has variants: a type of another kind is an error, for any value.
    let text = "(define-table-type point (x))
                (define (index v kind) (variant-index v kind))
                (list (kind-of (index (Shape:Circle 1) Shape:Circle-type)) (kind-of (variant-index (Shape:Circle 1) Shape:Circle-type)) (kind-of (let ((s (Shape:Circle 1))) (variant-index s Shape:Circle-type)))
                      (kind-of (index (point 1) point-type)) (kind-of (variant-index 5 point-type)) (kind-of (index 5 5)) (kind-of (variant-index 5 5)))";
    assert_eq!(shapes(text), "(wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type)");
}

/// The names of the variants are their types, and still work in patterns, in `struct-copy` and in other modules.
#[test]
fn an_enum_can_be_without_constructors() {
    for options in ["#:no-constructor #:meta base", "#:meta base #:no-constructor"] {
        let text = format!("(define base {{'who 'base}}) (enum Exp (Num n) (Add l r) Nil {options})
            (define (num n) (rg/intr make-typed-table Exp:Num n)) (define (add l r) (make-typed-table Exp:Add-type l r))
            (define (sum e) (match e [(Exp:Num n) n] [(Exp:Add l r) (+ (sum l) (sum r))] [Exp:Nil 0]))
            (list (sum (add (num 1) (add (num 2) Exp:Nil))) (eq? Exp:Num Exp:Num-type) (Exp:Num? (num 1)) (variant-index (add 1 2) Exp) (struct-copy Exp:Num (num 1) (n 5))
                  (table-ref (table-meta (num 1)) 'who) (kind-of (Exp:Num 1)) (kind-of ((car (list Exp:Add)) 1 2)) (map table-type? (list Exp:Num Exp:Add Exp:Nil)))");
        assert_eq!(shapes(&text), "(3 #t #t 1 (Exp:Num 5) base not-procedure not-procedure (#t #t #f))", "{options}");
    }
}

/// Checks that a `match` with `clauses` is refused because it has no clause for `names`.
fn misses(clauses: &str, names: &str) {
    let form = format!("(match s {clauses})");
    assert_eq!(refused(&format!("(define (f s) {form})")), (missing(names), form));
}

#[test]
fn a_match_over_an_enum_must_cover_every_variant() {
    misses("[(Shape:Circle r) r] [Shape:Empty 0]", "`Shape:Rect`");
    misses("[Shape:Empty 0]", "`Shape:Circle`, `Shape:Rect`");
    // A clause whose sub-patterns can fail, or that has a guard, does not cover its variant.
    misses("[(Shape:Circle 0) 0] [(Shape:Rect w h) w] [Shape:Empty 0]", "`Shape:Circle`");
    // A variable that appears twice is a test of equality.
    misses("[(Shape:Circle r) r] [(Shape:Rect x x) x] [Shape:Empty 0]", "`Shape:Rect`");
    misses("[(Shape:Circle r) #:when (> r 0) r] [(Shape:Rect w h) w] [Shape:Empty 0]", "`Shape:Circle`");
    // A refined `and` covers its variant only partly, as `(Shape:Circle 0)` does.
    misses("[(and (Shape:Circle r) (? positive?)) r] [(Shape:Rect w h) w] [Shape:Empty 0]", "`Shape:Circle`");
    misses("[(and (Shape:Circle x) x) x] [(Shape:Rect w h) w] [Shape:Empty 0]", "`Shape:Circle`");
    // `(and p ...)` covers what its one pattern of variants covers, and `(Shape)` covers every variant.
    assert_eq!(shapes("(define (f s) (match s [(and c (Shape:Circle r)) c] [(Shape:Rect w h) w] [Shape:Empty 0])) (f (Shape:Circle 2))"), "(Shape:Circle 2)");
    assert_eq!(shapes("(define (f s) (match s [(Shape:Circle r) r] [(Shape) 0])) (list (f Shape:Empty) (f (Shape:Rect 1 2)))"), "(0 0)");
    // Each alternative of an `or` binds its variables afresh.
    assert_eq!(shapes("(define (f s) (match s [(or (Shape:Circle r) (Shape:Rect r _)) r] [Shape:Empty 0])) (f (Shape:Rect 4 5))"), "4");
    let refined = "(match s [(and (Shape:Circle r) (app (lambda (c) c.radius) (? positive?))) r] [(Shape:Circle _) 0] [(Shape:Rect w h) w] [Shape:Empty 0])";
    assert_eq!(shapes(&format!("(define (f s) {refined}) (list (f (Shape:Circle 2)) (f (Shape:Circle -2)))")), "(2 0)");
}

#[test]
fn a_match_over_more_than_one_enum_is_not_checked() {
    let literal = "(match s [(Shape:Circle r) r] [5 5] [Shape:Empty 0])";
    assert_eq!(warned(&format!("(define (f s) {literal})")), [(UncheckedMatch, literal.to_string())]);
    let other = "(enum Light Red Green)";
    let mixed = "(match s [(Shape:Circle r) r] [Light:Red 0])";
    assert_eq!(warned(&format!("{other} (define (f s) {mixed})")), [(UncheckedMatch, mixed.to_string())]);
    // A match over every variant of one enum and some of another misses the others.
    let two = "(match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0] [Light:Red 1])";
    assert_eq!(warned(&format!("{other} (define (f s) {two})")), [(UncheckedMatch, two.to_string())]);
    let both = "(match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0] [Light:Red 1] [Light:Green 2])";
    assert_eq!(warned(&format!("{other} (define (f s) {both})")), []);
    // No warning when the variant clauses handle every variant, or a clause matches every value.
    assert_eq!(warned("(define (f s) (match s [(Shape:Circle r) r] [5 5] [(Shape:Rect w h) w] [Shape:Empty 0]))"), []);
    assert_eq!(warned("(define (f s) (match s [(Shape:Circle r) r] [5 5] [_ 0]))"), []);
    assert_eq!(shapes("(define (f s) (match s [(Shape:Circle 0) 0] [_ 1])) (f Shape:Empty)"), "1");
    assert_eq!(shapes("(define (f s) (match s [(Shape:Circle r) r] [5 5] [Shape:Empty 0])) (f 5)"), "5");
    assert_eq!(shapes("(define (f s) (match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0] [x x])) (f 5)"), "5");
}

#[test]
fn enum_declarations_are_checked() {
    for (text, place) in [
        ("(enum Nothing)", "(enum Nothing)"),
        ("(enum 5 A)", "5"),
        ("(enum Shape (Circle 5))", "5"),
        ("(enum Shape (Circle (r number?)))", "(r number?)"),
        ("(enum Shape ())", "()"),
        ("(enum Shape A #:fold-const)", "#:fold-const"),
        ("(enum Shape A #:meta)", "#:meta"),
        ("(enum Shape A #:no-constructor #:no-constructor)", "#:no-constructor"),
        ("(enum Shape A #:no-constructor B)", "B"),
        ("(enum Shape A #:meta 1 B)", "B"),
    ] {
        assert_eq!(error(text), (BadSyntax, place), "{text}");
    }
    assert_eq!(error("(enum Twice A (A x))"), (Duplicate, "A"));
    assert_eq!(error("(enum Pair (P x x))"), (Duplicate, "x"));
    assert_eq!(error("(define (f) (enum Inner A) 1)"), (Definition, "(enum Inner A)"));
    assert_eq!(eval_in(&mut arena(), "(define e Shape:Empty) (enum Shape Empty)").unwrap(), Err(Fault::Unbound));
    assert_eq!(on_both("(define (make) (list Shape:Empty (Shape:Circle 1) (Shape? 1))) (enum Shape Empty (Circle r)) (make)"), "(Shape:Empty (Shape:Circle 1) #f)");
}

#[test]
fn capitalized_pattern_variables_are_reported() {
    // A misspelled variant binds a variable, which matches everything.
    let misspelled = [(CapitalizedVariable, "Shape:Emty".to_string()), (UnreachableClause, "[(Shape:Circle r) r]".to_string())];
    assert_eq!(warned("(define (f s) (match s [Shape:Emty 0] [(Shape:Circle r) r]))"), misspelled);
    assert_eq!(warned("(define (f s) (match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0]))"), []);
    assert_eq!(warned("(define (f s) (match s [(var Name) Name]))"), []);
    assert_eq!(warned("(define (f s) (match s [(list X X) X] [_ 0]))"), [(CapitalizedVariable, "X".to_string())]);
}

#[test]
fn unit_variants_work_in_repeated_patterns() {
    // `Shape:Empty ...` matches each element, not the whole list.
    assert_eq!(shapes("(list (match (list Shape:Empty Shape:Empty) [(list Shape:Empty ...) 'all-empty] [_ 'other]) (match (list Shape:Empty 1) [(list Shape:Empty ...) 'all-empty] [_ 'other]))"), "(all-empty other)");
    let pair = "(enum Pair (Two first second))";
    assert_eq!(shapes(&format!("{pair} (list (match (Pair:Two Shape:Empty Shape:Empty) [(Pair:Two Shape:Empty ...) 'both] [_ 'no]) (match (Pair:Two Shape:Empty 1) [(Pair:Two Shape:Empty ...) 'both] [_ 'no]))")), "(both no)");
    assert_eq!(warned(&format!("{pair} (define (f p) (match p [(Pair:Two X ...) X]))")), [(CapitalizedVariable, "X".to_string())]);
}

#[test]
fn enums_are_used_across_modules() {
    let mut arena = arena();
    module_in(&mut arena, "shapes", "(provide (table-type-out Shape)) (enum Shape (Circle radius) (Rect width height) Empty)").unwrap().unwrap();
    let area = "(define (area s) (match s [(Shape:Circle r) (* 3 r r)] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))";
    let user = format!("(require shapes) {area} (list (area (Shape:Circle 2)) (area (Shape:Rect 2 5)) (area Shape:Empty) (Shape? Shape:Empty) (Shape:Rect? 1) (table-type? Shape:Rect-type))");
    assert_eq!(module_in(&mut arena, "user", &user).unwrap().unwrap(), "(12 10 0 #t #f #t)");
    // A match over the variants of an enum from another module must handle each of them, also if the module sees only one of them.
    for (name, partial, names) in [
        ("partial", "(require shapes) (define (f s) (match s [(Shape:Circle r) r] [Shape:Empty 0]))", "`Shape:Rect`"),
        ("only", "(require (only-in shapes Shape:Circle)) (define (f s) (match s [(Shape:Circle r) r]))", "`Shape:Rect`, `Shape:Empty`"),
    ] {
        let found = module_in(&mut arena, name, partial);
        assert!(matches!(&found, Err(Error::Expand(e)) if e.kind == missing(names)), "{found:?}");
    }
    // `table-type-out` of a variant provides that one alone.
    module_in(&mut arena, "one", "(provide (table-type-out Light:Red)) (enum Light Red Green)").unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "one-user", "(require one) (list Light:Red (Light:Red? Light:Red))").unwrap().unwrap(), "(Light:Red #t)");
    let hidden = module_in(&mut arena, "hidden", "(require one) Light:Green");
    assert!(matches!(&hidden, Err(Error::Expand(e)) if e.kind == Unbound), "{hidden:?}");
    // A macro that expands to an enum works in another module. The names come from the use.
    module_in(&mut arena, "macros", "(define-syntax two-sided (syntax-rules () ((_ name a b) (enum name a b)))) (provide two-sided)").unwrap().unwrap();
    let used = "(require macros) (two-sided Coin Heads Tails) (define (flip c) (match c [Coin:Heads Coin:Tails] [Coin:Tails Coin:Heads])) (eq? (flip Coin:Heads) Coin:Tails)";
    assert_eq!(module_in(&mut arena, "macro-user", used).unwrap().unwrap(), "#t");
}

#[test]
fn define_datatype_is_an_enum_with_checked_fields() {
    let expression = "(define-datatype expression expression?
                        (var-exp (id symbol?))
                        (lambda-exp (id symbol?) (body expression?))
                        (app-exp (rator expression?) (rand expression?))
                        (empty-exp))
                      (define (show e)
                        (cases expression e
                          (var-exp (id) id)
                          (lambda-exp (id body) (list 'lambda id (show body)))
                          (app-exp (rator rand) (list (show rator) (show rand)))
                          (empty-exp () 'empty)))
                      (define (count-vars e)
                        (cases expression e
                          (var-exp (id) 1)
                          (lambda-exp (id body) (count-vars body))
                          (else 0)))
                      (define e (app-exp (lambda-exp 'x (var-exp 'x)) (empty-exp)))
                      (define (try thunk) (guard (err (#t (cons (error-object-message err) (error-object-irritants err)))) (thunk)))";
    assert_eq!(on_both(&format!("{expression} (list (show e) (count-vars e) (count-vars (lambda-exp 'y (var-exp 'y))))")), "(((lambda x x) empty) 0 1)");
    assert_eq!(on_both(&format!("{expression} (list (expression? e) (expression? 5) (map expression? (list (var-exp 'a) 'a)))")), "(#t #f (#t #f))");
    // Each constructor checks its fields. The type is the enum, whose variants have the enum's names too.
    let checked = format!("{expression} (define v (var-exp 'a)) (list (try (lambda () (var-exp 5))) (try (lambda () (lambda-exp 'x 'no))) (expression:var-exp? v) v.id)");
    assert_eq!(on_both(&checked), "((\"var-exp.id: value rejected by field check\" 5) (\"lambda-exp.body: value rejected by field check\" no) #t a)");
    // The enum has no constructor that would skip the checks.
    assert_eq!(on_both(&format!("{expression} (list (table-type? expression:var-exp) (guard (c (#t (error-object-kind c))) (expression:var-exp 5)))")), "(#t not-procedure)");
    // The predicate can have a name of its own.
    assert_eq!(on_both("(define-datatype tree is-tree (leaf (v number?)) (node (l is-tree) (r is-tree))) (list (is-tree (node (leaf 1) (leaf 2))) (is-tree 5) (tree? (leaf 1)))"), "(#t #f #t)");
    // A `cases` without a clause for a variant is reported where it is written, as a `match` is.
    let partial = "(define-datatype shape shape? (circle (r number?)) (dot)) (define (f s) (cases shape s (circle (r) r)))";
    assert_eq!(error(partial), (missing("`shape:dot`"), "(cases shape s (circle (r) r))"));
    assert_eq!(error("(define-datatype shape shape? (circle (r number?))) (cases shape 1 (circle r 1))").0, BadSyntax);
}
