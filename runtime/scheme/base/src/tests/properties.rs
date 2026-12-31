//! Tests of properties: they change nothing at run time, and `syntax-property` gives macros what the source says about any syntax.

use super::modules::module_in;
use super::*;

/// A macro that gives a property on a name as a datum.
const PROPERTY_OF: &str = "(define-syntax property-of (lambda (stx) (syntax-case stx () [(_ id key) (let ((property (syntax-property #'id (syntax->datum #'key)))) #`(quote #,property))])))";

fn marked(text: &str) -> String {
    eval(&format!("(require scheme/typed) {PROPERTY_OF} {text}"))
}

#[test]
fn properties_do_not_change_what_code_does() {
    for (text, result) in [
        ("#^(a) 5", "5"),
        ("#^(a b) #^(c (d . e)) (+ 1 2)", "3"),
        ("#^(a) (define x 5) x", "5"),
        ("#^(a) (begin (define x 5) (define (f) x)) (f)", "5"),
        ("#^(a) (define-table-type p (x)) (p? (p 1))", "#t"),
        ("#^(a) (define-syntax-rule (m) 7) (m)", "7"),
        ("(define (f) #^(a) (define x 5) #^(b) (set! x 6) #^(c) x) (f)", "6"),
        // A property on a jump, on a tail call and on a call that returns several values.
        ("(let loop ((i 0)) #^(a) (if (< i 100000) #^(b) (loop (+ i 1)) i))", "100000"),
        ("(rg/loop l ((i 0)) #^(a) (if (= i 9) #^(b) (rg/break l i) #^(c) (rg/continue l (+ i 1))))", "9"),
        ("(call-with-values (lambda () #^(a) (values 1 2)) list)", "(1 2)"),
        ("(define (f x) #^(a) (case-lambda ((y) (list x y)) (z z))) ((f 1) 2)", "(1 2)"),
        // Properties on names that a form introduces.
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
        // `~` is an ordinary name, and quoted code has no properties.
        ("(define (~ a b) (- a b)) (~ 5 3)", "2"),
        ("'(#^(k) a #^(k) (a b) #^\"Text.\" 5)", "(a (a b) 5)"),
        ("`(1 #^(k) (a ,(+ 1 1)) #^(k) ,(+ 1 2) #^(k) #(1 2))", "(1 (a 2) 3 #(1 2))"),
        // `rg/property` was a form, and is a name like any other.
        ("(define (rg/property x) x) #^(a) (rg/property 5)", "5"),
        // Nothing evaluates a property.
        ("#^(a (car 5 nope)) 1", "1"),
    ] {
        assert_eq!(eval(text), result, "{text}");
    }
    // A property on a list with a name in it, where the name is meant.
    for text in [
        "(define #^\"Text.\" (f x) x)",
        "(define b 5) (define #^\"Text.\" (f b) 1)",
        "(define #^(a) ((f x) y) x)",
        "(let () (define #^(a) (f x) x) 1)",
        "(lambda (#^(a) [x 1]) 1)",
        "(lambda #^(a) (x) 1)",
        "(define (f #^\"Text.\" [x 1]) 1)",
        "(let ([#^(a) (x) 1]) 1)",
        "(let (#^(a) [x 1]) 1)",
        "(let* (#^(a) [x 1]) 1)",
        "(letrec (#^(a) [x 1]) 1)",
        "(let #^(a) ([x 1]) 1)",
        "(struct p (#^(a) [x #:mutable]))",
        "(struct p #^(a) (x))",
        "(enum e #^(a) (V x))",
        "#`(a #^(k) #,@'())",
    ] {
        assert_eq!(error(text).0, ExpandErrorKind::MisplacedProperty, "{text}");
    }
    // The typed forms take these lists apart, and say the same.
    for text in [
        "(define: #^(a) (f [x Int]) x)",
        "(define: #^(a) [x Int] 1)",
        "(define: (f #^(a) [x Int]) 1)",
        "(define: (f [y Int] #^(a) [x Int 1]) 1)",
        "(lambda #^(a) ([x Int]) 1)",
        "(let (#^(a) ([x Int] 1)) x)",
        "(let #^(a) (([x Int] 1)) x)",
        "(let ((#^(a) [x Int] 1)) x)",
        "(struct: P (#^(a) [x Int]))",
        "(struct: P #^(a) ([x Int]))",
    ] {
        assert_eq!(error(&format!("(require scheme/typed) {text}")).0, ExpandErrorKind::MisplacedProperty, "{text}");
    }
    assert_eq!(error("(list #^(a) (define x 1))").0, ExpandErrorKind::Definition);
}

#[test]
fn macros_see_types() {
    for (text, result) in [
        ("(define: [x Int] 1) (property-of x type)", "Int"),
        ("(define: (f [n Int] [s String]) -> (List Int) '()) (property-of f type)", "(-> (Int String) (List Int))"),
        ("(define: (f [n Int]) -> Any (property-of n type)) (f 1)", "Int"),
        ("(define: (f [n Int] [m String 5]) -> Any (list (property-of n type) (property-of m type))) (f 1)", "(Int String)"),
        ("(define: (f) (let (([a Int?] 1) (b 2)) (list (property-of a type) (property-of b type)))) (f)", "((? Int) #f)"),
        ("(define: (f) (let* (([a Int] 1) ([b (List Int)] '())) (list (property-of a type) (property-of b type)))) (f)", "(Int (List Int))"),
        ("(define: (f) (letrec (([g (-> () Int)] (lambda () 1))) (property-of g type))) (f)", "(-> () Int)"),
        ("(define: (f) (let loop (([i Int] 0)) (property-of i type))) (f)", "Int"),
        ("(define: (f) (define: (g [k Int]) -> Int k) (define: [m Float] 1.0) (list (property-of g type) (property-of m type))) (f)", "((-> (Int) Int) Float)"),
        ("(struct: P ([x Int] [y P? #:mutable])) (list (property-of P fields) (property-of P? fields) (property-of P type))", "(((x Int) (y (? P) #:mutable)) #f #f)"),
        // Only what is written: not a result that is missing, an unannotated variable or code without types.
        ("(define: (f [n Int]) n) (define: y 5) (define z 5) (list (property-of f type) (property-of y type) (property-of z type) (property-of car type))", "(#f #f #f #f)"),
        // The inner variable hides the outer one and its type.
        ("(define: (f [n Int]) -> Any (let ((n 1)) (property-of n type))) (f 1)", "#f"),
    ] {
        assert_eq!(marked(text), result, "{text}");
    }
}

#[test]
fn macros_see_and_leave_properties() {
    for (text, result) in [
        ("#^\"Adds.\" (define (add a b) (+ a b)) (property-of add doc)", "\"Adds.\""),
        ("#^\"Adds.\" (define (add #^\"One.\" a b) (property-of a doc)) (list (property-of add doc) (add 1 2))", "(\"Adds.\" \"One.\")"),
        ("#^\"A point.\" (struct point (x y)) (property-of point doc)", "\"A point.\""),
        ("(define #^\"Five.\" x 5) (define (f . #^(a 1) r) (property-of r a)) (list (property-of x doc) (f))", "(\"Five.\" 1)"),
        ("(enum E (#^\"Text.\" V x) U) (list (property-of E:V doc) (property-of E:U doc))", "(\"Text.\" #f)"),
        ("(define: (f [#^\"One.\" n Int] [#^\"Two.\" m Int 5]) -> Any (list (property-of n doc) (property-of n type) (property-of m doc) (property-of m type))) (f 1 2)", "(\"One.\" Int \"Two.\" Int)"),
        ("#^(pure) (define x 1) (list (property-of x pure) (property-of x other))", "(#t #f)"),
        ("#^(a 1) #^(b 2) (begin (define x 1) (define y 1)) (define z 1) (list (property-of x a) (property-of y b) (property-of z a))", "(1 2 #f)"),
        // The outermost property counts, on a form and on a name.
        ("#^(a 1) #^(a 2) (define #^(a 3) x 1) (define #^(a 4) #^(a 5) y 1) (list (property-of x a) (property-of y a))", "(1 4)"),
        ("(define (f) #^(a 1) #^(a 2) (define #^(a 3) x 1) (property-of x a)) (f)", "1"),
        ("(define (f) #^(a 1) (define x 1) (define y 1) (list (property-of x a) (property-of y a))) (f)", "(1 #f)"),
        ("#^(k v) (struct: P ([x Int])) (list (property-of P k) (property-of P? k) (property-of P fields))", "(v v ((x Int)))"),
        // A macro leaves a property, and another one reads it.
        ("(define-syntax-rule (define/doc text name value) #^(doc text) (define name value)) (define/doc \"five\" x 5) (list x (property-of x doc))", "(5 \"five\")"),
        // A later form can ask about a name that a macro saw before the name had its property.
        ("(define (f) (property-of x a)) #^(a 1) (define x 1) (f)", "1"),
        // The type can go into the code that a macro makes, where its names mean what they meant.
        ("(define-syntax copy-of (lambda (stx) (syntax-case stx () [(_ id) #`(the #,(syntax-property #'id 'type) id)]))) (define: [x Int] 4) (copy-of x)", "4"),
        ("(struct: P ([x Int] [y String])) (define-syntax fields->list (lambda (stx) (syntax-case stx () [(_ type value) (with-syntax ([((name _) ...) (syntax-property #'type 'fields)]) #'(list (table-ref value 'name) ...))])))
          (fields->list P (P 1 \"a\"))", "(1 \"a\")"),
    ] {
        assert_eq!(marked(text), result, "{text}");
    }
    for text in ["(syntax-property 5 'type)", "(syntax-property '(x) 'type)", "(syntax-property #'x 5)"] {
        assert!(uncaught(text).contains("syntax-property: wrong type"), "{text}");
    }
}

/// Any syntax can have properties. A macro sees it as it is without them, and can read them, add some and pass them on.
#[test]
fn any_syntax_core_has_properties() {
    let own = "(define-syntax own (lambda (stx) (syntax-case stx () [(_ x key) (let ((property (syntax-property #'x (syntax->datum #'key)))) #`(quote #,property))])))";
    for (text, result) in [
        ("(list (own #^(a 1) (+ 1 2) a) (own #^(a 1) #(1 2) a) (own #^(a 1) 5 a) (own #^(a 1) \"text\" a) (own #^(a 1) () a))", "(1 1 1 1 1)"),
        ("(list (own #^(a 1) (lambda (x) x) a) (own #^(a 1) 'x a) (own #^(a 1) x.y a) (own #^(a 1) {'k 1} a) (own #^(a 1) #~\"{x}\" a))", "(1 1 1 1 1)"),
        ("(list (own #^(a) (f) a) (own #^(a 1) (f) b) (own (f) a) (own 5 a) (own #^(a 1) #^(a 2) (f) a))", "(#t #f #f #f 1)"),
        // The form has the shape that it has without the property, and its parts keep theirs.
        ("(define-syntax head (lambda (stx) (syntax-case stx () [(_ (f . rest)) #'(quote (f . rest))]))) (head #^(a) (+ 1 2))", "(+ 1 2)"),
        ("(define-syntax-rule (second (a b)) (own b k)) (second #^(j) (1 #^(k 2) (+ 1 2)))", "2"),
        ("(define-syntax-rule (pass x) (own x k)) (pass #^(k 1) (+ 1 2))", "1"),
        ("(define-syntax-rule (pass x) (own #^(k 2) x k)) (pass #^(k 1) (+ 1 2))", "2"),
        ("(define-syntax-rule (pass x) (list (own #^(k 2) x j) (own #^(k 2) (x x) k))) (pass #^(j 1) (+ 1 2))", "(1 2)"),
        ("(define-syntax-rule (pass x ...) (own #^(k (x ...)) #(x ...) k)) (pass 1 (2) 3)", "(1 (2) 3)"),
        // A list that a macro takes apart and builds again loses its property, unless the macro copies it.
        ("(define-syntax again (lambda (stx) (syntax-case stx () [(_ (x ...)) #'(own (x ...) k)]))) (again #^(k 1) (a b))", "#f"),
        ("(define-syntax again (lambda (stx) (syntax-case stx () [(_ (x ...)) #`(own #,(syntax-property #'(x ...) 'k 1) k)]))) (again (a b))", "1"),
        ("(define-syntax again (lambda (stx) (syntax-case stx () [(_ x) #`(own #,(syntax-property (list #'x #'x) 'k 1) k)]))) (again 5)", "error"),
        // A macro reads the properties on its own use, and they go to what it makes.
        ("(define-syntax here (lambda (stx) #`(quote #,(syntax-property stx 'k)))) (list #^(k 1) (here) (here))", "(1 #f)"),
        ("(define-syntax here (lambda (stx) (syntax-case stx () [(_ x) #`(define x '#,(syntax-property stx 'k))]))) #^(k 1) (here x) (list x (own x k))", "(1 1)"),
        ("(define-syntax-rule (def x) (define x 5)) #^(k 1) (def y) (list y (own y k))", "(5 1)"),
        ("(define-syntax-rule (def x) #^(k 2) (define x 5)) #^(k 1) #^(j 3) (def y) (list (own y k) (own y j))", "(1 3)"),
        ("(define (f) (define-syntax-rule (def x) (define x 5)) #^(k 1) (def y) (own y k)) (f)", "1"),
        // The names in a property mean what they mean at the property.
        ("(define-syntax value-of (lambda (stx) (syntax-case stx () [(_ x) (syntax-property #'x 'a)]))) (let ((n 1)) (define-syntax-rule (m x) (let ((n 2)) (value-of x))) (m #^(a n) (+ 1 2)))", "1"),
        ("(define-syntax value-of (lambda (stx) (syntax-case stx () [(_ x) (syntax-property #'x 'a)]))) (let ((n 1)) (define-syntax-rule (m x) (let ((n 2)) (list n (value-of #^(a n) x)))) (m (+ 1 2)))", "(2 2)"),
        // Properties on code that runs, in each kind of place.
        ("(define (f x) #^(a) (if #^(b) (< x 5) #^(c) (f #^(d) (+ x 1)) #^(e) x)) (f 0)", "5"),
        ("(let ((s #^(a) #'#^(k 7) (x y))) (syntax->datum (syntax-property s 'k)))", "7"),
    ] {
        if result == "error" {
            assert!(eval_in(&mut arena(), &format!("{own} {text}")).is_err(), "{text}");
            continue;
        }
        assert_eq!(eval(&format!("{own} {text}")), result, "{text}");
    }
}

#[test]
fn macros_list_and_copy_properties() {
    let own = "(define-syntax own (lambda (stx) (syntax-case stx () [(_ x key) (let ((property (syntax-property #'x (syntax->datum #'key)))) #`(quote #,property))])))
        (define-syntax keys (lambda (stx) (syntax-case stx () [(_ x) #`(quote #,(datum->syntax #'x (syntax-property-symbol-keys #'x)))])))
        (define-syntax again (lambda (stx) (syntax-case stx () [(_ f (x ...)) (syntax-case stx () [(_ _ from) #`(f #,(syntax-copy-properties #'from #'(x ... 0)))])])))
        (define-syntax-rule (ab x) (list (own x a) (own x b) (keys x)))";
    for (text, result) in [
        ("(list (keys (f)) (keys #^(a) (f)) (keys #^(b 1) #^(a 2) #^(b 3) x) (keys #^(a) 5) (keys #^\"Text.\" #(1)))", "(() (a) (b a) (a) (doc))"),
        // Not those on the variable.
        ("(let ([#^(a 1) x 5]) (list (keys x) (own x a)))", "(() 1)"),
        ("(again ab #^(a 1) #^(b) (1 2))", "(1 #t (a b))"),
        ("(again ab #^(a 1) #^(a 2) (1 2))", "(1 #f (a))"),
        // A property whose datum is `#t` still has one, and a copy in front of other properties counts first.
        ("(again ab #^(a #t) (1 2))", "(#t #f (a))"),
        ("(define-syntax m (lambda (stx) (syntax-case stx () [(_ x y) #`(ab #,(syntax-copy-properties #'x #'y))]))) (list (m #^(a 1) f #^(a 2) #^(b 3) g) (m f #^(a 2) g))", "((1 3 (a b)) (2 #f (a)))"),
        // The names in a copied property mean what they meant.
        ("(define-syntax value-of (lambda (stx) (syntax-case stx () [(_ x) (syntax-property #'x 'a)])))
          (let ((n 1)) (define-syntax copied (lambda (stx) (syntax-case stx () [(_ x) #`(let ((n 2)) (value-of #,(syntax-copy-properties #'x #'(+ 1 2))))]))) (copied #^(a n) (f)))", "1"),
        // A macro that makes a definition again keeps its text.
        ("(define-syntax twice (lambda (stx) (syntax-case stx () [(_ form) (syntax-case #'form () [(define (f . xs) e) (syntax-copy-properties #'form #'(define (f . xs) (* 2 e)))])])))
          (twice #^\"Adds one.\" (define (inc n) (+ n 1))) (list (inc 1) (doc-of inc))", "(4 \"Adds one.\")"),
        ("(let loop ((i 0) (stx #'(f))) (if (< i 1000) (loop (+ i 1) (syntax-property stx 'k i)) (syntax->datum (syntax-property (syntax-copy-properties stx #'x) 'k))))", "999"),
    ] {
        assert_eq!(eval(&format!("{own} {text}")), result, "{text}");
    }
    for text in ["(syntax-property-symbol-keys 5)", "(syntax-copy-properties 5 #'x)", "(syntax-copy-properties #'#^(a) x '(1))"] {
        assert!(uncaught(text).contains("wrong type"), "{text}");
    }
}

/// The properties on syntax that a macro of another module makes, and that a macro keeps for later.
#[test]
fn properties_on_syntax_go_between_modules() {
    let mut repl = arena();
    let library = "(provide own marked keep kept) (define-syntax own (lambda (stx) (syntax-case stx () [(_ x key) #`(quote #,(syntax-property #'x (syntax->datum #'key)))])))
        (define-syntax-rule (marked x) (own #^(k (a b)) (x x) k)) (define-for-syntax cell (box #f)) (define-for-syntax (kept) (unbox cell))
        (define-syntax keep (lambda (stx) (syntax-case stx () [(_ x) (begin (set-box! cell #'x) #''kept)])))";
    assert!(matches!(module_in(&mut repl, "lib", library), Ok(Ok(_))));
    assert_eq!(eval_in(&mut repl, "(require lib) (list (marked 1) (own #^(k 2) (f) k))"), Ok(Ok("((a b) 2)".into())));
    let text = "(require lib) (keep #^(k (1 2)) (f #^(j 3) (g))) (define-syntax later (lambda (stx) (syntax-case (kept) () [(f x) #`(quote (#,(syntax-property (kept) 'k) #,(syntax-property #'x 'j)))]))) (later)";
    assert_eq!(eval_in(&mut repl, text), Ok(Ok("((1 2) 3)".into())));
}

#[test]
fn doc_of_gives_the_text_of_a_property() {
    for (text, result) in [
        ("(define (#^\"Adds one.\" inc n) (+ n 1)) (doc-of inc)", "\"Adds one.\""),
        ("#^\"Adds one.\" (define (inc n) (+ n 1)) (list (doc-of inc) (doc-of car))", "(\"Adds one.\" #f)"),
        ("(define (help) (doc-of x)) (define #^\"Five.\" x 5) (help)", "\"Five.\""),
        ("(define-syntax-rule (~ text form) #^(doc text) form) (~ \"Adds one.\" (define (inc n) (+ n 1))) (list (inc 1) (doc-of inc))", "(2 \"Adds one.\")"),
        ("(doc-of #^\"Text.\" (+ 1 2))", "\"Text.\""),
    ] {
        assert_eq!(eval(text), result, "{text}");
    }
}

/// A macro sees a name with properties as a plain name, and can ask the name itself for them.
#[test]
fn macros_see_names_and_not_properties() {
    let own = "(define-syntax own (lambda (stx) (syntax-case stx () [(_ id key) (identifier? #'id) (let ((property (syntax-property #'id (syntax->datum #'key)))) #`(quote #,property))])))";
    for (text, result) in [
        ("(own #^(a 1) x a)", "1"),
        ("(own #^(a) x a)", "#t"),
        ("(own #^(a 1) x b)", "#f"),
        ("(own #^(a 1) #^(a 2) x a)", "1"),
        // The properties on the name come before those on its variable.
        ("(let ([#^(a 1) x 5]) (list (own x a) (own #^(a 2) x a) (own #^(b 2) x a)))", "(1 2 1)"),
        ("(define-syntax-rule (my-lambda (name ...) body) (lambda (name ...) body)) ((my-lambda (#^(a 1) x #^(a 2) y) (list (own x a) (own y a))) 0 0)", "(1 2)"),
        ("(define-syntax-rule (literal? x) (own x a)) (literal? #^(a 1) y)", "1"),
        ("(define-syntax f (lambda (stx) (syntax-case stx (else) [(_ else) #'1] [(_ x) #'2]))) (f #^(a) else)", "1"),
    ] {
        assert_eq!(eval(&format!("{own} {text}")), result, "{text}");
    }
}

/// `#^` in a template, where the property, the name or both can come from pattern variables.
#[test]
fn templates_make_properties() {
    for (text, result) in [
        ("(define-syntax-rule (def text name value) (define #^(doc text) name value)) (def \"five\" x 5) (list x (property-of x doc))", "(5 \"five\")"),
        ("(define-syntax-rule (def name value) (define #^(a 1) name value)) (def x 5) (property-of x a)", "1"),
        // The variable stands for a list.
        ("(define-syntax-rule (m text form) #^(doc text) form) (m \"five\" (define x 5)) (m \"six\" (+ 1 2)) (property-of x doc)", "\"five\""),
        ("(define-syntax-rule (f [name property] ...) (lambda (#^(a property) name ...) (list (property-of name a) ...))) ((f [x 1] [y 2] [z 3]) 0 0 0)", "(1 2 3)"),
        ("(define-syntax-rule (f name property ...) (let ([#^(a (property ...)) name 5]) (property-of name a))) (f x 1 2)", "(1 2)"),
        ("(define-syntax-rule (f key) (let ([#^(key 1) x 5]) (property-of x a))) (f a)", "1"),
        ("(define-syntax-rule (f name) (let ([#^(a 1) #^(b 2) name 5]) (list (property-of name a) (property-of name b)))) (f #^(c) x)", "(1 2)"),
        ("(define-syntax-rule (f name) (let ([#^(b 2) name 5]) (list (property-of name a) (property-of name b)))) (f #^(a 1) x)", "(1 2)"),
        // A name of the template itself.
        ("(define-syntax-rule (f) (let ([#^(a 1) x 5]) (property-of x a))) (f)", "1"),
        ("(define-syntax-rule (f v) (let ([#^(a v) x 5]) (property-of x a))) (f 1)", "1"),
        // The same with the expressions of a `quasisyntax`.
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ name) #`(let ([#^(a #,(+ 1 2)) #,#'name 5]) (property-of name a))]))) (f x)", "3"),
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ form) #`#^(a 1) #^(b #,#'2) #,#'form]))) (f (define x 5)) (list (property-of x a) (property-of x b))", "(1 2)"),
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ name) (with-syntax ([n (syntax-property #'name 'a 1)]) #'(let ([n 5]) (property-of name a)))]))) (f x)", "1"),
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ form) (syntax-property (syntax-property #'form 'a 1) 'b #t)]))) (f (define x 5)) (list (property-of x a) (property-of x b))", "(1 #t)"),
        // The symbols of a datum mean what they mean at the name.
        ("(define-syntax f (lambda (stx) (syntax-case stx () [(_ name) (syntax-property (syntax-property #'name 'a 'car) 'a)]))) ((f x) '(1 2))", "1"),
        ("(define-syntax-rule (f name) #^(a 1) name) (define x 5) (f x)", "5"),
    ] {
        assert_eq!(marked(text), result, "{text}");
    }
    for text in ["(syntax-property #'x 5 1)", "(syntax-property 5 'a 1)", "(syntax-property 'x 'a 1)"] {
        assert!(uncaught(text).contains("syntax-property: wrong type"), "{text}");
    }
    // The template makes a list that is no property.
    assert_eq!(error("(define-syntax-rule (f k ...) (lambda (#^(k ...) x) 1)) (f a b c)").0, ExpandErrorKind::BadSyntax);
}

/// A name in the property on a parameter can be an earlier parameter. In a `let` it is a name around the `let`, as in the values.
#[test]
fn names_in_properties_mean_what_they_mean_there() {
    let value_of = "(define-syntax value-of (lambda (stx) (syntax-case stx () [(_ id) (syntax-property #'id 'a)])))";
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
fn properties_go_with_what_a_module_provides() {
    let mut repl = arena();
    let library = "(require scheme/typed) (provide (properties-out (type doc fields) (rename-out [f g]) x hidden-type P))
        (struct: P ([x Int])) (struct: Secret ([x Int]))
        (define: (f [p P]) -> Int 1) #^\"text\" (define x 1) (define: (hidden-type [s Secret]) -> Int 1)";
    assert!(matches!(module_in(&mut repl, "typed", library), Ok(Ok(_))));
    let ask = |text: &str| format!("(require typed scheme/typed) {PROPERTY_OF} {text}");
    let text = ask("(list (property-of g type) (property-of x doc) (property-of P fields) (property-of hidden-type type))");
    assert_eq!(eval_in(&mut repl, &text), Ok(Ok("((-> (P) Int) \"text\" ((x Int)) (-> (Secret) Int))".into())));
    // The name in a type means the struct of the other module, if that provides it.
    let first = "(define-syntax first-type (lambda (stx) (syntax-case stx () [(_ id) (syntax-case (syntax-property #'id 'type) () [(_ (type) _) #'type])])))";
    assert_eq!(eval_in(&mut repl, &ask(&format!("{first} (let ((P 5)) (table-ref ((first-type g) 3) 'x))"))), Ok(Ok("3".into())));
    assert!(eval_in(&mut repl, &ask(&format!("{first} (first-type hidden-type)"))).is_err());
    // A module that passes a name on passes its properties on too.
    assert!(matches!(module_in(&mut repl, "between", "(require typed) (provide (all-from-out typed))"), Ok(Ok(_))));
    let text = format!("(require between) {PROPERTY_OF} (property-of x doc)");
    assert_eq!(eval_in(&mut repl, &text), Ok(Ok("\"text\"".into())));
}

/// A module drops its properties once it is loaded, except for those that `properties-out` names.
#[test]
fn modules_keep_the_properties_that_they_ask_for() {
    let properties = "(define (#^\"Text.\" #^(type Int) f x) x) (define #^\"More.\" g 1) (struct #^\"A type.\" p (x)) (define-syntax-rule (m) 1)";
    for (provide, result) in [
        ("(provide f g p)", "(#f #f #f #f)"),
        ("(provide (properties-out (doc) f g p))", "(\"Text.\" #f \"More.\" \"A type.\")"),
        ("(provide (properties-out (doc) f) g p)", "(\"Text.\" #f #f #f)"),
        ("(provide (properties-out (type) f g) p)", "(#f Int #f #f)"),
        ("(provide (properties-out (doc type other) f) (properties-out (other) g) p)", "(\"Text.\" Int #f #f)"),
        ("(provide (properties-out (doc) (properties-out (type) f) g) p)", "(\"Text.\" Int \"More.\" #f)"),
        ("(provide (properties-out (doc) (all-defined-out)))", "(\"Text.\" #f \"More.\" \"A type.\")"),
        ("(provide (properties-out (doc) (except-out (all-defined-out) g)) (rename-out (g g)))", "(\"Text.\" #f #f \"A type.\")"),
        ("(provide (properties-out (doc) (table-type-out p)) f g)", "(#f #f #f \"A type.\")"),
        ("(provide (properties-out (doc) f m) g p)", "(\"Text.\" #f #f #f)"),
    ] {
        let mut repl = arena();
        assert_eq!(module_in(&mut repl, "lib", &format!("{provide} {properties} (list (f 1) g)")), Ok(Ok("(1 1)".into())), "{provide}");
        let ask = "(list (property-of f doc) (property-of f type) (doc-of g) (doc-of p))";
        assert_eq!(eval_in(&mut repl, &format!("(require lib) {PROPERTY_OF} {ask}")), Ok(Ok(result.into())), "{provide}");
        // A module that passes the names on passes on what there is.
        assert!(matches!(module_in(&mut repl, "between", "(require lib) (provide (all-from-out lib))"), Ok(Ok(_))));
        assert_eq!(eval_in(&mut repl, &format!("(require between) {PROPERTY_OF} {ask}")), Ok(Ok(result.into())), "{provide}");
    }
    for provide in ["(provide (properties-out))", "(provide (properties-out (doc)))", "(provide (properties-out () x))", "(provide (properties-out doc x))", "(provide (properties-out (5) x))", "(provide (except-out (properties-out (doc) x y) y))"] {
        assert_eq!(error(&format!("{provide} (define x 1) (define y 2)")).0, ExpandErrorKind::BadSyntax, "{provide}");
    }
    assert_eq!(error("(provide (properties-out (doc) z)) (define x 1)").0, ExpandErrorKind::NotDefined);
}

/// A kept property is plain data, and becomes the syntax again that it was.
#[test]
fn kept_properties_mean_what_they_meant() {
    let mut repl = arena();
    let library = "(provide (properties-out (a) empty one text vector dotted deep quoted nothing name) five (rename-out (inner outer)) same?)
        (define five 5) (define inner 6) (define private 7) (define-syntax-rule (twice x) (* 2 x)) (define-syntax-rule (same? x y) (free-identifier=? #'x #'y))
        (define #^(a) empty 1) (define #^(a 1.5) one 1) (define #^(a \"text\") text 1) (define #^(a #(1 b (c))) vector 1) (define #^(a (b . c)) dotted 1)
        (define #^(a (if #t (list five inner private (twice five) (let ((five 1)) five)) 0)) deep 1) (define #^(a '(x #\\y #:z ())) quoted 1) (define #^(a #t) nothing 1) (define #^(a five) name 1)";
    assert!(matches!(module_in(&mut repl, "lib", library), Ok(Ok(_))));
    let value_of = "(define-syntax value-of (lambda (stx) (syntax-case stx () [(_ id) (syntax-property #'id 'a)])))";
    for (text, result) in [
        ("(list (property-of empty a) (property-of one a) (property-of text a) (property-of vector a) (property-of dotted a) (property-of nothing a))", "(#t 1.5 \"text\" #(1 b (c)) (b . c) #t)"),
        ("(property-of deep a)", "(if #t (list five inner private (twice five) (let ((five 1)) five)) 0)"),
        // The name is that of the library, whatever it is here.
        ("(let ((five 50) (inner 60) (list +)) (value-of name))", "5"),
        ("(value-of quoted)", "(x #\\y #:z ())"),
        // A name that the library does not bind is the same as that name elsewhere.
        ("(define-syntax first-of (lambda (stx) (syntax-case stx () [(_ id other) (syntax-case (syntax-property #'id 'a) () [(x . _) #`(quote #,(free-identifier=? #'x #'other))])])))
          (list (first-of dotted b) (first-of dotted c) (first-of deep if) (first-of deep b) (let ((b 1)) (first-of dotted b)))", "(#t #f #t #f #f)"),
        ("(define-syntax same-name (lambda (stx) (syntax-case stx () [(_ id other) #`(quote #,(free-identifier=? (syntax-property #'id 'a) #'other))]))) (list (same-name name five) (same-name name six))", "(#t #f)"),
        ("(define-syntax kind (lambda (stx) (syntax-case stx () [(_ id) #`(quote #,(list (syntax? (syntax-property #'id 'a)) (length (syntax-property-symbol-keys #'id))))]))) (kind deep)", "(#t 0)"),
        ("(length (let loop ((i 0) (all '())) (if (< i 100) (loop (+ i 1) (cons (syntax-property #'deep 'a) all)) all)))", "100"),
    ] {
        assert_eq!(eval_in(&mut repl, &format!("(require lib) {PROPERTY_OF} {value_of} {text}")), Ok(Ok(result.into())), "{text}");
    }
}

/// Identifiers are still told apart as before.
#[test]
fn properties_do_not_change_which_identifiers_are_the_same() {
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
fn a_flood_of_properties_ends() {
    let mut repl = arena();
    let many = format!("{}{}{}", "#^(a) ".repeat(500), "(define x 1)", "");
    assert!(eval_in(&mut repl, &many).is_ok());
    let mut definitions = String::new();
    for number in 0..3_000 {
        definitions.push_str(&format!("(define z{number} 1) "));
    }
    // Each property goes to each definition. A limit stops that, and the runtime still works.
    let wide = format!("{}(begin {})", "#^(a) ".repeat(500), definitions);
    assert!(matches!(eval_in(&mut repl, &wide), Ok(Err(Fault::OutOfMemory))), "a flood is stopped");
    // Each property copies the list of those after it, so a limit stops this too.
    let one = format!("(define {}x 1)", "#^(a) ".repeat(20_000));
    assert!(matches!(eval_in(&mut repl, &one), Err(_) | Ok(Err(Fault::OutOfMemory))), "a flood on one name is stopped");
    assert_eq!(eval_in(&mut repl, &format!("(define {}x 1) x", "#^(a) ".repeat(500))), Ok(Ok("1".into())));
    let deep = format!("#^(a {}1{}) (define y 1) y", "(b ".repeat(20_000), ")".repeat(20_000));
    assert_eq!(eval_in(&mut repl, &deep), Ok(Ok("1".into())));
}
