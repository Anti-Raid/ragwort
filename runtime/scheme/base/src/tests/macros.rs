use super::*;

#[test]
fn syntax_rules_macros_are_hygienic() {
    // A variable that a macro binds does not capture an identifier of the macro's input. An identifier that the macro's template introduces
    // refers to the binding that it had where the macro was defined.
    let swap = "(define-syntax swap! (syntax-rules () ((_ a b) (let ((tmp a)) (set! a b) (set! b tmp)))))
                (define tmp 1) (define y 2) (swap! tmp y) (list tmp y)";
    assert_eq!(eval(swap), "(2 1)");
    let or = "(define-syntax my-or (syntax-rules () ((_) #f) ((_ e) e) ((_ e r ...) (let ((t e)) (if t t (my-or r ...))))))
              (list (let ((t 5) (if list)) (my-or #f t)) (my-or) (my-or #f #f 3))";
    assert_eq!(eval(or), "(5 #f 3)");
    // A top-level definition that a macro introduces is private to the macro's output. It is distinct from a definition of the same name in the code.
    let hidden = "(define-syntax def-hidden (syntax-rules () ((_ get) (begin (define secret 42) (define (get) secret)))))
                  (def-hidden get-it) (define secret 1) (list (get-it) secret)";
    assert_eq!(eval(hidden), "(42 1)");
}

#[test]
fn patterns_take_ellipses_tails_vectors_and_literals() {
    let text = "(define-syntax my-let* (syntax-rules ()
                  ((_ () body ...) (let () body ...))
                  ((_ ((x v) rest ...) body ...) (let ((x v)) (my-let* (rest ...) body ...)))))
                (define-syntax flat (syntax-rules () ((_ (a ...) ...) '(a ... ...))))
                (define-syntax table (syntax-rules () ((_ (k v ...) ...) '((k v ...) ...))))
                (define-syntax each (syntax-rules () ((_ x (y ...)) '((x y) ...))))
                (define-syntax ends (syntax-rules () ((_ a ... z) '(z a ...))))
                (define-syntax rest (syntax-rules () ((_ a . r) 'r)))
                (define-syntax vec (syntax-rules () ((_ #(a ...) b) (+ b a ...))))
                (define-syntax arrow (syntax-rules (=>) ((_ a => b) (list a b)) ((_ . _) 'other)))
                (list (my-let* ((a 1) (b (+ a 1))) (* a b))
                      (flat (1 2) (3) ())
                      (table (a 1 2) (b))
                      (each a (1 2))
                      (ends 1 2 3)
                      (rest 1 2 3)
                      (vec #(1 2 3) 10)
                      (arrow 1 => 2)
                      (let ((=> 0)) (arrow 1 => 2)))";
    assert_eq!(eval(text), "(2 (1 2 3) ((a 1 2) (b)) ((a 1) (a 2)) (3 1 2) (2 3) 16 (1 2) other)");
}

#[test]
fn macros_define_and_nest() {
    // A macro that defines a macro. `(... ...)` in its template stands for an ellipsis of the macro that it defines.
    let text = "(define-syntax def-const (syntax-rules () ((_ name v) (define-syntax name (syntax-rules () ((_) v))))))
                (define-syntax def-lister (syntax-rules () ((_ name) (define-syntax name (syntax-rules () ((_ x (... ...)) (list x (... ...))))))))
                (define-syntax define-two (syntax-rules () ((_ a b v) (begin (define a v) (define b v)))))
                (def-const five 5) (def-lister lst) (define-two p q 7)
                (define (f) (define-two r s 1) (define-syntax twice (syntax-rules () ((_ e) (+ e e)))) (twice (+ r s)))
                (list (five) (lst 1 2 3) p q (f))";
    assert_eq!(eval(text), "(5 (1 2 3) 7 7 4)");
    let local = "(define-syntax m (syntax-rules () ((_) 'outer)))
                 (list (let-syntax ((m (syntax-rules () ((_) (list 'inner (m)))))) (m))
                       (letrec-syntax ((my-and (syntax-rules () ((_) #t) ((_ e) e) ((_ e r ...) (if e (my-and r ...) #f)))))
                         (my-and 1 2 3))
                       (let-syntax ((double (syntax-rules () ((_ x) (* x 2))))) (define y (double 4)) y))";
    assert_eq!(eval(local), "((inner outer) 3 8)");
}

#[test]
fn syntax_case_transformers_run_as_they_expand() {
    let text = "(define-syntax aif
                  (lambda (stx)
                    (syntax-case stx ()
                      ((k test then else)
                       (with-syntax ((it (datum->syntax #'k 'it)))
                         #'(let ((it test)) (if it then else)))))))
                (define-syntax kind (lambda (stx) (syntax-case stx () ((_ x) (identifier? #'x) #''id) ((_ x) #''other))))
                (define-syntax same? (lambda (stx) (syntax-case stx () ((_ a b) (if (free-identifier=? #'a #'b) #''yes #''no)))))
                (define-syntax count-args (lambda (stx) (syntax-case stx () ((_ x ...) (datum->syntax stx (length (syntax->list #'(x ...))))))))
                (define-syntax quoted (lambda (stx) (syntax-case stx () ((_ x) (datum->syntax #'x (list 'quote (syntax->datum #'x)))))))
                (define-syntax values-of (lambda (stx)
                  (syntax-case stx ()
                    ((_ e ...) (with-syntax (((t ...) (generate-temporaries #'(e ...)))) #'(let ((t e) ...) (list t ...)))))))
                (define-syntax answer (lambda (stx) #'42))
                (list (aif (memv 2 '(1 2 3)) (car it) 'none)
                      (kind a) (kind 1)
                      (same? car car) (same? car cdr) (let ((car 1)) (same? car car)) (same? else else)
                      (count-args a b c)
                      (quoted (a b))
                      (values-of 1 2 3)
                      (+ answer 1))";
    assert_eq!(eval(text), "(2 id other yes no yes yes 3 (a b) (1 2 3) 43)");
    let ids = "(define-syntax ids (lambda (stx)
                 (syntax-case stx ()
                   ((_ a b) (if (bound-identifier=? #'a #'b) #''same #''apart)))))
               (list (ids x x) (ids x y))";
    assert_eq!(eval(ids), "(same apart)");
}

#[test]
fn syntax_objects_are_values() {
    let text = "(list (syntax->datum #'(a (b . c) #(d e))) (identifier? #'x) (identifier? #'(x)) (syntax? 1)
                      (bound-identifier=? #'x #'x) (syntax-e #'5) (syntax->datum (datum->syntax #f '(p q))))";
    assert_eq!(eval(text), "((a (b . c) #(d e)) #t #f #f #t 5 (p q))");
    assert_eq!(eval("(list #'(a 1) (lambda () 1))"), "(#<syntax (a 1)> #<procedure>)");
}

#[test]
fn syntax_procedures_run_outside_macros() {
    // Each temporary has a scope of its own. It has the name of its list element if the element is an identifier.
    let temporaries = "(let ((ts (generate-temporaries #'(a 1))) (us (generate-temporaries '(a))))
                         (list (map syntax->datum ts) (syntax->datum (car us)) (map identifier? ts)
                               (bound-identifier=? (car ts) (car ts)) (bound-identifier=? (car ts) (car us))
                               (bound-identifier=? (car ts) #'a)))";
    assert_eq!(eval(temporaries), "((a t) t (#t #t) #t #f #f)");
    // A syntax violation is an error of kind `syntax`. Its irritants are the form and the subform.
    let violation = "(guard (e (#t (list (error-object-kind e) (error-object-message e) (map syntax->datum (error-object-irritants e)))))
                       (syntax-violation 'who \"no good\" #'(x y) #'y))";
    assert_eq!(eval(violation), "(syntax \"no good\" ((x y) y))");
}

#[test]
fn syntax_case_runs_outside_macros() {
    let text = "(define (parts stx)
                  (syntax-case stx (to)
                    ((a to b) (list 'range (syntax->datum #'a) (syntax->datum #'b)))
                    ((x (y ...) ...) (syntax->datum #'((y ... x) ...)))
                    (#(v ...) (length (syntax->list #'(v ...))))
                    (_ 'other)))
                (list (parts #'(1 to 2)) (parts #'(k (1 2) (3))) (parts #'#(a b c)) (parts #'(1 2)) (parts 5))";
    assert_eq!(eval(text), "((range 1 2) ((1 2 k) (3 k)) 3 other other)");
    // If no clause matches, `syntax-case` raises a syntax error whose irritant is its input.
    let none = "(guard (e (#t (list (error-object-kind e) (syntax->datum (car (error-object-irritants e))))))
                  (syntax-case #'(a b) () ((x) 'one)))";
    assert_eq!(eval(none), "(syntax (a b))");
    // A template also raises a syntax error if one ellipsis repeats variables whose matches have different lengths.
    let uneven = "(define (zip stx) (syntax-case stx () (((a ...) (b ...)) #'((a b) ...))))
                  (list (syntax->datum (zip #'((1 2) (3 4)))) (guard (e (#t (error-object-kind e))) (zip #'((1 2) (3)))))";
    assert_eq!(eval(uneven), "(((1 3) (2 4)) syntax)");
}

#[test]
fn free_identifiers_are_the_same_if_they_refer_to_the_same_binding() {
    // `quote-syntax` returns its argument as syntax, unchanged. A pattern variable in it is not replaced by its match.
    let quoted = "(define-syntax q (lambda (stx) (syntax-case stx () ((_ x) (list (quote-syntax quote) (list #'x (quote-syntax x)))))))
                  (list (q a) (syntax->datum (quote-syntax (b #(c)))) (identifier? (quote-syntax d)))";
    assert_eq!(eval(quoted), "((a x) (b #(c)) #t)");
    let runtime = "(list (free-identifier=? #'car #'car) (free-identifier=? #'car #'cdr) (free-identifier=? (let ((car 1)) (quote-syntax car)) #'car)
                         (free-identifier=? (datum->syntax #'car 'car) #'car) (free-identifier=? #'nowhere #'nowhere))";
    // Syntax quoted at run time loses the scopes of the local bindings around it, as in Racket: the local `car` is the module's.
    assert_eq!(eval(runtime), "(#t #f #t #t #t)");
    // An identifier in a template refers to the module's definition of its name, even if the definition comes after the template.
    let later = "(define-syntax to? (lambda (stx) (syntax-case stx () ((_ x) (if (free-identifier=? #'x #'to) #''yes #''no)))))
                 (define-syntax range (lambda (stx) (syntax-case stx (to) ((_ a to b) #''(a b)) ((_ . _) #''bad))))
                 (define to 1)
                 (list (to? to) (let ((to 2)) (to? to)) (range 1 to 2) (let ((to 2)) (range 1 to 2)))";
    assert_eq!(eval(later), "(yes no (1 2) bad)");
    let mut arena = arena();
    assert_eq!(eval_in(&mut arena, "(define (a-car) #'car) (define (a-mine) #'mine) (define mine 1)"), Ok(Ok("#<void>".into())));
    let across = "(list (free-identifier=? (a-car) #'car) (let ((car 1)) (free-identifier=? (a-car) #'car)) (free-identifier=? (a-mine) #'mine))";
    // The `#'car` inside the `let` is the module's `car` too, as syntax quoted at run time has no local scopes.
    assert_eq!(eval_in(&mut arena, across), Ok(Ok("(#t #t #t)".into())));
}

#[test]
fn transformers_can_catch_syntax_violations() {
    let text = "(define-syntax m (lambda (stx) (guard (e ((error-object? e) #''caught)) (syntax-violation 'm \"no\" stx))))
                (m)";
    assert_eq!(eval(text), "caught");
}

#[test]
fn syntax_from_an_earlier_load_keeps_its_scopes() {
    let mut arena = arena();
    assert_eq!(eval_in(&mut arena, "(define (an-x) #'x) (define (a-car) #'car)"), Ok(Ok("#<void>".into())));
    // Each load's top level is a scope of its own, as each module's is.
    assert_eq!(eval_in(&mut arena, "(list (bound-identifier=? (an-x) (an-x)) (bound-identifier=? (an-x) #'x))"), Ok(Ok("(#t #f)".into())));
    // A transformer can put the identifier from the earlier load into its output. The identifier still refers to the binding it had in that load.
    let using = "(define-syntax first (lambda (stx) (syntax-case stx () ((_ e) (list (a-car) #'e)))))
                 (let ((car cdr)) (first '(1 2)))";
    assert_eq!(eval_in(&mut arena, using), Ok(Ok("1".into())));
}

#[test]
fn macro_mistakes_point_at_themselves() {
    assert_eq!(error("(define-syntax two (syntax-rules () ((_ a b) a))) (two 1)"), (BadSyntax, "(two 1)"));
    let violation = "(define-syntax bad (lambda (stx) (syntax-case stx () ((_ x) (syntax-violation 'bad \"no\" stx #'x))))) (bad oops)";
    assert_eq!(error(violation), (BadSyntax, "oops"));
    assert_eq!(error("(define-syntax boom (lambda (stx) (car 1))) (boom)"), (Transformer, "(boom)"));
    assert_eq!(error("(define-syntax sym (lambda (stx) 'x)) (sym)"), (BadSyntax, "(sym)"));
    assert_eq!(error("(let ((x 1)) (define-syntax m (lambda (s) x)) (m))"), (Phase, "(lambda (s) x)"));
    assert_eq!(error("(define-syntax e (syntax-rules () ((_ a ...) a)))"), (BadSyntax, "a"));
    assert_eq!(error("(define-syntax e (syntax-rules () ((_ a) (a ...))))"), (BadSyntax, "a"));
    assert_eq!(error("(define-syntax d (syntax-rules () ((_ x x) x)))"), (Duplicate, "x"));
    assert_eq!(error("(define-syntax p (lambda (s) (syntax-case s () ((_ x) x))))"), (BadSyntax, "x"));
    assert_eq!(error("(define-syntax two-dots (syntax-rules () ((_ a ... b ...) 1)))"), (BadSyntax, "(_ a ... b ...)"));
    assert_eq!(error("(define-syntax zip (syntax-rules () ((_ (a ...) (b ...)) '((a b) ...)))) (zip (1 2) (3))"), (BadSyntax, "(zip (1 2) (3))"));
    // A macro that expands to a use of itself stops when its expansions fill the arena. This holds at the top level
    // and inside an expression.
    assert_eq!(eval_in(&mut arena(), "(define-syntax loop (syntax-rules () ((_) (loop)))) (loop)"), Ok(Err(Fault::OutOfMemory)));
    assert_eq!(eval_in(&mut arena(), "(define-syntax loop (syntax-rules () ((_) (+ 1 (loop))))) (loop)"), Ok(Err(Fault::OutOfMemory)));
    // A transformer that runs forever runs out of fuel. On wasm, macros spend the fuel of the load.
    assert_eq!(eval_in(&mut arena(), "(define-syntax spin (lambda (s) (let f () (f)))) (spin)"), Ok(Err(Fault::OutOfFuel)));
}

#[test]
fn define_syntax_rule_defines_a_macro_with_one_rule() {
    let swap = "(define-syntax-rule (swap! a b) (let ((tmp a)) (set! a b) (set! b tmp))) (define tmp 1) (define y 2) (swap! tmp y) (list tmp y)";
    assert_eq!(eval(swap), "(2 1)");
    let parts = "(define-syntax-rule (unless* test body ...) (if test #f (begin body ...))) (define-syntax-rule (rest a . r) 'r) (define-syntax-rule (five) 5)
                 (list (unless* #f 1 2) (rest 1 2 3) (five))";
    assert_eq!(eval(parts), "(2 (2 3) 5)");
    // It can stand in a body, in the output of a macro and in another module, and its macro can use itself.
    let nested = "(define (f x) (define-syntax-rule (twice e) (+ e e)) (twice x))
                  (define-syntax-rule (define-constant name value) (define-syntax-rule (name) value)) (define-constant seven 7)
                  (list (f 4) (seven))";
    assert_eq!(eval(nested), "(8 7)");
    let mut arena = arena();
    modules::module_in(&mut arena, "lib", "(provide double) (define (add a b) (+ a b)) (define-syntax-rule (double e) (add e e))").unwrap().unwrap();
    assert_eq!(modules::module_in(&mut arena, "main", "(require lib) (double 4)").unwrap().unwrap(), "8");
    assert_eq!(error("(define-syntax-rule (two a b) a) (two 1)"), (BadSyntax, "(two 1)"));
    assert_eq!(error("(define-syntax-rule two 1)"), (BadSyntax, "two"));
    assert_eq!(error("(define-syntax-rule (1 a) a)"), (BadSyntax, "(1 a)"));
    assert_eq!(error("(define-syntax-rule (two a))"), (BadSyntax, "(define-syntax-rule (two a))"));
}

#[test]
fn compile_time_definitions_are_for_transformers() {
    // A `define-for-syntax` procedure is one that transformers call. Several macros can share it.
    let shared = "(define-for-syntax (twice items) (map (lambda (item) (* 2 item)) items))
                  (define-syntax doubled (lambda (stx) (syntax-case stx () ((_ n ...) (datum->syntax stx (list 'quote (twice (syntax->datum #'(n ...)))))))))
                  (define-syntax doubled-twice (lambda (stx) (syntax-case stx () ((_ n ...) (datum->syntax stx (list 'quote (twice (twice (syntax->datum #'(n ...))))))))))
                  (list (doubled 1 2 3) (doubled-twice 1 2))";
    assert_eq!(eval(shared), "((2 4 6) (4 8))");
    // A compile-time variable can be assigned. The transformers of a load run in the order of their uses.
    let counter = "(define-for-syntax count 10)
                   (define-syntax next (lambda (stx) (set! count (+ count 1)) (datum->syntax stx count)))
                   (list (next) (next) (let-syntax ((peek (lambda (stx) (datum->syntax stx count)))) (peek)))";
    assert_eq!(eval(counter), "(11 12 12)");
    // The definitions of a `begin-for-syntax` see each other, and its expressions run during expansion.
    let group = "(begin-for-syntax
                   (define (even-count? n) (if (= n 0) #t (odd-count? (- n 1))))
                   (define (odd-count? n) (if (= n 0) #f (even-count? (- n 1))))
                   (define seen 0)
                   (set! seen (+ seen 5)))
                 (define-syntax even-args? (lambda (stx) (syntax-case stx () ((_ a ...) (datum->syntax stx (even-count? (length (syntax->datum #'(a ...)))))))))
                 (define-syntax seen-so-far (lambda (stx) (datum->syntax stx seen)))
                 (list (even-args? a b) (even-args? a) (seen-so-far))";
    assert_eq!(eval(group), "(#t #f 5)");
    // A compile-time procedure can build the output with templates, and a later definition can use an earlier one.
    let templates = "(define-for-syntax (pair-of stx) (syntax-case stx () ((_ a) #'(cons a a))))
                     (define-for-syntax (nested stx) (pair-of stx))
                     (define-syntax dup (lambda (stx) (nested stx)))
                     (dup 4)";
    assert_eq!(eval(templates), "(4 . 4)");
}

#[test]
fn compile_time_bindings_do_not_exist_at_run_time() {
    assert_eq!(error("(define-for-syntax (twice x) (* 2 x)) (twice 4)"), (ForSyntax, "twice"));
    assert_eq!(error("(define-for-syntax count 0) (define (f) count)"), (ForSyntax, "count"));
    assert_eq!(error("(define-for-syntax count 0) (set! count 1)"), (ForSyntax, "count"));
    // A template that names a compile-time variable gives run-time code, which can't use it.
    assert_eq!(error("(define-for-syntax (twice x) (* 2 x)) (define-syntax m (lambda (stx) #'(twice 4))) (m)"), (ForSyntax, "twice"));
    // Compile-time code runs before the module's variables are defined, as a transformer does.
    assert_eq!(error("(define base 1) (define-for-syntax (f) base)"), (Transformer, "(define-for-syntax (f) base)"));
    assert_eq!(error("(define-for-syntax (boom) (car 1)) (begin-for-syntax (boom))"), (Transformer, "(boom)"));
    // The forms belong to the top level.
    assert_eq!(error("(let () (define-for-syntax x 1) 2)"), (Definition, "(define-for-syntax x 1)"));
    assert_eq!(error("(define (f) (begin-for-syntax (define x 1)) 2)"), (Definition, "(begin-for-syntax (define x 1))"));
    assert_eq!(error("(begin-for-syntax (define-syntax m (lambda (stx) stx)))"), (Definition, "(define-syntax m (lambda (stx) stx))"));
}

/// The identifiers that one transformer writes are the same identifiers in its output, wherever in the transformer they are written:
/// in the template, in an escape of a `quasisyntax`, in a `let` around the `syntax-case`, or in a helper's argument. Racket's
/// `quote-syntax` prunes the scopes of the transformer's own binding forms for this, and R6RS has no such scopes.
#[test]
fn identifiers_that_one_transformer_writes_bind_each_other() {
    let shapes = [
        "#`(let ((t v)) (+ #,#'t 1))",
        "(let ((tt #'t)) #`(let ((t v)) (+ #,tt 1)))",
        "((lambda () (define tt #'t) #`(let ((t v)) (+ #,tt 1))))",
        "#`(let ((t v)) #,(add #'t))",
    ];
    for shape in shapes {
        let text = format!(
            "(define-for-syntax (add t) #`(+ #,t 1))
             (define-syntax m (lambda (stx) (syntax-case stx () ((_ v) {shape}))))
             (m 41)"
        );
        assert_eq!(eval(&text), "42", "{shape}");
    }
    let outside = "(define-syntax m (lambda (stx) (let ((tt #'t)) (syntax-case stx () ((_ v) #`(let ((t v)) (+ #,tt 1))))))) (m 41)";
    assert_eq!(eval(outside), "42");
    // They stay apart from the program's own: a `t` of the macro's input is not the macro's `t`.
    let input = "(define-syntax m (lambda (stx) (syntax-case stx () ((_ e) #`(let ((t 1)) (list #,#'t e)))))) (define t 5) (m t)";
    assert_eq!(eval(input), "(1 5)");
    // Syntax quoted at run time does not depend on the local bindings around it, such as the `let`s of `and`, or a parameter.
    let runtime = "(define (param car) #'car)
                   (let ((c #'x)) (list (bound-identifier=? c #'x) (and #t (bound-identifier=? c #'x)) (free-identifier=? (param 1) #'car)))";
    assert_eq!(eval(runtime), "(#t #t #t)");
    // The scopes of the code around a transformer stay: a `letrec-syntax` macro refers to itself, and a local macro to a definition
    // that comes after it in the body.
    let recursive = "(define (f) (letrec-syntax ([my-or (syntax-rules () [(_) #f] [(_ e r ...) (let ([t e]) (if t t (my-or r ...)))])]) (my-or #f 7))) (f)";
    assert_eq!(eval(recursive), "7");
    assert_eq!(eval("(define (f) (define-syntax m (syntax-rules () [(_) (g)])) (define (g) 8) (m)) (f)"), "8");
    // The scopes of the code around a local macro stay, so its template still refers to a variable of that code.
    assert_eq!(eval("(define (f y) (define-syntax m (lambda (stx) #'y)) (m)) (f 42)"), "42");
    assert_eq!(eval("(define (f y) (let ((z (+ y 1))) (let-syntax ((m (lambda (stx) #'(list y z)))) (m)))) (f 1)"), "(1 2)");
}

#[test]
fn quasisyntax_templates_take_expressions() {
    // `#,e` stands for the value of `e`, and `#,@e` for the elements of the list that `e` gives.
    let text = "(define-syntax swap-pair (lambda (stx) (syntax-case stx () ((_ a b) #`(list #,#'b #,#'a)))))
                (define-syntax sum-all (lambda (stx) (syntax-case stx () ((_ n ...) #`(+ #,@(syntax->list #'(n ...)) 100)))))
                (list (swap-pair 1 2) (sum-all 1 2 3) (sum-all))";
    assert_eq!(eval(text), "((2 1) 106 100)");
    // The expressions run when the macro is used. They go into a list's tail, into a vector, and next to pattern variables.
    let text = "(define-syntax tagged
                  (lambda (stx)
                    (syntax-case stx ()
                      ((_ name v ...)
                       (let ((count (length (syntax->list #'(v ...)))))
                         #`(list 'name #,count (vector v ... #,@(list #'1 #'2)) '#(a #,count) '(b . #,count)))))))
                (tagged t 'x 'y)";
    assert_eq!(eval(text), "(t 2 #(x y 1 2) #(a 2) (b . 2))");
    // A template without expressions is a `syntax` template.
    assert_eq!(eval("(define-syntax plain (lambda (stx) #`'(nothing here))) (plain)"), "(nothing here)");
    // A `quasisyntax` in the template starts a level of its own. An `unsyntax` in it stays as written.
    let nested = "(define-syntax nested (lambda (stx) (syntax-case stx () ((_ x) #`'(outer #,#'x (quasisyntax (inner (unsyntax y))))))))
                  (nested 5)";
    assert_eq!(eval(nested), "(outer 5 (quasisyntax (inner (unsyntax y))))");
    // Two macros that use a helper of the same shape keep their variables apart.
    let twice = "(define-syntax both (lambda (stx) (syntax-case stx () ((_ a) #`(list #,#'a #,#`(car (list #,#'a)))))))
                 (both 7)";
    assert_eq!(eval(twice), "(7 7)");
    // `#,@` is an element of a list or a vector, and the two forms mean nothing outside a template.
    assert_eq!(error("(define-syntax m (lambda (stx) #`#,@(list 1)))"), (BadSyntax, "#,@(list 1)"));
    assert_eq!(error("(unsyntax x)"), (BadSyntax, "unsyntax"));
}

#[test]
fn macro_3d_syntax_is_rejected() {
    // Returning a live runtime/VM control object from a macro (bare, via `datum->syntax`, or via `quasisyntax`) is 3D syntax.
    assert_eq!(error("(define-syntax m (lambda (stx) (lambda (x) x))) (m)"), (ThreeDSyntax, "(m)"));
    assert_eq!(error("(define-syntax m (lambda (stx) (datum->syntax stx (lambda (x) x)))) (m)"), (ThreeDSyntax, "(m)"));
    assert_eq!(error("(define-syntax m (lambda (stx) #`(quote #,(lambda (x) x)))) (m)"), (ThreeDSyntax, "(m)"));
    assert_eq!(error("(define-syntax m (lambda (stx) (box 1))) (m)"), (ThreeDSyntax, "(m)"));
    assert_eq!(error("(define-syntax m (lambda (stx) (table 'a 1))) (m)"), (ThreeDSyntax, "(m)"));
    // Plain 2D datums (numbers, strings, chars, booleans, keywords, bytevectors, lists, vectors) stay allowed.
    let ok = "(define-syntax ok (lambda (stx) #`(list #,42 #,3.5 #,1/2 #,\"hi\" #,#\\a #,#t #,#u8(1 2))))
              (ok)";
    assert_eq!(eval(ok), "(42 3.5 1/2 \"hi\" #\\a #t #u8(1 2))");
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
                      (define (try thunk) (guard (err (#t (error-object-message err))) (thunk)))";
    // The constructors have the variants' own names, and a variant without fields is made by a call. A field of the type itself
    // names the type's predicate.
    assert_eq!(eval(&format!("{expression} (list (show e) (count-vars e) (count-vars (lambda-exp 'y (var-exp 'y))))")), "(((lambda x x) empty) 0 1)");
    assert_eq!(eval(&format!("{expression} (list (expression? e) (expression? 5) (map expression? (list (var-exp 'a) 'a)))")), "(#t #f (#t #f))");
    // Each field is checked, and the type is the enum: its variants have the enum's names too.
    let checked = format!("{expression} (list (try (lambda () (var-exp 5))) (try (lambda () (lambda-exp 'x 'no))) (expression:var-exp? (var-exp 'a)) (expression:var-exp-id (var-exp 'a)))");
    assert_eq!(eval(&checked), "(\"expression:var-exp.id: value rejected by field predicate\" \"expression:lambda-exp.body: value rejected by field predicate\" #t a)");
    // The predicate can have a name of its own.
    assert_eq!(eval("(define-datatype tree is-tree (leaf (v number?)) (node (l is-tree) (r is-tree))) (list (is-tree (node (leaf 1) (leaf 2))) (is-tree 5) (tree? (leaf 1)))"), "(#t #f #t)");
    // A `cases` without a clause for a variant is reported where it is written, as a `match` is.
    let missing = "(define-datatype shape shape? (circle (r number?)) (dot)) (define (f s) (cases shape s (circle (r) r)))";
    assert_eq!(error(missing), (missing_variants("`shape:dot`"), "(cases shape s (circle (r) r))"));
    assert_eq!(error("(define-datatype shape shape? (circle (r number?))) (cases shape 1 (circle r 1))").0, BadSyntax);
}
