use ragwort_types::gc::{Arena, Gc, Value, WINDOW};
use ragwort_vm::objects::{Condition, ConditionFields, Module};
use ragwort_vm::{Fault, Intrinsic, MIN_SEGMENT, Machine, Outcome, Purity, Request};

use ragwort_types::pair::Pair;
use ragwort_types::string::Strings;

use ragwort_types::pair::Pairs;

use super::*;
use crate::LowerErrorKind::*;

#[path = "macros.rs"]
mod macros;

/// Creates an arena for a test. Root 0 holds the symbol table. Root 1 holds the modules that have
/// run, as a list of `(name . module)` pairs, so code loaded later can require them.
fn arena() -> Arena {
    let mut arena = Arena::new(1 << 24, 2);
    arena.mutate(|mc| {
        mc.set_root(0, Symbols::with_seed(mc, 1).unwrap().value(mc));
        mc.set_root(1, Value::NULL);
    });
    arena
}

/// A [`Resolver`] that finds modules in root 1.
struct Registry;

impl<'gc> Resolver<'gc> for Registry {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        let name = Symbols::of(mc.root(0))?.intern_str(&Strings::new(mc), name).ok()?.value(mc);
        let mut entries = Pairs::new(mc).elements(mc.root(1)).filter_map(Pair::of);
        entries.find(|entry| entry.head(mc) == name)?.tail(mc).downcast::<Module>(mc)
    }
}

fn add_host<'s, 'gc>(_: &mut ragwort_vm::HostContext<'s, 'gc>, args: ragwort_vm::HostArgs<'s, 'gc>) -> Result<ragwort_vm::Reply<'gc>, Fault> {
    let sum = args.iter().map(|v| v.as_fixnum().ok_or(Fault::WrongType)).sum::<Result<i64, _>>()?;
    Ok(ragwort_vm::Reply::Value(Value::fixnum(sum).unwrap()))
}

fn list_host<'s, 'gc>(cx: &mut ragwort_vm::HostContext<'s, 'gc>, args: ragwort_vm::HostArgs<'s, 'gc>) -> Result<ragwort_vm::Reply<'gc>, Fault> {
    Ok(ragwort_vm::Reply::Value(Pairs::new(cx.mc()).list(&args.iter().collect::<Vec<_>>())?))
}

/// The host function `(wait n)`. It defers the call with `n` as a fixnum, and the test supplies the reply.
fn wait_host<'s, 'gc>(_: &mut ragwort_vm::HostContext<'s, 'gc>, args: ragwort_vm::HostArgs<'s, 'gc>) -> Result<ragwort_vm::Reply<'gc>, Fault> {
    Ok(ragwort_vm::Reply::Defer(Box::new(args.get(0).and_then(|n| n.as_fixnum()))))
}

/// The host functions that every test's code is loaded with.
static HOSTS: [HostDef; 3] = [
    ragwort_vm::host!("add", 2, Purity::Pure, add_host),
    ragwort_vm::host!("wait", 1, Purity::Impure, wait_host),
    ragwort_vm::host!("list", -1, Purity::Discardable, list_host),
];

fn show<'gc>(mc: &Mutation<'gc>, v: Value<'gc>) -> String {
    ragwort_printer_scheme::to_string(mc, v, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap()
}

/// Runs `thunk` to completion. Returns its value, or the fault of the condition that it raised.
fn run<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let mut machine = Machine::new(mc, MIN_SEGMENT, thunk, &[]).unwrap();
    loop {
        match machine.run(mc).unwrap() {
            Outcome::Paused => {}
            Outcome::Yielded(_) | Outcome::Deferred(_) => panic!("yielded"),
            Outcome::Done(value) => return Ok(value),
            Outcome::Raised(raised) => return Err(raised.downcast::<Condition>(mc).unwrap().failure(mc).unwrap().fault),
        }
    }
}

/// Loads `text` as the module `name` and runs its forms in order. If every form completes, the module is
/// registered so that later code can require it. Returns the written form of the last form's value, or the fault that a form raised.
fn module_in(arena: &mut Arena, name: &str, text: &str) -> Result<Result<String, Fault>, Error> {
    arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let loaded = load(mc, symbols, name, &HOSTS, Some(&ragwort_printer_scheme::PRINTER), &[&session], &mut Registry)?;
        let mut last = Value::VOID;
        for thunk in loaded.thunks {
            match run(mc, thunk) {
                Ok(value) => last = value,
                Err(fault) => return Ok(Err(fault)),
            }
        }
        let name = symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc);
        let entry = Pairs::new(mc).list_with_tail(vec![name], Value::object(mc, loaded.module)).unwrap();
        let modules = Pairs::new(mc).list_with_tail(vec![entry], mc.root(1)).unwrap();
        mc.set_root(1, modules);
        Ok(Ok(show(mc, last)))
    })
}

fn eval_in(arena: &mut Arena, text: &str) -> Result<Result<String, Fault>, Error> {
    module_in(arena, "main", text)
}

fn eval(text: &str) -> String {
    eval_in(&mut arena(), text).unwrap().unwrap()
}

fn fault(text: &str) -> Fault {
    eval_in(&mut arena(), text).unwrap().unwrap_err()
}

/// Returns the kind of the lowering error in `text`, and the source text that the error spans.
fn error(text: &str) -> (LowerErrorKind, &str) {
    match eval_in(&mut arena(), text) {
        Err(Error::Lower(e)) => (e.kind, &text[e.start as usize..e.end as usize]),
        other => panic!("{text} lowered: {other:?}"),
    }
}

#[test]
fn quotes_ifs_and_intrinsics() {
    assert_eq!(eval("'a"), "a");
    assert_eq!(eval("(%quote (a (b . c) 'd))"), "(a (b . c) (quote d))");
    assert_eq!(eval("(%if (%intrinsic null? '()) 'yes 'no)"), "yes");
    assert_eq!(eval("(%if (%intrinsic pair? '()) 'yes 'no)"), "no");
    assert_eq!(eval("(%intrinsic cons 'a (%intrinsic cdr '(b c)))"), "(a c)");
}

#[test]
fn lets_scope_and_shadow() {
    assert_eq!(eval("(%let ((x 'a)) (%let ((x 'b)) x))"), "b");
    // The inits of a `%let` are in the enclosing scope. The inits of a `%letrec` are in the scope of its own names.
    assert_eq!(eval("(%let ((x 'a)) (%let ((y x) (x 'b)) (%intrinsic cons y x)))"), "(a . b)");
    assert_eq!(eval("(%let ((x 'outer)) (%letrec ((f (%lambda () x)) (x 'inner)) (%app f)))"), "inner");
    // Each init of a `%let*` can refer to the names bound before it. A name may be bound more than once.
    assert_eq!(eval("(%let ((x 'a)) (%let* ((y x) (x 'b) (z (%intrinsic cons y x)) (x z)) x))"), "(a . b)");
    assert_eq!(eval("(%let* () 'a)"), "a");
    assert_eq!(eval("(%let ((x 'a)) (%intrinsic cons (%let* ((x 'b) (x 'c)) x) x))"), "(c . a)");
    // A body's expressions run in order.
    assert_eq!(eval("(%let ((x 'a)) (%set! x 'b) (%set! x (%intrinsic cons x x)) x)"), "(b . b)");
}

#[test]
fn closures_and_assignment() {
    let push = "(%let ((xs '()))
                  (%let ((push (%lambda (x) (%set! xs (%intrinsic cons x xs)) xs)))
                    (%app push 'a)
                    (%app push 'b)))";
    assert_eq!(eval(push), "(b a)");
    assert_eq!(eval("(%app (%lambda args args) 'a 'b)"), "(a b)");
    assert_eq!(eval("(%app (%app (%lambda (a . r) (%lambda () r)) 'a 'b 'c))"), "(b c)");
}

#[test]
fn letrec_and_definitions() {
    let rev = "(%define reverse
                 (%lambda (xs)
                   (%letrec ((loop (%lambda (xs acc)
                                     (%if (%intrinsic null? xs)
                                          acc
                                          (%app loop (%intrinsic cdr xs) (%intrinsic cons (%intrinsic car xs) acc))))))
                     (%app loop xs '()))))
               (%app reverse '(a b c))";
    assert_eq!(eval(rev), "(c b a)");
    // Code can refer to a module variable before its definition, but cannot use the variable until the definition has run.
    assert_eq!(eval("(%define f (%lambda () later)) (%define later 'yes) (%app f)"), "yes");
    assert_eq!(fault("(%define f (%lambda () later)) (%app f) (%define later 'yes)"), Fault::Unbound);
    assert_eq!(fault("(%set! later 'no) (%define later 'yes)"), Fault::Unbound);
    assert_eq!(eval("(%define g 'a) (%set! g (%intrinsic cons g g)) g"), "(a . a)");
    assert_eq!(error("nowhere"), (Unbound, "nowhere"));
    assert_eq!(error("(%set! nowhere 'a)"), (Unbound, "nowhere"));
    assert_eq!(error("(%define x 1) (%define x 2)"), (Duplicate, "x"));
    assert_eq!(error("(%let ((x 1)) (%define y x))"), (Definition, "(%define y x)"));
    assert_eq!(error("(%app (%lambda () (%require lib)))"), (Definition, "(%require lib)"));
}

#[test]
fn modules_require_what_others_provide() {
    let mut arena = arena();
    let lib = "(%provide g (rename-out (bump bump!)) counter first)
               (%define g 'a)
               (%define counter 0)
               (%define bump (%lambda () (%set! counter (%intrinsic + counter 1)) counter))
               (%define first (%lambda (p) (%intrinsic car p)))
               (%define hidden 'h)";
    assert_eq!(module_in(&mut arena, "lib", lib), Ok(Ok("#<void>".into())));
    fn eval(arena: &mut Arena, text: &str) -> String {
        eval_in(arena, text).unwrap().unwrap()
    }
    assert_eq!(eval(&mut arena, "(%require lib) g"), "a");
    // An export that its own module assigns is read with its current value.
    assert_eq!(eval(&mut arena, "(%require lib) (%app bump!) (%app bump!) counter"), "2");
    assert_eq!(eval(&mut arena, "(%require \"lib\") (%app first '(x y))"), "x");
    assert_eq!(eval(&mut arena, "(%require (only-in lib g first)) (%app first (%intrinsic cons g g))"), "a");
    assert_eq!(eval(&mut arena, "(%require (prefix-in lib: lib)) lib:g"), "a");
    assert_eq!(eval(&mut arena, "(%require (rename-in lib (g h))) h"), "a");
    assert_eq!(eval(&mut arena, "(%require (except-in lib g)) (%define g 'mine) g"), "mine");
    // Requiring the same binding twice is allowed.
    assert_eq!(eval(&mut arena, "(%require lib (only-in lib g)) g"), "a");
    fn error(arena: &mut Arena, text: &str) -> (LowerErrorKind, String) {
        match eval_in(arena, text) {
            Err(Error::Lower(e)) => (e.kind, text[e.start as usize..e.end as usize].to_string()),
            other => panic!("{text} lowered: {other:?}"),
        }
    }
    assert_eq!(error(&mut arena, "(%require lib) hidden"), (Unbound, "hidden".into()));
    assert_eq!(error(&mut arena, "(%require lib) bump"), (Unbound, "bump".into()));
    assert_eq!(error(&mut arena, "(%require lib) (%set! g 'b)"), (Immutable, "g".into()));
    assert_eq!(error(&mut arena, "(%require lib) (%define g 'b)"), (Conflict, "g".into()));
    assert_eq!(error(&mut arena, "(%require lib (rename-in lib (first g)))"), (Conflict, "(rename-in lib (first g))".into()));
    assert_eq!(error(&mut arena, "(%require (only-in lib nope))"), (NotProvided, "nope".into()));
    assert_eq!(error(&mut arena, "(%require (rename-in lib (nope x)))"), (NotProvided, "(nope x)".into()));
    assert_eq!(error(&mut arena, "(%require nowhere)"), (Resolve, "nowhere".into()));
    // A list that is no filter is a group of specs, so a misspelt filter is read as a module's name.
    assert_eq!(error(&mut arena, "(%require (sideways lib))"), (Resolve, "sideways".into()));
    assert_eq!(error(&mut arena, "(%require (only-in))"), (BadShape, "(only-in)".into()));
    assert_eq!(error(&mut arena, "(%require ())"), (BadShape, "()".into()));
    assert_eq!(error(&mut arena, "(%provide nope)"), (NotDefined, "nope".into()));
    assert_eq!(error(&mut arena, "(%define a 1) (%provide a (rename-out (a a)))"), (Duplicate, "(a a)".into()));
    assert_eq!(error(&mut arena, "(%provide (all-defined-out x))"), (BadShape, "(all-defined-out x)".into()));
}

#[test]
fn structs() {
    fn list(items: &[&str]) -> String {
        items.iter().rfold(String::from("'()"), |rest, item| format!("(%intrinsic cons {item} {rest})"))
    }
    let point = "(%struct point (x (y #:mutable)))";
    let made = format!("{point} (%define p (%app point 1 2)) (%app set-point-y! p 5) {}", list(&[
        "(%app point? p)", "(%app point? 5)", "(%app point-x p)", "(%app point-y p)", "p", "struct:point", "(%intrinsic equal? p (%app point 1 5))",
        "(%let ((get point-x)) (%app get p))",
    ]));
    assert_eq!(eval(&made), "(#t #f 1 5 #(struct:point 1 5) #<struct-type:point> #t 1)");
    let sub = format!("{point} (%struct point3 point (z) #:mutable #:transparent) (%define q (%app point3 1 2 3)) (%app set-point3-z! q 30) {}", list(&[
        "q", "(%app point-x q)", "(%app point3-z q)", "(%app point? q)", "(%app point3? (%app point 1 2))",
    ]));
    assert_eq!(eval(&sub), "(#(struct:point3 1 2 30) 1 30 #t #f)");
    let identity = format!("(%struct session (token) #:identity-eq? #:extra-constructor-name make-session) (%define s (%app make-session 7)) {}", list(&[
        "s", "(%app session? s)", "(%app session-token s)", "(%intrinsic equal? s (%app session 7))", "(%intrinsic equal? s s)",
    ]));
    assert_eq!(eval(&identity), "(#(struct:session 7) #t 7 #f #t)");
    assert_eq!(fault(&format!("{point} (%app point 1)")), Fault::Arity);
    assert_eq!(fault(&format!("{point} (%app point-x 5)")), Fault::WrongType);
    assert_eq!(fault(&format!("{point} (%struct session (token)) (%app session-token (%app point 1 2))")), Fault::WrongType);
    // Any code can use the intrinsics that inspect a whole struct, such as `struct-type` and `struct->list`.
    // The internal intrinsics that a struct form is built from are not available to this code.
    let whole = format!("{point} (%define p (%app point 1 2)) {}", list(&["(%intrinsic struct-fields (%intrinsic struct-type p))", "(%intrinsic struct->list p)"]));
    assert_eq!(eval(&whole), "((x y) (1 2))");
    assert_eq!(error(&format!("{point} (%intrinsic struct-ref (%app point 1 2) struct:point 0)")), (LowerErrorKind::UnknownIntrinsic, "struct-ref"));
    assert_eq!(error(&format!("{point} (%apply-intrinsic make-struct struct:point '(1 2))")), (LowerErrorKind::UnknownIntrinsic, "make-struct"));
    // Code before the struct form can call the procedures that the form defines, but only after the form has run.
    assert_eq!(eval(&format!("(%define sum (%lambda (p) (%intrinsic + (%app point-x p) (%app point-y p)))) {point} (%app sum (%app point 3 4))")), "7");
    assert_eq!(fault(&format!("(%define make (%lambda () (%app point 1 2))) (%define early (%app make)) {point}")), Fault::Unbound);
    for (bad, at) in [
        ("(%struct point)", "(%struct point)"),
        ("(%struct point (x 1))", "1"),
        ("(%struct point ((x #:auto)))", "(x #:auto)"),
        ("(%struct point (x) #:prefab)", "#:prefab"),
        ("(%struct point (x) #:constructor-name)", "#:constructor-name"),
        ("(%struct point nope (x))", "nope"),
        ("(%define f 1) (%struct point f (x))", "f"),
        ("(%struct point (x) #:identity-eq? 1)", "1"),
    ] {
        assert_eq!(error(bad), (LowerErrorKind::BadShape, at), "{bad}");
    }
    assert_eq!(error("(%struct point (x x))"), (LowerErrorKind::Duplicate, "x"));
    assert_eq!(error("(%struct point (x)) (%define point? 1)").0, LowerErrorKind::Duplicate);
    assert_eq!(error("(%struct point (x)) (%set! point-x 1)"), (LowerErrorKind::Immutable, "point-x"));
    assert_eq!(error("(%if 1 (%struct point (x)) 2)"), (LowerErrorKind::Definition, "(%struct point (x))"));

    // Structs have no guard option. A procedure that checks its arguments and then calls the constructor does the job of a guard.
    assert_eq!(error("(%struct p (x) #:guard car)"), (LowerErrorKind::BadShape, "#:guard"));
    assert_eq!(error("(%struct p ((x #:guard car)))"), (LowerErrorKind::BadShape, "(x #:guard car)"));
    // A sealed struct type cannot have subtypes.
    assert_eq!(eval("(%struct leaf (v) #:sealed) (%app leaf-v (%app leaf 4))"), "4");
    assert_eq!(error("(%struct leaf (v) #:sealed) (%struct more leaf (w))"), (LowerErrorKind::BadShape, "leaf"));

    let mut arena = arena();
    module_in(&mut arena, "shapes", "(%provide (struct-out point) origin) (%struct point (x y)) (%define origin (%app point 0 0))").unwrap().unwrap();
    let user = "(%require shapes) (%struct point3 point (z)) (%intrinsic cons (%app point-y (%app point3 1 2 3)) (%app point? origin))";
    assert_eq!(module_in(&mut arena, "user", user), Ok(Ok("(2 . #t)".into())));
    assert_eq!(error("(%provide (struct-out f)) (%define f 1)").0, LowerErrorKind::NotDefined);
}

#[test]
fn switches() {
    fn list(items: &[&str]) -> String {
        items.iter().rfold(String::from("'()"), |rest, item| format!("(%intrinsic cons {item} {rest})"))
    }
    let pick = "(%define pick (%lambda (n) (%switch n 'zero 'one 'two #:else 'other)))";
    let picked = list(&["(%app pick 0)", "(%app pick 1)", "(%app pick 2)", "(%app pick 3)", "(%app pick 'x)"]);
    assert_eq!(eval(&format!("{pick} {picked}")), "(zero one two other other)");
    assert_eq!(eval("(%switch 4 1 2)"), "#<void>");
    assert_eq!(error("(%switch 1)"), (LowerErrorKind::BadShape, "(%switch 1)"));
    assert_eq!(error("(%switch 1 #:else 2)"), (LowerErrorKind::BadShape, "(%switch 1 #:else 2)"));
    assert_eq!(error("(%switch 1 2 #:other 3)"), (LowerErrorKind::BadShape, "#:other"));
}

#[test]
fn enums() {
    fn list(items: &[&str]) -> String {
        items.iter().rfold(String::from("'()"), |rest, item| format!("(%intrinsic cons {item} {rest})"))
    }
    let shape = "(%enum Shape (Circle radius) (Rect width height) Empty)";
    let checks = list(&[
        "(%app Shape:Circle-radius (%app Shape:Circle 2))", "(%app Shape? Shape:Empty)", "(%app Shape? 5)", "(%app Shape:Rect? (%app Shape:Rect 1 2))",
        "(%app Shape:Empty? Shape:Empty)", "(%intrinsic eq? Shape:Empty Shape:Empty)",
    ]);
    assert_eq!(eval(&format!("{shape} {checks}")), "(2 #t #f #t #t #t)");
    // Only the names with the enum's prefix are defined, and they cannot be assigned.
    assert_eq!(error(&format!("{shape} (%app Circle 1)")), (LowerErrorKind::Unbound, "Circle"));
    assert_eq!(error(&format!("{shape} (%set! Shape:Empty 1)")), (LowerErrorKind::Immutable, "Shape:Empty"));
    for (bad, at) in [("(%enum Shape)", "(%enum Shape)"), ("(%enum Shape (Circle 1))", "(Circle 1)"), ("(%enum (Shape) A)", "(%enum (Shape) A)")] {
        assert_eq!(error(bad), (LowerErrorKind::BadShape, at), "{bad}");
    }
    assert_eq!(error("(%enum Shape A (A x))").0, LowerErrorKind::Duplicate);
    assert_eq!(error("(%enum Shape (A x x))").0, LowerErrorKind::Duplicate);
    assert_eq!(error("(%if 1 (%enum Shape A) 2)"), (LowerErrorKind::Definition, "(%enum Shape A)"));
    // No struct can extend an enum or one of its variants.
    assert_eq!(error(&format!("{shape} (%struct more Shape (x))")), (LowerErrorKind::BadShape, "Shape"));
    assert_eq!(error(&format!("{shape} (%struct more Shape:Circle (x))")), (LowerErrorKind::BadShape, "Shape:Circle"));

    let mut arena = arena();
    module_in(&mut arena, "shapes", &format!("(%provide (enum-out Shape)) {shape}")).unwrap().unwrap();
    let used = list(&["(%app Shape:Circle-radius (%app Shape:Circle 3))", "(%app Shape:Empty? Shape:Empty)", "(%app Shape? (%app Shape:Rect 1 2))"]);
    let user = format!("(%require shapes) {used}");
    assert_eq!(module_in(&mut arena, "user", &user), Ok(Ok("(3 #t #t)".into())));
    assert_eq!(error("(%provide (enum-out f)) (%define f 1)").0, LowerErrorKind::NotDefined);
    assert_eq!(error("(%provide (enum-out)) (%define f 1)"), (LowerErrorKind::BadShape, "(enum-out)"));
}

#[test]
fn optional_and_keyword_parameters() {
    let optional = "(%define f (%lambda (a [b 2] [c (%intrinsic + a b)]) (%intrinsic cons a (%intrinsic cons b c))))
                    (%intrinsic cons (%app f 1) (%intrinsic cons (%app f 1 5) (%app f 1 5 0)))";
    assert_eq!(eval(optional), "((1 2 . 3) (1 5 . 6) 1 5 . 0)");
    let greet = "(%define greet (%lambda (name #:greeting [greeting \"hi\"]) (%intrinsic string-append greeting \" \" name)))";
    assert_eq!(eval(&format!("{greet} (%app greet \"bob\")")), "\"hi bob\"");
    assert_eq!(eval(&format!("{greet} (%app greet \"bob\" #:greeting \"yo\")")), "\"yo bob\"");
    assert_eq!(eval(&format!("{greet} (%app greet #:greeting \"yo\" \"al\")")), "\"yo al\"");
    // When the callee is a local variable, the keyword call is made with `keyword-apply`.
    assert_eq!(eval(&format!("{greet} (%let ((g greet)) (%app g \"x\" #:greeting \"hey\"))")), "\"hey x\"");
    assert_eq!(eval("(%app (%lambda (#:q [q 7]) q) #:q 8)"), "8");
    assert_eq!(eval("(%app (%lambda (#:q [q 7]) q))"), "7");
    let rest = "(%define r (%lambda (#:a [a 1] . more) (%intrinsic cons a more)))";
    assert_eq!(eval(&format!("{rest} (%intrinsic cons (%app r 1 2) (%app r #:a 9 1))")), "((1 1 2) 9 1)");
    // A default can refer to the parameters before it, including keyword parameters.
    assert_eq!(eval("(%define d (%lambda (#:x [x 1] #:y [y (%intrinsic + x 1)]) (%intrinsic cons x y))) (%app d #:x 5)"), "(5 . 6)");
    let need = "(%define need (%lambda (x #:k k) (%intrinsic cons x k)))";
    assert_eq!(eval(&format!("{need} (%app need 1 #:k 2)")), "(1 . 2)");
    assert_eq!(fault(&format!("{need} (%app need 1)")), Fault::Keyword);
    assert_eq!(fault(&format!("{greet} (%app greet \"x\" #:nope 1)")), Fault::Keyword);
    assert_eq!(fault(&format!("{greet} (%let ((g greet)) (%app g \"x\" #:nope 1))")), Fault::Keyword);
}

#[test]
fn bad_formals_and_keyword_calls() {
    assert_eq!(error("(%lambda (#:k) 1)"), (BadShape, "#:k"));
    assert_eq!(error("(%lambda ([a 1] b) 1)"), (BadShape, "b"));
    assert_eq!(error("(%lambda ([a] b) 1)"), (BadShape, "[a]"));
    assert_eq!(error("(%lambda (#:k a #:k b) 1)"), (Duplicate, "#:k"));
    assert_eq!(error("(%lambda (a #:k a) 1)"), (Duplicate, "a"));
    assert_eq!(error("(%define f (%lambda (#:k [k 1]) k)) (%app f #:k)"), (BadShape, "#:k"));
    assert_eq!(error("(%define f (%lambda (#:k [k 1]) k)) (%app f #:k 1 #:k 2)"), (Duplicate, "#:k"));
    assert_eq!(error("(%define f (%lambda (#:k [k 1]) k)) (%set! f 1)"), (Immutable, "f"));
}

#[test]
fn keyword_procedures_of_other_modules_are_called_directly() {
    let mut arena = arena();
    let lib = "(%provide (all-defined-out))
               (%define greet (%lambda (name #:greeting [greeting \"hi\"]) (%intrinsic string-append greeting \" \" name)))";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    let main = "(%require lib) (%define f (%lambda (n) (%app greet n #:greeting \"yo\")))";
    let ops = arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, main).unwrap();
        let loaded = load(mc, symbols, "main", &HOSTS, Some(&ragwort_printer_scheme::PRINTER), &[&session], &mut Registry).unwrap();
        for &thunk in &loaded.thunks {
            run(mc, thunk).unwrap();
        }
        let f = ragwort_vm::objects::ModuleFields::items(loaded.module, mc).get(0);
        let f = f.downcast::<ragwort_vm::objects::Closure>(mc).unwrap();
        let ops = ragwort_vm::objects::ClosureFields::code(f, mc).unwrap();
        ragwort_vm::objects::BytecodeFields::ops(ops, mc).unwrap().to_vec()
    });
    assert!(!format!("{ops:?}").contains("KeywordApply"), "{ops:?}");
    assert_eq!(eval_in(&mut arena, &format!("{main} (%app f \"al\")")).unwrap().unwrap(), "\"yo al\"");
    assert_eq!(eval_in(&mut arena, "(%require lib) (%app greet \"al\")").unwrap().unwrap(), "\"hi al\"");
}

#[test]
fn calls_of_imported_wrappers_inline() {
    let mut arena = arena();
    let lib = "(%provide (all-defined-out))
               (%define first (%lambda (p) (%intrinsic car p)))
               (%define sum (%lambda xs (%apply-intrinsic + xs)))
               (%define add1 (%lambda (z) (%intrinsic + z 1)))";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    let main = "(%require lib) (%define f (%lambda (p) (%app add1 (%app sum (%app first p) 2 3))))";
    let ops = arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, main).unwrap();
        let loaded = load(mc, symbols, "main", &HOSTS, Some(&ragwort_printer_scheme::PRINTER), &[&session], &mut Registry).unwrap();
        for &thunk in &loaded.thunks {
            run(mc, thunk).unwrap();
        }
        let f = ragwort_vm::objects::ModuleFields::items(loaded.module, mc).get(0);
        let f = f.downcast::<ragwort_vm::objects::Closure>(mc).unwrap();
        let ops = ragwort_vm::objects::ClosureFields::code(f, mc).unwrap();
        ragwort_vm::objects::BytecodeFields::ops(ops, mc).unwrap().to_vec()
    });
    assert!(!ops.iter().any(|op| matches!(op, ragwort_vm::Op::Call { .. } | ragwort_vm::Op::TailCall { .. })), "{ops:?}");
    assert_eq!(eval_in(&mut arena, &format!("{main} (%app f '(1))")).unwrap().unwrap(), "7");
}

#[test]
fn a_module_reads_its_variables_unchecked_once_theyre_defined() {
    fn ops(text: &str) -> Vec<ragwort_vm::Op> {
        let mut arena = arena();
        arena.mutate(|mc| {
            let symbols = Symbols::of(mc.root(0)).unwrap();
            let session = SyntaxSession::new(mc, text).unwrap();
            let loaded = load(mc, symbols, "main", &HOSTS, Some(&ragwort_printer_scheme::PRINTER), &[&session], &mut Registry).unwrap();
            let mut ops = Vec::new();
            for thunk in loaded.thunks {
                let thunk = thunk.downcast::<ragwort_vm::objects::Closure>(mc).unwrap();
                let code = ragwort_vm::objects::ClosureFields::code(thunk, mc).unwrap();
                ops.extend_from_slice(ragwort_vm::objects::BytecodeFields::ops(code, mc).unwrap());
                // Also collect the code of the lambdas that the thunk creates.
                let constants = ragwort_types::constant::Constants::of(ragwort_vm::objects::BytecodeFields::constants(code, mc)).unwrap();
                for i in 0..constants.len(mc) as u32 {
                    let constant = constants.get(mc, i).unwrap();
                    let closure = constant.downcast::<ragwort_vm::objects::Closure>(mc).and_then(|c| ragwort_vm::objects::ClosureFields::code(c, mc));
                    if let Some(code) = constant.downcast::<ragwort_vm::objects::Bytecode>(mc).or(closure) {
                        ops.extend_from_slice(ragwort_vm::objects::BytecodeFields::ops(code, mc).unwrap());
                    }
                }
            }
            ops
        })
    }
    fn checked(ops: &[ragwort_vm::Op]) -> bool {
        ops.iter().any(|op| matches!(op, ragwort_vm::Op::LoadSlotChecked { .. }))
    }
    fn unchecked(ops: &[ragwort_vm::Op]) -> bool {
        ops.iter().any(|op| matches!(op, ragwort_vm::Op::LoadSlot { .. }))
    }
    let earlier = ops("(%define a 1) a");
    assert!(unchecked(&earlier) && !checked(&earlier), "{earlier:?}");
    let later = ops("(%define f (%lambda () b)) (%define b 1)");
    assert!(checked(&later), "{later:?}");
    let own = ops("(%define loop (%lambda (n) (%if (%intrinsic eqv? n 0) 0 (%app loop (%intrinsic + n -1)))))");
    assert!(unchecked(&own) && !checked(&own), "{own:?}");
    let not_lambda = ops("(%define x (%let ((y 1)) x))");
    assert!(checked(&not_lambda), "{not_lambda:?}");
}

#[test]
fn requests_are_intrinsics_too() {
    let prompt = "(%let ((tag (%intrinsic make-continuation-prompt-tag)))
                    (%intrinsic call-with-prompt tag
                      (%lambda (v) (%intrinsic cons 'aborted v))
                      (%lambda () (%intrinsic cons 'not (%intrinsic abort tag 'x)))))";
    assert_eq!(eval(prompt), "(aborted . x)");
}

#[test]
fn requests_pass_on_their_arguments_from_where_they_are() {
    // At some depth, the call that `with-mark` makes does not fit on the stack segment that holds its arguments.
    let deep = "(%define go
                  (%lambda (n)
                    (%if (%intrinsic eqv? n 0)
                         0
                         (%intrinsic + (%intrinsic with-mark 'k n (%lambda (a b c) (%intrinsic + a (%intrinsic + b c))) n 1 2)
                                       (%app go (%intrinsic + n -1))))))
                (%app go 2000)";
    assert_eq!(eval(deep), "2007000");
    assert_eq!(eval("(%apply-intrinsic apply (%lambda xs xs) 1 '(2 (3 4)))"), "(1 2 3 4)");
    assert_eq!(eval("(%intrinsic apply (%lambda (a b c) (%intrinsic cons a (%intrinsic cons b c))) '(1 2 3))"), "(1 2 . 3)");
    let long = "(%letrec ((up (%lambda (n xs) (%if (%intrinsic eqv? n 0) xs (%app up (%intrinsic + n -1) (%intrinsic cons n xs))))))
                  (%intrinsic length (%intrinsic apply (%lambda xs xs) (%app up 100 '()))))";
    assert_eq!(eval(long), "100");
    let co = "(%intrinsic co/resume (%intrinsic make-coroutine (%lambda (a b c) (%intrinsic cons a (%intrinsic cons b c)))) 1 2 3)";
    assert_eq!(eval(co), "(1 2 . 3)");
}

#[test]
fn reads_see_the_marks_where_they_run() {
    let k = "(%define k (%intrinsic make-continuation-prompt-tag))";
    // A mark value is read in one frame and used in a closure that runs under another mark. The closure sees the value that the frame read.
    let outer = "(%intrinsic with-mark k 5
                   (%lambda () (%let ((h (%intrinsic mark-value k 0))) (%intrinsic with-mark k 1 (%lambda () h)))))";
    assert_eq!(eval(&format!("{k} {outer}")), "5");
    // A mark value is read inside a closure that runs under another mark. The read returns that other mark's value, whether or not the closure is inlined.
    let inner = "(%let ((f (%lambda () (%intrinsic mark-value k 0))))
                   (%intrinsic cons (%intrinsic with-mark k 1 f) (%intrinsic with-mark k 2 (%lambda () (%app f)))))";
    assert_eq!(eval(&format!("{k} {inner}")), "(1 . 2)");
    let all = "(%intrinsic with-mark k 'a
                 (%lambda () (%intrinsic cons (%intrinsic frame-mark k 0) (%intrinsic frame-marks k 0 #f))))";
    assert_eq!(eval(&format!("{k} {all}")), "(a a)");
    // `mark-value` can take its arguments from a list through `%apply-intrinsic`, as any intrinsic can. The number of arguments is still checked.
    assert_eq!(eval(&format!("{k} (%intrinsic with-mark k 3 (%lambda () (%apply-intrinsic mark-value k '(0))))")), "3");
    let spread = eval_in(&mut arena(), "(%apply-intrinsic mark-value 'k '())");
    assert!(format!("{spread:?}").contains("Arity"), "{spread:?}");
}

#[test]
fn intrinsics_and_requests_have_different_names() {
    let mut names: Vec<&str> = Intrinsic::ALL.iter().map(|i| i.name()).collect();
    names.extend(Request::ALL.iter().map(|r| r.name()));
    let count = names.len();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), count);
}

#[test]
fn bad_forms_point_at_themselves() {
    assert_eq!(error("(f x)"), (NotAForm, "(f x)"));
    assert_eq!(error("'a ()"), (NotAForm, "()"));
    assert_eq!(error("(%if a b)"), (BadShape, "(%if a b)"));
    assert_eq!(error("(%if a b . c)"), (BadShape, "(%if a b . c)"));
    assert_eq!(error("(%let (x) x)"), (BadShape, "x"));
    assert_eq!(error("(%let ((x)) x)"), (BadShape, "((x))"));
    assert_eq!(error("(%let ((x 'a)))"), (BadShape, "(%let ((x 'a)))"));
    assert_eq!(error("(%let ((x 'a) (x 'b)) x)"), (Duplicate, "x"));
    assert_eq!(error("(%let* ((x)) x)"), (BadShape, "((x))"));
    assert_eq!(error("(%let* ((x 'a)))"), (BadShape, "(%let* ((x 'a)))"));
    assert_eq!(error("(%lambda (a b . a) a)"), (Duplicate, "a"));
    assert_eq!(error("(%lambda ('a) a)"), (BadShape, "'a"));
    assert_eq!(error("(%set! (a) 'b)"), (BadShape, "(a)"));
    assert_eq!(error("(%intrinsic frob 'a)"), (UnknownIntrinsic, "frob"));
    assert_eq!(error("(%intrinsic car)"), (Arity { expected: ragwort_vm::ExpectedArity::Exactly(1), got: 0 }, "(%intrinsic car)"));
    assert_eq!(error("(%intrinsic capture 'a)"), (Arity { expected: ragwort_vm::ExpectedArity::Exactly(2), got: 1 }, "(%intrinsic capture 'a)"));
    fn deep(depth: usize) -> String {
        format!("{}'a{}", "(%intrinsic car ".repeat(depth), ")".repeat(depth))
    }
    // A form nested 20,000 levels deep still lowers and compiles. It fails only when it runs.
    assert_eq!(fault(&deep(20_000)), Fault::WrongType);
    // A body with many expressions lowers to a single `let`, however many expressions there are.
    let long = format!("(%let ((n '())) {} (%intrinsic length n))", "(%set! n (%intrinsic cons 'a n)) ".repeat(10_000));
    assert_eq!(eval(&long), "10000");
    assert!(matches!(eval_in(&mut arena(), "(%if"), Err(Error::Read(_))));
}

#[test]
fn apply_takes_lists_longer_than_a_frame() {
    fn list(length: usize) -> String {
        format!("'({})", vec!["a"; length].join(" "))
    }
    fn count(text: &str) -> usize {
        text.matches('a').count()
    }
    for n in [WINDOW - 3, WINDOW - 2, WINDOW - 1, WINDOW, 1000] {
        assert_eq!(count(&eval(&format!("(%intrinsic apply (%lambda xs xs) {})", list(n)))), n);
        assert_eq!(count(&eval(&format!("(%intrinsic apply (%lambda (x y . r) r) {})", list(n)))), n - 2);
        assert_eq!(count(&eval(&format!("(%intrinsic apply (%lambda xs xs) 'a 'a {})", list(n)))), n + 2);
    }
    assert_eq!(fault(&format!("(%intrinsic apply (%lambda (x) x) {})", list(300))), Fault::Arity);
}

#[test]
fn calls_and_lambdas_of_any_size() {
    fn symbols(count: usize) -> String {
        vec!["'a"; count].join(" ")
    }
    fn names(count: usize) -> String {
        (0..count).map(|i| format!("p{i}")).collect::<Vec<_>>().join(" ")
    }
    assert_eq!(eval(&format!("(%intrinsic receive (%lambda xs (%intrinsic length xs)) (%lambda () (%intrinsic values {})))", symbols(300))), "300");
    assert_eq!(eval(&format!("(%app (%lambda xs xs) {})", symbols(300))).matches('a').count(), 300);
    let wide = format!("(%app (%lambda ({}) (%intrinsic cons p0 p299)) {})", names(300), (0..300).map(|i| format!("'s{i}")).collect::<Vec<_>>().join(" "));
    assert_eq!(eval(&wide), "(s0 . s299)");
}

#[test]
fn literals_and_vectors_are_self_quoting() {
    assert_eq!(eval("(%intrinsic cons 1 #t)"), "(1 . #t)");
    assert_eq!(eval("(%intrinsic + 1 2 3)"), "6");
    assert_eq!(eval("'(a `(b ,c ,@d))"), "(a (quasiquote (b (unquote c) (unquote-splicing d))))");
    assert_eq!(eval("(%intrinsic equal? '#(a #(b)) #(a #(b)))"), "#t");
    assert_eq!(error("`a"), (Unsupported, "`a"));
}

#[test]
fn apply_intrinsic_spreads_its_last_argument() {
    assert_eq!(eval("(%apply-intrinsic + '(1 2 3))"), "6");
    assert_eq!(eval("(%apply-intrinsic + 1 2 '(3 4))"), "10");
    assert_eq!(eval("(%apply-intrinsic cons 'a '(b))"), "(a . b)");
    assert_eq!(eval("(%intrinsic receive (%lambda xs (%intrinsic length xs)) (%lambda () (%apply-intrinsic values 'a '(b c))))"), "3");
    assert_eq!(fault("(%apply-intrinsic cons 'a '(b c))"), Fault::Arity);
    assert_eq!(fault("(%apply-intrinsic + 1 'x)"), Fault::WrongType);
    let tag = "(%let ((tag (%intrinsic make-continuation-prompt-tag)))
                 (%intrinsic call-with-prompt tag (%lambda (v) v) (%lambda () (%apply-intrinsic abort tag '(x)))))";
    assert_eq!(eval(tag), "x");
    let many = vec!["1"; 300].join(" ");
    assert_eq!(eval(&format!("(%apply-intrinsic + {many} '(1 1))")), "302");
    assert_eq!(error("(%apply-intrinsic +)"), (BadShape, "(%apply-intrinsic +)"));
}

#[test]
fn the_winders_take_only_winders() {
    let set = "(%let ((w (%intrinsic winders)))
                 (%intrinsic set-winders! (%intrinsic cons (%intrinsic make-winder 'in 'out) w))
                 (%let ((inside (%intrinsic winders)))
                   (%intrinsic set-winders! w)
                   (%intrinsic cons (%intrinsic length inside) (%intrinsic winders))))";
    assert_eq!(eval(set), "(1)");
    assert_eq!(fault("(%intrinsic set-winders! 1)"), Fault::WrongType);
    assert_eq!(fault("(%intrinsic set-winders! '(1))"), Fault::WrongType);
}

#[test]
fn a_mark_set_for_a_call_is_put_back_when_it_returns() {
    let simple = "(%let ((key (%intrinsic make-continuation-prompt-tag)))
                    (%let ((r (%intrinsic with-mark key 1 (%lambda (x) (%intrinsic cons x (%intrinsic mark-value key #f))) 'in)))
                      (%intrinsic cons r (%intrinsic mark-value key #f))))";
    assert_eq!(eval(simple), "((in . 1) . #f)");
    // Each level sets the mark to `n` around a thunk. The thunk goes down one level and then checks that the mark is still `n`.
    // After `with-mark` returns, the level checks that the mark is `outer` again. Meanwhile frames overflow stack segments, are split into
    // continuation records and are copied back. That happens again each time the continuation captured at the bottom is called.
    fn deep(inside: &str) -> String {
        format!(
            "(%let* ((key (%intrinsic make-continuation-prompt-tag)) (saved #f) (count 0)
                     (check (%lambda (want) (%if (%intrinsic eqv? (%intrinsic mark-value key #f) want) 0 1))))
               (%letrec ((down (%lambda (n outer)
                                 (%if (%intrinsic eqv? n 0)
                                      (%intrinsic call/cc (%lambda (k) (%set! saved k) 0))
                                      (%let ((r (%intrinsic with-mark key n (%lambda () {inside}))))
                                        (%intrinsic + r (%app check outer)))))))
                 (%let ((r (%app down 2000 #f)))
                   (%set! count (%intrinsic + count 1))
                   (%if (%intrinsic eqv? count 3) (%intrinsic cons r count) (%app saved 0)))))"
        )
    }
    // A `with-mark` in tail position replaces the level's mark. These requests keep the continuation records small.
    let replaced = "(%intrinsic with-mark key (%intrinsic + n 1000)
                      (%lambda ()
                        (%let ((inner (%app down (%intrinsic + n -1) (%intrinsic + n 1000))))
                          (%intrinsic + inner (%app check (%intrinsic + n 1000))))))";
    assert_eq!(eval(&deep(replaced)), "(0 . 3)");
    // With no requests on the way down, each continuation record is as large as a segment. Copying a record
    // back then splits it between a frame and the call that set the frame's mark.
    let calls = "(%let ((inner (%app down (%intrinsic + n -1) n))) (%intrinsic + inner (%app check n)))";
    assert_eq!(eval(&deep(calls)), "(0 . 3)");
}

#[test]
fn deferred_host_calls_go_to_what_runs_the_machine() {
    // A host call can defer from the main task and from a coroutine that the task resumes. The reply to a deferred call is the
    // value that the call returns. Resuming with a plain `run` instead of a reply makes the call return void.
    let text = "(%let ((co (%intrinsic make-coroutine (%lambda () (%intrinsic cons (%call-host wait 3) 'done)))))
                  (%let* ((a (%call-host wait 1)) (b (%intrinsic co/resume co)) (c (%call-host wait 2)))
                    (%intrinsic cons a (%intrinsic cons b c))))";
    let mut arena = arena();
    let asked = arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let [thunk] = load(mc, symbols, "main", &HOSTS, Some(&ragwort_printer_scheme::PRINTER), &[&session], &mut Registry).unwrap().thunks[..] else { panic!("one form") };
        let mut machine = Machine::new(mc, MIN_SEGMENT, thunk, &[]).unwrap();
        let mut asked = Vec::new();
        let mut outcome = machine.run(mc);
        loop {
            match outcome.unwrap() {
                Outcome::Deferred(waits) => {
                    asked.push(*waits.into_inner().downcast::<Option<i64>>().unwrap());
                    outcome = if asked.len() == 3 {
                        machine.run(mc)
                    } else {
                        machine.reply(mc, Value::fixnum(asked.len() as i64).unwrap())
                    };
                }
                Outcome::Paused => outcome = machine.run(mc),
                Outcome::Done(v) => break (asked, show(mc, v), format!("{:?}", machine.reply(mc, Value::NULL).err())),
                other => panic!("{other:?}"),
            }
        }
    });
    assert_eq!(asked, (vec![Some(1), Some(3), Some(2)], "(1 (2 . done) . #<void>)".into(), "Some(Finished)".into()));
}

#[test]
fn a_finished_machine_restarts_on_its_stack() {
    // A continuation that the first task captured keeps its frames while the later tasks run.
    let text = "(%define k #f)
                (%define first (%lambda () (%intrinsic + 1 (%intrinsic call/cc (%lambda (c) (%set! k c) 1)))))
                (%define again (%lambda (n) (%intrinsic cons n (%intrinsic co/resume (%intrinsic make-coroutine (%lambda () n))))))
                (%define back (%lambda (n) (%app k n)))";
    let mut arena = arena();
    eval_in(&mut arena, text).unwrap().unwrap();
    let shown = arena.mutate(|mc| {
        let module = Registry.resolve(mc, "main", Value::FALSE).unwrap();
        let names = ragwort_types::vector::Vectors::new(mc).vector(ragwort_vm::objects::ModuleFields::names(module, mc)).unwrap();
        fn variable<'gc>(mc: &Mutation<'gc>, module: Gc<'gc, Module>, names: ragwort_types::vector::AnyVector<'gc>, name: &str) -> Value<'gc> {
            let i = (0..names.len(mc)).find(|&i| show(mc, names.get(mc, i).unwrap()) == name).unwrap();
            ragwort_vm::objects::ModuleFields::items(module, mc).get(i)
        }
        fn finish<'gc>(mc: &Mutation<'gc>, machine: &mut Machine) -> String {
            loop {
                match machine.run(mc).unwrap() {
                    Outcome::Paused => {}
                    Outcome::Done(v) => break show(mc, v),
                    other => panic!("{other:?}"),
                }
            }
        }
        let mut machine = Machine::new(mc, MIN_SEGMENT, variable(mc, module, names, "first"), &[]).unwrap();
        let busy = format!("{:?}", machine.restart(mc, variable(mc, module, names, "first"), &[]).err());
        let a = finish(mc, &mut machine);
        machine.restart(mc, variable(mc, module, names, "again"), &[Value::fixnum(7).unwrap()]).unwrap();
        let b = finish(mc, &mut machine);
        machine.restart(mc, variable(mc, module, names, "back"), &[Value::fixnum(41).unwrap()]).unwrap();
        (busy, a, b, finish(mc, &mut machine))
    });
    assert_eq!(shown, ("Some(NotPending)".into(), "2".into(), "(7 . 7)".into(), "42".into()));
}

#[test]
fn native_code_calls_the_host_and_wraps_it_for_other_code() {
    assert_eq!(eval("(%call-host add 1 2)"), "3");
    assert_eq!(eval("(%call-host list 1 2 3)"), "(1 2 3)");
    // A wrapper is an ordinary procedure. It passes the host function the values that it needs, such as the value of a mark.
    let wrapped = "(%define add (%lambda (a) (%call-host add a (%intrinsic mark-value 'k 0))))
                   (%intrinsic with-mark 'k 5 (%lambda () (%app add 1)))";
    assert_eq!(eval(wrapped), "6");
    assert_eq!(fault("(%call-host add 1 'x)"), Fault::WrongType);
    assert_eq!(error("(%call-host nope 1)"), (UnknownHost, "nope"));
    assert_eq!(error("(%call-host add 1)"), (Arity { expected: ragwort_vm::ExpectedArity::Exactly(2), got: 1 }, "(%call-host add 1)"));
    assert_eq!(error("(%call-host)"), (BadShape, "(%call-host)"));
    assert_eq!(error("(%call-host (add) 1)"), (BadShape, "(add)"));
}

/// A `%loop` runs its body until a `%break` of it. A `%break` or `%continue` can be any statement of the body, and names the loop it means.
#[test]
fn loops_break_and_continue() {
    let counted = "(%let ((i 0) (sum 0))
                     (%loop top
                       (%if (%intrinsic < i 5)
                            (%let () (%set! sum (%intrinsic + sum i)) (%set! i (%intrinsic + i 1)))
                            (%break top)))
                     sum)";
    assert_eq!(eval(counted), "10");
    // A statement in the middle of the body leaves the loop or starts the next round. The statements after it are skipped.
    let skipping = "(%let ((i 0) (seen '()))
                      (%loop top
                        (%set! i (%intrinsic + i 1))
                        (%if (%intrinsic < 6 i) (%break top) #f)
                        (%if (%intrinsic eq? i 3) (%continue top) #f)
                        (%set! seen (%intrinsic cons i seen)))
                      seen)";
    assert_eq!(eval(skipping), "(6 5 4 2 1)");
    // An inner loop leaves or restarts an outer loop by its name. A loop name is apart from a variable of the same name.
    let nested = "(%let ((outer 0) (pairs '()))
                    (%loop outer
                      (%set! outer (%intrinsic + outer 1))
                      (%if (%intrinsic < 4 outer) (%break outer) #f)
                      (%let ((inner 0))
                        (%loop inner
                          (%set! inner (%intrinsic + inner 1))
                          (%if (%intrinsic < 2 inner) (%break inner) #f)
                          (%if (%intrinsic eq? outer 2) (%continue outer) #f)
                          (%if (%intrinsic eq? outer 4) (%break outer) #f)
                          (%set! pairs (%intrinsic cons (%intrinsic cons outer inner) pairs)))
                        (%set! pairs (%intrinsic cons 'done pairs))))
                    pairs)";
    assert_eq!(eval(nested), "(done (3 . 2) (3 . 1) done (1 . 2) (1 . 1))");
    // A loop is an expression, and its value is void.
    assert_eq!(eval("(%intrinsic cons (%loop once (%break once)) 'after)"), "(#<void> . after)");
    // A lambda made in a loop keeps the variables of its round.
    let made = "(%let ((i 0) (made '()))
                  (%loop top
                    (%if (%intrinsic eq? i 3) (%break top) #f)
                    (%let ((round i)) (%set! made (%intrinsic cons (%lambda () round) made)))
                    (%set! i (%intrinsic + i 1)))
                  (%intrinsic cons (%app (%intrinsic car made)) (%app (%intrinsic car (%intrinsic cdr made)))))";
    assert_eq!(eval(made), "(2 . 1)");
}

/// A `%block` has the value of its body, or the value of a `%break` of it. A `%break` with a value gives a loop that value.
#[test]
fn blocks_and_breaks_with_values() {
    let first = "(%let ((first (%lambda (items)
                                  (%block return
                                    (%if (%intrinsic null? items) (%break return 'empty) #f)
                                    (%intrinsic car items)))))
                   (%intrinsic cons (%app first '()) (%app first '(1 2))))";
    assert_eq!(eval(first), "(empty . 1)");
    // A `%break` of a block from inside a loop leaves both. The block's value is used by the call around it.
    let found = "(%let ((i 0))
                   (%intrinsic cons 'found
                     (%block search
                       (%loop top
                         (%set! i (%intrinsic + i 1))
                         (%if (%intrinsic eq? i 4) (%break search i) #f))
                       'never)))";
    assert_eq!(eval(found), "(found . 4)");
    assert_eq!(eval("(%intrinsic cons (%loop once (%break once 5)) 'after)"), "(5 . after)");
    // A `%continue` of a block is found by the compiler.
    assert_eq!(error("(%block top (%continue top))"), (Jump, "(%continue top)"));
}

#[test]
fn bad_loops_and_jumps() {
    assert_eq!(error("(%break nowhere)"), (Label, "nowhere"));
    assert_eq!(error("(%loop top (%continue other))"), (Label, "other"));
    assert_eq!(error("(%let ((x 1)) (%loop top (%break top)) (%break top))").0, Label);
    assert_eq!(error("(%loop top)"), (BadShape, "(%loop top)"));
    assert_eq!(error("(%loop 5 'a)"), (BadShape, "5"));
    assert_eq!(error("(%break)"), (BadShape, "(%break)"));
    assert_eq!(error("(%break top 1 2)"), (BadShape, "(%break top 1 2)"));
    assert_eq!(error("(%loop top (%continue top 1))"), (BadShape, "(%continue top 1)"));
    // A jump where a value is needed is found by the compiler.
    assert_eq!(error("(%loop top (%intrinsic cons 'a (%break top)))"), (Jump, "(%break top)"));
    assert_eq!(error("(%loop top (%if (%break top) 'a 'b))"), (Jump, "(%break top)"));
    // A jump in a lambda inside the loop is found by the expander.
    assert_eq!(error("(%loop top (%app (%lambda () (%break top))) (%break top))"), (LabelInLambda, "top"));
    assert_eq!(eval("(%loop top (%app (%lambda () (%block inner (%break inner 1)))) (%break top 2))"), "2");
}

