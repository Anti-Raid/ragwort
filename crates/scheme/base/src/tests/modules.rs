use ragwort_common_front::module::Resolver;
use ragwort_common_types::pair::Pair;
use ragwort_common_types::string::Strings;

use super::*;

/// A resolver that finds the modules registered in root 3.
struct Registry;

impl<'gc> Resolver<'gc> for Registry {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        let name = Symbols::of(mc.root(0))?.intern_str(&Strings::new(mc), name).ok()?.value(mc);
        let mut entries = Pairs::new(mc).elements(mc.root(3)).filter_map(Pair::of);
        entries.find(|entry| entry.head(mc) == name)?.tail(mc).downcast::<Module>(mc)
    }
}

/// Loads the module `name` from the Scheme source `text`, runs it, and registers it so that modules
/// loaded later can require it. Returns the written form of its last form's value, or the fault that a form raised.
pub(super) fn module_in(arena: &mut Arena, name: &str, text: &str) -> Result<Result<String, Fault>, Error> {
    arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let libraries: Vec<Gc<Module>> = Pairs::new(mc).elements(mc.root(2)).map(|module| module.downcast::<Module>(mc).unwrap()).collect();
        let session = SyntaxSession::new(mc, text).unwrap();
        let loaded = load(mc, symbols, name, Some(&ragwort_printer_scheme::PRINTER), &[&session], &libraries, &mut Registry)?;
        Ok(run_and_register(mc, name, loaded))
    })
}

/// Runs the forms of `loaded`, and registers its module as `name`.
fn run_and_register<'gc>(mc: &Mutation<'gc>, name: &str, loaded: ragwort_common_front::module::Loaded<'gc>) -> Result<String, Fault> {
    let symbols = Symbols::of(mc.root(0)).unwrap();
    let mut last = Value::VOID;
    for thunk in loaded.thunks {
        last = run(mc, thunk)?;
    }
    let name = symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc);
    let entry = Pairs::new(mc).list_with_tail(vec![name], Value::object(mc, loaded.module)).unwrap();
    mc.set_root(3, Pairs::new(mc).list_with_tail(vec![entry], mc.root(3)).unwrap());
    Ok(show(mc, last))
}

/// Creates an arena with a module `lib` registered. `lib` provides `twice`, `bump!` and `total`. `total` is the number of
/// calls of `bump!`, which assigns it.
fn with_lib() -> Arena {
    let mut arena = arena();
    let lib = "(provide twice bump! (rename-out (count total)))
               (define count 0)
               (define (twice x) (+ x x))
               (define (bump!) (set! count (+ count 1)) count)";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    arena
}

#[test]
fn modules_require_what_other_modules_provide() {
    let mut arena = with_lib();
    fn eval(arena: &mut Arena, text: &str) -> String {
        module_in(arena, "main", text).unwrap().unwrap()
    }
    // A read of an export that its module assigns gives the value that the export has at the time of the read.
    assert_eq!(eval(&mut arena, "(require lib) (let* ((a (bump!)) (b (bump!))) (list (twice 4) a b total))"), "(8 1 2 2)");
    assert_eq!(eval(&mut arena, "(require (prefix-in l: lib)) (l:twice 2)"), "4");
    assert_eq!(eval(&mut arena, "(require (rename-in lib (twice double))) (double 3)"), "6");
    assert_eq!(eval(&mut arena, "(require (only-in lib twice) (except-in lib twice bump!)) (list (twice 1) total)"), "(2 2)");
    // A definition of the module shadows a prelude export of the same name. A definition of a name that the module requires is a conflict instead.
    assert_eq!(eval(&mut arena, "(require lib) (define (car x) (twice x)) (car 5)"), "10");
}

#[test]
fn calls_of_wrappers_of_another_module_run_operands_in_order() {
    // A call of a procedure that is one operation becomes that operation. The operands still run once each and in order, even
    // where the operation reads them in another order, twice, or not at all.
    let mut arena = arena();
    let lib = "(provide swap twice-of second)
               (define (swap a b) (rg/intr cons b a))
               (define (twice-of a) (rg/intr cons a a))
               (define (second a b) (rg/intr car b))";
    module_in(&mut arena, "wrappers", lib).unwrap().unwrap();
    let main = "(require wrappers)
                (define trail '())
                (define (note x) (set! trail (cons x trail)) x)
                (list (swap (note 1) (note 2)) (swap 3 4) (twice-of (note 5)) (second (note '(6)) (note '(7))) (reverse trail))";
    assert_eq!(module_in(&mut arena, "main", main).unwrap().unwrap(), "((2 . 1) (4 . 3) (5 . 5) 7 (1 2 5 (6) (7)))");
}

#[test]
fn modules_mistakes_point_at_themselves() {
    let mut arena = with_lib();
    fn error(arena: &mut Arena, text: &str) -> (ExpandErrorKind, String) {
        match module_in(arena, "main", text) {
            Err(Error::Expand(e)) => (e.kind, text[e.start as usize..e.end as usize].to_string()),
            other => panic!("{text} expanded: {other:?}"),
        }
    }
    assert_eq!(error(&mut arena, "(require nowhere)"), (Resolve, "nowhere".into()));
    assert_eq!(error(&mut arena, "(require (only-in lib nope))"), (NotProvided, "nope".into()));
    assert_eq!(error(&mut arena, "(require (rename-in lib (nope x)))"), (NotProvided, "(nope x)".into()));
    // A list that is no filter is a group of specs, so a misspelt filter is read as a module's name.
    assert_eq!(error(&mut arena, "(require (sideways lib))"), (Resolve, "sideways".into()));
    assert_eq!(error(&mut arena, "(require (only-in))"), (BadSyntax, "(only-in)".into()));
    assert_eq!(error(&mut arena, "(require ())"), (BadSyntax, "()".into()));
    assert_eq!(error(&mut arena, "(require lib) (define twice 1)"), (Conflict, "twice".into()));
    assert_eq!(error(&mut arena, "(require lib) (set! total 1)"), (Immutable, "total".into()));
    assert_eq!(error(&mut arena, "(require (only-in lib twice)) bump!"), (Unbound, "bump!".into()));
    assert_eq!(error(&mut arena, "(provide nope)"), (NotDefined, "nope".into()));
    assert_eq!(error(&mut arena, "(define a 1) (provide a (rename-out (a a)))"), (Duplicate, "(a a)".into()));
    assert_eq!(error(&mut arena, "(define a 1) (define a 2)"), (Duplicate, "a".into()));
    assert_eq!(error(&mut arena, "(let () (require lib) 1)"), (Definition, "(require lib)".into()));
    assert_eq!(error(&mut arena, "(if #t (provide x) 1)"), (Definition, "(provide x)".into()));
    // A name that nothing defines is an expansion error, before any code runs. That holds wherever the name occurs.
    assert_eq!(error(&mut arena, "(define (f) (g)) (define (g) 1) (define (h) nowhere)"), (Unbound, "nowhere".into()));
    // A transformer runs before the module's variables are defined.
    assert_eq!(error(&mut arena, "(define helper 1) (define-syntax m (lambda (s) helper)) (m)"), (Phase, "(lambda (s) helper)".into()));
}

#[test]
fn a_variable_used_before_its_definition_runs_is_unbound() {
    let mut arena = arena();
    fn eval(arena: &mut Arena, text: &str) -> Result<String, Fault> {
        module_in(arena, "main", text).unwrap()
    }
    assert_eq!(eval(&mut arena, "(define (f) y) (define r (f)) (define y 1)"), Err(Fault::Unbound));
    assert_eq!(eval(&mut arena, "(define y 1) (define (f) y) (f)"), Ok("1".into()));
}

/// Returns the kind of the expansion error of the module `text`, and the text that the error points at.
fn provide_error(arena: &mut Arena, text: &str) -> (ExpandErrorKind, String) {
    match module_in(arena, "main", text) {
        Err(Error::Expand(e)) => (e.kind, text[e.start as usize..e.end as usize].to_string()),
        other => panic!("{text} expanded: {other:?}"),
    }
}

#[test]
fn except_out_leaves_names_out_of_a_spec() {
    let mut arena = arena();
    // `helper` is left out of the variables. Of its three external names, nested `except-out`s leave out two.
    let parts = "(provide (except-out (all-var-defined-out) helper) (except-out (except-out (rename-out (helper aid) (helper other) (helper third)) other) third))
                 (define (helper x) (* x 2))
                 (define (twice x) (helper x))";
    module_in(&mut arena, "parts", parts).unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "user", "(require parts) (list (twice 2) (aid 3))"), Ok(Ok("(4 6)".into())));
    assert_eq!(provide_error(&mut arena, "(require parts) helper"), (Unbound, "helper".into()));
    assert_eq!(provide_error(&mut arena, "(require (only-in parts other))"), (NotProvided, "other".into()));
    // A name that the spec does not export is a mistake, and so is an `except-out` without names.
    assert_eq!(provide_error(&mut arena, "(define a 1) (provide (except-out (all-defined-out) b))"), (NotProvided, "b".into()));
    assert_eq!(provide_error(&mut arena, "(define a 1) (provide (except-out (all-defined-out)))"), (BadSyntax, "(except-out (all-defined-out))".into()));
    assert_eq!(provide_error(&mut arena, "(define a 1) (provide (except-out a 5))"), (BadSyntax, "5".into()));
}

#[test]
fn a_name_that_starts_with_percent_is_private() {
    let mut arena = arena();
    // `all-defined-out` and `all-var-defined-out` leave out `%` names, variables and macros alike.
    let all = "(provide (all-defined-out))
               (define (%double x) (* x 2))
               (define-syntax %twice (syntax-rules () ((_ e) (begin e e))))
               (define (quadruple x) (%double (%double x)))";
    module_in(&mut arena, "all", all).unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "all-user", "(require all) (quadruple 3)"), Ok(Ok("12".into())));
    assert_eq!(provide_error(&mut arena, "(require all) (%double 1)"), (Unbound, "%double".into()));
    assert_eq!(provide_error(&mut arena, "(require (only-in all %twice))"), (NotProvided, "%twice".into()));
    module_in(&mut arena, "vars", "(provide (all-var-defined-out)) (define %hidden 1) (define shown 2)").unwrap().unwrap();
    assert_eq!(provide_error(&mut arena, "(require vars) %hidden"), (Unbound, "%hidden".into()));
    // A module can still export a private name by name.
    module_in(&mut arena, "named", "(provide (all-defined-out) %hidden) (define %hidden 3)").unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "named-user", "(require named) %hidden"), Ok(Ok("3".into())));
}

#[test]
fn names_required_for_syntax_are_for_transformers() {
    let mut arena = with_lib();
    fn eval(arena: &mut Arena, text: &str) -> String {
        module_in(arena, "main", text).unwrap().unwrap()
    }
    fn error(arena: &mut Arena, text: &str) -> (ExpandErrorKind, String) {
        match module_in(arena, "main", text) {
            Err(Error::Expand(e)) => (e.kind, text[e.start as usize..e.end as usize].to_string()),
            other => panic!("{text} expanded: {other:?}"),
        }
    }
    let quadruple = "(define-syntax quadruple (lambda (stx) (syntax-case stx () ((_ n) (datum->syntax stx (twice (twice (syntax->datum #'n))))))))";
    // A transformer, a `define-for-syntax` definition and a `let-syntax` transformer use the names.
    assert_eq!(eval(&mut arena, &format!("(require (for-syntax lib)) {quadruple} (quadruple 3)")), "12");
    assert_eq!(eval(&mut arena, "(require (for-syntax (only-in lib twice))) (define-for-syntax four (twice 2)) (let-syntax ((m (lambda (stx) (datum->syntax stx (twice four))))) (m))"), "8");
    // Run-time code does not, also not the code of a macro's output.
    assert_eq!(error(&mut arena, "(require (for-syntax lib)) (twice 2)"), (ForSyntax, "twice".into()));
    assert_eq!(error(&mut arena, "(require (for-syntax lib)) (define (f) twice)"), (ForSyntax, "twice".into()));
    assert_eq!(error(&mut arena, "(require (for-syntax lib)) (define-syntax m (lambda (stx) #'(twice 2))) (m)"), (ForSyntax, "twice".into()));
    assert_eq!(error(&mut arena, "(require (for-syntax (prefix-in l: lib))) (l:twice 2)"), (ForSyntax, "l:twice".into()));
    // A name that the module also requires plainly is for both, whichever comes first. A local variable of the same name is no import.
    assert_eq!(eval(&mut arena, &format!("(require (for-syntax lib) lib) {quadruple} (list (quadruple 3) (twice 1))")), "(12 2)");
    assert_eq!(eval(&mut arena, &format!("(require lib (for-syntax lib)) {quadruple} (list (quadruple 3) (twice 1))")), "(12 2)");
    assert_eq!(eval(&mut arena, "(require (for-syntax lib) (only-in lib bump!)) (let ((twice 5)) (list twice (bump!)))"), "(5 1)");
    assert_eq!(error(&mut arena, "(require (for-syntax lib) (only-in lib bump!)) (list (bump!) (twice 1))"), (ForSyntax, "twice".into()));
    assert_eq!(error(&mut arena, "(require (for-syntax nowhere))"), (Resolve, "nowhere".into()));
}

#[test]
fn compile_time_variables_are_shared_by_files_and_modules() {
    let mut arena = arena();
    // The second file of the module uses what the first one defines.
    let first = "(define-for-syntax (twice x) (* 2 x)) (define-for-syntax count 100)";
    let second = "(provide doubled next (for-syntax twice))
                  (define-syntax doubled (lambda (stx) (syntax-case stx () ((_ n) (datum->syntax stx (twice (syntax->datum #'n)))))))
                  (define-syntax next (lambda (stx) (set! count (+ count 1)) (datum->syntax stx count)))
                  (list (doubled 4) (next))";
    let value = arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let libraries: Vec<Gc<Module>> = Pairs::new(mc).elements(mc.root(2)).map(|module| module.downcast::<Module>(mc).unwrap()).collect();
        let sessions = [SyntaxSession::new(mc, first).unwrap(), SyntaxSession::new(mc, second).unwrap()];
        let loaded = load(mc, symbols, "two", Some(&ragwort_printer_scheme::PRINTER), &[&sessions[0], &sessions[1]], &libraries, &mut Registry).unwrap();
        run_and_register(mc, "two", loaded).unwrap()
    });
    assert_eq!(value, "(8 101)");
    fn error(arena: &mut Arena, text: &str) -> (ExpandErrorKind, String) {
        match module_in(arena, "main", text) {
            Err(Error::Expand(e)) => (e.kind, text[e.start as usize..e.end as usize].to_string()),
            other => panic!("{text} expanded: {other:?}"),
        }
    }
    // A module that requires it gets a provided compile-time variable for its own transformers. The variable is one: the count goes on.
    let quad = "(require two) (define-syntax quad (lambda (stx) (syntax-case stx () ((_ n) (datum->syntax stx (twice (twice (syntax->datum #'n))))))))
                (list (quad 3) (next) (doubled 1))";
    assert_eq!(module_in(&mut arena, "main", quad).unwrap().unwrap(), "(12 102 2)");
    assert_eq!(error(&mut arena, "(require two) (twice 3)"), (ForSyntax, "twice".into()));
    // Only the module that defines a compile-time variable assigns it, as with any other variable.
    assert_eq!(error(&mut arena, "(require two) (define-syntax m (lambda (stx) (set! twice 1) stx))"), (Immutable, "twice".into()));
    // `count` is not provided.
    assert_eq!(error(&mut arena, "(require two) (define-syntax m (lambda (stx) (datum->syntax stx count))) (m)"), (Unbound, "count".into()));
    // `all-defined-out` provides the compile-time variables too, so each input of a REPL sees those of the inputs before it.
    module_in(&mut arena, "all", "(provide (all-defined-out)) (define-for-syntax (thrice x) (* 3 x)) (define plain 1)").unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "main", "(require all) (define-syntax m (lambda (stx) (datum->syntax stx (thrice 2)))) (list (m) plain)").unwrap().unwrap(), "(6 1)");
    assert_eq!(error(&mut arena, "(provide (for-syntax (nested)))"), (BadSyntax, "(nested)".into()));
}

#[test]
fn a_subtype_in_another_module_checks_the_fields_it_inherits() {
    let mut arena = arena();
    module_in(&mut arena, "lib", "(provide (struct-out base)) (struct base ([id (lambda (v) (and (integer? v) (>= v 100)))] [name string?]))").unwrap().unwrap();
    let text = "(require lib) (struct derived base ([extra symbol?]))
                (define (try thunk) (guard (e (#t (error-object-message e))) (thunk)))
                (list (base-id (derived 100 \"n\" 's)) (try (lambda () (derived 5 \"n\" 's))) (try (lambda () (derived 100 7 's))) (try (lambda () (derived 100 \"n\" 7))) (try (lambda () (base 1 \"n\"))))";
    let rejected = |field: &str| format!("\"{field}: value rejected by field predicate\"");
    assert_eq!(module_in(&mut arena, "main", text).unwrap().unwrap(), format!("(100 {} {} {} {})", rejected("derived.id"), rejected("derived.name"), rejected("derived.extra"), rejected("base.id")));
}

#[test]
fn a_checked_field_of_another_module_is_assigned_by_its_mutator() {
    let mut arena = arena();
    let lib = "(provide make-entity set-entity-hp! entity-hp) (struct entity ([hp (lambda (v) (and (integer? v) (>= v 0))) #:mutable])) (define (make-entity) (entity 10))";
    module_in(&mut arena, "lib", lib).unwrap().unwrap();
    let text = "(require lib) (define e (make-entity))
                (define (kind thunk) (guard (e (#t (if (error-object? e) (error-object-kind e) e))) (thunk)))
                (list (kind (lambda () (set! e.hp 5))) (begin (set-entity-hp! e 7) e.hp) (kind (lambda () (set-entity-hp! e -1))) e.hp)";
    assert_eq!(module_in(&mut arena, "main", text).unwrap().unwrap(), "(checked-field 7 error 7)");
}
