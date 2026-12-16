use ragwort_common_types::gc::{Arena, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::Strings;
use ragwort_bytecode_vm::objects::{Condition, ConditionFields};
use ragwort_bytecode_vm::{Fault, Intrinsic, MIN_SEGMENT, Machine, Op, Outcome};
use ragwort_bytecode_vm::HostLib;
use ragwort_bytecode_vm::host::{HostLibrary, host_call};
use ragwort_common_front::Callable;

use super::*;

#[path = "macros.rs"]
mod macros;
#[path = "hosts.rs"]
mod hosts;

/// Creates an arena for a test. Root 0 holds the symbol table. Root 1 holds the `scheme` module, which every test module requires implicitly. Root 2 holds the
/// modules that other modules can require, as a list of `(name . module)` pairs. It starts with Scheme's libraries, which have already run.
fn arena() -> Arena {
    let arena = Arena::new(1 << 24, 3);
    arena.mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).unwrap();
        mc.set_root(0, symbols.value(mc));
        let built = scheme(mc, symbols).unwrap();
        for &thunk in &built.thunks {
            run(mc, thunk).unwrap();
        }
        mc.set_root(1, Value::object(mc, built.all()));
        let mut modules = Value::NULL;
        for &(name, module) in &built.modules {
            let name = symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc);
            let entry = Pairs::new(mc).cons(name, Value::object(mc, module)).unwrap().value(mc);
            modules = Pairs::new(mc).cons(entry, modules).unwrap().value(mc);
        }
        mc.set_root(2, modules);
    });
    arena
}

fn run<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
    loop {
        match machine.run(mc).unwrap() {
            Outcome::Paused => {}
            Outcome::Done(value) => return Ok(value),
            Outcome::Raised(raised) => return Err(raised.downcast::<Condition>(mc).expect("a condition").failure(mc).unwrap().fault),
            _ => panic!("yielded"),
        }
    }
}

/// A [`Resolver`] that finds the modules registered in root 2.
struct Registry;

impl<'gc> Resolver<'gc> for Registry {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        let name = Symbols::of(mc.root(0))?.intern_str(&Strings::new(mc), name).ok()?.value(mc);
        let mut entries = Pairs::new(mc).elements(mc.root(2)).filter_map(Pair::of);
        entries.find(|entry| entry.head(mc) == name)?.tail(mc).downcast::<Module>(mc)
    }
}

/// Loads the module `name` from `files`, runs it, and registers it so that modules loaded later
/// can require it. Returns the written form of the last form's value, or the fault that a form raised.
fn module_in(arena: &mut Arena, name: &str, files: &[&str]) -> Result<Result<String, Fault>, Error> {
    arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let prelude = mc.root(1).downcast::<Module>(mc).unwrap();
        let sessions: Vec<SyntaxSession> = files.iter().map(|text| SyntaxSession::new(mc, text).unwrap()).collect();
        let files: Vec<&SyntaxSession> = sessions.iter().collect();
        let loaded = load(mc, symbols, &Source { name, callable: Callable::NONE, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[prelude] }, &mut Registry)?;
        let mut last = Value::VOID;
        for thunk in loaded.thunks {
            match run(mc, thunk) {
                Ok(value) => last = value,
                Err(fault) => return Ok(Err(fault)),
            }
        }
        let name = symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc);
        let entry = Pairs::new(mc).list_with_tail(vec![name], Value::object(mc, loaded.module)).unwrap();
        mc.set_root(2, Pairs::new(mc).list_with_tail(vec![entry], mc.root(2)).unwrap());
        Ok(Ok(ragwort_printer_scheme::to_string(mc, last, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap()))
    })
}

/// Works like [`module_in`], for a module whose files name the host calls of [`HOSTS`] with `rg/intr`.
fn module_calling(arena: &mut Arena, name: &str, files: &[&str]) -> Result<Result<String, Fault>, Error> {
    arena.mutate(|mc| {
        let symbols = Symbols::of(mc.root(0)).unwrap();
        let prelude = mc.root(1).downcast::<Module>(mc).unwrap();
        let sessions: Vec<SyntaxSession> = files.iter().map(|text| SyntaxSession::new(mc, text).unwrap()).collect();
        let files: Vec<&SyntaxSession> = sessions.iter().collect();
        let loaded = load(mc, symbols, &Source { name, callable: HOSTED, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[prelude] }, &mut Registry)?;
        let mut last = Value::VOID;
        for thunk in loaded.thunks {
            match run_hosted(mc, thunk) {
                Ok(value) => last = value,
                Err(fault) => return Ok(Err(fault)),
            }
        }
        let name = symbols.intern_str(&Strings::new(mc), name).unwrap().value(mc);
        let entry = Pairs::new(mc).list_with_tail(vec![name], Value::object(mc, loaded.module)).unwrap();
        mc.set_root(2, Pairs::new(mc).list_with_tail(vec![entry], mc.root(2)).unwrap());
        Ok(Ok(ragwort_printer_scheme::to_string(mc, last, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap()))
    })
}

/// A library with one host call: `add` adds two fixnums.
#[derive(HostLibrary)]
#[host_library(crate = ragwort_bytecode_vm::host)]
enum Calc {
    Add,
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "add")]
fn add(first: i64, second: i64) -> Result<i64, Fault> {
    first.checked_add(second).ok_or(Fault::OutOfRange)
}

/// The libraries of the machines that run the tests' code.
static HOSTS: [HostLib; 5] = [
    HostLib::of::<Calc>(),
    HostLib::of::<sums::Sums>(),
    HostLib::of::<products::Products>(),
    HostLib::of::<events::Events>(),
    HostLib::of::<shaped::Shaped>(),
];

/// The host calls of [`HOSTS`], for compiling and saving.
const HOSTED: Callable = Callable::new(&[Calc::DEFS, sums::Sums::DEFS, products::Products::DEFS, events::Events::DEFS, shaped::Shaped::DEFS]);

/// Works like [`run`], in a machine with [`HOSTS`].
fn run_hosted<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
    machine.set_hosts(&HOSTS);
    loop {
        match machine.run(mc).unwrap() {
            Outcome::Paused => {}
            Outcome::Done(value) => return Ok(value),
            Outcome::Raised(raised) => return Err(raised.downcast::<Condition>(mc).expect("a condition").failure(mc).unwrap().fault),
            _ => panic!("yielded"),
        }
    }
}

#[test]
fn scheme_calls_intrinsics_with_rg_intr() {
    let mut arena = arena();
    let bindings = "(provide add) (define (add a b) (rg/intr + a b)) (add 2 3)";
    assert_eq!(module_in(&mut arena, "host", &[bindings]), Ok(Ok("5".into())));
    assert_eq!(module_in(&mut arena, "bot", &["(require \"host\") (add 4 5)"]), Ok(Ok("9".into())));
    // `rg/intr` names the machine operations too. `mark-value` gives its default when no mark has the key.
    assert_eq!(module_in(&mut arena, "marks", &["(rg/intr mark-value 'missing 7)"]), Ok(Ok("7".into())));
    let unknown = module_in(&mut arena, "plain", &["(rg/intr frob 1 2)"]);
    assert!(matches!(&unknown, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::UnknownIntrinsic), "{unknown:?}");
}

#[test]
fn intrinsic_wrappers_inline_into_the_modules_that_require_them() {
    let mut arena = arena();
    let bindings = "(define (add a b) (rg/intr + a b)) (provide (all-defined-out))";
    assert_eq!(module_in(&mut arena, "host", &[bindings]), Ok(Ok("#<void>".into())));
    // A module that names no group requires `host` and calls the wrapper. A third module
    // requires the second and calls a procedure that wraps the wrapper.
    let wrapper = "(require \"host\") (define (add10 n) (add n 10)) (provide add10) (add 1 2)";
    assert_eq!(module_in(&mut arena, "mid", &[wrapper]), Ok(Ok("3".into())));
    assert_eq!(module_in(&mut arena, "bot", &["(require \"mid\") (list (add10 5) (map add10 '(1 2)))"]), Ok(Ok("(15 (11 12))".into())));
}

#[test]
fn a_modules_files_are_one_body() {
    let mut arena = arena();
    // Code in each file refers by name to the definitions of the other file. The exception is a definition that a macro
    // introduces hygienically.
    let first = "(define (inc x) (+ x 1))
                 (define-syntax def-hidden (syntax-rules () ((_ get) (begin (define secret 42) (define (get) secret)))))
                 (def-hidden get-secret)
                 (define (use) (list (twice 5) (inc 10) (get-secret)))";
    let second = "(define (twice x) (+ x x))
                  (define result (use))
                  result";
    assert_eq!(module_in(&mut arena, "main", &[first, second]), Ok(Ok("(10 11 42)".into())));
    let defines = "(define-syntax def-hidden (syntax-rules () ((_ get) (begin (define secret 42) (define (get) secret))))) (def-hidden get-secret)";
    assert_eq!(module_in(&mut arena, "other", &[defines, "(get-secret)"]), Ok(Ok("42".into())));
    let hidden = module_in(&mut arena, "other", &[defines, "secret"]);
    assert!(matches!(&hidden, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{hidden:?}");
    // A module can provide definitions from any of its files.
    let provides = "(provide twice) (define (twice x) (+ x x))";
    module_in(&mut arena, "mixed", &["(provide inc) (define (inc x) (+ x 1))", provides]).unwrap().unwrap();
    let main = module_in(&mut arena, "user", &["(require mixed) (inc (twice 2))"]);
    assert_eq!(main, Ok(Ok("5".into())));
}

#[test]
fn keyword_procedures_are_called_across_modules_and_files() {
    let mut arena = arena();
    let lib = "(provide greet) (define (greet name #:greeting [greeting \"hi\"]) (string-append greeting \" \" name))";
    module_in(&mut arena, "lib", &[lib]).unwrap().unwrap();
    let user = module_in(&mut arena, "user", &["(require lib) (list (greet \"al\") (greet \"al\" #:greeting \"yo\"))"]);
    assert_eq!(user, Ok(Ok("(\"hi al\" \"yo al\")".into())));
    // Within one module, code in each file calls the core of a keyword procedure that the other file defines.
    let first = "(define (f #:k [k 1]) k) (define (use) (g #:j 3))";
    let second = "(define (g #:j j) (f #:k j)) (use)";
    assert_eq!(module_in(&mut arena, "main", &[first, second]), Ok(Ok("3".into())));
    let ops = arena.mutate(|mc| {
        let (symbols, prelude) = (Symbols::of(mc.root(0)).unwrap(), mc.root(1).downcast::<Module>(mc).unwrap());
        let sessions = [SyntaxSession::new(mc, first).unwrap(), SyntaxSession::new(mc, second).unwrap()];
        let files = [&sessions[0], &sessions[1]];
        let loaded = load(mc, symbols, &Source { name: "main", callable: Callable::NONE, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[prelude] }, &mut Registry).unwrap();
        for thunk in loaded.thunks {
            run(mc, thunk).unwrap();
        }
        let items = ragwort_bytecode_vm::objects::ModuleFields::items(loaded.module, mc);
        let closures = (0..items.len()).filter_map(|i| items.get(i).downcast::<ragwort_bytecode_vm::objects::Closure>(mc));
        let code = closures.map(|f| ragwort_bytecode_vm::objects::ClosureFields::code(f, mc).unwrap());
        code.map(|code| listing(ragwort_bytecode_vm::objects::BytecodeFields::ops(code, mc).unwrap())).collect::<Vec<_>>().join("\n")
    });
    assert!(ops.contains("Call") && !ops.contains("KeywordApply"), "{ops}");
    // Only the compiler makes a keyword procedure. A core made by hand could see the value that stands for an omitted keyword.
    let made = module_in(&mut arena, "made", &["(rg/intr keyword-procedure #f (lambda (k) k) '(#:k) '())"]);
    assert!(matches!(&made, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::UnknownIntrinsic), "{made:?}");
}

/// Loads and runs `text` as the Scheme module `name`. Returns the instructions of the procedures that the module defines, as
/// debug text.
fn closure_ops(arena: &mut Arena, name: &str, text: &str) -> String {
    arena.mutate(|mc| {
        let (symbols, prelude) = (Symbols::of(mc.root(0)).unwrap(), mc.root(1).downcast::<Module>(mc).unwrap());
        let session = SyntaxSession::new(mc, text).unwrap();
        let files = [&session];
        let loaded = load(mc, symbols, &Source { name, callable: Callable::NONE, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[prelude] }, &mut Registry).unwrap();
        for thunk in loaded.thunks {
            run(mc, thunk).unwrap();
        }
        let items = ragwort_bytecode_vm::objects::ModuleFields::items(loaded.module, mc);
        let closures = (0..items.len()).filter_map(|i| items.get(i).downcast::<ragwort_bytecode_vm::objects::Closure>(mc));
        let code = closures.map(|f| ragwort_bytecode_vm::objects::ClosureFields::code(f, mc).unwrap());
        code.map(|code| listing(ragwort_bytecode_vm::objects::BytecodeFields::ops(code, mc).unwrap())).collect::<Vec<_>>().join("\n")
    })
}

/// Returns how many times `name` occurs in `ops` as a whole word. The name of an instruction or of an intrinsic is a whole word.
fn count(ops: &str, name: &str) -> usize {
    ops.split(|c: char| !c.is_alphanumeric()).filter(|&word| word == name).count()
}

/// Returns the number of calls in `ops` of the intrinsic named `name`, such as `string-length`.
fn intrinsic_calls(ops: &str, name: &str) -> usize {
    let Some(intrinsic) = Intrinsic::find(name) else {
        return 0;
    };
    count(ops, &format!("{intrinsic:?}"))
}

/// Returns `ops` as their debug text, with the name of each intrinsic in place of its number.
pub(crate) fn listing(ops: &[Op]) -> String {
    let mut parts = Vec::with_capacity(ops.len());
    for op in ops {
        let mut text = format!("{op:?}");
        if let Some(number) = intrinsic_number(op)
            && let Some(intrinsic) = Intrinsic::from_u16(number)
        {
            text = text.replacen(&format!("intrinsic: {number}"), &format!("intrinsic: {intrinsic:?}"), 1);
        }
        parts.push(text);
    }
    format!("[{}]", parts.join(", "))
}

/// Returns the number of the intrinsic that `op` runs, if it is one of the intrinsic forms.
fn intrinsic_number(op: &Op) -> Option<u16> {
    match *op {
        Op::Intrinsic { intrinsic, .. }
        | Op::Intrinsic1 { intrinsic, .. }
        | Op::Intrinsic2 { intrinsic, .. }
        | Op::Intrinsic3 { intrinsic, .. }
        | Op::TailIntrinsic { intrinsic, .. }
        | Op::ApplyIntrinsic { intrinsic, .. }
        | Op::BranchIntrinsic1 { intrinsic, .. }
        | Op::BranchIntrinsic2 { intrinsic, .. } => Some(intrinsic),
        _ => None,
    }
}

/// Returns the number of procedure calls in `ops`. Calls of intrinsics are not counted.
fn calls(ops: &str) -> usize {
    count(ops, "Call") + count(ops, "TailCall")
}

/// A procedure that only its own definition names gets no template. A call that a macro builds from a string still runs it, but
/// is not inlined. A procedure that another form names, or that the module exports, keeps its template.
#[test]
fn procedures_that_no_other_form_names_get_no_template() {
    let mut arena = arena();
    // `helper` adds 100. Each copy of its body in the code is one `AddImm`.
    let helper = "(define (helper x) (+ x 100))";
    let named = closure_ops(&mut arena, "named", &format!("{helper} (define (use y) (helper y))"));
    assert_eq!(count(&named, "AddImm"), 2, "{named}");
    let built = format!(
        "{helper}
         (define-syntax call-built
           (lambda (stx) (syntax-case stx () ((_ e) (with-syntax ((h (datum->syntax stx (string->symbol (string-append \"hel\" \"per\"))))) #'(h e))))))
         (define (use y) (call-built y))"
    );
    let ops = closure_ops(&mut arena, "built", &built);
    assert_eq!(count(&ops, "AddImm"), 1, "{ops}");
    assert_eq!(module_in(&mut arena, "built-run", &[&format!("{built} (use 1)")]).unwrap().unwrap(), "101");
    // An exported procedure keeps its template, so a module that requires it can inline it.
    module_in(&mut arena, "exports", &[&format!("(provide helper) {helper}")]).unwrap().unwrap();
    let user = closure_ops(&mut arena, "user", "(require exports) (define (use y) (helper y))");
    assert_eq!(count(&user, "AddImm"), 1, "{user}");
}

#[test]
fn chains_of_tests_of_the_kind_jump_by_a_table() {
    let mut arena = arena();
    // Four tests of the kind of one variable are one switch on the kind. No test is left.
    let chain = closure_ops(&mut arena, "chain", "(define (f x) (cond [(null? x) 'a] [(pair? x) 'b] [(string? x) 'c] [(number? x) 'd] [else 'e]))");
    let tests = count(&chain, "IsNull") + count(&chain, "IsPair") + count(&chain, "IsString") + count(&chain, "IsNumber");
    assert_eq!((count(&chain, "SwitchKind"), tests), (1, 0), "{chain}");
    // Three tests are a switch too. Two stay branches.
    let three = closure_ops(&mut arena, "three", "(define (f x) (cond [(null? x) 'a] [(pair? x) 'b] [(string? x) 'c] [else 'd]))");
    assert_eq!(count(&three, "SwitchKind"), 1, "{three}");
    let short = closure_ops(&mut arena, "short", "(define (f x) (cond [(null? x) 'a] [(pair? x) 'b] [else 'd]))");
    assert_eq!(count(&short, "SwitchKind"), 0, "{short}");
    // An `or` of tests and a `not` of one are tests of the kind too.
    let joined = "(define (f x) (cond [(or (null? x) (pair? x)) 'a] [(string? x) 'b] [(symbol? x) 'c] [(not (number? x)) 'd] [else 'e]))";
    let joined = closure_ops(&mut arena, "joined", joined);
    assert_eq!((count(&joined, "SwitchKind"), count(&joined, "IsNull") + count(&joined, "IsPair")), (1, 0), "{joined}");
    // A test that is no test of the kind ends the run. The tests after it are a switch of their own. The number of the kind is
    // found once, and both switches jump by it. The `list?` test is gone: `x` is no empty list and no pair there, so it is `#f`.
    let broken = "(define (f x) (cond [(null? x) 'a] [(pair? x) 'b] [(string? x) 'c] [(number? x) 'd] [(list? x) 'never]
                                      [(symbol? x) 'e] [(keyword? x) 'f] [(char? x) 'g] [(vector? x) 'h] [else 'i]))";
    let broken = closure_ops(&mut arena, "broken", broken);
    assert_eq!((count(&broken, "KindIndex"), count(&broken, "Switch"), count(&broken, "IsList")), (1, 2, 0), "{broken}");
    // A `case` on the name of the kind is the same switch, and the name is never made.
    let named = closure_ops(&mut arena, "named", "(define (f x) (case (type-of x) [(null pair) 'a] [(string) 'b] [(number) 'c] [(symbol) 'd] [else 'e]))");
    assert_eq!((count(&named, "SwitchKind"), count(&named, "TypeOf") + count(&named, "SwitchKeys") + count(&named, "SwitchTable")), (1, 0), "{named}");
    // One comparison of the name is the type predicate of the kind.
    let one = closure_ops(&mut arena, "one", "(define (f x) (if (eq? (type-of x) 'pair) 'a 'b))");
    assert_eq!((count(&one, "IsPair"), count(&one, "TypeOf")), (1, 0), "{one}");
}

#[test]
fn a_lambda_that_receives_values_takes_them_in_place() {
    let mut arena = arena();
    // The producer is called, and its values are taken into registers. No closure is made for the consumer, and it is not called.
    let text = "(define produce #f) (define (f n) (let-values (((a b) (produce n))) (+ a b n)))";
    let ops = closure_ops(&mut arena, "taken", text);
    let call = ops.lines().last().unwrap();
    assert_eq!((count(call, "TakeValues"), count(call, "NewClosure"), count(call, "CallReceived")), (1, 0, 0), "{call}");
    // A consumer that takes the rest of the values as a list is called with them.
    let text = "(define produce #f) (define (f n) (call-with-values (lambda () (produce n)) (lambda (a . more) (cons a more))))";
    let ops = closure_ops(&mut arena, "rest", text);
    let call = ops.lines().last().unwrap();
    assert_eq!((count(call, "TakeValues"), count(call, "TailCallReceived")), (0, 1), "{call}");
}

#[test]
fn a_checked_constructor_call_tests_its_fields_in_place() {
    let mut arena = arena();
    // Predicates are tested where the constructor is called, with no call of a procedure: a combinator, a `lambda` with a
    // variable of its own, and the predicate of a field that a subtype inherits. The constructor calls each predicate, and the
    // call of the constructor and the calls of the predicates in its expansion are inlined.
    let text = "(struct item ([id (or/c string? integer?)] [size (lambda (v) (let ((limit 100)) (if (integer? v) (< v limit) #f)))]))
                (struct special item ([extra symbol?]))
                (define (f a b c) (special a b c))";
    let ops = closure_ops(&mut arena, "checked", text);
    let call = ops.lines().last().unwrap();
    assert_eq!((count(call, "Call"), count(call, "StructFieldCheck"), count(call, "MakeStruct")), (0, 0, 1), "{call}");
    // A template holds a limited number of nodes. A constructor whose inlined predicates do not fit has no template, so a call of it
    // stays a call.
    let text = "(struct item ([id (or/c string? (and/c integer? positive?))]
                              [size (lambda (v) (let ((limit 100)) (and (integer? v) (< v limit))))]
                              [tag (not/c (or/c string? null?))]
                              [more (or/c symbol? keyword? char?)]))
                (define (f a b c d) (item a b c d))";
    let ops = closure_ops(&mut arena, "large", text);
    let call = ops.lines().last().unwrap();
    assert_eq!((count(call, "TailCall"), count(call, "MakeStruct")), (1, 0), "{call}");
    // An assignment `(set! q.y v)` is one instruction. On a struct whose type the compiler knows, it is a plain write.
    // `p` escapes twice, so it stays a struct that is written.
    let text = "(struct point (x (y #:mutable))) (define (f q v) (set! q.y v)) (define (g v h) (let ((p (point 1 2))) (set! p.y v) (h p) p))";
    let ops = closure_ops(&mut arena, "assigned", text);
    let mut closures = ops.lines().rev();
    let (known, unknown) = (closures.next().unwrap(), closures.next().unwrap());
    assert_eq!((count(unknown, "DotSetHinted"), count(unknown, "Jump")), (1, 0), "{unknown}");
    assert_eq!((count(known, "DotSetHinted"), count(known, "StructSet")), (0, 1), "{known}");
}

/// A constructor of another module calls its field predicates through that module's variables, whose templates the module keeps.
/// So a call of the constructor tests the fields in place, and so does a call of a subtype's constructor.
#[test]
fn a_constructor_of_another_module_tests_its_fields_in_place() {
    let mut arena = arena();
    let library = "(provide (struct-out item)) (struct item ([id (lambda (v) (integer? v))] [name (or/c string? symbol?)]))";
    module_in(&mut arena, "items", &[library]).unwrap().unwrap();
    let user = "(require items) (struct tagged item ([tag symbol?])) (define (f a b) (item a b)) (define (g a b c) (tagged a b c))";
    let ops = closure_ops(&mut arena, "item-user", user);
    // The constructor of `tagged`, `f` and `g`.
    let made: Vec<&str> = ops.lines().filter(|line| count(line, "MakeStruct") > 0).collect();
    assert_eq!(made.len(), 3, "{ops}");
    for call in made {
        assert_eq!(count(call, "Call"), 0, "{call}");
    }
    let run = "(require items) (struct tagged item ([tag symbol?]))
               (list (item-id (item 1 \"a\")) (guard (e (#t (error-object-message e))) (tagged 1 2 'x)) (guard (e (#t (error-object-message e))) (item 'no 'x)))";
    assert_eq!(module_in(&mut arena, "item-run", &[run]), Ok(Ok("(1 \"tagged.name: value rejected by field predicate\" \"item.id: value rejected by field predicate\")".into())));
}

#[test]
fn chains_of_tests_of_small_fixnums_jump_by_a_table() {
    let mut arena = arena();
    let switch = closure_ops(&mut arena, "switch", "(define (pick n) (rg/switch n ['a] ['b] ['c] [else 'd]))");
    assert_eq!(count(&switch, "Switch"), 1, "{switch}");
    assert_eq!(count(&switch, "Eq"), 0, "{switch}");
    // A chain that a program writes is a switch too, if it tests one value against at least three small fixnums.
    let written = closure_ops(&mut arena, "written", "(define (pick n) (if (eq? n 2) 'a (if (eqv? 0 n) 'b (if (equal? n 1) 'c 'd))))");
    assert_eq!(count(&written, "Switch"), 1, "{written}");
    // `case` tests with `memv`. A clause of several fixnums sends each of them to its body.
    let case = closure_ops(&mut arena, "case", "(define (pick n) (case n [(0 1) 'a] [(2) 'b] [(3) 'c] [else 'd]))");
    assert_eq!(count(&case, "Switch"), 1, "{case}");
    assert_eq!(count(&case, "Memv"), 0, "{case}");
    // A `match` over three variants of an enum picks the clauses of a variant by a table. The switch finds the variant itself.
    let shapes = "(enum Shape (Circle radius) (Rect width height) Empty)";
    let area = closure_ops(&mut arena, "area", &format!("{shapes} (define (area s) (match s [(Shape:Circle r) r] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))"));
    assert_eq!(count(&area, "SwitchVariant"), 1, "{area}");
    assert_eq!(count(&area, "VariantIndex"), 0, "{area}");
    // An arm knows the variant, so its field reads need no check of the type.
    let switched = area.lines().find(|line| line.contains("SwitchVariant")).unwrap();
    assert_eq!(count(switched, "StructRef"), 0, "{area}");
    assert_eq!(count(switched, "StructField"), 3, "{area}");
    // A variant known while the code is compiled picks its arm.
    let known = closure_ops(&mut arena, "known", &format!("{shapes} (define (area r) (match (Shape:Circle r) [(Shape:Circle r) r] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))"));
    assert_eq!(count(&known, "SwitchVariant") + count(&known, "VariantIndex") + count(&known, "Mul"), 0, "{known}");
    // `rg/switch` always jumps by a table, even with one arm. A constant index picks its arm while the code is compiled.
    for text in ["(define (pick n) (rg/switch n ['a] ['b] [else 'd]))", "(define (pick n) (rg/switch n ['a]))"] {
        let ops = closure_ops(&mut arena, "small", text);
        assert_eq!(count(&ops, "Switch"), 1, "{text}: {ops}");
    }
    let folded = closure_ops(&mut arena, "folded", "(define (pick) (rg/switch 1 ['a] ['b] ['c]))");
    assert_eq!(count(&folded, "Switch"), 0, "{folded}");
    // Two tests that a program writes stay branches. So do tests of different values, and tests that compare strings in two ways.
    for text in [
        "(define (pick n) (if (eq? n 0) 'a (if (eq? n 1) 'b 'd)))",
        "(define (pick n m) (if (eq? n 0) 'a (if (eq? m 1) 'b (if (eq? n 2) 'c 'd))))",
        "(define (pick s) (if (equal? s \"a\") 1 (if (eqv? s \"b\") 2 (if (equal? s \"c\") 3 4))))",
    ] {
        let ops = closure_ops(&mut arena, "branches", text);
        assert_eq!(count(&ops, "Switch") + count(&ops, "SwitchKeys") + count(&ops, "SwitchTable"), 0, "{text}: {ops}");
    }
    // A table can start at another fixnum, negative or not.
    for text in ["(define (pick n) (case n [(200) 'ok] [(201) 'created] [(204) 'empty] [else 'other]))", "(define (pick n) (case n [(-1) 'a] [(-2) 'b] [(-3) 'c] [else 'd]))"] {
        let ops = closure_ops(&mut arena, "low", text);
        assert_eq!(count(&ops, "Switch"), 1, "{text}: {ops}");
    }
    // Other keys are compared with the value one by one, up to eight of them. More are looked up in a table.
    let names = ["ready", "message-create", "interaction-create", "guild-create", "typing-start", "presence-update", "voice-state-update", "channel-create", "channel-delete", "thread-create", "resumed"];
    for (keys, op) in [(3, "SwitchKeys"), (8, "SwitchKeys"), (9, "SwitchTable"), (11, "SwitchTable")] {
        let mut clauses = String::new();
        for (position, name) in names[..keys].iter().enumerate() {
            clauses.push_str(&format!("[(\"{name}\") {position}] "));
        }
        for text in [format!("(define (pick s) (case s {clauses} [else -1]))"), format!("(define (pick s) (case s {} [else -1]))", clauses.replace('"', "")), format!("(define (pick n) (case n {} [else -1]))", (0..keys).map(|key| format!("[({}) {key}]", key * 10)).collect::<String>())] {
            let ops = closure_ops(&mut arena, "keys", &text);
            assert_eq!(count(&ops, op), 1, "{text}: {ops}");
        }
    }
}

#[test]
fn calls_with_the_same_arguments_are_made_once() {
    let mut arena = arena();
    // A call whose result depends only on its arguments reuses a dominating call with the same arguments.
    for (text, name, calls) in [
        ("(define (f s) (+ (string-length s) (string-length s)))", "string-length", 1),
        ("(define (f x y) (list (* x y) (* y x) (* x 3) (* 3 x)))", "Mul", 2),
        ("(define (f s) (if (> (string-length s) 3) (string-length s) 0))", "string-length", 1),
        // A call in one branch does not dominate the code after the branches.
        ("(define (f s c) (if c (string-length s) 0) (string-length s))", "string-length", 2),
        // A read of a vector is reused in its block, until something may write.
        ("(define (f v i) (+ (vector-ref v i) (vector-ref v i)))", "VectorRef", 1),
        ("(define (f v i) (let ([a (vector-ref v i)]) (vector-set! v i 9) (+ a (vector-ref v i))))", "VectorRef", 2),
        ("(define (f v i g) (let ([a (vector-ref v i)]) (g) (+ a (vector-ref v i))))", "VectorRef", 2),
        ("(define (f v w) (let ([a (equal? v w)]) (vector-set! v 0 9) (list a (equal? v w))))", "Equal", 2),
    ] {
        let ops = closure_ops(&mut arena, "reused", text);
        assert_eq!(count(&ops, name) + intrinsic_calls(&ops, name), calls, "{text}: {ops}");
    }
    let changed = "(let* ([v (vector 1 2)] [a (vector-ref v 0)]) (vector-set! v 0 5) (list a (vector-ref v 0) (equal? v (vector 5 2))))";
    assert_eq!(module_in(&mut arena, "changed", &[changed]), Ok(Ok("(1 5 #t)".into())));
}

/// Returns the positions of the instructions named `name` in the procedure of `ops` that has a loop, and the position where its loop
/// starts: the target of its backward jump or branch.
fn around_loop(ops: &str, name: &str) -> (Vec<usize>, usize) {
    let code = ops.lines().find(|line| line.contains("offset: -")).unwrap();
    let mut found = Vec::new();
    let mut start = None;
    for (at, op) in code.trim_matches(['[', ']']).split("}, ").enumerate() {
        if op.starts_with(name) {
            found.push(at);
        }
        if let Some((_, offset)) = op.split_once("offset: -") {
            let back: usize = offset.trim_end_matches([' ', '}']).parse().unwrap();
            start = Some(at + 1 - back);
        }
    }
    (found, start.unwrap())
}

#[test]
fn code_that_gives_the_same_value_in_each_round_runs_before_the_loop() {
    let mut arena = arena();
    let moved = [
        ("(define (f v) (let loop ([i 0] [acc 0]) (if (< i (vector-length v)) (loop (+ i 1) (+ acc (vector-ref v i))) acc)))", "Intrinsic1"),
        ("(define (f s c) (let loop ([i 0] [n 0]) (if (= i (string-length s)) n (loop (+ i 1) (if (char=? (string-ref s i) c) (+ n 1) n)))))", "Intrinsic1"),
        ("(define (f v) (let loop ([i 0] [acc 0]) (if (= i 10) acc (loop (+ i 1) (+ acc (* 3 (vector-ref v i)))))))", "LoadConst"),
    ];
    for (text, name) in moved {
        let ops = closure_ops(&mut arena, "moved", text);
        let (found, start) = around_loop(&ops, name);
        assert!(!found.is_empty() && found.iter().all(|&at| at < start), "{text}: {ops}");
    }
    // An instruction that can fault stays in the loop unless it runs in every round before anything that writes.
    let kept = [
        ("(define (f v n) (let loop ([i 0]) (if (= i n) 'done (begin (vector-length v) (loop (+ i 1))))))", "Intrinsic1"),
        ("(define (f v) (let loop ([i 0]) (vector-set! v 0 i) (if (< i (vector-length v)) (loop (+ i 1)) i)))", "Intrinsic1"),
    ];
    for (text, name) in kept {
        let ops = closure_ops(&mut arena, "kept", text);
        let (found, start) = around_loop(&ops, name);
        assert!(found.iter().any(|&at| at >= start), "{text}: {ops}");
    }
    // A module variable is loaded in each round. Another task can assign it while the loop is paused.
    let limit = "(define limit 10) (define (f) (let loop ([i 0]) (if (= i limit) i (loop (+ i 1)))))";
    let (found, start) = around_loop(&closure_ops(&mut arena, "limit", limit), "LoadSlot");
    assert!(found.iter().any(|&at| at >= start), "{limit}");
    // A load before the loop is not reused in it either.
    let poll = "(define stop 0) (define (wait) (if (= stop 1) 'early (let loop () (if (= stop 1) 'done (loop)))))";
    let (found, start) = around_loop(&closure_ops(&mut arena, "poll", poll), "LoadSlot");
    assert!(found.iter().any(|&at| at >= start), "{poll}");
    // A loop of one block compiles.
    closure_ops(&mut arena, "spin", "(define (spin) (let loop () (loop)))");
    // A field read that a test in the loop makes safe stays behind the test.
    let tested = "(struct point (x y)) (define (f s n) (let loop ([i 0] [acc 0]) (if (= i n) acc (loop (+ i 1) (if (point? s) (+ acc (point-x s)) acc))))) (list (f 'x 5) (f (point 2 0) 3))";
    assert_eq!(module_in(&mut arena, "tested", &[tested]), Ok(Ok("(0 6)".into())));
    // An instruction that can fault stays behind one before it in the header that can fault too, so the first fault is the same.
    let order = "(define (f v n) (let loop ([i n]) (if (< (quotient 1 i) (vector-length v)) (loop (- i 1)) i))) (rg/guard e (f 'x 0) e)";
    let raised = module_in(&mut arena, "order", &[order]);
    assert!(matches!(&raised, Ok(Ok(text)) if text.contains("quotient")), "{raised:?}");
    // A loop that runs no round faults where it did before.
    let none = "(define (f v n) (let loop ([i 0]) (if (= i n) 'done (begin (vector-length v) (loop (+ i 1)))))) (f 'x 0)";
    assert_eq!(module_in(&mut arena, "none", &[none]), Ok(Ok("done".into())));
}

/// A loop that tests at its start ends each round with a copy of its test, not a jump back to it. An increment of the tested counter
/// just before is part of that copy.
#[test]
fn a_counted_loop_ends_each_round_with_one_instruction() {
    let mut arena = arena();
    let ops = closure_ops(&mut arena, "register", "(define (f n) (let loop ([s 0] [i 0]) (if (< i n) (loop (+ s i) (+ i 1)) s)))");
    assert!(ops.contains("Add { dst: 3, a: 3, b: 4 }, LoopNext { a: 4, b: 1, step: 1, compare: Lt, branch_if: true, offset: -2 }"), "{ops}");
    let ops = closure_ops(&mut arena, "constant", "(define (f) (let loop ([i 10] [s 0]) (if (> i 0) (loop (+ i -2) (+ s i)) s)))");
    assert!(ops.contains("LoopNextImm") && ops.contains("step: -2, limit: 0, compare: Gt"), "{ops}");
    // A test of something else is copied as it is.
    let ops = closure_ops(&mut arena, "list", "(define (f xs) (let loop ([xs xs] [n 0]) (if (null? xs) n (loop (cdr xs) (+ n 1)))))");
    assert_eq!((count(&ops, "Jump"), ops.matches("intrinsic: IsNull").count()), (0, 2), "{ops}");
}

#[test]
fn a_branch_on_a_comparison_with_a_small_integer_takes_it_as_a_constant() {
    let mut arena = arena();
    let ops = closure_ops(&mut arena, "below", "(define (f x) (if (< x 100) 'yes 'no))");
    assert!(ops.contains("BranchCmpImm { a: 1, imm: 100, compare: Lt") && !ops.contains("LoadConst { dst: 2, value: 100"), "{ops}");
    let ops = closure_ops(&mut arena, "fixnum", "(define (f x) (if (fx>= x -7) 'yes 'no))");
    assert!(ops.contains("imm: -7, compare: FxGe"), "{ops}");
    // A constant that needs more than 16 bits, a constant first operand, and a test whose result is also a value keep the general forms.
    for text in ["(define (f x) (if (< x 40000) 'yes 'no))", "(define (f x) (if (< 100 x) 'yes 'no))", "(define (f x) (let ((small (< x 100))) (if small small x)))"] {
        let ops = closure_ops(&mut arena, "general", text);
        assert!(!ops.contains("BranchCmpImm"), "{text}: {ops}");
    }
}

#[test]
fn an_image_holds_modules_for_another_arena() {
    let library = "(provide (struct-out point) (struct-out user #:omit-constructor) make-user greet next! table big area total pick none)
                   (struct point (x [y #:mutable]))
                   (struct user (name age))
                   (define (make-user name age) (user name age))
                   (define (greet name #:greeting [greeting \"hello\"]) (string-append greeting \", \" name))
                   (define next! (let ((n 0)) (lambda () (set! n (+ n 1)) n)))
                   (next!)
                   (define table (list 'apple \"a string that is too long to fit in a word\" #(1 2 3) #\\x 1.5 (point 1 2)))
                   (define big (expt 2 100))
                   (define (area p) (match p [(point x y) (* x y)]))
                   (define pick (case-lambda [(a) (list 'one a)] [(a b) (list 'two b)] [(a b . more) more]))
                   (define none (case-lambda))";
    let hosted = "(define (total a b) (rg/intr + a b))";
    let user = "(require library)
                (define p (point 3 4))
                (set-point-y! p 5)
                (list (area p) (match (make-user \"ann\" 3) [(user name _ ...) name]) (greet \"bo\") (greet \"cy\" #:greeting \"hi\") (next!) (next!)
                      (eq? (car table) 'apple) table (+ big 1) (total 20 22) (struct-copy point p [x 9]) (equal? (point 1 2) (list-ref table 5))
                      (string->symbol \"apple\") (eq? (string->symbol \"apple\") (car table)))";
    let expected = "(15 \"ann\" \"hello, bo\" \"hi, cy\" 2 3 #t (apple \"a string that is too long to fit in a word\" #(1 2 3) #\\x 1.5 #(struct:point 1 2)) 1267650600228229401496703205377 42 #(struct:point 9 5) #t apple #t)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library, hosted]).map(|ran| ran.is_ok()), Ok(true));
    arena.collect();
    let bytes = arena.mutate(|mc| image::save(mc, Callable::NONE, &[mc.root(0), mc.root(1), mc.root(2)])).unwrap();
    // The arena that saved the image keeps working as before.
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));

    fn restored(bytes: &[u8]) -> Arena {
        let arena = Arena::new(1 << 24, 3);
        arena.mutate(|mc| {
            let roots = image::load(mc, Callable::NONE, bytes, [&ragwort_printer_scheme::PRINTER]).unwrap();
            assert_eq!(roots.len(), 3);
            roots.iter().enumerate().for_each(|(i, &root)| mc.set_root(i, root));
        });
        arena
    }
    // A second arena that loads the image has the state that the first arena had when it saved the image. It has none of the first arena's later changes.
    let mut other = restored(&bytes);
    assert_eq!(module_in(&mut other, "user", &[user]), Ok(Ok(expected.into())));
    other.collect();
    assert_eq!(module_in(&mut other, "again", &["(require library) (list (next!) (area (point 2 3)))"]), Ok(Ok("(4 6)".into())));
    // The clauses of a procedure come with its code.
    let clauses = "(require library) (list (pick 1) (pick 1 2) (pick 1 2 3) (apply pick '(4)) (guard (e (#t 'refused)) (none)))";
    assert_eq!(module_in(&mut other, "clauses", &[clauses]), Ok(Ok("((one 1) (two 2) (3) (one 4) refused)".into())));
    let wrong = module_in(&mut other, "wrong", &["(require library) (user \"ann\" 3)"]);
    assert!(matches!(&wrong, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::NoConstructor), "{wrong:?}");
    // An arena that loaded an image can save an image in turn. The new image includes the modules that were loaded after the first image.
    other.collect();
    let more = other.mutate(|mc| image::save(mc, Callable::NONE, &[mc.root(0), mc.root(1), mc.root(2)])).unwrap();
    let mut third = restored(&more);
    assert_eq!(module_in(&mut third, "last", &["(require library again) (next!)"]), Ok(Ok("5".into())));

    let mut cut = bytes.clone();
    cut.truncate(bytes.len() / 2);
    let cut = Arena::new(1 << 24, 3).mutate(|mc| image::load(mc, Callable::NONE, &cut, [&ragwort_printer_scheme::PRINTER]).map(|roots| roots.len()));
    assert_eq!(cut, Err(image::ImageError::Load(ragwort_common_types::gc::image::LoadError::Malformed)));
}

/// A table saved in an image is complete in the arena that loads it. Its entries keep their order, and each key still finds its entry. A list used as a key is a key by identity, and a lookup still finds it although the list is at a different place in the new arena.
#[test]
fn an_image_keeps_tables_and_their_keys() {
    let library = "(provide scores point lookup ann half)
                   (define point (list 1 2))
                   (define scores (table 'ann 1 \"a key that is too long to fit in a word\" 2 3 'three 2.5 'half point 'here))
                   (table-set! scores (expt 2 100) 'big)
                   (table-delete! scores 3)
                   (define (lookup key) (table-ref scores key 'none))
                   (define (ann) (table-ref scores 'ann 'gone))
                   (define (half) (table-ref scores 2.5))
                   (ann) (half)";
    let user = "(require library)
                (list (ann) (half) (table->list scores) (lookup 'ann) (lookup \"a key that is too long to fit in a word\") (lookup 3) (lookup 2.5) (lookup (expt 2 100)) (lookup point) (lookup (list 1 2))
                      (begin (table-set! scores 'new 9) (table-delete! scores 'ann) (table-keys scores)) (ann))";
    let expected = "(1 half ((ann . 1) (\"a key that is too long to fit in a word\" . 2) (2.5 . half) ((1 2) . here) (1267650600228229401496703205376 . big)) 1 2 none half big here none \
                    (\"a key that is too long to fit in a word\" 2.5 (1 2) 1267650600228229401496703205376 new) gone)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library]).map(|ran| ran.is_ok()), Ok(true));
    arena.collect();
    let bytes = arena.mutate(|mc| image::save(mc, Callable::NONE, &[mc.root(0), mc.root(1), mc.root(2)])).unwrap();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
    for _ in 0..2 {
        let mut other = Arena::new(1 << 24, 3);
        other.mutate(|mc| {
            let roots = image::load(mc, Callable::NONE, &bytes, [&ragwort_printer_scheme::PRINTER]).unwrap();
            roots.iter().enumerate().for_each(|(i, &root)| mc.set_root(i, root));
        });
        other.collect();
        assert_eq!(module_in(&mut other, "user", &[user]), Ok(Ok(expected.into())));
    }
}

/// In a branch where `nil?` or `none?` held for a variable, the variable is known to be that value. So a truth test of the variable in that branch is decided at compile time.
#[test]
fn a_test_of_a_variable_known_to_be_false_is_compiled_away() {
    let mut arena = arena();
    let known = "(provide a b)
                 (define (a x) (if (nil? x) (if x 'yes 'no) 'other))
                 (define (b x) (if (none? x) (if x 'yes 'no) 'other))";
    let ops = closure_ops(&mut arena, "known", known);
    assert_eq!((count(&ops, "JumpIfFalse"), count(&ops, "BranchIntrinsic1")), (0, 2), "{ops}");
    let unknown = "(provide a) (define (a x) (if (pair? x) (if x 'yes 'no) (if x 'true 'false)))";
    let ops = closure_ops(&mut arena, "unknown", unknown);
    assert_eq!((count(&ops, "JumpIfFalse"), count(&ops, "BranchIntrinsic1")), (1, 1), "{ops}");
}

/// A type test that the kinds of its argument decide is compiled away. See `types.rs` in `ragwort-common-compiler`.
#[test]
fn a_type_test_that_the_kinds_decide_is_compiled_away() {
    let mut arena = arena();
    // After `(car x)` returns, `x` is a pair. `+` returns a number. A rest parameter holds a list, which is no vector.
    let known = "(provide a b c)
                 (define (a x) (car x) (if (pair? x) 'pair 'other))
                 (define (b y) (let ([n (+ y 1)]) (if (number? n) n 0)))
                 (define (c . r) (vector? r))";
    let ops = closure_ops(&mut arena, "known", known);
    assert_eq!((count(&ops, "IsPair"), count(&ops, "IsNumber"), count(&ops, "IsVector")), (0, 0, 0), "{ops}");
    // The other arguments of a call may run before `(car x)`, so they learn nothing from it. A guard's handler may run after
    // part of the body, so it learns nothing from the body either.
    let unknown = "(provide a b)
                   (define (a x) (cons (car x) (pair? x)))
                   (define (b x) (guard (e (#t (pair? x))) (car x) (pair? x)))";
    let ops = closure_ops(&mut arena, "unknown", unknown);
    assert_eq!(count(&ops, "IsPair"), 2, "{ops}");
    let run = "(define (a x) (car x) (if (pair? x) 'pair 'other))
               (define (b y) (let ([n (+ y 1)]) (if (number? n) n 0)))
               (define (c . r) (vector? r))
               (define (d x) (guard (e (#t (pair? x))) (car x) 'body))
               (list (a '(1)) (b 2) (c 1 2) (d 5))";
    assert_eq!(module_in(&mut arena, "run", &[run]), Ok(Ok("(pair 3 #f #f)".into())));
}

/// A table read or write whose key is a constant is compiled to an instruction with a hint, whatever kind of value the key is. A key that is computed uses the plain operation.
#[test]
fn constant_keys_compile_to_hinted_table_instructions() {
    let mut arena = arena();
    let hinted = "(provide a b c d e f)
                  (define (a t) (table-ref t 'name))
                  (define (b t) (list (table-ref t \"id\") (table-ref t 7 0) (table-ref t #\\x)))
                  (define (c t v) (table-set! t 'name v))
                  (define (d t v) (begin (table-set! t \"n\" v) (table-ref t 'name)))
                  (define (e t) (if (table-ref t 'on) (table-ref t 'a) (table-ref t 'b)))
                  (define (f t) (if (table-has? t 'on) (table-has? t 7) (table-has? t \"id\")))";
    let ops = closure_ops(&mut arena, "hinted", hinted);
    // A test for a constant key is hinted too, also where an `if` branches on it.
    assert_eq!((count(&ops, "TableHasHinted"), count(&ops, "TableHas")), (3, 0), "{ops}");
    // The read with the default 0 keeps a register for its default. The others have the default `#f`.
    assert_eq!((count(&ops, "TableRefHinted"), count(&ops, "TableRefOrHinted"), count(&ops, "TableSetHinted"), count(&ops, "TableRef"), count(&ops, "TableSet")), (7, 1, 2, 0, 0), "{ops}");
    // A long string, a large float and a bignum are objects. As constant keys they are hinted too. Only the keys read from a variable are not.
    let plain = "(provide a b c d)
                 (define (a t k) (table-ref t k))
                 (define (b t) (list (table-ref t \"a key that is too long to fit in a word\") (table-ref t 1.5e300) (table-ref t (expt 2 100))))
                 (define (c t k v) (table-set! t k v))
                 (define (d t k) (table-has? t k))";
    let ops = closure_ops(&mut arena, "plain", plain);
    assert_eq!((count(&ops, "TableHasHinted"), count(&ops, "TableHas")), (0, 1), "{ops}");
    assert_eq!((count(&ops, "TableRefHinted"), count(&ops, "TableRefOrHinted"), count(&ops, "TableSetHinted"), count(&ops, "TableRef"), count(&ops, "TableSet")), (3, 0, 0, 1, 1), "{ops}");
}

/// A call of `for-each`, `vector-for-each` or `table-for-each` with a lambda compiles to a loop in the caller, without a closure or a
/// call. A `call/cc` whose continuation only the lambda calls becomes a jump out of the loop.
#[test]
fn loops_with_lambdas_are_unfolded_into_the_caller() {
    let mut arena = arena();
    let text = "(provide a b c d e f g h)
                (define (a xs) (let ([total 0]) (for-each (lambda (x) (set! total (+ total x))) xs) total))
                (define (b v) (let ([total 0]) (vector-for-each (lambda (x) (set! total (+ total x))) v) total))
                (define (c t) (let ([total 0]) (table-for-each (lambda (k v) (set! total (+ total v))) t) total))
                (define (d xs) (call/cc (lambda (return) (for-each (lambda (x) (when (< x 0) (return x))) xs) #f)))
                (define (e s) (call/cc (lambda (return) (string-for-each (lambda (c) (when (char=? c #\\x) (return c))) s) #f)))
                (define (f xs) (map (lambda (x) (+ x 1)) xs))
                (define (g v) (vector-map (lambda (x) (+ x 1)) v))
                (define (h s) (string-map (lambda (c) (char-upcase c)) s))";
    let ops = closure_ops(&mut arena, "loops", text);
    assert_eq!((calls(&ops), count(&ops, "NewClosure"), count(&ops, "CallCc"), count(&ops, "TailCallRequest")), (0, 0, 0, 0), "{ops}");
}

/// Neighbouring constant parts of an interpolated string are joined at compile time, and a string of constants is a constant. A list
/// is written when the code runs, because it can change before then.
#[test]
fn constant_parts_of_interpolated_strings_are_joined() {
    let mut arena = arena();
    let text = r#"(provide a b c)
                  (define (a x) (let ([n 42] [s "s"]) #~"n={n} {x} {s}={#\c}{'sym}"))
                  (define (b) (let ([f 1.5] [k #t]) #~"{f} {k}"))
                  (define (c x) (let ([l (list 1 2)]) #~"{l} {x}"))"#;
    let ops = closure_ops(&mut arena, "joined", text);
    let [a, b, c] = ops.lines().collect::<Vec<_>>()[..] else { panic!("three procedures: {ops}") };
    // `a` passes the printer, "n=42 ", `x` and " s=csym". `b` returns "1.5 #t". `c` passes the printer and all three parts.
    assert!(a.contains("args: 4, intrinsic: StringInterpolate"), "{a}");
    assert_eq!(count(b, "StringInterpolate"), 0, "{b}");
    assert!(c.contains("args: 4, intrinsic: StringInterpolate"), "{c}");
}

/// A loop's parameters start in the registers of the values that enter it, so no moves come before the loop. A value that only goes
/// to a parameter that nothing reads, such as the result of `for-each`, is not made. The loop's test is copied to the end of the loop,
/// so no jump is left.
#[test]
fn loops_start_without_moves() {
    let mut arena = arena();
    let text = "(provide sum count)
                (define (sum v) (let ([total 0]) (vector-for-each (lambda (x) (set! total (+ total x))) v) total))
                (define (count s) (let ([n 0]) (string-for-each (lambda (c) (when (char=? c #\\a) (set! n (+ n 1)))) s) n))";
    let ops = closure_ops(&mut arena, "moves", text);
    // Each procedure has one backward branch, to the start of its loop.
    assert_eq!((count(&ops, "Move"), count(&ops, "Move2"), count(&ops, "Jump")), (0, 0, 0), "{ops}");
    assert_eq!(ops.matches("offset: -").count(), 2, "{ops}");
    assert!(!ops.contains("#<void>"), "{ops}");
}

/// `struct-meta-ref` with a constant key is a cached instruction. On a value of known type whose meta table exists at compile time,
/// as an imported type's does once its module has run, it is a constant.
#[test]
fn a_meta_lookup_is_cached_or_folded() {
    let mut arena = arena();
    let library = "(provide (struct-out point)) (define (point-iter p) 'iter) (struct point (x y) #:meta {'iter point-iter 'n 1})";
    module_in(&mut arena, "metas", &[library]).unwrap().unwrap();
    let user = "(require metas) (define (f p) (struct-meta-ref p 'iter)) (define (g) (struct-meta-ref (point 1 2) 'n)) (define (h p) (if (point? p) (struct-meta-ref p 'n) 0))";
    let ops = closure_ops(&mut arena, "meta-user", user);
    let lines: Vec<&str> = ops.lines().collect();
    // `point` is not sealed, so `point?` leaves the type of `p` open: a subtype could have its own meta table.
    assert_eq!((count(lines[0], "StructMetaRefHinted"), count(lines[1], "StructMetaRefHinted"), count(lines[1], "MakeStruct"), count(lines[2], "StructMetaRefHinted")), (1, 0, 0, 1), "{ops}");
    let run = "(require metas) (define (f p) (struct-meta-ref p 'iter)) (list ((f (point 1 2)) 0) (struct-meta-ref (point 1 2) 'n))";
    assert_eq!(module_in(&mut arena, "meta-run", &[run]), Ok(Ok("(iter 1)".into())));
}

/// A module variable defined as a frozen table of constants is read at compile time by later forms, and by a module that imports it.
/// Nothing is folded where the table could change or the variable could be assigned.
/// A call of a `case-lambda` whose number of arguments is known is inlined from the template of the clause that it runs.
#[test]
fn a_call_of_a_case_lambda_with_a_known_count_runs_its_clause() {
    let mut arena = arena();
    let library = "(provide pair*) (define pair* (case-lambda [(a) a] [(a b) (cons a b)] [(a b . rest) (cons a (cons b rest))]))";
    module_in(&mut arena, "pairs", &[library]).unwrap().unwrap();
    // A call from another module calls the clause, which is inlined.
    let ops = closure_ops(&mut arena, "user", "(require pairs) (define (f x y) (pair* x y))");
    assert_eq!((count(&ops, "Cons"), count(&ops, "Eq"), calls(&ops)), (1, 0, 0), "{ops}");
    // A call with more arguments gives the rest clause a list that the call builds. The arguments are evaluated in the order written.
    let ordered = "(require pairs) (define seen '()) (define (note x) (set! seen (cons x seen)) x) (list (pair* (note 1) (note 2) (note 3) (note 4)) seen)";
    assert_eq!(module_in(&mut arena, "ordered", &[ordered]), Ok(Ok("((1 2 3 4) (4 3 2 1))".into())));
    // A call that does not know the procedure runs the clause that takes its number of arguments. A number that no clause takes is refused.
    let indirect = "(require pairs) (list (apply pair* '(1 2 3)) (map pair* '(1 2) '(3 4)) (pair* 5))";
    assert_eq!(module_in(&mut arena, "indirect", &[indirect]), Ok(Ok("((1 2 3) ((1 . 3) (2 . 4)) 5)".into())));
    assert_eq!(module_in(&mut arena, "none", &["(require pairs) (pair*)"]), Ok(Err(Fault::Arity)));
    // In its own module, a call checks first that the variable still holds the procedure, since a later form may assign it. If it does
    // not, the call goes ahead. Three of the `Cons` are in the clauses of `pair*`.
    let ops = closure_ops(&mut arena, "own", &format!("{library} (define (f x y) (pair* x y))"));
    assert_eq!((count(&ops, "Cons"), count(&ops, "Eq"), calls(&ops)), (4, 1, 1), "{ops}");
    let assigned = "(define two (case-lambda [(a) (list 'one a)] [(a b) (list 'two a b)]))
                    (define (f x y) (two x y))
                    (define before (f 1 2))
                    (set! two (lambda args (cons 'new args)))
                    (list before (f 1 2) (two 3))";
    assert_eq!(module_in(&mut arena, "assigned", &[assigned]), Ok(Ok("((two 1 2) (new 1 2) (new 3))".into())));
    // An assigned procedure exports no clauses, so another module calls whatever the variable holds.
    let exported = "(provide two swap!) (define two (case-lambda [(a) 'one] [(a b) 'two])) (define (swap!) (set! two (lambda args 'new)))";
    module_in(&mut arena, "exported", &[exported]).unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "exported-user", &["(require exported) (define a (two 1 2)) (swap!) (list a (two 1 2))"]), Ok(Ok("(two new)".into())));
    // A clause can call its own procedure, and a `case-lambda` that a macro makes works as before.
    let recursive = "(define len (case-lambda [(xs) (len xs 0)] [(xs n) (if (null? xs) n (len (cdr xs) (+ n 1)))]))
                     (define-syntax two-ways (syntax-rules () ((_ a b) (case-lambda [() a] [(x) b]))))
                     (define made (two-ways 'none 'one))
                     (list (len '(a b c)) (made) (made 1))";
    assert_eq!(module_in(&mut arena, "recursive", &[recursive]), Ok(Ok("(3 none one)".into())));
    // A clause too big for a template does not keep a small clause from being inlined. A call that runs the big one stays a call.
    let big = (0..60).fold("a".to_string(), |sum, _| format!("(+ b {sum})"));
    module_in(&mut arena, "mixed", &[&format!("(provide mixed) (define mixed (case-lambda [(a) (- a 1)] [(a b) {big}]))")]).unwrap().unwrap();
    let ops = closure_ops(&mut arena, "mixed-user", "(require mixed) (define (f x) (mixed x)) (define (g x y) (mixed x y))");
    assert_eq!((count(&ops, "AddImm"), calls(&ops)), (1, 1), "{ops}");
    assert_eq!(module_in(&mut arena, "mixed-result", &["(require mixed) (list (mixed 5) (mixed 1 2))"]), Ok(Ok("(4 121)".into())));
}

#[test]
fn calls_of_the_module_s_own_procedures_are_inlined() {
    let mut arena = arena();
    // The call is inlined behind a check that the variable still holds the procedure that its definition stored.
    let ops = closure_ops(&mut arena, "own", "(provide f) (define (sq x) (* x x)) (define (f y) (sq y))");
    assert_eq!((count(&ops, "Mul"), count(&ops, "Eq"), calls(&ops)), (2, 1, 1), "{ops}");
    // A later assignment makes the check fail, and the call goes ahead.
    let reassigned = "(define (sq x) (* x x)) (define (f y) (sq y)) (define before (f 5)) (set! sq (lambda (x) (+ x 1))) (list before (f 5))";
    assert_eq!(module_in(&mut arena, "reassigned", &[reassigned]), Ok(Ok("(25 6)".into())));
    // A form that waits until every assignment is known needs no check. A form that reads a frozen table waits.
    let waiting = "(provide f) (define colors (table-freeze! {'a 3})) (define (sq x) (* x x)) (define (f) (sq (table-ref colors 'a)))";
    let ops = closure_ops(&mut arena, "settled", waiting);
    assert_eq!((count(&ops, "Eq"), calls(&ops)), (0, 0), "{ops}");
    // Such a form calls a procedure that is assigned.
    let ops = closure_ops(&mut arena, "assigned", &format!("{waiting} (set! sq (lambda (x) x))"));
    assert_eq!((count(&ops, "Eq"), calls(&ops)), (0, 1), "{ops}");
    // The template of `f` keeps the plain call of `sq`, and the module keeps the template of `sq`. A module that requires `f`
    // inlines both, so `g` returns a constant.
    assert_eq!(module_in(&mut arena, "own", &["(provide f) (define (sq x) (* x x)) (define (f y) (sq y))"]), Ok(Ok("#<void>".into())));
    let user = closure_ops(&mut arena, "own-user", "(require own) (provide g) (define (g) (+ 1 (f 4)))");
    assert_eq!((count(&user, "Eq"), calls(&user), count(&user, "Mul")), (0, 0, 0), "{user}");
    assert_eq!(module_in(&mut arena, "own-result", &["(require own) (f 4)"]), Ok(Ok("16".into())));
    // A template holds symbols and keywords by name. Each expansion interns the name, which gives the same symbol or keyword.
    let named = "(provide name) (define (name n) (rg/switch n ['zero] ['#:one] [else 'other])) (define (g x) (list (name x) 'k))";
    let ops = closure_ops(&mut arena, "named", named);
    assert_eq!((count(&ops, "Switch"), calls(&ops)), (2, 1), "{ops}");
    assert_eq!(module_in(&mut arena, "named", &[named]), Ok(Ok("#<void>".into())));
    let same = "(require named) (list (eq? (name 0) 'zero) (eq? (name 1) '#:one) (eq? (name 9) 'other))";
    assert_eq!(module_in(&mut arena, "named-user", &[same]), Ok(Ok("(#t #t #t)".into())));
}

#[test]
fn reads_of_frozen_tables_of_constants_are_folded() {
    fn reads(ops: &str) -> usize {
        let names = ["TableRefHinted", "TableRefOrHinted", "TableHasHinted", "TableRef", "TableHas", "TableLength", "IsTableFrozen"];
        names.iter().map(|name| count(ops, name)).sum()
    }
    let mut arena = arena();
    let read = "(list (table-ref colors 'red) (table-ref colors 'green 0) (table-has? colors 'blue) (table-has? colors 'green) (table-length colors) (table-frozen? colors))";
    let defined = format!("(provide colors read) (define colors (table-freeze! {{'red 1 'blue 2}})) (define (read) {read})");
    let ops = closure_ops(&mut arena, "colors-here", &defined);
    assert_eq!(reads(&ops), 0, "{ops}");
    assert_eq!(module_in(&mut arena, "colors", &[&format!("{defined} (read)")]), Ok(Ok("(1 0 #t #f 2 #t)".into())));
    let ops = closure_ops(&mut arena, "user", &format!("(require colors) (provide look) (define (look) {read})"));
    assert_eq!(reads(&ops), 0, "{ops}");
    // Each of these reads stays. The variable is assigned by a later form; the table is not frozen, or is frozen later; a value is not a
    // constant; or the read comes before the definition.
    for kept in [
        "(define colors (table-freeze! {'red 1})) (define (f) (table-ref colors 'red)) (set! colors (table-freeze! {'red 2}))",
        "(define colors {'red 1}) (define (f) (table-ref colors 'red))",
        "(define colors {'red 1}) (table-freeze! colors) (define (f) (table-ref colors 'red))",
        "(define colors (table-freeze! {'red (vector 1)})) (define (f) (table-ref colors 'red))",
        "(define (f) (table-ref colors 'red)) (define colors (table-freeze! {'red 1}))",
    ] {
        let ops = closure_ops(&mut arena, "kept", &format!("(provide f) {kept}"));
        assert_eq!(reads(&ops), 1, "{kept}\n{ops}");
    }
    // A new table that nothing reads, after the reads of it are folded, is not made at all.
    let unused = "(provide f g) (define (f) (let ([c (table-freeze! {'a 1 'b 2})]) (+ (table-ref c 'a) (table-ref c 'b)))) (define (g) (let ([c {'a 1}]) 5))";
    let ops = closure_ops(&mut arena, "unused", unused);
    assert_eq!((count(&ops, "MakeShapedTable"), count(&ops, "TableFreeze"), reads(&ops)), (0, 0, 0), "{ops}");
    // A later file assigns the variable. The compiler finds that assignment before it compiles the form that reads the variable.
    let first = "(define colors (table-freeze! {'red 1})) (define (red) (table-ref colors 'red)) (define (other) (table-freeze! {'red 2}))";
    assert_eq!(module_in(&mut arena, "mixed", &[first, "(set! colors (other)) (red)"]), Ok(Ok("2".into())));
}

/// Host-owned data exposed as external tables: an event that the host received, which programs read, and a set of counters, which programs also modify.
mod events {
    use ragwort_bytecode_vm::host::{HostCx, HostOut, HostTable, HostVector, Key, Refused};

    use super::*;

    /// A message with the kinds of field that a JSON payload has: a number, text, a nested object, an array, `false` and `null`.
    struct Message;
    struct Author;

    #[derive(Default)]
    struct Counters(Vec<(String, i64)>);

    /// The names that a message mentions. This is an array of the payload, exposed as an external vector and read in place.
    struct Mentions;

    /// A vector of numbers that programs can modify.
    struct Numbers(Vec<i64>);

    impl HostVector for Mentions {
        fn len(&self) -> usize {
            2
        }

        fn get(&self, index: usize, out: &mut dyn HostOut) {
            out.string(["ann", "bo"][index]);
        }
    }

    impl HostVector for Numbers {
        fn writable(&self) -> bool {
            true
        }

        fn len(&self) -> usize {
            self.0.len()
        }

        fn get(&self, index: usize, out: &mut dyn HostOut) {
            out.integer(self.0[index]);
        }

        fn set(&mut self, index: usize, value: Key<'_>) -> Result<(), Refused> {
            let Key::Integer(number) = value else { return Err(Refused) };
            self.0[index] = number;
            Ok(())
        }
    }

    const FIELDS: [&str; 6] = ["id", "content", "author", "mentions", "pinned", "edited"];

    impl HostTable for Message {
        fn len(&self) -> usize {
            FIELDS.len()
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::Symbol(name) if FIELDS.contains(&name))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            match key {
                Key::Symbol("id") => out.integer(7),
                Key::Symbol("content") => out.string("hello from the host"),
                Key::Symbol("author") => out.table(Box::new(Author), 0),
                Key::Symbol("mentions") => out.vector(Box::new(Mentions), 0),
                Key::Symbol("pinned") => out.boolean(false),
                Key::Symbol("edited") => out.none(),
                _ => return false,
            }
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            FIELDS.into_iter().map(Key::Symbol).collect()
        }
    }

    impl HostTable for Author {
        fn len(&self) -> usize {
            1
        }

        fn has(&self, key: Key<'_>) -> bool {
            key == Key::Symbol("name")
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            if !self.has(key) {
                return false;
            }
            out.string("cy");
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            vec![Key::Symbol("name")]
        }
    }

    impl HostTable for Counters {
        fn writable(&self) -> bool {
            true
        }

        fn len(&self) -> usize {
            self.0.len()
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::String(name) if self.0.iter().any(|(held, _)| held == name))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            let Key::String(name) = key else { return false };
            let Some(&(_, count)) = self.0.iter().find(|(held, _)| held == name) else { return false };
            out.integer(count);
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            self.0.iter().map(|(name, _)| Key::String(name)).collect()
        }

        fn set(&mut self, key: Key<'_>, value: Key<'_>) -> Result<(), Refused> {
            let (Key::String(name), Key::Integer(count)) = (key, value) else { return Err(Refused) };
            match self.0.iter_mut().find(|(held, _)| held == name) {
                Some(entry) => entry.1 = count,
                None => self.0.push((name.to_string(), count)),
            }
            Ok(())
        }

        fn delete(&mut self, key: Key<'_>) -> bool {
            let before = self.0.len();
            self.0.retain(|(held, _)| key != Key::String(held));
            self.0.len() < before
        }

        fn clear(&mut self) {
            self.0.clear();
        }
    }

    /// The host calls that make the host's tables. They run on every back end.
    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_bytecode_vm::host)]
    pub enum Events {
        #[host(MakeMessage)] Message,
        #[host(MakeCounters)] Counters,
        #[host(MakeNumbers)] Numbers,
        #[host(MakeSquared)] Squared,
        #[host(MakeText)] Text,
        #[host(TextRange)] Range,
    }

    /// The host's text of `make-text`, which counts its reads.
    #[derive(Clone)]
    pub struct Counted(std::sync::Arc<str>);

    thread_local! {
        /// The reads of every `Counted` text so far.
        pub static TEXT_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    impl ragwort_bytecode_vm::host::HostText for Counted {
        fn text(&self) -> &str {
            TEXT_READS.with(|reads| reads.set(reads.get() + 1));
            &self.0
        }
    }

    /// Makes a string of the host's text: `len` copies of `x`.
    #[host_call(crate = ragwort_bytecode_vm::host, name = "make-text")]
    fn make_text<'gc, C: HostCx<'gc>>(cx: &mut C, len: i64) -> Result<C::Value, Fault> {
        let len = usize::try_from(len).map_err(|_| Fault::OutOfRange)?;
        let made = cx.external_string(Counted("x".repeat(len).into()))?;
        Ok(cx.str_value(made))
    }

    /// Returns the byte range of `string` in the host's text that it was made of, as a list, or `#f`.
    #[host_call(crate = ragwort_bytecode_vm::host, name = "text-range")]
    fn text_range<'gc, C: HostCx<'gc>>(cx: &mut C, string: C::Value) -> Result<C::Value, Fault> {
        let string = cx.as_str(string).ok_or(Fault::WrongType)?;
        let Some((_, range)) = cx.host_text::<Counted>(string) else { return Ok(cx.boolean(false)) };
        let start = cx.integer(range.start as i64)?;
        let end = cx.integer(range.end as i64)?;
        cx.list(&[start, end])
    }

    #[host_call(crate = ragwort_bytecode_vm::host, name = "message")]
    fn make_message<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Table, Fault> {
        cx.external_table(Message, None, 0)
    }

    #[host_call(crate = ragwort_bytecode_vm::host, name = "counters")]
    fn make_counters<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Table, Fault> {
        cx.external_table(Counters::default(), None, 0)
    }

    #[host_call(crate = ragwort_bytecode_vm::host, name = "numbers")]
    fn make_numbers<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Vector, Fault> {
        cx.external_vector(Numbers(vec![1, 2, 3]), 24)
    }

    thread_local! {
        /// The reads of every `Squared` table so far.
        pub static SQUARED_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// Squares under integer keys, and an `Author` table under `-1`. It holds its cache limit.
    struct Squared(Option<usize>);

    impl HostTable for Squared {
        fn len(&self) -> usize {
            0
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::Integer(_))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            let Key::Integer(number) = key else { return false };
            SQUARED_READS.with(|reads| reads.set(reads.get() + 1));
            if number == -1 {
                out.table(Box::new(Author), 0);
            } else {
                out.integer(number.wrapping_mul(number));
            }
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            Vec::new()
        }

        fn cache_limit(&self) -> Option<usize> {
            self.0
        }
    }

    /// Makes a `Squared` table with the cache limit `limit`, or with none if `limit` is negative.
    #[host_call(crate = ragwort_bytecode_vm::host, name = "squared")]
    fn make_squared<'gc, C: HostCx<'gc>>(cx: &mut C, limit: i64) -> Result<C::Table, Fault> {
        cx.external_table(Squared(usize::try_from(limit).ok()), None, 0)
    }
}

/// Returns the reads of every `Squared` table so far.
fn squared_reads() -> usize {
    events::SQUARED_READS.with(std::cell::Cell::get)
}

/// A program reads a host table with a cache limit. The VM caches at most the limit of plain values: past it, each new one pushes
/// out the oldest, which the host is asked for again. A nested table is always kept, so it stays the same object. A limit of `0`
/// asks the host on every read.
#[test]
fn the_vm_caches_at_most_the_limit_of_a_host_table() {
    let mut arena = arena();
    let bindings = "(define (squared limit) (rg/intr squared limit)) (provide (all-defined-out))";
    assert_eq!(module_calling(&mut arena, "squares", &[bindings]), Ok(Ok("#<void>".into())));
    let before = squared_reads();
    let capped = "(require \"squares\")
                  (define t (squared 4))
                  (define author (table-ref t -1))
                  (let loop ((i 0)) (if (< i 100) (begin (table-ref t i) (loop (+ i 1)))))
                  (let loop ((i 96)) (if (< i 100) (begin (table-ref t i) (loop (+ i 1)))))
                  (list (table-ref t 95) (eq? author (table-ref t -1)))";
    assert_eq!(module_calling(&mut arena, "capped", &[capped]), Ok(Ok("(9025 #t)".into())));
    // The nested table, the 100 keys, and key 95 again, which was pushed out.
    assert_eq!(squared_reads() - before, 102);
    let before = squared_reads();
    let zero = "(require \"squares\") (define z (squared 0)) (list (table-ref z 3) (table-ref z 3) (eq? (table-ref z -1) (table-ref z -1)))";
    assert_eq!(module_calling(&mut arena, "zero", &[zero]), Ok(Ok("(9 9 #t)".into())));
    assert_eq!(squared_reads() - before, 3);
}

/// A host call makes a string of the host's text without a copy, and a later host call gets the text back with the string's
/// range in it. A part that shares the text keeps it, and a short text is copied, so it has no host text.
#[test]
fn a_host_text_comes_back_to_the_host() {
    let mut arena = arena();
    let bindings = "(define (make-text len) (rg/intr make-text len)) (define (text-range s) (rg/intr text-range s)) (provide (all-defined-out))";
    assert_eq!(module_calling(&mut arena, "texts", &[bindings]), Ok(Ok("#<void>".into())));
    let program = "(require \"texts\")
                   (define s (make-text 100))
                   (list (string-length s) (text-range s) (text-range (substring s 10 90)) (text-range (substring s 0 3))
                         (text-range (make-text 10)) (string=? (make-text 10) \"xxxxxxxxxx\"))";
    assert_eq!(module_calling(&mut arena, "ranges", &[program]), Ok(Ok("(100 (0 100) (10 90) #f #f #t)".into())));
    let kept = "(require \"texts\") (define kept (make-text 70)) (provide kept)";
    assert_eq!(module_calling(&mut arena, "kept", &[kept]), Ok(Ok("#<void>".into())));
    // The range comes from the string, so getting the text back reads none of it.
    let before = events::TEXT_READS.with(std::cell::Cell::get);
    let back = "(require \"texts\" \"kept\") (text-range kept)";
    assert_eq!(module_calling(&mut arena, "back", &[back]), Ok(Ok("(0 70)".into())));
    assert_eq!(events::TEXT_READS.with(std::cell::Cell::get), before);
}

/// Returns the bytes that a module holding a `Squared` table with the cache limit `limit` keeps after it reads `keys` distinct
/// keys.
fn squared_cache_bytes(limit: i64, keys: i64) -> usize {
    let mut arena = arena();
    let bindings = "(define (squared limit) (rg/intr squared limit)) (provide (all-defined-out))";
    assert_eq!(module_calling(&mut arena, "squares", &[bindings]), Ok(Ok("#<void>".into())));
    let held = format!("(require \"squares\") (provide big) (define big (squared {limit}))");
    assert_eq!(module_calling(&mut arena, "big", &[&held]), Ok(Ok("#<void>".into())));
    // The second collection sweeps what the first found dead, so the bytes are those of live objects.
    arena.collect();
    arena.collect();
    let before = arena.occupied_bytes();
    // Each step runs in one mutation, which never collects, so the keys are read in steps of 10,000 with a collection after each.
    for start in (0..keys).step_by(10_000) {
        let reading = format!("(require \"big\") (let loop ((i {start})) (if (< i {}) (begin (table-ref big i) (loop (+ i 1))))) (table-ref big {start})", start + 10_000);
        assert_eq!(module_calling(&mut arena, &format!("reading-{start}"), &[&reading]), Ok(Ok((start * start).to_string())));
        arena.collect();
    }
    arena.collect();
    arena.occupied_bytes().saturating_sub(before)
}

/// The cache of a host table with a limit stays small however many keys a program reads. Without a limit, it holds every value.
#[test]
fn the_vm_cache_of_a_host_table_stays_small_over_many_keys() {
    let capped = squared_cache_bytes(256, 200_000);
    assert!(capped < 256 << 10, "{capped} bytes with a limit");
    // 200,000 values would not fit the arena without a limit.
    let unlimited = squared_cache_bytes(-1, 50_000);
    assert!(unlimited > 1 << 20, "{unlimited} bytes without a limit");
}

/// A program uses a host-owned table as it uses a table of its own: it can read it, iterate over it, compare it and print it. It can modify the table only if the host's type is writable.
#[test]
fn programs_use_tables_the_host_holds() {
    let mut arena = arena();
    let bindings = "(define (message) (rg/intr message)) (define (counters) (rg/intr counters)) (define (numbers) (rg/intr numbers)) (provide (all-defined-out))";
    assert_eq!(module_calling(&mut arena, "events", &[bindings]), Ok(Ok("#<void>".into())));
    let reading = "(require \"events\")
                   (define msg (message))
                   (list (table? msg) (table-length msg) (table-ref msg 'id) (table-ref msg 'content) (table-ref (table-ref msg 'author) 'name) (vector-ref (table-ref msg 'mentions) 1)
                         (eq? (table-ref msg 'author) (table-ref msg 'author)) (eq? (table-ref msg 'content) (table-ref msg 'content))
                         (table-ref msg 'missing) (table-ref msg 'missing 'none) (table-ref msg \"id\") (table-has? msg 'missing) (table-ref msg (list 'id)))";
    assert_eq!(module_calling(&mut arena, "reading", &[reading]), Ok(Ok("(#t 6 7 \"hello from the host\" \"cy\" \"bo\" #t #t #f none #f #f #f)".into())));
    // `false`, `null` and a missing key are three distinct cases.
    let nothing = "(require \"events\")
                   (define msg (message))
                   (map (lambda (key) (list (table-has? msg key) (table-ref msg key 'absent) (if (table-ref msg key) 'true 'false))) '(pinned edited deleted))";
    assert_eq!(module_calling(&mut arena, "nothing", &[nothing]), Ok(Ok("((#t #f false) (#t #none false) (#f absent false))".into())));
    let walking = "(require \"events\")
                   (define msg (message))
                   (define seen '())
                   (table-for-each (lambda (key value) (set! seen (cons key seen))) msg)
                   (list (reverse seen) (table-keys msg) (length (table->list msg)) (table->list (table-copy (table-ref msg 'author)))
                         (equal? (table-ref msg 'author) (table 'name \"cy\")) (equal? (table 'name \"cy\") (table-ref msg 'author)) (equal? msg (message)) (equal? msg (table 'id 7))
                         msg)";
    let written = "((id content author mentions pinned edited) (id content author mentions pinned edited) 6 ((name . \"cy\")) #t #t #t #f \
                   #table((id . 7) (content . \"hello from the host\") (author . #table((name . \"cy\"))) (mentions . #(\"ann\" \"bo\")) (pinned . #f) (edited . #none)))";
    assert_eq!(module_calling(&mut arena, "walking", &[walking]), Ok(Ok(written.into())));
    let refused = "(require \"events\")
                   (define msg (message))
                   (define (kind thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (thunk)))
                   (list (kind (lambda () (table-set! msg 'id 8))) (kind (lambda () (table-delete! msg 'id))) (kind (lambda () (table-clear! msg))) (kind (lambda () (table-update! msg 'id (lambda (id) (+ id 1)))))
                         (table-ref msg 'id) (table-length msg))";
    assert_eq!(module_calling(&mut arena, "refused", &[refused]), Ok(Ok("((immutable table-set!) (immutable table-delete!) (immutable table-clear!) (immutable table-set!) 7 6)".into())));
    // A table that programs cannot modify is frozen, and its host promises that it never changes. A module that imports one reads it when it
    // is compiled. A writable table is read when the code runs.
    let exported = "(require \"events\") (provide msg counted) (define msg (message)) (define counted (counters))";
    assert_eq!(module_calling(&mut arena, "event-data", &[exported]), Ok(Ok("#<void>".into())));
    let folded = "(require \"event-data\") (provide f) (define (f) (list (table-ref msg 'id) (table-has? msg 'missing) (table-length msg) (table-frozen? msg) (table-ref msg 'author)))";
    let ops = closure_ops(&mut arena, "folded", folded);
    assert_eq!((count(&ops, "TableRefHinted"), count(&ops, "TableHasHinted"), count(&ops, "TableLength"), count(&ops, "IsTableFrozen")), (0, 0, 0, 0), "{ops}");
    let same = "(require \"event-data\") (define (f) (list (table-ref msg 'id) (table-has? msg 'missing) (table-length msg) (table-frozen? msg) (eq? (table-ref msg 'author) (car (list (table-ref msg 'author))))))";
    assert_eq!(module_calling(&mut arena, "same", &[&format!("{same} (f)")]), Ok(Ok("(7 #f 6 #t #t)".into())));
    let ops = closure_ops(&mut arena, "writable", "(require \"event-data\") (provide f) (define (f) (table-ref counted 'x))");
    assert_eq!(count(&ops, "TableRefHinted"), 1, "{ops}");
    // An array of the payload is a host-owned vector. A vector that the program can modify is host-owned too.
    let arrays = "(require \"events\")
                  (define msg (message))
                  (define names (table-ref msg 'mentions))
                  (define nums (numbers))
                  (define (kind thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (thunk)))
                  (list (vector? names) (vector-length names) (vector-ref names 0) (vector->list names) (equal? names (vector \"ann\" \"bo\")) (equal? (vector \"ann\" \"bo\") names) (equal? names (vector \"ann\"))
                        (eq? names (table-ref msg 'mentions)) names
                        (kind (lambda () (vector-set! names 0 \"x\"))) (kind (lambda () (vector-ref names 2))) (kind (lambda () (vector-ref names -1)))
                        (begin (vector-set! nums 1 20) (vector->list nums)) (kind (lambda () (vector-set! nums 0 \"one\"))) (kind (lambda () (vector-set! nums 3 1))) (vector-ref nums 1) nums
                        (vector-map string-length names) (vector-map (lambda (name n) (list name n)) names nums) (let ((sum 0)) (vector-for-each (lambda (n) (set! sum (+ sum n))) nums) sum))";
    let read = "(#t 2 \"ann\" (\"ann\" \"bo\") #t #t #f #t #(\"ann\" \"bo\") (immutable vector-set!) (out-of-range vector-ref) (out-of-range vector-ref) \
                (1 20 3) (wrong-type vector-set!) (out-of-range vector-set!) 20 #(1 20 3) #(3 2) #((\"ann\" 1) (\"bo\" 20)) 24)";
    assert_eq!(module_calling(&mut arena, "arrays", &[arrays]), Ok(Ok(read.into())));
    let counting = "(require \"events\")
                    (define counts (counters))
                    (table-set! counts \"hits\" 1)
                    (table-update! counts \"hits\" (lambda (hits) (+ hits 1)))
                    (table-update! counts \"misses\" (lambda (misses) (+ misses 1)) 0)
                    (define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                    (list (table->list counts) (table-length counts) (kind (lambda () (table-set! counts \"hits\" \"many\"))) (kind (lambda () (table-set! counts 'hits 1))) (table-ref counts \"hits\")
                          (table-delete! counts \"hits\") (table-delete! counts \"hits\") (table-keys counts) (table->list counts) (begin (table-clear! counts) (list (table-length counts) counts)))";
    assert_eq!(module_calling(&mut arena, "counting", &[counting]), Ok(Ok("(((\"hits\" . 2) (\"misses\" . 1)) 2 wrong-type wrong-type 2 #t #f (\"misses\") ((\"misses\" . 1)) (0 #table()))".into())));
}

/// The libraries `sums` and `products` each have a host call that combines two fixnums. The two host calls do different things, and each module
/// calls one of them.
mod sums {
    use super::*;

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_bytecode_vm::host)]
    pub enum Sums {
        CombineSum,
    }

    #[host_call(crate = ragwort_bytecode_vm::host, name = "combine-sum")]
    fn combine_sum(first: i64, second: i64) -> Result<i64, Fault> {
        first.checked_add(second).ok_or(Fault::OutOfRange)
    }
}

mod products {
    use super::*;

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_bytecode_vm::host)]
    pub enum Products {
        CombineProduct,
    }

    #[host_call(crate = ragwort_bytecode_vm::host, name = "combine-product")]
    fn combine_product(first: i64, second: i64) -> Result<i64, Fault> {
        first.checked_mul(second).ok_or(Fault::OutOfRange)
    }
}

#[test]
fn an_image_names_each_intrinsic_by_its_group() {
    let user = "(require (prefix-in s: sums) (prefix-in p: products)) (list (s:combine 3 4) (p:combine 3 4) (map s:combine '(1 2) '(3 4)) (map p:combine '(1 2) '(3 4)))";
    let mut arena = arena();
    module_calling(&mut arena, "sums", &["(provide combine) (define (combine a b) (rg/intr combine-sum a b))"]).unwrap().unwrap();
    module_calling(&mut arena, "products", &["(provide combine) (define (combine a b) (rg/intr combine-product a b))"]).unwrap().unwrap();
    assert_eq!(module_calling(&mut arena, "user", &[user]), Ok(Ok("(7 12 (4 6) (3 8))".into())));
    arena.collect();
    let bytes = arena.mutate(|mc| ragwort_common_front::image::save(mc, &ragwort_bytecode_compiler::Compiler::image_types(), image::BUILD, HOSTED, &[mc.root(0), mc.root(1), mc.root(2)])).unwrap();
    // Each module calls the operation of its own group.
    let mut other = Arena::new(1 << 24, 3);
    other.mutate(|mc| {
        let roots = ragwort_common_front::image::load(mc, &ragwort_bytecode_compiler::Compiler::image_types(), image::BUILD, HOSTED, &bytes, [&ragwort_printer_scheme::PRINTER]).unwrap();
        roots.iter().enumerate().for_each(|(i, &root)| mc.set_root(i, root));
    });
    assert_eq!(module_calling(&mut other, "after", &[user]), Ok(Ok("(7 12 (4 6) (3 8))".into())));
    // Code that calls host calls loads only with the host calls it was saved with.
    other.mutate(|mc| assert!(image::load(mc, Callable::NONE, &bytes, [&ragwort_printer_scheme::PRINTER]).is_err()));
}

#[test]
fn structs_provided_without_their_constructor_are_only_matched() {
    use ragwort_scheme::ExpandErrorKind;
    let mut arena = arena();
    let users = "(provide (struct-out user #:omit-constructor) make-user)
                 (struct user (name [age #:mutable]) #:extra-constructor-name raw-user)
                 (define (make-user name age) (if (string? name) (user name age) (raw-user \"nobody\" 0)))
                 (struct-copy user (make-user 'x 1) [age 2])";
    assert_eq!(module_in(&mut arena, "users", &[users]), Ok(Ok("#(struct:user \"nobody\" 2)".into())));
    // Every binding except the constructors is imported, and the struct's name works in a `match` pattern.
    let reader = "(require users) (define u (make-user \"ann\" 3)) (set-user-age! u 4)
                  (list (match u [(user name age) (list name age)]) (match u [(user name _ ...) name]) (match 5 [(user _ ...) 'user] [_ 'other])
                        (user? u) (user-name u) u struct:user)";
    let expected = "((\"ann\" 4) \"ann\" other #t \"ann\" #(struct:user \"ann\" 4) #<struct-type:user>)";
    assert_eq!(module_in(&mut arena, "reader", &[reader]), Ok(Ok(expected.into())));
    let renamed = "(require (prefix-in u: users)) (match (u:make-user \"bo\" 1) [(u:user name _) name])";
    assert_eq!(module_in(&mut arena, "renamed", &[renamed]), Ok(Ok("\"bo\"".into())));
    // A module that requires `users` cannot construct a `user`, except through the other procedures that `users` provides.
    let wrong = [
        ("(user \"ann\" 3)", ExpandErrorKind::NoConstructor),
        ("user", ExpandErrorKind::NoConstructor),
        ("(map user '(\"ann\") '(3))", ExpandErrorKind::NoConstructor),
        ("(struct-copy user (make-user \"ann\" 3) [age 5])", ExpandErrorKind::NoConstructor),
        ("(struct admin user (level))", ExpandErrorKind::BadSyntax),
        ("(raw-user \"ann\" 3)", ExpandErrorKind::Unbound),
        ("(set! user 1)", ExpandErrorKind::Immutable),
    ];
    for (text, kind) in wrong {
        let result = module_in(&mut arena, "wrong", &[&format!("(require users) {text}")]);
        assert!(matches!(&result, Err(Error::Expand(e)) if e.kind == kind), "{text}: {result:?}");
    }
    for (text, kind) in [("(provide (struct-out p #:nope))", ExpandErrorKind::BadSyntax), ("(provide (struct-out p #:omit-constructor) p)", ExpandErrorKind::Duplicate)] {
        let result = module_in(&mut arena, "wrong", &[&format!("{text} (struct p (x))")]);
        assert!(matches!(&result, Err(Error::Expand(e)) if e.kind == kind), "{text}: {result:?}");
    }
}

#[test]
fn structs_are_used_across_modules() {
    let mut arena = arena();
    let shapes = "(provide (struct-out point) (struct-out session) origin)
                  (struct point (x [y #:mutable]))
                  (struct session (token) #:identity-eq?)
                  (define origin (point 0 0))";
    module_in(&mut arena, "shapes", &[shapes]).unwrap().unwrap();
    let user = "(require shapes)
                (struct point3 point (z))
                (define p (point3 1 2 3))
                (set-point-y! p 20)
                (define (first-of p) (point-x p))
                (list p (first-of p) (point-y p) (point? origin) (point3? origin) (equal? origin (point 0 0)) (session-token (session 7)) (equal? (session 1) (session 1))
                      struct:point (map point-x (list origin)))";
    let expected = "(#(struct:point3 1 20 3) 1 20 #t #f #t 7 #f #<struct-type:point> (0))";
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
    // A struct's name refers to its type under whatever name it is required. That also holds for a struct that `(all-defined-out)` exports with everything else.
    let renamed = "(require (prefix-in s: shapes)) (struct p3 s:point (z)) (list (s:point-x (p3 1 2 3)) (s:point? (s:point 1 2)) (s:point? (p3 1 2 3)))";
    assert_eq!(module_in(&mut arena, "renamed", &[renamed]), Ok(Ok("(1 #t #t)".into())));
    module_in(&mut arena, "all", &["(provide (all-defined-out)) (struct pair2 (a b))"]).unwrap().unwrap();
    let all = "(require all) (struct triple pair2 (c)) (list (pair2-b (triple 1 2 3)) (pair2? (pair2 1 2)))";
    assert_eq!(module_in(&mut arena, "uses-all", &[all]), Ok(Ok("(2 #t)".into())));
    // `struct-out` exports exactly the bindings that the struct form defines.
    let hidden = module_in(&mut arena, "hidden", &["(require shapes) set-point-x!"]);
    assert!(matches!(&hidden, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{hidden:?}");
    let not_one = module_in(&mut arena, "not-one", &["(provide (struct-out f)) (define (f) 1)"]);
    assert!(matches!(&not_one, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::NotDefined), "{not_one:?}");
    // A call of another module's accessor compiles to a direct field read, with the struct type as a constant.
    let ops = closure_ops(&mut arena, "reader", "(require shapes) (define (first-of p) (point-x p))");
    assert!(ops.contains("StructRef") && calls(&ops) == 0, "{ops}");
    // A struct of another module can be extended, assigned, copied and matched. A module's files share their structs.
    module_in(&mut arena, "pairs", &["(provide (struct-out pair2)) (struct pair2 (a [b #:mutable]))"]).unwrap().unwrap();
    let pair_user = "(require pairs) (struct triple pair2 (c)) (define t (triple 1 2 3)) (set-pair2-b! t 20)
                     (list (match t [(triple a b c) (list a b c)]) (struct-copy pair2 t [a 10]) (match (pair2 5 6) [(pair2 a _) a]))";
    assert_eq!(module_in(&mut arena, "pair-user", &[pair_user]), Ok(Ok("((1 20 3) #(struct:pair2 10 20) 5)".into())));
    let mixed = ["(struct cell (v))", "(struct labelled cell (name)) (define (unwrap c) (match c [(cell v) v])) (unwrap (labelled 4 'four))"];
    assert_eq!(module_in(&mut arena, "mixed", &mixed), Ok(Ok("4".into())));
    // A sealed struct stays sealed in the modules that require it.
    let bank = "(provide (struct-out account) (struct-out receipt))
                (struct account (id [balance #:mutable]))
                (struct receipt (amount) #:sealed)";
    module_in(&mut arena, "bank", &[bank]).unwrap().unwrap();
    let customer = "(require bank) (struct savings account (rate)) (define s (savings 1 5 2)) (set-account-balance! s 9) (list s (receipt-amount (receipt 3)))";
    assert_eq!(module_in(&mut arena, "customer", &[customer]), Ok(Ok("(#(struct:savings 1 9 2) 3)".into())));
    let sealed = module_in(&mut arena, "sealed", &["(require bank) (struct more receipt (x))"]);
    assert!(matches!(&sealed, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::BadSyntax), "{sealed:?}");
    // A `match` or a `struct-copy` of another module's struct compiles to direct field reads too. The `match`
    // does not check the type again after its own type test.
    let ops = closure_ops(&mut arena, "matcher", "(require shapes) (define (f p) (match p [(point x y) (+ x y)]))");
    assert!(ops.contains("IsStructDerivedFrom") && ops.contains("StructField") && !ops.contains("StructRef") && calls(&ops) == 0, "{ops}");
    let ops = closure_ops(&mut arena, "copier", "(require shapes) (define (f p n) (struct-copy point p [y n]))");
    assert!(ops.contains("StructRef") && ops.contains("MakeStruct") && calls(&ops) == 0, "{ops}");
    // Code cannot use the compiler-only intrinsics that a struct form is built from, by name or with `rg/intr`.
    for name in ["make-struct-type", "make-struct", "struct-ref", "struct-field", "struct-set!"] {
        let scheme = module_in(&mut arena, "direct", &[&format!("(require bank) ({name} struct:account 1 2)")]);
        assert!(matches!(&scheme, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{name}: {scheme:?}");
    }
    let direct = [
        ("make-struct-type", "(rg/intr make-struct-type 'forged #f '() '() 0)"),
        ("make-struct", "(rg/intr make-struct struct:account 1 -1)"),
        ("struct-ref", "(rg/intr struct-ref (account 1 1) struct:account 0)"),
        ("struct-set!", "(rg/intr struct-set! (account 1 1) struct:account 1 -1)"),
        ("struct-field", "(rg/intr struct-field (account 1 1) 0)"),
        ("make-struct", "(rg/intr/apply make-struct struct:account '(1 -1))"),
    ];
    for (name, body) in direct {
        let result = module_in(&mut arena, "direct", &[&format!("(require bank) {body}")]);
        assert!(matches!(&result, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::UnknownIntrinsic), "{name}: {result:?}");
    }
    // Any code can use the intrinsics that inspect a whole struct.
    let whole = "(require bank) (define a (account 1 5)) (cons (rg/intr struct-fields (rg/intr struct-type a)) (rg/intr struct->list a))";
    assert_eq!(module_in(&mut arena, "whole", &[whole]), Ok(Ok("((id balance) 1 5)".into())));
    // A module's other file cannot assign a binding that a struct form defines either.
    let assigned = module_in(&mut arena, "main", &["(struct point (x))", "(set! point-x 1)"]);
    assert!(matches!(&assigned, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Immutable), "{assigned:?}");
    assert_eq!(module_in(&mut arena, "main", &["(struct point (x))", "(point-x (point 4))"]), Ok(Ok("4".into())));
}

#[test]
fn enums_are_used_across_modules() {
    let mut arena = arena();
    module_in(&mut arena, "shapes", &["(provide (enum-out Shape)) (enum Shape (Circle radius) (Rect width height) Empty)"]).unwrap().unwrap();
    let area = "(define (area s) (match s [(Shape:Circle r) (* 3 r r)] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))";
    let scheme = format!("(require shapes) {area} (list (area (Shape:Circle 2)) (area (Shape:Rect 2 5)) (area Shape:Empty) (Shape? Shape:Empty))");
    assert_eq!(module_in(&mut arena, "scheme-user", &[&scheme]), Ok(Ok("(12 10 0 #t)".into())));
    // A match over the variants of an enum from another module must handle each of them.
    let partial = "(require shapes) (define (f s) (match s [(Shape:Circle r) r] [Shape:Empty 0]))";
    let missing = module_in(&mut arena, "partial", &[partial]);
    let rect = ragwort_scheme::ExpandErrorKind::MissingVariant { missing: "`Shape:Rect`".into() };
    assert!(matches!(&missing, Err(Error::Expand(e)) if e.kind == rect), "{missing:?}");
    // A module's files share an enum, and `enum-out` in one file exports an enum that another file declares.
    let mixed = ["(enum Light Red Green)", "(provide (enum-out Light)) (define (go? l) (match l [Light:Green #t] [Light:Red #f])) (list (go? Light:Green) (go? Light:Red))"];
    assert_eq!(module_in(&mut arena, "mixed", &mixed), Ok(Ok("(#t #f)".into())));
    assert_eq!(module_in(&mut arena, "mixed-user", &["(require mixed) (eq? Light:Red Light:Red)"]), Ok(Ok("#t".into())));
    // A macro that expands to an enum works in another module. The names come from the use.
    let macros = "(define-syntax two-sided (syntax-rules () ((_ name a b) (enum name a b)))) (provide two-sided)";
    module_in(&mut arena, "enum-macros", &[macros]).unwrap().unwrap();
    let used = "(require enum-macros) (two-sided Coin Heads Tails) (define (flip c) (match c [Coin:Heads Coin:Tails] [Coin:Tails Coin:Heads])) (eq? (flip Coin:Heads) Coin:Tails)";
    assert_eq!(module_in(&mut arena, "macro-user", &[used]), Ok(Ok("#t".into())));
    let direct = module_in(&mut arena, "direct", &["(%enum Coin Heads Tails)"]);
    assert!(matches!(&direct, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{direct:?}");
}

#[test]
fn no_file_assigns_a_keyword_procedure() {
    // Scheme calls of a keyword procedure go directly to its core. Assigning the procedure would leave those calls with the old core.
    let mut arena = arena();
    let other = module_in(&mut arena, "main", &["(define (f #:k k) k)", "(set! f 1)"]);
    assert!(matches!(&other, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Immutable), "{other:?}");
    let scheme = module_in(&mut arena, "main", &["(define (f #:k k) k) (set! f 1)"]);
    assert!(matches!(&scheme, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Immutable), "{scheme:?}");
    assert_eq!(module_in(&mut arena, "main", &["(define (f k) k)", "(set! f 1) f"]), Ok(Ok("1".into())));
}

#[test]
fn errors_in_any_file_of_a_module_are_reported() {
    let mut arena = arena();
    let read = module_in(&mut arena, "main", &["(define x", "1"]);
    assert!(matches!(&read, Err(Error::Read(_))), "{read:?}");
    let expand = module_in(&mut arena, "main", &["1", "(if)"]);
    assert!(matches!(&expand, Err(Error::Expand(_))), "{expand:?}");
    // An empty require or provide spec is bad syntax.
    for text in ["(require ())", "(provide ())"] {
        let scheme = module_in(&mut arena, "main", &[text]);
        assert!(matches!(&scheme, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::BadSyntax), "{text}: {scheme:?}");
    }
}

/// Checks the facts that the compiler derives about struct values. The compiler must use each fact and must not assume more than it knows.
#[test]
fn struct_code_is_optimized() {
    let mut arena = arena();
    let kinds = "(provide (struct-out point) (struct-out point3) (struct-out circle) (struct-out cell))
                 (struct point (x y)) (struct point3 point (z)) (struct circle (r)) (struct cell ([v #:mutable]))";
    module_in(&mut arena, "kinds", &[kinds]).unwrap().unwrap();
    let mut users = 0;
    fn ops_of(arena: &mut Arena, users: &mut usize, text: &str) -> String {
        *users += 1;
        closure_ops(arena, &format!("user{users}"), &format!("(require kinds) {text}"))
    }
    fn made(ops: &str) -> usize {
        count(ops, "MakeStruct")
    }
    fn checked(ops: &str) -> usize {
        count(ops, "StructRef")
    }
    fn unchecked(ops: &str) -> usize {
        count(ops, "StructField")
    }
    fn tests(ops: &str) -> usize {
        count(ops, "IsStructDerivedFrom")
    }

    // A struct that is created only to be read is never allocated. A read of a field becomes the constructor argument, whether
    // that argument is a variable or an expression that must be evaluated first.
    let ops = ops_of(&mut arena, &mut users, "(define (f a b) (let ((p (point a b))) (+ (point-x p) (point-y p))))");
    assert!(made(&ops) == 0 && checked(&ops) == 0 && unchecked(&ops) == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f g) (let ((p (point (g) (g)))) (point? p) (point-y p)))");
    assert!(made(&ops) == 0 && checked(&ops) == 0 && tests(&ops) == 0 && calls(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f a b) (point-x (point a b)))");
    assert!(made(&ops) == 0 && checked(&ops) == 0, "{ops}");
    // A struct that escapes is allocated. Reads of its immutable fields still become the constructor arguments.
    let ops = ops_of(&mut arena, &mut users, "(define (f a b g) (let ((p (point a b))) (g p) (point-x p)))");
    assert!(made(&ops) == 1 && checked(&ops) == 0 && unchecked(&ops) == 0, "{ops}");
    // A mutable field is read from the struct, because the code that receives the struct may set the field. The struct's type
    // is still known, so the read is unchecked.
    let ops = ops_of(&mut arena, &mut users, "(define (f n g) (let ((c (cell n))) (g c) (cell-v c)))");
    assert!(made(&ops) == 1 && checked(&ops) == 0 && unchecked(&ops) == 1, "{ops}");

    // The first field read of a value checks the value's type. Later reads of the same value do not.
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (+ (point-x p) (point-y p)))");
    assert!(checked(&ops) == 1 && unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (if (point? p) (+ (point-x p) (point-y p)) 0))");
    assert!(tests(&ops) == 1 && checked(&ops) == 0 && unchecked(&ops) == 2, "{ops}");
    // A value that is known to be of a subtype needs no check for a read through the supertype. The reverse
    // does not hold.
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (if (point3? p) (point-x p) 0))");
    assert!(checked(&ops) == 0 && unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (if (point? p) (point3-z p) 0))");
    assert!(checked(&ops) == 1 && unchecked(&ops) == 0, "{ops}");
    // A fact that is learned in one branch or inside one procedure is not known to the code after it.
    let ops = ops_of(&mut arena, &mut users, "(define (f p c) (if c (point-x p) 0) (point-y p))");
    assert!(checked(&ops) == 2 && unchecked(&ops) == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p h) (h (lambda () (point-x p))) (point-y p))");
    assert!(checked(&ops) == 1 && unchecked(&ops) == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (if (point? p) 1 (point-x p)))");
    assert!(checked(&ops) == 1 && unchecked(&ops) == 0, "{ops}");
    // Nothing is known about a variable that is assigned.
    let ops = ops_of(&mut arena, &mut users, "(define (f p q) (let ((a (point-x p))) (set! p q) (+ a (point-y p))))");
    assert!(checked(&ops) == 2 && unchecked(&ops) == 0, "{ops}");

    // A value of one struct type is also of that type's supertypes. It is of no unrelated struct type and of no other
    // kind of value. A test for a subtype must still be made.
    let ops = ops_of(&mut arena, &mut users, "(define (f v) (if (point3? v) (list (point? v) (circle? v) (struct? v) (pair? v) (procedure? v)) 0))");
    assert!(tests(&ops) == 1 && count(&ops, "IsStruct") == 0 && count(&ops, "IsPair") == 0 && count(&ops, "IsProcedure") == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f v) (if (point? v) (point3? v) 0))");
    assert!(tests(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f a) (let ((p (point3 a a a))) (list (point? p) (point3? p) (circle? p) (struct? p) (vector? p))))");
    assert!(tests(&ops) == 0 && made(&ops) == 0, "{ops}");
    // A `match` reads only the fields that it binds, after a single type test.
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (match p [(point x _) x]))");
    assert!(tests(&ops) == 1 && checked(&ops) == 0 && unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (match p [(point3 _ _ z) z] [(point x y) (+ x y)] [(circle r) r]))");
    assert!(tests(&ops) == 3 && checked(&ops) == 0 && unchecked(&ops) == 4, "{ops}");

    // A struct that is only read, set and tested in the code that creates it is never allocated, even if its
    // fields are set. Each field becomes a variable. The same holds for a struct that is passed to procedures that are
    // inlined. A struct that escapes is allocated.
    let ops = ops_of(&mut arena, &mut users, "(define (f n) (let ((c (cell n)) (get (lambda (x) (cell-v x)))) (set-cell-v! c (+ (get c) 1)) (get c)))");
    assert!(made(&ops) == 0 && count(&ops, "StructSet") == 0 && calls(&ops) == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f n) (let ((c (cell n)) (bump! (lambda (x) (set-cell-v! x 5)))) (bump! c) (cell-v c)))");
    assert!(made(&ops) == 0 && count(&ops, "StructSet") == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f n) (let ((c (cell n))) (set-cell-v! c (+ (cell-v c) 1)) (if (cell? c) (cell-v c) 0)))");
    assert!(made(&ops) == 0 && checked(&ops) == 0 && unchecked(&ops) == 0 && count(&ops, "StructSet") == 0 && tests(&ops) == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f n) (let ((c (cell n))) (lambda () (set-cell-v! c (+ (cell-v c) 1)) (cell-v c))))");
    assert!(made(&ops) == 0, "{ops}");
    // A struct that escapes once, after its last field use, is made there from its fields as they are.
    let ops = ops_of(&mut arena, &mut users, "(define (f n) (let ((c (cell n))) (set-cell-v! c (+ (cell-v c) 1)) c))");
    assert!(made(&ops) == 1 && count(&ops, "StructSet") == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f n h) (let ((c (cell n))) (set-cell-v! c 1) (h c) (cell-v c)))");
    assert!(made(&ops) == 1 && count(&ops, "StructSet") == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f n) (let ((c (cell n))) (set-cell-v! c c) (cell-v c)))");
    assert!(made(&ops) == 1 && count(&ops, "StructSet") == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f n) (let ((c (cell n))) (if c (cell-v c) 0)))");
    assert!(made(&ops) == 1, "{ops}");

    // A type test that fails shows that the value is not of that type, nor of any subtype.
    let ops = ops_of(&mut arena, &mut users, "(define (f v) (if (point? v) 1 (if (point3? v) 2 (if (point? v) 3 4))))");
    assert!(tests(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f v) (cond [(point3? v) 1] [(point? v) 2] [(point3? v) 3] [else 4]))");
    assert!(tests(&ops) == 2, "{ops}");
    // The same test with the same value later reuses the result of the first.
    let ops = ops_of(&mut arena, &mut users, "(define (f v) (if (point? v) 1 0) (point? v))");
    assert!(tests(&ops) == 1, "{ops}");

    // An immutable field is read once. Later reads reuse the first read that dominates them,
    // whatever code runs in between. A mutable field is read again.
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (let ((a (point-x p))) (+ a (point-x p))))");
    assert!(checked(&ops) + unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (* (point-x p) (point-x p)))");
    assert!(checked(&ops) + unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p g) (if (> (point-x p) 0) (begin (g) (point-x p)) (- (point-x p))))");
    assert!(checked(&ops) + unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p) (match p [(point x _) (+ x (point-x p) (point-y p))]))");
    assert!(checked(&ops) == 0 && unchecked(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p c) (if c (point-x p) 0) (point-x p))");
    assert!(checked(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f p q) (+ (point-x p) (point-x q)))");
    assert!(checked(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f c g) (let ((a (cell-v c))) (g) (+ a (cell-v c))))");
    assert!(checked(&ops) == 1 && unchecked(&ops) == 1, "{ops}");

    // A fact about a module variable holds until code runs that could assign the variable: a
    // call or an assignment.
    // The variable is loaded once for a group of reads with no such code between them, and an immutable field
    // of its value is read once for the group.
    fn loads(ops: &str) -> usize {
        count(ops, "LoadSlot") + count(ops, "LoadSlotChecked")
    }
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f) (+ (point-x origin) (point-y origin)))");
    assert!(checked(&ops) == 1 && unchecked(&ops) == 1 && loads(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f) (* (point-x origin) (point-x origin)))");
    assert!(checked(&ops) + unchecked(&ops) == 1 && loads(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f h) (let ((a (point-x origin))) (h) (+ a (point-x origin))))");
    assert!(checked(&ops) == 2 && loads(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f) (if (point? origin) (point-x origin) 0))");
    assert!(tests(&ops) == 1 && checked(&ops) == 0 && unchecked(&ops) == 1 && loads(&ops) == 1, "{ops}");
    // The same holds across branches. A read in a branch reuses the value that was loaded before the branch.
    // A read after the branches does not reuse a value that only one branch loaded.
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f c) (let ((a (point-x origin))) (+ a (if c (point-y origin) (point-x origin)))))");
    assert!(checked(&ops) == 1 && unchecked(&ops) == 1 && loads(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f h) (if (point? origin) (begin (h) (point-x origin)) 0))");
    assert!(loads(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f c) (if c (point-x origin) 0) (point-y origin))");
    assert!(loads(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f c h) (let ((a (point-x origin))) (if c (h) 0) (+ a (point-y origin))))");
    assert!(loads(&ops) == 2, "{ops}");

    // Two loads of a captured variable yield the same struct. So an immutable field of the struct
    // is read once, and a load that is left without a use is removed. `make` is inlined, so the struct comes from a vector, which
    // hides its fields.
    fn captured(ops: &str) -> usize {
        count(ops, "LoadUpvalue")
    }
    let ops = ops_of(&mut arena, &mut users, "(define (make p) (lambda () (* (point-x p) (point-x p)))) (define g (make (vector-ref (vector (point 1 2)) 0)))");
    assert!(captured(&ops) == 1 && checked(&ops) + unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (make p h) (lambda () (let ((a (point-x p))) (h) (+ a (point-x p))))) (define g (make (vector-ref (vector (point 1 2)) 0) (vector-ref (vector list) 0)))");
    assert!(captured(&ops) == 2 && checked(&ops) + unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (make c) (lambda () (+ (cell-v c) (cell-v c)))) (define g (make (vector-ref (vector (cell 1)) 0)))");
    assert!(captured(&ops) == 2 && checked(&ops) == 1 && unchecked(&ops) == 1, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f h) (let ((a (point-x origin))) (h) (+ a (point-y origin))))");
    assert!(checked(&ops) == 2 && unchecked(&ops) == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f v) (let ((a (point-x origin))) (set! origin v) (+ a (point-y origin))))");
    assert!(checked(&ops) == 2 && unchecked(&ops) == 0, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define origin (point 1 2)) (define (f h) (if (point? origin) (h (lambda () (point-x origin))) 0))");
    assert!(unchecked(&ops) == 0, "{ops}");

    // When a `match` clause fails, the clauses after it use the reason. A value that was not a `point` skips the later `point`
    // clauses. A value that was a `point` skips the clauses for other types. No type test is made twice on
    // any path.
    let ops = ops_of(&mut arena, &mut users, "(define (f v) (match v [(point 0 y) y] [(circle r) r] [(point x y) (+ x y)] [_ 'none]))");
    assert!(tests(&ops) == 2, "{ops}");
    let ops = ops_of(&mut arena, &mut users, "(define (f v) (match v [(point3 0 _ z) z] [(circle 0) 'dot] [(point3 x _ _) x] [(circle r) r] [(point x y) (+ x y)]))");
    assert!(tests(&ops) <= 4, "{ops}");
    // The same holds for any number of clauses. Thirty clauses over three types test for each type once.
    let long: String = (0..30).map(|i| [format!("[(point {i} y) (+ y {i})]"), format!("[(circle {i}) {i}]"), format!("[(cell {i}) {i}]")][i % 3].clone()).collect();
    let ops = ops_of(&mut arena, &mut users, &format!("(define (f v) (match v {long} [_ 'none]))"));
    assert!(tests(&ops) == 3, "{ops}");

    // The optimized code still computes the right results.
    let run = "(require kinds)
        (define (sum a b) (let ((p (point a b))) (+ (point-x p) (point-y p))))
        (define (twice g) (let ((p (point (g) (g)))) (list (point? p) (point-y p) (point-x p))))
        (define (kept n g) (let ((c (cell n))) (g c) (cell-v c)))
        (define (both p) (+ (point-x p) (point-y p)))
        (define (after p c) (if c (point-x p) 0) (point-y p))
        (define (kind v) (if (point? v) (list (point3? v) (circle? v) (struct? v) (pair? v)) (if (circle? v) 'circle 'other)))
        (define (area v) (match v [(point3 _ _ z) z] [(point x y) (+ x y)] [(circle r) r] [_ 'none]))
        (define n 0) (define (next) (set! n (+ n 1)) n)
        (define (caught thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (bump n) (let ((c (cell n))) (set-cell-v! c (+ (cell-v c) 1)) (if (cell? c) (cell-v c) 0)))
        (define (counter n) (let ((c (cell n))) (lambda () (set-cell-v! c (+ (cell-v c) 1)) (cell-v c))))
        (define count (counter 10))
        (define (which v) (cond [(point3? v) 1] [(point? v) 2] [(point3? v) 3] [else 4]))
        (define (twice-x p) (let ((a (point-x p))) (+ a (point-x p))))
        (define (square-x p) (* (point-x p) (point-x p)))
        (define (helped n) (let ((c (cell n)) (get (lambda (x) (cell-v x)))) (set-cell-v! c (+ (get c) 1)) (get c)))
        (define (origin-sum) (+ (* (point-x origin) (point-x origin)) (point-y origin)))
        (define (stale c g) (let ((a (cell-v c))) (g c) (+ a (cell-v c))))
        (define (pick v) (match v [(point 0 y) y] [(circle r) r] [(point x y) (+ x y)] [_ 'none]))
        (define (deep v) (match v [(point3 0 _ z) z] [(circle 0) 'dot] [(point3 x _ _) x] [(circle r) r] [(point x y) (+ x y)] [(cell (? pair?)) 'pair] [(cell v) v] [_ 'other]))
        (define (long v) (match v LONG [_ 'none]))
        (define (through p) (lambda (h) (let ((a (point-x p))) (h) (+ a (point-x p) (point-y p)))))
        (define (branched c h) (let ((a (point-x origin))) (if c (h) 0) (+ a (if c (point-y origin) (point-x origin)))))
        (define picked (list (map pick (list (point 0 7) (point 1 2) (circle 3) (point3 0 1 2) 5))
                             (map deep (list (point3 0 1 2) (point3 4 5 6) (circle 0) (circle 9) (point 1 2) (cell '(1)) (cell 8) 'x))))
        (define origin (point 1 2))
        (define (moved v) (let ((a (point-x origin))) (set! origin v) (list a (caught (lambda () (point-y origin))))))
        (define (swapped) (let ((a (point-x origin))) (set! origin (point 5 6)) (+ a (point-y origin))))
        (define more
          (list (map long (list (point 27 1) (point 0 1) (circle 28) (cell 29) (cell 2) (point 5 5) (point3 9 1 1) 'x))
                ((through (point 3 4)) list) (branched #f list) (branched #t (lambda () (set! origin (point 5 60)))) (begin (set! origin (point 1 2)) 'reset)
                (bump 4) (count) (count) (map which (list (point3 1 2 3) (point 1 2) (circle 1))) (twice-x (point 4 5))
                (stale (cell 1) (lambda (c) (set-cell-v! c 10))) (square-x (point 3 0)) (helped 6) (origin-sum) (swapped) (moved 'gone)
                (caught (lambda () (twice-x 5))) (caught (lambda () (square-x 'x)))))
        (list (sum 1 2) (twice next) (kept 1 (lambda (c) (set-cell-v! c 9))) (both (point3 1 2 3)) (after (point 1 2) #f)
              (kind (point 1 2)) (kind (point3 1 2 3)) (kind (circle 1)) (kind 5)
              (map area (list (point3 1 2 3) (point 1 2) (circle 4) 'x))
              (caught (lambda () (both 5))) (caught (lambda () (both (circle 1)))) (caught (lambda () (after (circle 1) #f)))
              more picked)";
    let expected = "(3 (#t 2 1) 9 3 2 (#f #f #t #f) (#t #f #t #f) circle other (3 3 4 none) wrong-type wrong-type wrong-type \
                    ((28 1 28 29 2 none 10 none) 10 2 61 reset 5 11 12 (1 2 4) 8 11 9 7 3 7 (5 wrong-type) wrong-type wrong-type) \
                    ((7 3 3 1 none) (2 4 dot 9 3 pair 8 other)))";
    assert_eq!(module_in(&mut arena, "runs", &[&run.replace("LONG", &long)]), Ok(Ok(expected.into())));
}

/// A `table` call whose keys are all constants is compiled to a call that takes its keys from a shape. A call with any other key stays as it is.
#[test]
fn a_table_call_with_constant_keys_takes_its_keys_from_a_shape() {
    let mut arena = arena();
    let shaped = "(provide a b c)
                  (define (a x y) (table 'id x 'name y))
                  (define (b x) (list (table 1 x \"two\" x #\\c x) (table 'id x 'name x)))
                  (define (c) (table 'on #t))";
    let ops = closure_ops(&mut arena, "shaped", shaped);
    assert_eq!((count(&ops, "MakeShapedTable"), count(&ops, "MakeTableOf")), (4, 0), "{ops}");
    let plain = "(provide a b c d)
                 (define (a k x) (table k x))
                 (define (b x) (table 'id x 'id x))
                 (define (c x) (table '(1 2) x))
                 (define (d) (table))";
    let ops = closure_ops(&mut arena, "plain", plain);
    assert_eq!((count(&ops, "MakeShapedTable"), count(&ops, "MakeTableOf")), (0, 4), "{ops}");
}

/// A table literal that the code uses only through constant keys is never made: its keys become variables. A single use that
/// passes it on, after its last read, makes it there from the keys as they are.
#[test]
fn local_table_literals_are_replaced_by_their_keys() {
    let mut arena = arena();
    let text = "(provide opts f g h d r area)
                (define (opts a o) (+ a (table-ref o 'size 1) (table-ref o 'hello 2)))
                (define (f i) (opts i {'size 3 'hello 4}))
                (define (g i) (opts i {'size 3}))
                (define (h i)
                  (let ((o {'a i 'b 2}))
                    (table-set! o 'a (+ (table-ref o 'a) 1))
                    (list (table-ref o 'a) (table-has? o 'b) (table-has? o 'c) (table-length o) (table? o) (table-frozen? o))))
                (define (d)
                  (let ((o {'k 1}) (n 0))
                    (+ (table-ref o 'k (begin (set! n (+ n 1)) 0)) (table-ref o 'z (begin (set! n (+ n 10)) 5)) n)))
                (define (r) (let ((o {'k 1})) (table-set! o 'k 7) o))
                (define (area w) (let/tbl [(width 'width 1) (height 'height 1)] {'width w} (* width height)))";
    let ops = closure_ops(&mut arena, "options", text);
    let lines: Vec<&str> = ops.lines().collect();
    let [_, f, g, h, d, r, area] = lines[..] else { panic!("seven procedures: {ops}") };
    assert!(!area.contains("Table"), "{area}");
    // `f` and `g` inline `opts` and read their literal's keys as variables. Only the call that cp0 keeps beside the inlined body,
    // in case `opts` changes, makes the table.
    for inlined in [f, g] {
        assert!(!inlined.contains("TableRef") && count(inlined, "MakeShapedTable") <= 1, "{inlined}");
    }
    for local in [h, d] {
        assert!(!local.contains("Table") && count(local, "MakeShapedTable") == 0, "{local}");
    }
    assert!(count(r, "MakeShapedTable") == 1 && count(r, "TableSet") == 0, "{r}");
    let run = format!("{text} (list (f 1) (g 1) (h 5) (d) (table-ref (r) 'k) (area 6))");
    assert_eq!(module_in(&mut arena, "run", &[&run]), Ok(Ok("(8 6 (6 #t #f 2 #t #f) 17 7 6)".into())));
}

/// A table literal that is passed on before a read, or whose read passes it on, stays a table, so the read sees what the callee
/// did to it. A frozen literal refuses writes.
#[test]
fn table_literals_that_escape_before_a_read_stay_tables() {
    let mut arena = arena();
    let text = "(define bump #f)
                (set! bump (lambda (t) (table-set! t 'k (+ (table-ref t 'k) 10)) 0))
                (define (after) (let ((o {'k 1})) (table-set! o 'k 2) (bump o) (table-ref o 'k)))
                (define (inside) (let ((o {'k 1})) (table-ref o 'k (bump o))))
                (define (twice) (let ((o {'k 1})) (bump o) (bump o) (table-ref o 'k)))
                (define (frozen) (let ((o (table-freeze! {'k 1}))) (table-ref o 'k)))
                (list (after) (inside) (twice) (frozen))";
    assert_eq!(module_in(&mut arena, "escapes", &[text]), Ok(Ok("(12 11 21 1)".into())));
    let refused = "(define (write) (let ((o (table-freeze! {'k 1}))) (table-set! o 'k 2) (table-ref o 'k))) (write)";
    assert_eq!(module_in(&mut arena, "refused", &[refused]), Ok(Err(Fault::Immutable)));
}

/// A shape is a constant of the code that uses it. An image keeps it, and the code makes working tables from it in another arena.
/// A frozen table of fields has a shape of its own, the frozen twin of the shape of its keys. An arena that loads the image keeps the
/// table frozen, and the tables that it makes with the same keys are not.
#[test]
fn an_image_keeps_frozen_tables_frozen() {
    let library = "(provide fresh fields keyed grown)
                   (define (fresh n) {'id n 'name \"a name\"})
                   (define fields (table-freeze! (fresh 1)))
                   (define keyed (let ([t (make-table)]) (table-set! t 10 'ten) (table-set! t \"a key that is too long to fit in a word\" 'long) (table-freeze! t)))
                   (define grown (let ([t (fresh 2)]) (table-set! t 7 'seven) (table-freeze! t)))";
    let user = "(require library)
                (define (refused thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                (define made (fresh 3))
                (table-set! made 'id 30)
                (table-set! made 'more #t)
                (list (table-frozen? fields) (table-frozen? keyed) (table-frozen? grown) (table-frozen? made)
                      (refused (lambda () (table-set! fields 'id 9))) (refused (lambda () (table-set! fields 'more 9)))
                      (refused (lambda () (table-set! keyed 10 9))) (refused (lambda () (table-delete! grown 7)))
                      (table->list fields) (table-ref keyed 10) (table-ref grown 7) (table->list made)
                      (table-frozen? (table-copy fields)) (table-frozen? (table-freeze! (fresh 4))) (equal? fields (fresh 1)))";
    let expected = "(#t #t #t #f immutable immutable immutable immutable ((id . 1) (name . \"a name\")) ten seven ((id . 30) (name . \"a name\") (more . #t)) #f #t #t)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library]).map(|ran| ran.is_ok()), Ok(true));
    arena.collect();
    let bytes = arena.mutate(|mc| image::save(mc, Callable::NONE, &[mc.root(0), mc.root(1), mc.root(2)])).unwrap();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
    for _ in 0..2 {
        let mut other = Arena::new(1 << 24, 3);
        other.mutate(|mc| {
            let roots = image::load(mc, Callable::NONE, &bytes, [&ragwort_printer_scheme::PRINTER]).unwrap();
            roots.iter().enumerate().for_each(|(i, &root)| mc.set_root(i, root));
        });
        other.collect();
        assert_eq!(module_in(&mut other, "user", &[user]), Ok(Ok(expected.into())));
    }
}

#[test]
fn an_image_keeps_the_shapes_of_table_calls() {
    let library = "(provide fresh kept)
                   (define (fresh n) (table 'id n \"a key that is too long to fit in a word\" 'long 2.5 'half))
                   (define kept (fresh 1))";
    let user = "(require library)
                (list (table->list kept) (table->list (fresh 2)) (begin (table-set! kept 'more 3) (table-delete! kept 2.5) (table-keys kept))
                      (table-ref (fresh 4) \"a key that is too long to fit in a word\") (table-ref (fresh 5) 'id) (equal? (fresh 6) (fresh 6)))";
    let expected = "(((id . 1) (\"a key that is too long to fit in a word\" . long) (2.5 . half)) ((id . 2) (\"a key that is too long to fit in a word\" . long) (2.5 . half)) \
                    (id \"a key that is too long to fit in a word\" more) long 5 #t)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library]).map(|ran| ran.is_ok()), Ok(true));
    arena.collect();
    let bytes = arena.mutate(|mc| image::save(mc, Callable::NONE, &[mc.root(0), mc.root(1), mc.root(2)])).unwrap();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
    for _ in 0..2 {
        let mut other = Arena::new(1 << 24, 3);
        other.mutate(|mc| {
            let roots = image::load(mc, Callable::NONE, &bytes, [&ragwort_printer_scheme::PRINTER]).unwrap();
            roots.iter().enumerate().for_each(|(i, &root)| mc.set_root(i, root));
        });
        other.collect();
        assert_eq!(module_in(&mut other, "user", &[user]), Ok(Ok(expected.into())));
    }
}

mod shaped {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use ragwort_bytecode_vm::host::{HostCx, HostOut, HostTable, Key};

    use super::*;

    const FIELDS: [&str; 3] = ["id", "channel", "pinned"];
    /// The fields of a reaction, a second kind of event. It has `id` at another position than [`FIELDS`] has it.
    const REACTION: [&str; 3] = ["emoji", "user", "id"];
    /// The number of reads that asked an [`Event`] by key, and the number that asked it by position.
    pub static BY_KEY: AtomicUsize = AtomicUsize::new(0);
    pub static BY_POSITION: AtomicUsize = AtomicUsize::new(0);

    /// An event whose fields are in the order of its shape. Field `position` of event `number` is `10 * number + position`. The second field is the list of its field names.
    struct Event(i64, &'static [&'static str; 3]);

    impl HostTable for Event {
        fn len(&self) -> usize {
            FIELDS.len()
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::Symbol(name) if self.1.contains(&name))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            BY_KEY.fetch_add(1, Ordering::Relaxed);
            let Key::Symbol(name) = key else { return false };
            let Some(position) = self.1.iter().position(|&field| field == name) else { return false };
            out.integer(10 * self.0 + position as i64);
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            self.1.iter().copied().map(Key::Symbol).collect()
        }

        fn get_at(&self, position: usize, out: &mut dyn HostOut) -> Option<bool> {
            BY_POSITION.fetch_add(1, Ordering::Relaxed);
            if position >= FIELDS.len() {
                return Some(false);
            }
            out.integer(10 * self.0 + position as i64);
            Some(true)
        }
    }

    /// Returns the field names of an event of kind `kind`: 0 for a message and anything else for a reaction.
    fn fields(kind: i64) -> &'static [&'static str; 3] {
        if kind == 0 {
            &FIELDS
        } else {
            &REACTION
        }
    }

    /// The host calls of the shaped events. `event-shape` makes the shape of the events of the kind that the caller passes. The
    /// module that names them calls it once for each kind and keeps the shapes in variables. `event` makes event `number` of kind
    /// `kind` with the shape that the caller passes.
    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_bytecode_vm::host)]
    pub enum Shaped {
        EventShape,
        #[host(MakeEvent)] Event,
    }

    #[host_call(crate = ragwort_bytecode_vm::host, name = "event-shape")]
    fn event_shape<'gc, C: HostCx<'gc>>(cx: &mut C, kind: i64) -> Result<C::Shape, Fault> {
        let mut keys = Vec::new();
        for name in fields(kind) {
            let symbol = cx.symbol(name)?;
            keys.push(cx.symbol_value(symbol));
        }
        cx.shape(&keys)
    }

    #[host_call(crate = ragwort_bytecode_vm::host, name = "event")]
    fn make_event<'gc, C: HostCx<'gc>>(cx: &mut C, shape: C::Shape, kind: i64, number: i64) -> Result<C::Table, Fault> {
        cx.external_table(Event(number, fields(kind)), Some(shape), 0)
    }
}

/// A program reads a new external table of a shape for each event. An instruction with a constant key remembers the position of its key from the first event, and from then on asks the host by position.
#[test]
fn programs_read_the_events_of_a_shape_by_position() {
    use std::sync::atomic::Ordering;
    let mut arena = arena();
    let bindings = "(define message-shape (rg/intr event-shape 0)) (define reaction-shape (rg/intr event-shape 1))
                    (define (event number) (rg/intr event message-shape 0 number))
                    (define (reaction number) (rg/intr event reaction-shape 1 number))
                    (provide event reaction)";
    assert_eq!(module_calling(&mut arena, "shaped", &[bindings]), Ok(Ok("#<void>".into())));
    let reading = "(require \"shaped\")
                   (define (sum number) (let ((e (event number))) (+ (table-ref e 'id) (table-ref e 'pinned) (table-ref e 'pinned) (table-ref e 'missing 1000))))
                   (define (by-name number key) (table-ref (event number) key))
                   (list (map sum '(1 2 3 4)) (by-name 5 'channel) (table->list (event 6)) (table-length (event 7)) (equal? (event 8) (event 8)) (table? (event 9)))";
    let (key_before, position_before) = (shaped::BY_KEY.load(Ordering::Relaxed), shaped::BY_POSITION.load(Ordering::Relaxed));
    assert_eq!(module_calling(&mut arena, "reading", &[reading]), Ok(Ok("((1034 1064 1094 1124) 51 ((id . 60) (channel . 61) (pinned . 62)) 3 #t #t)".into())));
    let (by_key, by_position) = (shaped::BY_KEY.load(Ordering::Relaxed) - key_before, shaped::BY_POSITION.load(Ordering::Relaxed) - position_before);
    // The key `missing` is asked for by key, once for each of the four events. The two reads of `id` and `pinned` in the first event may ask by key before their positions are known. Every later read of them asks by position.
    assert!(by_position >= 6, "{by_position} reads by position, {by_key} by key");
    assert!((4..=4 + 2 + 1 + 3 + 6).contains(&by_key), "{by_position} reads by position, {by_key} by key");
    // One procedure reads the `id` of messages and of reactions in turn. The two kinds have `id` at different positions. The read remembers both shapes, so only the first event of each kind can be asked by key.
    let turns = "(require \"shaped\")
                 (define (id-of e) (table-ref e 'id))
                 (let loop ((n 0) (ids '()))
                   (if (eqv? n 10) (reverse ids) (loop (+ n 1) (cons (id-of (if (even? n) (event n) (reaction n))) ids))))";
    let (key_before, position_before) = (shaped::BY_KEY.load(Ordering::Relaxed), shaped::BY_POSITION.load(Ordering::Relaxed));
    assert_eq!(module_calling(&mut arena, "turns", &[turns]), Ok(Ok("(0 12 20 32 40 52 60 72 80 92)".into())));
    let (by_key, by_position) = (shaped::BY_KEY.load(Ordering::Relaxed) - key_before, shaped::BY_POSITION.load(Ordering::Relaxed) - position_before);
    assert!(by_key <= 2 && by_position >= 8, "{by_position} reads by position, {by_key} by key");
}


