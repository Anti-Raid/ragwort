use std::path::{Path, PathBuf};

use super::*;

/// Creates a new, empty folder for the test `name`.
fn scratch(name: &str) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("ragwort-cli-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

/// Writes the file `name` in `folder`. A module that is not a REPL input starts with no procedure. So a Scheme file gets a last line that
/// requires all of Scheme, which leaves the lines and columns of `text` as they are.
fn file(folder: &Path, name: &str, text: &str) -> PathBuf {
    let path = folder.join(name);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let text = if name.ends_with(".rg") {
        format!("{text}\n(require scheme)")
    } else {
        text.to_string()
    };
    std::fs::write(&path, text).unwrap();
    path
}

fn dir(name: &str, folder: &Path) -> ModuleDir {
    ModuleDir { name: name.into(), folder: folder.into() }
}

/// Evaluates the REPL input `text` and returns the values that the REPL writes for it.
fn eval(program: &mut Program, text: &str) -> Result<Vec<String>, Vec<String>> {
    let mut written = Vec::new();
    program.eval(text, &mut |value| written.push(value.to_string()))?;
    Ok(written)
}

fn values(written: &[&str]) -> Result<Vec<String>, Vec<String>> {
    Ok(written.iter().map(|value| value.to_string()).collect())
}

/// Creates a library of two modules under `root`. `lib/foo` requires `lib/text`. The folder of `lib/text` has two source files
/// and two files that are not source code. One of them is an old native `.rgn` file.
fn library(root: &Path) -> Vec<ModuleDir> {
    file(root, "text/a.rg", "(provide shout (struct-out user #:omit-constructor) make-user)\n(struct user (name age))\n(define (make-user name age) (user name age))\n(define (shout s) (string-append s \"!\"))");
    file(root, "text/b.rg", "(provide twice)\n(define (twice x) (+ x x))");
    file(root, "text/notes.txt", "(not code");
    file(root, "text/old.rgn", "(%define");
    file(root, "foo/foo.rg", "(require lib/text)\n(provide greet)\n(define (greet u) (match u [(user name _ ...) (shout name)]))");
    vec![dir("lib/foo", &root.join("foo")), dir("lib/text", &root.join("text"))]
}

#[test]
fn the_repl_keeps_what_each_input_defines() {
    let mut program = Program::new(HEAP, Vec::new()).unwrap();
    assert_eq!(eval(&mut program, "(define x 4) (* x x)"), values(&["16"]));
    assert_eq!(eval(&mut program, "(define (f a)\n  (+ a x))\n(f 1) \"s\" (if #f #f) 'done"), values(&["5", "\"s\"", "done"]));
    assert_eq!(eval(&mut program, "(define x 10) (list x (f 1))"), values(&["(10 5)"]));
    assert_eq!(eval(&mut program, "(struct point (x y))"), values(&[]));
    assert_eq!(eval(&mut program, "(match (point 1 2) [(point a _ ...) a])"), values(&["1"]));
    assert_eq!(eval(&mut program, "(list display write newline)").map(|written| written.len()), Ok(1));
    // An input that fails does not change the inputs before it.
    assert_eq!(eval(&mut program, "(car 5)"), Err(vec!["error: car: wrong type of argument: 5\n  at <input>:1".to_string()]));
    assert_eq!(eval(&mut program, "1 (car 5) 2"), Err(vec!["error: car: wrong type of argument: 5\n  at <input>:1".to_string()]));
    assert_eq!(eval(&mut program, "\n (nope)"), Err(vec!["<input>:2:3: undefined identifier".to_string()]));
    // An input that fails keeps the definitions that ran before the error, and none of the definitions after it. Neither a reference nor a call reaches a procedure whose definition never ran.
    assert_eq!(eval(&mut program, "(define (kept) 10) (car 7) (define (lost) 20)").map_err(|e| e.len()), Err(1));
    assert_eq!(eval(&mut program, "(kept)"), values(&["10"]));
    assert_eq!(eval(&mut program, "lost"), Err(vec!["<input>:1:1: undefined identifier".to_string()]));
    assert_eq!(eval(&mut program, "(lost)"), Err(vec!["<input>:1:2: undefined identifier".to_string()]));
    assert_eq!(eval(&mut program, "(define (lost) 21) (lost)"), values(&["21"]));
    assert_eq!(eval(&mut program, "(set! x 2)"), Err(vec!["<input>:1:7: cannot assign to imported binding".to_string()]));
    assert_eq!(eval(&mut program, "(f x)"), values(&["14"]));
}

#[test]
fn the_repl_keeps_the_compile_time_definitions_of_each_input() {
    let mut program = Program::new(HEAP, Vec::new()).unwrap();
    assert_eq!(eval(&mut program, "(define-for-syntax (twice x) (* 2 x))"), values(&[]));
    assert_eq!(eval(&mut program, "(define-syntax doubled (lambda (stx) (syntax-case stx () ((_ n) (datum->syntax stx (twice (syntax->datum #'n)))))))"), values(&[]));
    // The macro of the input that defines a compile-time variable assigns it. The value stays for the inputs after it.
    assert_eq!(eval(&mut program, "(define-for-syntax count 0) (define-syntax next (lambda (stx) (set! count (+ count 1)) (datum->syntax stx count)))"), values(&[]));
    assert_eq!(eval(&mut program, "(list (doubled 21) (next) (next))"), values(&["(42 1 2)"]));
    assert_eq!(eval(&mut program, "(define-syntax seen (lambda (stx) (datum->syntax stx count))) (list (next) (seen))"), values(&["(3 3)"]));
    // An input after it can't, as it can't assign any variable of an earlier input.
    assert_eq!(eval(&mut program, "(define-syntax reset (lambda (stx) (set! count 0) stx))"), Err(vec!["<input>:1:42: cannot assign to imported binding".to_string()]));
    assert_eq!(eval(&mut program, "(twice 1)"), Err(vec!["<input>:1:2: for-syntax binding used in runtime code".to_string()]));
}

#[test]
fn an_input_is_whole_once_what_it_opens_is_closed() {
    let mut program = Program::new(HEAP, Vec::new()).unwrap();
    for (text, unfinished) in [("(define (f a)\n", true), ("(f \"a", true), ("#| note", true), ("(f 1) (g", true), ("(f 1)\n", false), ("x", false), ("", false), ("(f 1))", false)] {
        assert_eq!(program.unfinished(text), unfinished, "{text}");
    }
}

#[test]
fn code_requires_the_modules_the_command_line_names() {
    let root = scratch("requires");
    let mut program = Program::new(HEAP, library(&root)).unwrap();
    assert_eq!(eval(&mut program, "(require lib/foo lib/text) (list (greet (make-user \"ann\" 3)) (twice 21))"), values(&["(\"ann!\" 42)"]));
    assert_eq!(eval(&mut program, "(require lib/text) (user \"ann\" 3)"), Err(vec!["<input>:1:21: struct constructor not provided by module".to_string()]));
    // A module that an input requires by name stays visible to the inputs after it. A later definition
    // shadows the module's binding of the same name.
    assert_eq!(eval(&mut program, "(twice 4)"), values(&["8"]));
    assert_eq!(eval(&mut program, "(define (twice x) 'mine) (twice 4)"), values(&["mine"]));
    assert_eq!(eval(&mut program, "(list (twice 4) (shout \"a\"))"), values(&["(mine \"a!\")"]));
    let mut filtered = Program::new(HEAP, library(&root)).unwrap();
    assert_eq!(eval(&mut filtered, "(require (only-in lib/text twice)) (twice 4)"), values(&["8"]));
    assert_eq!(eval(&mut filtered, "(twice 4)"), Err(vec!["<input>:1:2: undefined identifier".to_string()]));
    let main = file(&root, "main.rg", "(require lib/foo lib/text)\n(define made (make-user \"bo\" 1))\n(greet made)\n(twice 2)");
    assert_eq!(Program::new(HEAP, library(&root)).unwrap().run_file(&main, true), Ok(()));
    let failing = file(&root, "failing.rg", "(require lib/text)\n(twice 'two)");
    assert_eq!(Program::new(HEAP, library(&root)).unwrap().run_file(&failing, true), Err(vec![format!("error: +: wrong type of argument: two two\n  at {}:2", failing.display())]));
    assert_eq!(Program::new(HEAP, library(&root)).unwrap().run_file(&failing, false), Ok(()));
    // A required module runs in steps, as an entry point does. The garbage that it creates while it runs is
    // collected along the way, however much there is.
    let churn = "(define (churn i last) (if (= i 0) (vector-length last) (churn (- i 1) (make-vector 200000 i))))";
    file(&root, "heavy/heavy.rg", &format!("(provide made)\n{churn}\n(define made (churn 400 #f))"));
    let mut heavy = Program::new(HEAP, vec![dir("heavy", &root.join("heavy"))]).unwrap();
    assert_eq!(eval(&mut heavy, "(require heavy) made"), values(&["200000"]));
    assert_eq!(eval(&mut heavy, &format!("{churn} (churn 400 #f)")), values(&["200000"]));
    // A long run is stepped, so its garbage is collected along the way.
    let long = file(&root, "long.rg", "(define (count i acc) (if (= i 0) (length acc) (count (- i 1) (cons i '()))))\n(count 3000000 '())");
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&long, true), Ok(()));
}

#[test]
fn what_is_wrong_says_where() {
    fn run(dirs: Vec<ModuleDir>, path: &Path) -> Vec<String> {
        Program::new(HEAP, dirs).unwrap().run_file(path, true).unwrap_err()
    }
    fn at(path: &Path, rest: &str) -> String {
        format!("{}:{rest}", path.display())
    }
    let root = scratch("wrong");
    let unbound = file(&root, "unbound.rg", "(define (f) 1)\n\n(f 1 2\n   (g))\n");
    assert_eq!(run(Vec::new(), &unbound), [at(&unbound, "4:5: undefined identifier")]);
    let unclosed = file(&root, "unclosed.rg", "(define x 1)\n(define y");
    assert_eq!(run(Vec::new(), &unclosed), [at(&unclosed, "2:1: unclosed list, string, or comment")]);
    let missing = file(&root, "missing.rg", "(require nope)");
    assert_eq!(run(Vec::new(), &missing), [at(&missing, "1:10: module not found")]);
    assert!(run(Vec::new(), &root.join("absent.rg"))[0].starts_with(&at(&root.join("absent.rg"), " ")));

    // An error in a required module is reported first, followed by the location of the `require`.
    let broken = file(&root, "broken/one.rg", "(provide f)\n(define (f) 1)");
    let second = file(&root, "broken/two.rg", "(define (g)\n  (h))");
    let user = file(&root, "user.rg", "(require broken)\n(f)");
    assert_eq!(run(vec![dir("broken", broken.parent().unwrap())], &user), [at(&second, "2:4: undefined identifier"), at(&user, "1:10: module not found")]);
    let raising = file(&root, "raising/one.rg", "(car 1)");
    let raises = file(&root, "raises.rg", "(require raising)");
    assert_eq!(run(vec![dir("raising", raising.parent().unwrap())], &raises), [format!("module raising: error: car: wrong type of argument: 1\n  at {}:1", raising.display()), at(&raises, "1:10: module not found")]);
    let empty = scratch("wrong-empty");
    let needs = file(&root, "needs.rg", "(require empty)");
    assert_eq!(run(vec![dir("empty", &empty)], &needs), [format!("{}: no .rg files", empty.display()), at(&needs, "1:10: module not found")]);

    // Modules that require each other can't be loaded.
    let a = file(&root, "a/a.rg", "(require b)");
    let b = file(&root, "b/b.rg", "(require a)");
    let dirs = vec![dir("a", a.parent().unwrap()), dir("b", b.parent().unwrap())];
    let cycle = file(&root, "cycle.rg", "(require a)");
    assert_eq!(run(dirs, &cycle), ["module a: circular dependency via a, b".to_string(), at(&b, "1:10: module not found"), at(&a, "1:10: module not found"), at(&cycle, "1:10: module not found")]);
}

#[test]
fn compiling_lists_the_bytecode_of_each_module() {
    let root = scratch("compiles");
    let main = file(&root, "main.rg", "(require lib/foo)\n(define (inc n) (+ n 1))\n(car 1)");
    let mut program = Program::new(HEAP, library(&root)).unwrap();
    program.list();
    assert_eq!(program.load_all(), Ok(()));
    assert_eq!(program.run_file(&main, false), Ok(()));
    let listing = program.take_listing();
    let modules: Vec<&str> = listing.lines().filter(|line| line.starts_with("module ")).collect();
    assert_eq!(modules, ["module lib/text", "module lib/foo", "module main"]);
    let main = &listing[listing.find("module main").unwrap()..];
    assert!(main.contains("  form 0\n    fn0: arity 0, 0 captured\n      0   LoadConst { dst: 2, value: closure(fn1) }"), "{main}");
    assert!(main.contains("    fn1: arity 1, 0 captured\n"), "{main}");
    assert!(main.contains("intrinsic: Car"), "{main}");
    assert_eq!(program.take_listing(), "");

    let wrong = file(&root, "wrong.rg", "(define (f) (g))");
    let mut program = Program::new(HEAP, library(&root)).unwrap();
    program.list();
    assert_eq!(program.run_file(&wrong, false), Err(vec![format!("{}:1:14: undefined identifier", wrong.display())]));
    assert_eq!(program.take_listing(), "");
}

#[test]
fn an_image_starts_a_program_from_the_modules_it_holds() {
    let root = scratch("images");
    let mut program = Program::new(HEAP, library(&root)).unwrap();
    assert_eq!(program.load_all(), Ok(()));
    let bytes = program.save_image().unwrap();
    // Nothing is read from the folders again. The modules come from the image.
    std::fs::remove_dir_all(root.join("text")).unwrap();
    std::fs::remove_dir_all(root.join("foo")).unwrap();
    let mut loaded = Program::from_image(HEAP, Vec::new(), &bytes).unwrap();
    assert_eq!(eval(&mut loaded, "(require lib/foo lib/text) (list (greet (make-user \"ann\" 3)) (twice 21))"), values(&["(\"ann!\" 42)"]));
    assert_eq!(eval(&mut loaded, "(list display (twice 1))").map(|written| written.len()), Ok(1));
    let main = file(&root, "main.rg", "(require lib/foo lib/text)\n(greet (make-user \"bo\" 1))\n(twice 'two)");
    assert_eq!(Program::from_image(HEAP, Vec::new(), &bytes).unwrap().run_file(&main, true), Err(vec![format!("error: +: wrong type of argument: two two\n  at {}:3", main.display())]));

    // Modules from folders are loaded on top of the image, and the combination can be saved as another image.
    file(&root, "extra/e.rg", "(require lib/text)\n(provide thrice)\n(define (thrice x) (+ x (twice x)))");
    let mut more = Program::from_image(HEAP, vec![dir("extra", &root.join("extra"))], &bytes).unwrap();
    assert_eq!(more.load_all(), Ok(()));
    let both = more.save_image().unwrap();
    let mut last = Program::from_image(HEAP, Vec::new(), &both).unwrap();
    assert_eq!(eval(&mut last, "(require extra) (thrice 5)"), values(&["15"]));

    let clash = Program::from_image(HEAP, vec![dir("lib/text", &root)], &bytes).err();
    assert_eq!(clash, Some(vec!["module `lib/text` is already present in the image".to_string()]));
    assert_eq!(Program::from_image(HEAP, Vec::new(), b"not an image").err(), Some(vec!["invalid or corrupted ragwort image".to_string()]));
    let mut other = bytes.clone();
    other[8] ^= 1;
    assert_eq!(Program::from_image(HEAP, Vec::new(), &other).err(), Some(vec!["image was created by a different build of ragwort".to_string()]));
}

#[test]
fn a_program_stops_at_its_memory_limit() {
    let big = "(define kept (make-vector 1000000 0)) (vector-length kept)";
    let mut small = Program::new(4 << 20, Vec::new()).unwrap();
    assert_eq!(eval(&mut small, big), Err(vec!["error: out of memory".to_string()]));
    assert_eq!(eval(&mut small, "(+ 1 2)"), values(&["3"]));
    let mut roomy = Program::new(HEAP, Vec::new()).unwrap();
    assert_eq!(eval(&mut roomy, big), values(&["1000000"]));
}

/// The two compilers agree on the number of values that each place takes. A value that is read must be one value: an argument,
/// a test, a variable that is used. Tail position and the body of a guard pass every value on. A statement and a variable that
/// nothing reads drop theirs. `two` cannot be inlined, and `inline-two` is.
#[test]
fn both_compilers_count_values_alike() {
    let cases: &[(&str, &str)] = &[
        ("(let ((r (two))) r)", "value-count"),
        ("(let ((r (values 1 2))) r)", "value-count"),
        ("(let ((r (apply values (list 1 2)))) r)", "value-count"),
        ("(let ((r (none))) r)", "value-count"),
        ("(let ((r (inline-two))) r)", "value-count"),
        ("((lambda (x) x) (two))", "value-count"),
        ("(let loop ((i (two))) i)", "value-count"),
        ("(id (two))", "value-count"),
        ("(opaque (two))", "value-count"),
        ("(vector (two))", "value-count"),
        ("(car (list (two)))", "value-count"),
        ("(if (two) 1 2)", "value-count"),
        ("(begin (set! cell (two)) 5)", "value-count"),
        ("(let ((r (guard (e (#f 0)) (two)))) r)", "value-count"),
        ("(let ((r (two))) 5)", "(5)"),
        ("(let ((r (values 1 2))) 5)", "(5)"),
        ("(let ((r (none))) 5)", "(5)"),
        ("(let ((r (inline-two))) 5)", "(5)"),
        ("(begin (two) 5)", "(5)"),
        ("(begin (values 1 2) 5)", "(5)"),
        ("(begin (inline-two) 5)", "(5)"),
        ("(two)", "(1 2)"),
        ("(inline-two)", "(1 2)"),
        ("(apply values (list 1 2))", "(1 2)"),
        ("(when (opaque #t) (two))", "(1 2)"),
        ("(dynamic-wind (lambda () #f) (lambda () (two)) (lambda () #f))", "(1 2)"),
        ("(guard (e (#f 0)) (two))", "(1 2)"),
        ("(guard (e (#f 0)) (inline-two))", "(1 2)"),
        ("(guard (e (#f 0)) (values 1 (opaque 2)))", "(1 2)"),
        ("(guard (e (#f 0)) (if (opaque #t) (values 1 2) (values 3 4)))", "(1 2)"),
        ("(guard (e (#f 0)) (if (opaque #f) (values 1 2) (values 3 4)))", "(3 4)"),
        // A consumer that is a lambda takes the values of an unknown producer straight into its parameters. A wrong number of
        // them is the same error as a call of the lambda with them.
        ("(call-with-values two (lambda (a b) (list a b)))", "((1 2))"),
        ("(let-values (((a b) (two)) ((c) (id 7))) (list a b c))", "((1 2 7))"),
        ("(call-with-values none (lambda () 'nothing))", "(nothing)"),
        ("(call-with-values two (lambda (a . more) (list a more)))", "((1 (2)))"),
        ("(call-with-values two (lambda (a b) (set! a (+ a 10)) (let ((f (lambda () (+ a b)))) (set! b 100) (f))))", "(111)"),
        ("(call-with-values (lambda () (call-with-values two (lambda (a b) (values b a 9)))) list)", "((2 1 9))"),
        ("(call-with-values two (lambda (a b c) a))", "arity"),
        ("(call-with-values none (lambda (a) a))", "arity"),
        ("(call-with-values (lambda () (id 7)) (lambda (a b) a))", "arity"),
        ("(let-values (((a) (two))) a)", "arity"),
    ];
    let root = scratch("values");
    let mut text = String::from(
        "(provide results)
(define cell 0)
(define two #f)
(define none #f)
(define opaque #f)
(define (inline-two) (values 1 2))
(define (id x) x)
(define (kind thunk) (guard (e (#t (error-object-kind e))) (call-with-values thunk list)))
(define (results)
  (set! two (lambda () (values 1 2)))
  (set! none (lambda () (values)))
  (set! opaque (lambda (x) x))
  (list",
    );
    for (case, _) in cases {
        text.push_str(&format!("\n    (kind (lambda () {case}))"));
    }
    text.push_str("))");
    file(&root, "cases/cases.rg", &text);
    let expected: Vec<&str> = cases.iter().map(|&(_, result)| result).collect();
    let expected = format!("({})", expected.join(" "));
    for quick in [false, true] {
        let mut program = Program::new(HEAP, vec![dir("cases", &root.join("cases"))]).unwrap();
        program.set_quick(quick);
        assert_eq!(eval(&mut program, "(require cases) (results)"), values(&[expected.as_str()]), "with the quick compiler: {quick}");
    }
}

/// Cases that one of the compilers or the VM got wrong. Each gives the same result with both compilers.
#[test]
fn both_compilers_unwind_and_fold_alike() {
    let cases: &[(&str, &str)] = &[
        // A string builder is cut only between characters.
        ("(string-builder->string (string-builder-add! (make-string-builder) 0 \"é\") 1)", "out-of-range"),
        ("(string-builder-add! (string-builder-add! (make-string-builder) 0 \"é\") 1 \"x\")", "out-of-range"),
        ("(string-length (string-builder->string (string-builder-add! (make-string-builder) 0 \"éa\") 2))", "(1)"),
        // An `after` thunk that raises runs once: the unwind has left the prompt inside it. A raise, an abort and two kinds of
        // continuation unwind here.
        ("(let ((count 0)) (guard (e (#t count)) (dynamic-wind (lambda () #f) (lambda () (call-with-continuation-prompt (lambda () (raise 'first)) inner (lambda () 'aborted))) (lambda () (set! count (+ count 1)) (if (= count 1) (raise 'second) #f)))))", "(1)"),
        ("(let ((count 0)) (guard (e (#t count)) (call-with-continuation-prompt (lambda () (dynamic-wind (lambda () #f) (lambda () (call-with-continuation-prompt (lambda () (abort-current-continuation outer)) inner (lambda () 'x))) (lambda () (set! count (+ count 1)) (if (= count 1) (raise 'second) #f)))) outer (lambda () 'aborted))))", "(1)"),
        ("(let ((count 0)) (guard (e (#t count)) (call/cc (lambda (k) (dynamic-wind (lambda () #f) (lambda () (call-with-continuation-prompt (lambda () (k 1)) inner (lambda () 'x))) (lambda () (set! count (+ count 1)) (if (= count 1) (raise 'second) #f)))))))", "(1)"),
        ("(let ((count 0)) (guard (e (#t count)) (call/ec (lambda (k) (dynamic-wind (lambda () #f) (lambda () (call-with-continuation-prompt (lambda () (k 1)) inner (lambda () 'x))) (lambda () (set! count (+ count 1)) (if (= count 1) (raise 'second) #f)))))))", "(1)"),
        // An unwind that raised nothing still gives its result.
        ("(let ((count 0)) (list (call-with-continuation-prompt (lambda () (dynamic-wind (lambda () #f) (lambda () (call-with-continuation-prompt (lambda () (abort-current-continuation outer 7)) inner (lambda () 'x))) (lambda () (set! count (+ count 1))))) outer (lambda (x) x)) count))", "((7 1))"),
        // A continuation that an `after` thunk captured during a raise goes on with the raise where it is entered. The winders
        // there are left first. With no guard there, nothing catches the value.
        ("(let ((seen '())) (let ((r (guard (e (#t (list 'second e))) (dynamic-wind (lambda () (set! seen (cons 'in seen))) (lambda () ((unwinding) #f)) (lambda () (set! seen (cons 'out seen))))))) (list r seen)))", "(((second boom) (out in)))"),
        ("((unwinding) #f)", "(raised boom)"),
        // A raise in an `after` thunk passes over a guard in the body that is left. The guard around the `dynamic-wind` catches
        // it: in another frame, in the same frame, or outside the prompt.
        ("(call-with-continuation-prompt left-inside outer (lambda () 'aborted))", "((around x))"),
        ("(call-with-continuation-prompt left-in-frame outer (lambda () 'aborted))", "((around x))"),
        ("(guard (e (#t (list 'far e))) (call-with-continuation-prompt (lambda () (dynamic-wind (lambda () #f) (lambda () (guard (e (#t (list 'inside e))) (abort-current-continuation outer))) (lambda () (raise 'x)))) outer (lambda () 'aborted)))", "((far x))"),
        // A fault in a guard's own frame runs the `after` thunks that the frame added, and then reaches the guard.
        ("(wound 5 (vector 'in))", "((caught wrong-type out))"),
        // A guard restores the winders that its body changed without a call.
        ("(rewound 5 (vector 'in))", "((caught #t out))"),
        // A call that can fail stays, also when nothing reads its result.
        ("(begin (make-string-builder -1) 'ok)", "out-of-range"),
        ("(guard (e (#t 'inner)) (make-string-builder 'bad))", "(inner)"),
        ("(guard (e (#t 'inner)) (let ((x (values 1 2))) x))", "(inner)"),
        ("(string-builder? (make-string-builder 'bad))", "wrong-type"),
        ("((lambda (x) (begin (rg/intr/apply values x) 'ok)) 42)", "wrong-type"),
        // A read of a vector from another module is not done at compile time.
        ("(begin (vector-set! shared 0 99) (vector-ref shared 0))", "(99)"),
        ("(letrec ((x 1)) (set! x 2) 3)", "(3)"),
        ("(list (tested (lambda () 5) (lambda (u) u)) (tested (lambda () #f) (lambda (u) u)))", "((1 2))"),
        ("(list (picked (list 1) (lambda () 1) (lambda () 2)) (picked 5 (lambda () 1) (lambda () 2)))", "((2 0))"),
        ("(let ((c (lambda (x) 'first))) (call-with-values (lambda () (set! c (lambda (x) 'second)) 1) c))", "(first)"),
        // The result of the call in the guard is in a spill slot here.
        ("(spilled)", "(1 2)"),
    ];
    let root = scratch("fixed");
    file(&root, "other/other.rg", "(provide shared)\n(define shared (vector 1 2 3))");
    let mut text = String::from(
        "(require other)
(provide results)
(define inner (make-continuation-prompt-tag))
(define outer (make-continuation-prompt-tag))
(define two #f)
(define id #f)
(define (unwinding)
  (let ((saved #f))
    (guard (e (#t 'caught))
      (call-with-continuation-prompt
        (lambda ()
          (dynamic-wind (lambda () #f)
            (lambda () (raise 'boom))
            (lambda () (call-with-composable-continuation (lambda (k) (set! saved k)) inner))))
        inner (lambda () 'aborted)))
    saved))
(define (wound x seen)
  (guard (e (#t (list 'caught (error-object-kind e) (vector-ref seen 0))))
    (let ((outside (rg/intr winders)))
      (rg/intr set-winders! (rg/intr cons (rg/intr make-winder (lambda () #f) (lambda () (vector-set! seen 0 'out))) outside))
      (let ((r (car x)))
        (rg/intr set-winders! outside)
        r))))
(define (rewound x seen)
  (let ((outside (rg/intr winders)))
    (let ((r (guard (e (#t 'caught))
               (rg/intr set-winders! (rg/intr cons (rg/intr make-winder (lambda () #f) (lambda () (vector-set! seen 0 'out))) outside))
               (car x))))
      (list r (rg/intr eq? (rg/intr winders) outside) (vector-ref seen 0)))))
(define (left-inside)
  (guard (e (#t (list 'around e)))
    (dynamic-wind (lambda () #f)
      (lambda () (guard (e (#t (list 'inside e))) (abort-current-continuation outer)))
      (lambda () (raise 'x)))))
(define (left-in-frame)
  (guard (e (#t (list 'around e)))
    (let ((outside (rg/intr winders)))
      (rg/intr set-winders! (rg/intr cons (rg/intr make-winder (lambda () #f) (lambda () (raise 'x))) outside))
      (let ((r (guard (e (#t (list 'inside e))) (abort-current-continuation outer))))
        (rg/intr set-winders! outside)
        r))))
(define tested (lambda (f g) (if (let ((temp (f))) (let ((u temp)) (if temp (g u) u))) 1 2)))
(define picked (lambda (x a b) (let ((d (lambda () (if (pair? x) (a) (b))))) (if (pair? x) (+ (d) (d)) 0))))
(define (kind thunk)
  (guard (e ((error-object? e) (error-object-kind e)) (#t (list 'raised e)))
    (call-with-values thunk list)))
",
    );
    let mut bindings = String::new();
    let mut sum = String::new();
    for index in 1..=50 {
        bindings.push_str(&format!("(a{index} (id {index})) "));
        sum.push_str(&format!(" a{index}"));
    }
    text.push_str(&format!("(define (spilled) (let ({bindings}) (guard (e (#t (+{sum}))) (two))))\n"));
    text.push_str("(define (results)\n  (set! two (lambda () (values 1 2)))\n  (set! id (lambda (x) x))\n  (list");
    for (case, _) in cases {
        text.push_str(&format!("\n    (kind (lambda () {case}))"));
    }
    text.push_str("))");
    file(&root, "cases/cases.rg", &text);
    let expected: Vec<&str> = cases.iter().map(|&(_, result)| result).collect();
    let expected = format!("({})", expected.join(" "));
    for quick in [false, true] {
        let mut program = Program::new(HEAP, vec![dir("cases", &root.join("cases")), dir("other", &root.join("other"))]).unwrap();
        program.set_quick(quick);
        assert_eq!(eval(&mut program, "(require cases) (results)"), values(&[expected.as_str()]), "with the quick compiler: {quick}");
    }
}

#[test]
fn an_uncaught_error_lists_the_calls_in_progress() {
    let root = scratch("trace");
    let main = file(&root, "main.rg", "(define (inner x) (vector-ref x 9))\n(define (middle x) (+ 1 (inner x)))\n(define (main) (+ 1 (middle (vector 1))))\n(main)");
    let at = main.display();
    // A procedure of the module is inlined into the forms after it. Its template keeps its own calls plain, and the expansion
    // inlines them in turn, so every entry is inlined.
    let report = format!("error: vector-ref: value out of range: #(1) 9\n  in inner [inlined] ({at}:1)\n  in middle [inlined] ({at}:2)\n  in main [inlined] ({at}:3)\n  at {at}:4");
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&main, true), Err(vec![report]));
    // `go` calls `apply-it` before it is defined, so that call is not inlined in `go`. Where `go` is inlined, `apply-it` is defined, so
    // the call in the expansion is inlined too, and so is the lambda. The failing `car` is then code of `go`.
    let anonymous = file(&root, "anonymous.rg", "(define (go) (apply-it (lambda (x) (+ 1 (car x)))))\n(define (apply-it f) (+ 1 (f 5)))\n(go)");
    let at = anonymous.display();
    let report = format!("error: car: wrong type of argument: 5\n  in go [inlined] ({at}:1)\n  at {at}:3");
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&anonymous, true), Err(vec![report]));
}

#[test]
fn a_lambda_of_an_inlined_procedure_reports_its_own_line() {
    let root = scratch("lambda-lines");
    let text = "(define (work x)\n  (+ 1 (car x)))\n(define (make)\n  (vector\n    (lambda () (+ 1 (work 5)))))\n(define (run v)\n  (+ 1 ((vector-ref v 0))))\n(run (make))";
    let main = file(&root, "main.rg", text);
    let at = main.display();
    // `make` is inlined, and the lambda of its expansion is a procedure of its own, written on line 5. `work` is inlined in it.
    let report = format!("error: car: wrong type of argument: 5\n  in work [inlined] ({at}:2)\n  in (anonymous) ({at}:5)\n  in run [inlined] ({at}:7)\n  at {at}:8");
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&main, true), Err(vec![report]));
}

#[test]
fn a_procedure_inlined_from_another_module_keeps_its_entry() {
    fn dirs(root: &Path) -> Vec<ModuleDir> {
        vec![dir("util", &root.join("util"))]
    }
    let root = scratch("inlined");
    let util = file(&root, "util/u.rg", "(provide second)\n(define (second xs)\n  (car\n    (cdr xs)))");
    let main = file(&root, "main.rg", "(require util)\n(define (use x)\n  (+ 1 (second x)))\n(+ 1 (use 5))");
    // The entry has the line of the operation that failed, not the line where the procedure's definition starts. `use` is
    // inlined too, and its template keeps the entry of `second`.
    let report = format!("error: cdr: wrong type of argument: 5\n  in second [inlined] ({}:4)\n  in use [inlined] ({at}:3)\n  at {at}:4", util.display(), at = main.display());
    assert_eq!(Program::new(HEAP, dirs(&root)).unwrap().run_file(&main, true), Err(vec![report.clone()]));
    // The entry survives an image, which saves the inline template with the lines of its operations.
    let mut library = Program::new(HEAP, dirs(&root)).unwrap();
    assert_eq!(library.load_all(), Ok(()));
    let bytes = library.save_image().unwrap();
    assert_eq!(Program::from_image(HEAP, Vec::new(), &bytes).unwrap().run_file(&main, true), Err(vec![report]));
}

#[test]
fn intrinsic_and_keyword_calls_report_their_lines() {
    let root = scratch("positions");
    let intrinsic = file(&root, "main.rg", "(define inner (lambda (x)\n  (rg/intr car x)))\n(define outer (lambda (x)\n  (rg/intr + 1 (inner x))))\n(rg/intr + 1 (outer 5))");
    let at = intrinsic.display();
    let report = format!("error: car: wrong type of argument: 5\n  in inner [inlined] ({at}:2)\n  in outer [inlined] ({at}:4)\n  at {at}:5");
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&intrinsic, true), Err(vec![report]));
    let keyword = file(&root, "keyword.rg", "(define (pick xs #:from [from 0])\n  (vector-ref xs from))\n(define (use xs)\n  (+ 1\n     (pick xs #:from 9)))\n(+ 1 (use (vector 1)))");
    let at = keyword.display();
    // `use` is inlined, and the call of `pick` in its expansion is too.
    let report = format!("error: vector-ref: value out of range: #(1) 9\n  in pick [inlined] ({at}:2)\n  in use [inlined] ({at}:5)\n  at {at}:6");
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&keyword, true), Err(vec![report]));
}

#[test]
fn a_module_starts_with_no_procedure() {
    let root = scratch("bare");
    // A file that is not a REPL input requires what it uses. The forms of the language need no library.
    let forms = root.join("forms.rg");
    std::fs::write(&forms, "(define (pick x) (match x [(list a b) a] [_ 'other]))\n(guard (e (#t 'caught)) (pick '(1 2)))").unwrap();
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&forms, true), Ok(()));
    // The report of a procedure that the module does not have names the library to require.
    let bare = root.join("bare.rg");
    std::fs::write(&bare, "(define (inc n)\n  (+ n 1))").unwrap();
    let report = format!("{}:2:4: undefined identifier: `+` is in `scheme/number`, which is not required", bare.display());
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&bare, true), Err(vec![report]));
    std::fs::write(&bare, "(require scheme/number)\n(define (inc n)\n  (+ n 1))\n(inc (car '(1)))").unwrap();
    let report = format!("{}:4:7: undefined identifier: `car` is in `scheme/list`, which is not required", bare.display());
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&bare, true), Err(vec![report]));
    std::fs::write(&bare, "(require scheme/number scheme/list)\n(define (inc n)\n  (+ n 1))\n(inc (car '(1)))").unwrap();
    assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&bare, true), Ok(()));
    // The report does not name a library that the module requires, also when a filter leaves the name out.
    for required in ["(require (prefix-in l: scheme/list))", "(require (only-in scheme/list cdr))", "(require [scheme/number (except-in scheme/list car)])", "(require (except-in scheme car))"] {
        std::fs::write(&bare, format!("{required}\n(car '(1))")).unwrap();
        let report = format!("{}:2:2: undefined identifier", bare.display());
        assert_eq!(Program::new(HEAP, Vec::new()).unwrap().run_file(&bare, true), Err(vec![report]), "{required}");
    }
    // A REPL input has all of Scheme, and can still require one library by name.
    let mut program = Program::new(HEAP, Vec::new()).unwrap();
    assert_eq!(eval(&mut program, "(map (lambda (n) (* n n)) '(1 2 3))"), values(&["(1 4 9)"]));
    assert_eq!(eval(&mut program, "(require (prefix-in n: scheme/number)) (n:+ 1 2)"), values(&["3"]));
    // A folder cannot be the module of a name that a library of Scheme has.
    let clash = Program::new(HEAP, vec![dir("scheme/list", &root)]).err();
    assert_eq!(clash, Some(vec!["module `scheme/list` is already a library of Scheme".to_string()]));
}

#[test]
fn a_group_that_an_input_requires_stays_visible() {
    let root = scratch("groups");
    let mut program = Program::new(HEAP, library(&root)).unwrap();
    // The modules of a group are required by name alone, so the inputs after it see them, as with `(require lib/foo lib/text)`.
    assert_eq!(eval(&mut program, "(require [lib/foo [lib/text]]) (twice 21)"), values(&["42"]));
    assert_eq!(eval(&mut program, "(list (twice 4) (greet (make-user \"ann\" 3)))"), values(&["(8 \"ann!\")"]));
    // A module inside a filter is required for that input only, in a group too.
    let mut filtered = Program::new(HEAP, library(&root)).unwrap();
    assert_eq!(eval(&mut filtered, "(require [lib/foo (only-in lib/text twice)]) (twice 4)"), values(&["8"]));
    assert_eq!(eval(&mut filtered, "(twice 4)"), Err(vec!["<input>:1:2: undefined identifier".to_string()]));
    assert_eq!(eval(&mut filtered, "(require (only-in lib/text make-user)) (greet (make-user \"bo\" 1))"), values(&["\"bo!\""]));
}
