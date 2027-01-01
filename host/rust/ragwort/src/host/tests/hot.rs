//! Bytecode functions that go on as compiled code once they ran often.

use crate::host::base::{Export, Word, objects, records};
use ragwort_wasm_engine::layout::{INDEX_MASK, INDEX_SHIFT};
use crate::host::{Host, Passes, Root, RunResult, Tier};

use super::*;

/// Calls `f` often enough for the loop to notice what runs. An assigned variable keeps the compiler from inlining `warm` and `f`.
const WARM: &str = "(define warm #f) (set! warm (lambda (f) (let loop ((i 0)) (if (< i 3000) (begin (f i) (loop (+ i 1))) 'warm))))";

impl Scripts {
    /// Returns a runtime that loads scripts as bytecode and notes what runs often. `source` is the module `bot`.
    fn noting(source: &str) -> Self {
        let mut loader = Loader::over(support::runtime(HEAP));
        loader.options.tier = Tier::Auto;
        loader.add_scheme();
        loader.add("handlers", HANDLERS);
        // Bytecode has no modules to count.
        let mut scripts = Self { loader, before: 0 };
        scripts.loader.add("bot", &format!("(require scheme handlers)\n{WARM}\n{source}"));
        assert!(scripts.hot().is_none());
        scripts
    }

    fn bot(&mut self, body: &str) -> String {
        self.run(&format!("(require bot)\n{body}"))
    }

    fn hot(&mut self) -> Option<Root> {
        self.loader.runtime.host().expect("memory").hot_code().expect("the compile")
    }

    /// Runs `body` and installs what ran often, until nothing new does. Returns the Wasm modules that this took. A function that only
    /// compiled code calls is noticed after its caller is installed.
    fn settle(&mut self, body: &str) -> Vec<Vec<u8>> {
        let mut made = Vec::new();
        for _ in 0..8 {
            self.bot(body);
            let Some(hot) = self.hot() else { return made };
            let mut host = self.loader.runtime.host().expect("memory");
            made.extend(modules(&mut host, &hot));
            host.install_code(&hot).expect("the link");
        }
        panic!("still something new after {} modules", made.len());
    }

    /// Returns the resume function of the top record of `co`, a suspended coroutine. All waiting bytecode frames have the same one.
    fn resumes_in(&mut self, co: &Root) -> u64 {
        let host = self.loader.runtime.host().expect("memory");
        let co = host.read_root(co).expect("a root").view_cells::<objects::WasmCoroutine>().expect("sound memory").expect("a coroutine");
        let object = u64::from(host.base().addresses().heap_base) + 8 * (co.segment().word().bits() >> INDEX_SHIFT & INDEX_MASK);
        // The slots of a segment come after its header and one field.
        let link = host.base().view().expect("memory").word(object + 16 + u64::from(co.frame())).expect("a record");
        link >> 32
    }

    /// Returns the table slot of the closure `name`, and that of the native variant that compiled code runs for it, or 0.
    fn native_of(&mut self, name: &str) -> (u32, u32) {
        let closure = self.loader.last(&format!("(require bot)\n{name}"));
        let host = self.loader.runtime.host().expect("memory");
        let closure = host.read_root(&closure).expect("a root").view_cells::<objects::WasmClosure>().expect("sound memory").expect("a closure");
        let natives = host.base().view_record_at::<records::Window>(host.base().addresses().stack_window).expect("the window").natives();
        let slot = closure.func_idx();
        (slot, host.base().view().expect("memory").half(u64::from(natives) + 4 * u64::from(slot)).expect("an item"))
    }

    /// Installs what ran often, and returns the Wasm modules that this took.
    fn swap(&mut self) -> Vec<Vec<u8>> {
        let hot = self.hot().expect("something that ran often");
        let mut host = self.loader.runtime.host().expect("memory");
        let modules = modules(&mut host, &hot);
        host.install_code(&hot).expect("the link");
        modules
    }
}

/// Returns the items of the vector `vector`.
fn items(host: &mut Host<'_>, vector: Word) -> Vec<Word> {
    let vector = host.base().value(vector).expect("memory");
    let vector = vector.view_cells::<objects::Vector>().expect("sound memory").expect("a vector");
    let mut words = Vec::new();
    while let Some(item) = vector.item(words.len()) {
        words.push(item.word());
    }
    words
}

fn modules(host: &mut Host<'_>, hot: &Root) -> Vec<Vec<u8>> {
    let hot = host.read_root(hot).expect("a root").word();
    let mut modules = Vec::new();
    for chunk in items(host, hot) {
        let program = items(host, chunk)[0];
        let len = host.base_mut().call_status(Export::ProgramCode, &[program.bits()]).expect("the code");
        modules.push(host.base().scratch(len).expect("the bytes").to_vec());
    }
    modules
}

/// A function that is compiled from its bytecode still checks reads that can come before the definition of a local variable.
#[test]
fn compiled_functions_check_early_reads_as_their_bytecode_did() {
    let mut scripts = Scripts::noting(
        "(provide warm late often)
         (define late #f)
         ; An assigned variable keeps `late` from being inlined.
         (set! late (lambda (early) (define (read i) (+ i q)) (define reads (list read)) (define x (if early ((car reads) 1) 0)) (define q 5) ((car reads) x)))
         (define (often i) (late #f))",
    );
    let calls = "(list (late #f) (guard (e (#t (error-object-message e))) (late #t)))";
    let expected = "(5 \"undefined variable\")";
    assert_eq!(scripts.bot(calls), expected);
    assert!(!scripts.settle("(warm often)").is_empty());
    assert_eq!(scripts.bot(calls), expected);
}

#[test]
fn compiled_functions_answer_as_their_bytecode_did() {
    let mut scripts = Scripts::noting(
        "(provide warm all counter kept)
         (define (sum n) (if (= n 0) 0 (+ n (sum (- n 1)))))
         (define either (case-lambda ((a) (list 1 a)) ((a b) (list 2 a b)) ((a . rest) (list 'rest a rest))))
         (define (inner n) (define (even n) (if (= n 0) #t (odd (- n 1)))) (define (odd n) (if (= n 0) #f (even (- n 1)))) (even n))
         (define (caught x) (guard (e ((symbol? e) (list 'caught e x))) (if (odd? x) (raise 'odd) (vector-ref (vector 1 2) x))))
         (define (make-counter) (let ((count 0)) (lambda () (set! count (+ count 1)) count)))
         (define counter (make-counter))
         (define (kind x) (case x ((a) 1) ((b c) 2) ((\"text\") 3) (else 4)))
         (define kept either)
         (define (all i) (let ((x (modulo i 2))) (counter)
           (list (sum 10) (either 1) (either 1 2) (either 1 2 3 4) (inner x) (caught x) (map kind '(a c d)) (string-append \"x\" (number->string x)))))",
    );
    let expected = scripts.bot("(all 1)");
    assert_eq!(expected, "(55 (1 1) (2 1 2) (rest 1 (2 3 4)) #f (caught odd 1) (1 2 4) \"x1\")");
    assert_eq!(scripts.bot("(warm all)"), "warm");
    assert!(!scripts.swap().is_empty());
    assert_eq!(scripts.bot("(all 1)"), expected);
    // Closures from before the swap are the same objects with the same captured variables.
    assert_eq!(scripts.bot("(list (counter) (counter) (kept 1 2))"), "(3003 3004 (2 1 2))");
    // Nothing of it is compiled a second time.
    scripts.bot("(warm all)");
    assert!(scripts.hot().is_none());
}

#[test]
fn the_calls_of_a_waiting_coroutine_go_on_with_their_values() {
    let mut scripts = Scripts::noting(
        "(provide warm step paused deep turn)
         (define (step x) (* 2 (+ x 1)))
         (define (deep n) (if (= n 0) (step (co/yield 'waiting)) (let ((below (deep (- n 1)))) (list n (step n) below))))
         (define (turn i) (let ((co (make-coroutine (lambda () (deep 1))))) (co/resume co) (co/resume co i)))
         (define paused (make-coroutine (lambda () (deep 3))))",
    );
    assert_eq!(scripts.bot("(co/resume paused)"), "waiting");
    assert!(!scripts.settle("(warm turn)").is_empty());
    // The frames of `deep` are from before the swap.
    assert_eq!(scripts.bot("(co/resume paused 10)"), "(3 8 (2 6 (1 4 22)))");
    assert_eq!(scripts.bot("(let ((co (make-coroutine (lambda () (deep 2))))) (co/resume co) (co/resume co 1))"), "(2 6 (1 4 4))");
}

/// Two tenants that use different parts of a script get the same bytes for the parts that both use.
#[test]
fn what_a_tenant_runs_does_not_change_its_modules() {
    let mut source = String::from("(provide warm handlers)\n(define handlers (make-vector 40 #f))\n");
    for number in 0..40 {
        source += &format!("(define (handle{number} x) (let loop ((i 0) (kept '())) (if (< i 5) (loop (+ i 1) (cons (list i x \"handler {number}\") kept)) (map (lambda (item) (cons {number} item)) kept))))\n");
        source += &format!("(vector-set! handlers {number} handle{number})\n");
    }
    let mut found = Vec::new();
    for used in [[1, 30], [30, 12], [1, 12]] {
        let mut scripts = Scripts::noting(&source);
        for number in used {
            scripts.bot(&format!("(warm (vector-ref handlers {number}))"));
        }
        found.push(scripts.swap());
    }
    let mut different = std::collections::HashSet::new();
    let mut total = 0;
    for module in found.iter().flatten() {
        different.insert(module);
        total += 1;
    }
    // Each handler and each library function is in one chunk, whoever runs it.
    for (first, second) in [(0, 1), (1, 2), (0, 2)] {
        assert!(found[first].iter().any(|module| found[second].contains(module)));
    }
    assert!(different.len() * 2 <= total, "{} of {total} differ", different.len());
}

#[test]
fn compiled_functions_live_through_collections_and_a_compaction() {
    let mut scripts = Scripts::noting("(provide warm add) (define (add x) (list 'sum (+ x 1) \"a constant\"))");
    scripts.bot("(warm add)");
    let hot = scripts.hot().expect("something that ran often");
    scripts.loader.runtime.collect().expect("a collection");
    scripts.loader.runtime.host().expect("memory").install_code(&hot).expect("the link");
    drop(hot);
    for _ in 0..2 {
        scripts.loader.runtime.collect().expect("a collection");
        // The script is bytecode that calls compiled code.
        assert_eq!(scripts.bot("(define (twice x) (list (add x) (add x))) (churn 1000) (twice 1)"), "((sum 2 \"a constant\") (sum 2 \"a constant\"))");
        scripts.loader.runtime.compact().expect("room for a copy");
        assert_eq!(scripts.bot("(add 2)"), "(sum 3 \"a constant\")");
    }
}

/// `small` and `fails` call nothing, so they get a native variant. Their closures are from before the swap.
#[test]
fn closures_made_on_bytecode_get_the_native_variant() {
    let mut scripts = Scripts::noting(
        "(provide warm small fails large both)
         (define (small x) (+ x 1))
         (define (fails x) (if (> x 100000) (raise 'large) (car (list x))))
         (define (large x) (list (string-append \"n\" (number->string x)) (warm (lambda (y) y))))
         (define (both x) (let ((kept (list x 'kept)) (f small) (g fails))
           (list (f x) (guard (e (#t (list e kept))) (list (g (+ x 100000)) kept)) kept)))",
    );
    let names = ["small", "fails", "large"];
    assert_eq!(names.map(|name| scripts.native_of(name).1), [0; 3]);
    for name in names {
        scripts.settle(&format!("(warm {name})"));
    }
    scripts.settle("(warm both)");
    let natives = names.map(|name| scripts.native_of(name).1 != 0);
    assert_eq!(natives, [true, true, false]);
    for _ in 0..2 {
        assert_eq!(scripts.bot("(list (both 0) (both 1))"), "((1 (100000 (0 kept)) (0 kept)) (2 (large (1 kept)) (1 kept)))");
        scripts.loader.runtime.collect().expect("a collection");
        scripts.loader.runtime.compact().expect("room for a copy");
        assert_eq!(names.map(|name| scripts.native_of(name).1 != 0), natives);
    }
}

/// The clauses of `pick` that call nothing get a native variant each. The closure is from before the swap.
#[test]
fn clauses_made_on_bytecode_get_native_variants() {
    let mut scripts = Scripts::noting(
        "(provide warm pick uses each uses-pick)
         (define (each n) (pick n) (pick n n) (pick n n 1))
         (define (uses-pick n) (uses pick))
         (define pick (case-lambda ((x) (+ x 1)) ((x y) (list (warm (lambda (z) z)) y)) ((x y z) (if (eq? z 0) (raise 'zero) (+ x (+ y z))))))
         (define (uses f) (let ((kept (list 'kept))) (list (f 1) (f 1 2) (f 1 2 3) (guard (e (#t (list e kept))) (list (f 1 2 0) kept)) kept)))",
    );
    let expected = scripts.bot("(uses pick)");
    scripts.settle("(warm each)");
    scripts.settle("(warm uses-pick)");
    let closure = scripts.loader.last("(require bot)\npick");
    let host = scripts.loader.runtime.host().expect("memory");
    let first = host.read_root(&closure).expect("a root").view_cells::<objects::WasmCaseClosure>().expect("sound memory").expect("a case-lambda").table_base();
    let natives = host.base().view_record_at::<records::Window>(host.base().addresses().stack_window).expect("the window").natives();
    for (slot, native) in (first..).zip([true, false, true]) {
        let item = host.base().view().expect("memory").half(u64::from(natives) + 4 * u64::from(slot)).expect("an item");
        assert_eq!(item != 0, native, "slot {slot}");
    }
    for _ in 0..2 {
        assert_eq!(scripts.bot("(uses pick)"), expected);
        scripts.loader.runtime.collect().expect("a collection");
    }
}

#[test]
fn a_new_function_in_the_slot_of_a_dead_one_has_no_native_variant() {
    let mut scripts = Scripts::noting("(provide warm current) (define (current) (handler))");
    scripts.run("(define (f x) (+ x 1)) (handle! f)");
    scripts.settle("(warm (current))");
    let (slot, native) = scripts.native_of("(current)");
    assert_ne!(native, 0);
    scripts.run("(handle! #f)");
    scripts.loader.runtime.collect().expect("a collection");
    let reused = (0..50).any(|_| {
        scripts.run("(define (g x) (list x)) (handle! g)");
        let (other, native) = scripts.native_of("(current)");
        assert_eq!(native, 0);
        other == slot
    });
    assert!(reused, "no function got slot {slot}");
}

#[test]
fn the_compiled_code_of_a_dead_script_is_freed() {
    let mut scripts = Scripts::noting("(provide warm)");
    scripts.bot("(define (f x) (list x x)) (handle! f)");
    assert!(scripts.settle("(warm (handler))").len() >= 2, "`warm` and `f`");
    assert_eq!(scripts.run("((handler) 1)"), "(1 1)");
    scripts.loader.runtime.collect().expect("a collection");
    let kept = scripts.dead_code().modules;
    assert_eq!(scripts.run("((handler) 2)"), "(2 2)");
    scripts.run("(handle! #f)");
    scripts.loader.runtime.collect().expect("a collection");
    assert_eq!(scripts.dead_code().modules, kept + 1);
}

#[test]
fn reports_name_the_same_calls_after_the_swap() {
    let mut scripts = Scripts::noting(
        "(provide warm outer)
         (define (inner x) (if (eq? x 'bad) (car x) (list x)))
         (define (outer x) (let ((made (inner x))) (cons 1 made)))",
    );
    let before = scripts.report("(require bot) (list (outer 'bad))");
    assert!(!scripts.settle("(warm outer)").is_empty());
    assert_eq!(scripts.report("(require bot) (list (outer 'bad))"), before);
}

/// The second script has no variables of its own.
#[test]
fn a_handler_is_compiled_however_the_script_writes_it() {
    for script in ["(define (f x) (list x x)) (handle! f)", "(handle! (lambda (x) (list x x)))", "(handle! (let ((y (list 1))) (lambda (x) (set! y (list x)) (list x (car y)))))"] {
        let mut scripts = Scripts::noting("(provide warm)");
        scripts.bot(script);
        assert_eq!(scripts.settle("(warm (handler))").len(), 2, "`warm` and the handler: {script}");
        assert_eq!(scripts.run("((handler) 1)"), "(1 1)");
    }
}

/// Each program is the body of a procedure of one argument. Bytecode answers first, and then the code that was compiled from it.
#[test]
fn compiled_code_answers_as_the_bytecode_it_was_made_from() {
    let mut scripts = Scripts::noting(
        "(provide warm turn one two none fails after-note notes)
         (define (turn i) ((handler) 7))
         (define one #f) (set! one (lambda (x) x)) (define two #f) (set! two (lambda (x) (values x (+ x 1)))) (define none #f) (set! none (lambda () (values)))
         (define fails #f) (set! fails (lambda (x) (raise (list 'raised x)))) (define notes '())
         (define after-note #f) (set! after-note (lambda (x) (set! notes (cons x notes))))",
    );
    for (number, body) in [
        // Guards inside each other, one after the other, and in the handler of another one.
        "(guard (e (#t (list 'outer e))) (guard (e ((number? e) (list 'inner e))) (if (odd? x) (raise x) (fails x))))",
        "(let ((a (guard (e (#t (list 1 e))) (fails x))) (b (guard (e (#t (list 2 e))) (fails x)))) (list a b))",
        "(guard (e (#t (list 'again e))) (guard (e (#t (fails (list e x)))) (fails x)))",
        "(guard (e (#t (list 'outer e))) (let ((first (guard (e (#t (one 5))) (fails x)))) (fails first)))",
        // A call in tail position leaves the guards around it. Another one inside a guard does not.
        "(guard (e (#t (list 'caught e))) (let ((got (guard (e ((number? e) 0)) (one x)))) (fails got)))",
        "(let loop ((n 0) (all '())) (if (= n 4) all (loop (+ n 1) (guard (e (#t (cons (list n e) all))) (if (odd? n) (fails n) (cons (one n) all))))))",
        // The handler reads what the body wrote last.
        "(let ((state 'before)) (guard (e (#t (list state e))) (set! state 'inside) (one x) (set! state (list 'later x)) (fails x)))",
        "(let ((state 0)) (guard (e (#t (list 'outer state))) (guard (e ((number? e) 0)) (set! state 1) (one 1) (set! state (+ state 1)) (fails x))))",
        "(let ((state 0)) (guard (e (#t (list state e))) (let loop ((n 0)) (set! state (+ state n)) (if (= n 5) (fails n) (begin (one n) (loop (+ n 1)))))))",
        // The runtime raises in the body, in operations and in calls. Each handler reads other values than the code after the body.
        "(let ((a (one 1)) (b (one 2)) (c (one 3))) (let ((got (guard (e (#t (list c (error-object-kind e) a))) (list b (car x) a)))) (list a b c got)))",
        "(let ((a (one 1)) (b (one 2))) (guard (e (#t (list 'outer b e))) (let ((got (guard (e ((number? e) (list a e))) (one a) (vector-ref (vector a b) x)))) (list b got))))",
        "(let ((v (vector 1 2)) (a (one 1))) (let loop ((n 0) (all '())) (if (= n 4) (list a all) (loop (+ n 1) (cons (guard (e (#t (list n (error-object-kind e)))) (+ (vector-ref v n) (one n) a)) all)))))",
        "(let ((state (one 0)) (a (one 1))) (guard (e (#t (list state a (error-object-kind e)))) (set! state (+ state a)) (one state) (set! state (list state a)) (car x)))",
        // Loops that count down and up, by one operation of the bytecode for each round.
        "(let loop ((n (+ x 6)) (all '())) (if (<= n 0) (list n all) (loop (- n 3) (cons (one n) all))))",
        "(let loop ((n x) (sum 0.5)) (if (> n 9) (list n sum) (loop (+ n 2) (+ sum n))))",
        "(guard (e (#t (error-object-irritants e))) (let loop ((n (one 'x))) (if (null? n) n (loop (- n 1)))))",
        // Results of a resume that are passed on, in both ways to write the arguments.
        "(call-with-values (lambda () (guard (e (#t (values 'caught e))) (rg/intr receive (lambda all (rg/intr/apply values x all)) (lambda () (rg/intr co/resume (make-coroutine (lambda (a b) (co/yield a b 'c))) x (one x)))))) list)",
        "(call-with-values (lambda () (guard (e (#t (values 'caught e))) (rg/intr receive (lambda all (rg/intr/apply values x all)) (lambda () (rg/intr/apply co/resume (make-coroutine (lambda all (raise all))) x (list 1 2)))))) list)",
        // Results that nothing needs, and lists of results.
        "(guard (e (#t (error-object-kind e))) (begin (apply values (one 5)) 'no-list))",
        "(begin (apply values (list 1 2 x)) (two 1) (none) 'dropped)",
        "(list (call-with-values (lambda () (two x)) list) (call-with-values (lambda () (apply values (list x x x))) list))",
        "(guard (e (#t (error-object-kind e))) (+ 1 (two x)))",
        // Closures that capture each other, and a variable that they change.
        "(letrec ((even (lambda (n) (if (= n 0) 'even (odd (- n 1))))) (odd (lambda (n) (if (= n 0) 'odd (even (- n 1)))))) (list ((one even) x) ((one odd) x)))",
        "(let ((count 0)) (let ((up (lambda () (set! count (+ count 1)) count))) (one up) (up) (list (up) count)))",
        "(let ((made (map (lambda (n) (lambda (y) (list n x y))) '(1 2)))) (map (lambda (f) (f 'y)) made))",
        // A call after a break leaves the guard, and the rest of the body does not. The handler reads what that rest wrote.
        "(let ((state 'start)) (rg/block out (guard (e (#t (list state e))) (if (odd? x) (rg/break out (one x)) #f) (set! state 'later) (fails x))))",
        "(let ((state 'start)) (guard (o (#t (list 'outer o))) (rg/block out (guard (e (#t (list state e))) (set! state 'inside) (if (odd? x) (rg/break out (fails x)) #f) (set! state (list state x)) (fails x)))))",
        // Only the body of the inner guard writes what the outer handler reads.
        "(let ((state 0)) (guard (e (#t (list 'outer state (error-object? e)))) (guard (e ((number? e) 0)) (set! state x) (vector-ref (vector 1 2) x))))",
        "(let ((state 0)) (guard (e (#t (list 'outer state e))) (guard (e ((number? e) 0)) (guard (e ((string? e) 1)) (set! state (list x)) (fails 'x)))))",
        // Something that is no list, with results that nothing needs.
        "(guard (e (#t (error-object-kind e))) (begin (apply values 1 (cons 2 x)) 'no-list))",
        "(guard (e (#t (error-object-kind e))) (begin (rg/intr/apply values (cons 2 x)) 'no-list))",
        // The meta table of a table, and of something that is none.
        "(let ((t (one (table 'a x)))) (table-set-meta! t (one (table 'k (list x)))) (list (table-meta-ref t 'k) (table-meta-ref t 'q 'none) (guard (e (#t (error-object-kind e))) (table-meta x))))",
        // Keys that are known only when the program runs, in a loop whose step and jump are one operation.
        "(let ((t (make-table)) (n (one x))) (let loop ((i 0)) (if (< i n) (begin (table-set! t (one i) (list i)) (loop (+ i 1))) #f)) (list (table-ref t (- n 1)) (table-ref t n)))",
        "(list (guard (e (#t (error-object-kind e))) (table-ref x (one x))) (guard (e (#t (error-object-kind e))) (table-set! x (one x) 1)))",
        // Winders, marks and escapes.
        "(guard (e (#t (list e x))) (dynamic-wind (lambda () (after-note 'in)) (lambda () (fails 1)) (lambda () (after-note 'out))))",
        "(call/ec (lambda (k) (dynamic-wind void (lambda () (for-each (lambda (n) (if (= n 2) (k (list 'left n)) (one n))) '(1 2 3))) void)))",
    ]
    .into_iter()
    .enumerate()
    {
        scripts.bot(&format!("(define kept #f) (set! kept (lambda (x) {body})) (handle! kept)"));
        let expected = scripts.run("(list ((handler) 7) ((handler) 8))");
        let made = scripts.settle("(warm turn)");
        assert!(!made.is_empty(), "program {number}");
        assert_eq!(scripts.run("(list ((handler) 7) ((handler) 8))"), expected, "program {number}");
    }
}

/// The body of the guard ends far from the first registers, and the handler begins with the first ones.
#[test]
fn a_handler_after_many_registers_reads_the_right_ones() {
    let mut scripts = Scripts::noting("(provide warm turn one) (define (turn i) ((handler) 3)) (define one #f) (set! one (lambda (x) x))");
    let (mut bindings, mut names) = (String::new(), String::new());
    for number in 0..300 {
        bindings += &format!("(v{number} (vector-ref v (if (eq? x {number}) 9 0)))");
        names += &format!(" v{number}");
    }
    let guarded = format!("(guard (e (#t (list b a (error-object-kind e)))) (let* ({bindings}) (vector{names})))");
    // In tail position, the body returns from there.
    for whole in [guarded.clone(), format!("(let ((got {guarded})) (list got b a))")] {
        let body = format!("(let ((a (one 1)) (b (one 2)) (v (vector 1 2))) {whole})");
        scripts.bot(&format!("(define kept #f) (set! kept (lambda (x) {body})) (handle! kept)"));
        let expected = scripts.run("(list ((handler) 0) ((handler) 1) ((handler) 299) ((handler) 1000))");
        let largest = scripts.settle("(warm turn)").iter().map(Vec::len).max();
        assert!(largest > Some(300_000), "a function that does not compile stays bytecode: {largest:?}");
        assert_eq!(scripts.run("(list ((handler) 0) ((handler) 1) ((handler) 299) ((handler) 1000))"), expected);
    }
}

/// Without the pass that turns local calls into jumps, a `continue` or a `break` is a call that the guards around it do not cover.
#[test]
fn a_continue_that_is_a_call_leaves_its_guard() {
    let mut scripts = Scripts::noting("(provide warm turn one fails) (define (turn i) ((handler) 7)) (define one #f) (set! one (lambda (x) x)) (define fails #f) (set! fails (lambda (x) (raise (list 'raised x))))");
    scripts.loader.options.passes.remove(Passes::CONTIFY);
    // From here on, only the programs are new.
    scripts.bot("(handle! (lambda (x) (guard (e (#t (list e))) (fails (one x)))))");
    scripts.settle("(warm turn)");
    for (number, body) in [
        // The next round raises before its own guard starts.
        "(guard (o (#t (list 'outer o))) (rg/loop l ((i 0)) (if (= i 2) (fails i) #f) (guard (e (#t (rg/break l (list 'inner i e)))) (one i) (rg/continue l (+ i 1)))))",
        "(let ((state 'start)) (guard (o (#t (list 'outer state o))) (rg/loop l ((i 0)) (if (= i 2) (fails i) #f) (guard (e (#t (rg/break l (list 'inner state e)))) (set! state (list i)) (if (< i x) (rg/continue l (+ i 1)) #f) (rg/break l (one i))))))",
        // The rest of the body is after the call, and the handler reads what it wrote.
        "(let ((state 'start)) (rg/loop l ((i 0)) (guard (e (#t (rg/break l (list state e)))) (if (< i 2) (rg/continue l (+ i 1)) #f) (set! state (list 'later i)) (fails x))))",
        "(let ((state 'start)) (rg/loop l ((i 0)) (guard (e (#t (rg/break l (list state (error-object? e))))) (if (< i 2) (rg/continue l (+ i 1)) #f) (set! state x) (rg/break l (vector-ref (vector 1 2) x)))))",
        // No closure captures `i`, so it stays in a register.
        "(rg/loop l ((i 0)) (guard (e (#t (rg/break l (list i e)))) (if (< i 2) (rg/continue l (+ i 1)) #f) (set! i (list 'later i)) (fails x)))",
        "(guard (o (#t (list 'outer o))) (rg/loop l ((i 0)) (if (= i 2) (fails i) #f) (guard (e (#t (rg/break l (list 'inner i e)))) (if (< i 5) (rg/continue l (+ i 1)) #f) (set! i (one i)) (fails i))))",
    ]
    .into_iter()
    .enumerate()
    {
        scripts.bot(&format!("(define kept #f) (set! kept (lambda (x) {body})) (handle! kept)"));
        let expected = scripts.run("(list ((handler) 7) ((handler) 1))");
        assert!(!scripts.settle("(warm turn)").is_empty(), "program {number} stays bytecode");
        assert_eq!(scripts.run("(list ((handler) 7) ((handler) 1))"), expected, "program {number}");
    }
}

/// More functions get hot than the list has room for, and more than one call compiles.
#[test]
fn every_function_that_is_hot_gets_its_turn() {
    let mut scripts = Scripts::noting("(provide warm kept) (define kept (make-vector 40 #f))");
    for number in 0..40 {
        scripts.bot(&format!("(vector-set! kept {number} (lambda (x) (list x {number})))"));
    }
    // Without a loop of the library, which would be compiled too if it happened to run whenever the runtime looks.
    let calls: String = (0..40).map(|number| format!("(warm (vector-ref kept {number}))")).collect();
    assert_eq!(scripts.settle(&calls).len(), 41, "`warm` and the others");
    assert_eq!(scripts.bot("((vector-ref kept 39) 1)"), "(1 39)");
}

/// The functions are in one chunk, and the second gets hot before the first is installed. They have loops, since a function counts as running only in its own calls and
/// loops.
#[test]
fn a_chunk_that_waits_for_the_host_is_not_compiled_again() {
    let mut scripts = Scripts::noting("(provide warm first second) (define (first x) (let loop ((i 0)) (if (< i 9) (loop (+ i 1)) (list 1 x)))) (define (second x) (let loop ((i 0)) (if (< i 9) (loop (+ i 1)) (list 2 x))))");
    scripts.bot("(warm first)");
    let hot = scripts.hot().expect("what ran often");
    scripts.bot("(warm second)");
    assert!(scripts.hot().is_none());
    scripts.loader.runtime.host().expect("memory").install_code(&hot).expect("the link");
    assert_eq!(scripts.bot("(list (first 1) (second 2))"), "((1 1) (2 2))");
}

/// The host gets the chunk of the hot function and that of a function that it calls, each once.
#[test]
fn hot_code_comes_with_what_it_calls_and_only_once() {
    // The functions between the two fill the chunk of `second`.
    let mut source = String::from("(provide warm first second) (define second #f) (set! second (lambda (x) (list x)))\n");
    for number in 0..60 {
        source += &format!("(define (between{number} x y) (list (vector x y {number}) (cons y x) (vector y x) (list x y x y)))\n");
    }
    source += "(define first #f) (set! first (lambda (x) (let ((made (second x))) (cons 'first made))))";
    let mut scripts = Scripts::noting(&source);
    scripts.bot("(warm first)");
    let hot = scripts.hot().expect("something that ran often");
    let mut host = scripts.loader.runtime.host().expect("memory");
    assert_eq!(modules(&mut host, &hot).len(), 2);
    scripts.bot("(warm second)");
    assert!(scripts.hot().is_none(), "the chunk is compiled, but not installed");
    scripts.loader.runtime.host().expect("memory").install_code(&hot).expect("the link");
    assert_eq!(scripts.bot("(first 1)"), "(first 1)");
}

/// Each program is the body of a procedure that yields in every round and never returns. A coroutine that waits in it goes on in compiled
/// code from the first resume after the swap.
#[test]
fn an_endless_loop_goes_on_in_compiled_code() {
    for (body, sent) in [
        ("(let loop ((n 0)) (co/yield n) (loop (+ n 1)))", "1"),
        // The body computes `(+ n 1)` before the yield and after it.
        ("(let loop ((n 0)) (let ((got (co/yield (list 'next (+ n 1) seed)))) (loop (+ n 1))))", "1"),
        ("(let loop ((n 0) (all '())) (let ((got (co/yield (cons n all)))) (loop (+ n 1) (if (= (remainder n 4) 0) '() (cons (list got n seed) all)))))", "'got"),
        ("(let ((seen 0)) (let ((up (lambda (x) (set! seen (+ seen x)) seen))) (let loop () (co/yield (list (up 1) seen)) (loop))))", "1"),
        // The handler reads what the body wrote last.
        ("(let loop ((n 0) (last 'none)) (let ((state 'start)) (let ((now (guard (e (#t (list state e))) (set! state (list 'waits n)) (let ((got (co/yield last))) (set! state (list got n)) (if (odd? n) (fails n)) (list 'fine state)))))
            (loop (+ n 1) now))))", "'got"),
        ("(let loop ((n 0) (last '())) (loop (+ n 1) (call-with-values (lambda () (co/yield n last)) (lambda (a b) (list b a n)))))", "1 2"),
        // The record keeps the symbols, so it is longer than the frame, and the two values have to move.
        ("(let loop ((n 0) (last 'none)) (let-values (((p q) (co/yield last)))
            (loop (+ n 1) (list p q (cond ((= n 0) 'a) ((= n 1) 'b) ((= n 2) 'c) ((= n 3) 'd) ((= n 4) 'e) ((= n 5) 'f) ((= n 6) 'g) (else 'h))))))", "1 2"),
        // The length is the same in every round, and the frame does not keep it.
        ("(let ((text (symbol->string seed))) (let loop ((n 0)) (co/yield (+ n (string-length text))) (loop (+ n 1))))", "1"),
        ("(let loop ((n 0) (last '())) (loop (+ n 1) (dynamic-wind (lambda () (set! last (cons 'in last))) (lambda () (list n (co/yield last))) (lambda () (set! last (list 'out last))))))", "1"),
    ] {
        let source = format!(
            "(provide warm turn paused) (define fails #f) (set! fails (lambda (x) (raise (list 'raised x))))
             (define (endless seed) {body})
             (define (turn i) (let ((co (make-coroutine endless))) (co/resume co 'seed) (let loop ((k 0)) (if (< k 8) (begin (co/resume co {sent}) (loop (+ k 1)))))))
             (define paused (make-coroutine endless))"
        );
        let resume = format!("(call-with-values (lambda () (co/resume paused {sent})) list)");
        let (mut plain, mut scripts) = (Scripts::noting(&source), Scripts::noting(&source));
        let co = scripts.loader.last("(require bot)\npaused");
        assert_eq!(scripts.bot("(co/resume paused 'seed)"), plain.bot("(co/resume paused 'seed)"), "{body}");
        let bytecode = scripts.resumes_in(&co);
        assert_eq!(scripts.bot(&resume), plain.bot(&resume), "{body}");
        assert_eq!(scripts.resumes_in(&co), bytecode, "{body}");
        assert!(!scripts.settle("(warm turn)").is_empty());
        assert_eq!(scripts.resumes_in(&co), bytecode, "{body}");
        for round in 0..6 {
            scripts.loader.runtime.collect().expect("a collection");
            assert_eq!(scripts.bot(&resume), plain.bot(&resume), "round {round}: {body}");
            assert_ne!(scripts.resumes_in(&co), bytecode, "round {round}: {body}");
        }
    }
}

/// The loop is in no procedure, and the load runs on the coroutine that waits.
#[test]
fn a_loop_at_the_top_level_goes_on_in_compiled_code() {
    let mut scripts = Scripts::noting("(provide warm)");
    let co = scripts.loader.runtime.host().expect("memory").new_coroutine().expect("a coroutine");
    let source = "(require scheme handlers)\n(define base 100)\n(let loop ((n 0) (sum 0)) (handle! (list n sum)) (let ((got (co/yield 'next))) (loop (+ n 1) (+ sum got base))))";
    let started = scripts.loader.load_on("events", &[("events", source)], &[], &co, FUEL).expect("the load runs");
    assert!(matches!(started, Outcome::Yielded(_)));
    let bytecode = scripts.resumes_in(&co);
    let mut rounds = 0;
    // The loop is noticed after about a thousand rounds.
    while scripts.resumes_in(&co) == bytecode {
        assert!(rounds < 5000, "still bytecode");
        scripts.next_events(&co, 250);
        rounds += 250;
        assert_eq!(scripts.run("(handler)"), format!("({rounds} {})", rounds * 101));
        if let Some(hot) = scripts.hot() {
            scripts.loader.runtime.host().expect("memory").install_code(&hot).expect("the link");
        }
    }
    scripts.next_events(&co, 10);
    rounds += 10;
    assert_eq!(scripts.run("(handler)"), format!("({rounds} {})", rounds * 101));
}

impl Scripts {
    /// Resumes `co` with 1 for `count` times.
    fn next_events(&mut self, co: &Root, count: usize) {
        let mut host = self.loader.runtime.host().expect("memory");
        for _ in 0..count {
            host.push_integer(1).expect("room");
            assert!(matches!(host.resume(co, 1).expect("a run"), RunResult::Yielded(_)));
        }
    }
}

/// The handler reads 40 values, more than the module's helpers take.
#[test]
fn a_handler_can_read_many_values() {
    let mut scripts = Scripts::noting("(provide warm one) (define one #f) (set! one (lambda (x) x))");
    let (mut bound, mut read) = (String::new(), String::new());
    for number in 0..40 {
        bound += &format!("(a{number} (one (+ x {number})))");
        read += &format!(" a{number}");
    }
    scripts.bot(&format!("(define (f x) (let ({bound}) (guard (e (#t (list (error-object-kind e){read}))) (one a0) (car (one x))))) (handle! f)"));
    let expected = scripts.run("((handler) 7)");
    assert!(!scripts.settle("(warm (handler))").is_empty());
    assert_eq!(scripts.run("((handler) 7)"), expected);
}

impl Scripts {
    fn work_left(&mut self) -> u64 {
        self.loader.runtime.host().expect("memory").base().work_left().expect("memory")
    }
}

/// The work of compiling a function grows with its size, however many guards it has.
#[test]
fn the_guards_of_a_function_cost_work_in_proportion() {
    let mut spent = Vec::new();
    for guards in [200, 800] {
        let mut scripts = Scripts::noting("(provide warm one) (define one #f) (set! one (lambda (x) x))");
        let mut body = String::new();
        for number in 0..guards {
            body += &format!("(guard (e (#t (one {number}))) (one x))");
        }
        scripts.bot(&format!("(define (f x) {body}) (handle! f)"));
        scripts.bot("(warm (handler))");
        let before = scripts.work_left();
        assert!(scripts.hot().is_some());
        spent.push(before - scripts.work_left());
    }
    assert!(spent[1] < 8 * spent[0], "{spent:?}");
}

/// `first` calls the other two so rarely that they do not get hot themselves.
#[test]
fn hot_code_comes_with_what_it_calls_in_every_module() {
    let mut scripts = Scripts::noting("(provide warm)");
    scripts.loader.add("tools", "(require scheme) (provide last-of) (define (last-of x) (if (pair? (cdr x)) (last-of (cdr x)) (car x)))");
    let mut source = String::from("(require scheme bot tools handlers) (define second #f) (set! second (lambda (x) (vector x)))\n");
    // The functions between the two fill the chunk of `second`.
    for number in 0..60 {
        source += &format!("(define (between{number} x y) (list (vector x y {number}) (cons y x) (vector y x) (list x y x y)))\n");
    }
    source += "(define (first x) (let loop ((n 0)) (cond ((< n 3) (loop (+ n 1))) ((eq? x 'rarely) (list (second x) (last-of (list 1 x)))) (else x)))) (handle! first)";
    scripts.loader.last(&source);
    scripts.bot("(warm (handler))");
    let hot = scripts.hot().expect("something that ran often");
    let mut host = scripts.loader.runtime.host().expect("memory");
    // Those of `warm`, `first`, `second` and `last-of`.
    assert_eq!(modules(&mut host, &hot).len(), 4);
    host.install_code(&hot).expect("the link");
    assert_eq!(scripts.run("((handler) 'rarely)"), "(#(rarely) rarely)");
}

#[test]
fn hot_code_that_ran_out_of_fuel_can_be_asked_for_again() {
    let mut scripts = Scripts::noting("(provide warm first) (define second #f) (set! second (lambda (x) (list x))) (define (first x) (cons 'first (second x)))");
    scripts.bot("(warm first)");
    let (mut fuel, mut failed) = (1, 0);
    let hot = loop {
        let mut host = scripts.loader.runtime.host().expect("memory");
        host.set_fuel(fuel).expect("a running runtime");
        match host.hot_code() {
            Ok(hot) => break hot.expect("what ran often"),
            Err(Fault::OutOfFuel) => failed += 1,
            Err(fault) => panic!("{fault:?}"),
        }
        fuel += 1;
    };
    assert!(failed > 10, "{failed}");
    let mut host = scripts.loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    host.install_code(&hot).expect("the link");
    scripts.bot("(warm first)");
    assert!(scripts.hot().is_none(), "all of it is compiled");
    assert_eq!(scripts.bot("(first 1)"), "(first 1)");
}

#[test]
fn another_thread_can_compile_while_scripts_run() {
    let mut scripts = Scripts::noting("(provide warm double) (define count 0) (define (double x) (set! count (+ count 1)) (list count (* 2 x)))");
    scripts.bot("(warm double)");
    let hot = scripts.hot().expect("what ran often");
    let mut host = scripts.loader.runtime.host().expect("memory");
    let wasm = host.hot_modules(&hot).expect("the modules");
    let copied = modules(&mut host, &hot);
    assert!(!wasm.is_empty() && wasm.len() == copied.len());
    for (wasm, copied) in wasm.iter().zip(&copied) {
        assert!(wasm.starts_with(b"\0asm") && copied.ends_with(wasm));
    }
    let engine = support::shared().0.clone();
    std::thread::scope(|scope| {
        let compile = scope.spawn(move || wasm.iter().try_for_each(|bytes| engine.prepare_code(bytes)));
        assert_eq!(scripts.bot("(double 1)"), "(3001 2)");
        compile.join().expect("the thread").expect("the modules compile");
    });
    scripts.loader.runtime.collect().expect("a collection");
    scripts.loader.runtime.host().expect("memory").install_code(&hot).expect("the link");
    assert_eq!(scripts.bot("(double 2)"), "(3002 4)");
    assert!(scripts.hot().is_none());
}

#[test]
fn only_the_auto_tier_is_compiled_later() {
    let mut scripts = Scripts::noting("(provide warm)");
    for (tier, modules) in [(Tier::Bytecode, 1), (Tier::Auto, 1)] {
        // `warm` is hot in the first round, and the function in the second.
        scripts.loader.options.tier = tier;
        scripts.bot("(define (f x) (list x x)) (handle! f)");
        assert_eq!(scripts.settle("(warm (handler))").len(), modules, "{tier:?}");
        assert_eq!(scripts.run("((handler) 1)"), "(1 1)");
    }
}

/// Each load is new code, so a loop that it inlined would be bytecode again each time.
#[test]
fn a_loop_that_each_load_calls_is_compiled_once() {
    let mut scripts = Scripts::noting(
        "(provide sum-to sum-twice)
         (define (sum-to n) (let loop ((i 0) (sum 0)) (if (< i n) (loop (+ i 1) (+ sum i)) sum)))
         (define (sum-twice n) (+ (sum-to n) (sum-to n)))",
    );
    for (body, expected) in [("(sum-to 5000)", "12497500"), ("(sum-twice 5000)", "24995000"), ("(let ((n 5000)) (+ (sum-to n) 1))", "12497501")] {
        // This fails if there is always something new to compile.
        scripts.settle(body);
        assert_eq!(scripts.bot(body), expected);
        assert!(scripts.hot().is_none(), "{body}");
    }
}

/// Only code that runs once keeps its calls of procedures with loops. `after` ends in a tail call, so a traceback names it only where it was inlined.
#[test]
fn procedures_still_inline_loops() {
    let mut scripts = Scripts::noting(
        "(provide after caller)
         (define (after n) (let loop ((i 0)) (if (< i n) (loop (+ i 1)) (debug/traceback))))
         (define (caller) (string-append (after 3) \"\"))",
    );
    assert_eq!(scripts.bot("(string-contains? (caller) \"function after\")"), "#t");
    assert_eq!(scripts.bot("(string-contains? (string-append (after 3) \"\") \"function after\")"), "#f");
}
