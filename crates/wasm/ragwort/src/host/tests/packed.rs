//! Functions that hold many values at once, some of which the compiler keeps in vectors. Such a function must do the same as its bytecode, which keeps
//! each value in a register.

use super::support::{FUEL, Loader, Outcome};
use crate::host::{Fault, PrintMode, Tier};

const HEAP: u32 = 32 << 20;

/// What the programs call. The compiler does not know these procedures, since they are assigned.
const CALLED: &str = "(require scheme)
(define step #f)
(set! step (lambda (a b) (remainder (+ (* a 3) b 1) 10007)))
(define saved '())
(define left 0)
; Returns `a`, and again with another value each time that `run` enters the continuation.
(define again #f)
(set! again (lambda (a) (call/cc (lambda (k) (set! saved (cons k saved)) a))))
(define (run program)
  (set! saved '())
  (set! left 6)
  (let ((log '()))
    (define (finish result)
      (set! log (cons result log))
      (if (and (pair? saved) (> left 0))
          (let ((k (car saved)))
            (set! saved (cdr saved))
            (set! left (- left 1))
            (k (* left 5)))
          log))
    (finish (program 7))))
(define (drive program)
  (let ((co (make-coroutine (lambda (start) (run program)))))
    (let next ((seen '()) (value 0))
      (let ((got (co/resume co value)))
        (if (eq? (co/status co) 'suspended)
            (next (cons got seen) (+ got 1))
            (list got seen))))))
";

/// Writes programs that hold many values. The number that it starts with decides everything about them.
struct Writer {
    state: u64,
    variables: usize,
}

impl Writer {
    /// Returns a number below `bound`.
    fn below(&mut self, bound: usize) -> usize {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state >> 16) as usize % bound
    }

    fn variable(&mut self) -> String {
        self.variables += 1;
        format!("v{}", self.variables)
    }

    fn one(&mut self, names: &[String]) -> String {
        let index = self.below(names.len());
        names[index].clone()
    }

    /// Returns `count` bindings and a body, which uses `used` of the variables that are visible there.
    fn body(&mut self, names: &[String], count: usize, used: usize, depth: usize) -> String {
        let mut names = names.to_vec();
        let mut bindings = String::new();
        for _ in 0..count {
            let value = self.value(&names, depth);
            let name = self.variable();
            bindings += &format!("({name} {value})\n");
            names.push(name);
        }
        let mut result = self.one(&names);
        if used >= names.len() {
            for name in &names {
                result = format!("(step {result} {name})");
            }
        } else {
            for _ in 0..used {
                result = format!("(step {result} {})", self.one(&names));
            }
        }
        format!("(let* ({bindings}) {result})")
    }

    fn value(&mut self, names: &[String], depth: usize) -> String {
        let (a, b, c) = (self.one(names), self.one(names), self.one(names));
        let mut kinds = 12;
        if depth == 0 {
            kinds = 7;
        }
        let count = 1 + self.below(6);
        match self.below(kinds) {
            0..=2 => format!("(step {a} {b})"),
            3 => format!("(remainder (+ {a} {b}) 1009)"),
            4 => format!("(if (odd? {a}) (step {b} {c}) {c})"),
            5 => format!("(again {a})"),
            6 => format!("(co/yield {a})"),
            7 => {
                let (then, other) = (self.body(names, count, 3, depth - 1), self.body(names, count, 2, depth - 1));
                format!("(if (odd? {a}) {then} {other})")
            }
            8 => {
                let body = self.body(names, count, 3, depth - 1);
                format!("(guard (e (#t (step (if (number? e) e 1) {a}))) (let ((r {body})) (if (odd? r) (raise {b}) (car (if (> r 5000) {c} (list r))))))")
            }
            9 => {
                let (i, sum) = (self.variable(), self.variable());
                let mut inner = names.to_vec();
                inner.extend([i.clone(), sum.clone()]);
                let body = self.body(&inner, count, 4, depth - 1);
                format!("(let loop (({i} 0) ({sum} {a})) (if (< {i} 3) (loop (+ {i} 1) {body}) {sum}))")
            }
            10 => {
                let changed = self.variable();
                let mut inner = names.to_vec();
                inner.push(changed.clone());
                let body = self.body(&inner, count, 3, depth - 1);
                format!("(let (({changed} {a})) (guard (e (#t (step {changed} {b}))) (set! {changed} {body}) (if (odd? {changed}) (raise 1) {changed})))")
            }
            _ => {
                let parameter = self.variable();
                let mut inner = names.to_vec();
                inner.push(parameter.clone());
                let body = self.body(&inner, count, 2, depth - 1);
                format!("(let ((f (lambda ({parameter}) {body}))) (step (f {a}) (f {b})))")
            }
        }
    }

    fn program(seed: u64) -> String {
        let mut writer = Writer { state: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, variables: 0 };
        let count = 20 + writer.below(60);
        let body = writer.body(&["x".to_string()], count, usize::MAX, 2);
        format!("{CALLED} (drive (lambda (x) {body}))")
    }
}

/// What `source` returns on `tier`.
fn answer_of(loader: &mut Loader, source: &str, tier: Tier) -> String {
    loader.options.tier = tier;
    let last = loader.last(source);
    loader.print(&last, PrintMode::Write)
}

/// What the program of `seed` returns on `tier`.
fn answer(loader: &mut Loader, seed: u64, tier: Tier) -> String {
    answer_of(loader, &Writer::program(seed), tier)
}

/// More programs can be tried with `RAGWORT_FIRST_SEED` and `RAGWORT_SEEDS`.
#[test]
fn a_function_with_many_values_answers_as_its_bytecode_does() {
    let mut loader = Loader::scheme(HEAP);
    let first: u64 = std::env::var("RAGWORT_FIRST_SEED").map_or(1, |seed| seed.parse().expect("a number"));
    let count: u64 = std::env::var("RAGWORT_SEEDS").map_or(6, |count| count.parse().expect("a number"));
    for seed in first..first + count {
        assert_eq!(answer(&mut loader, seed, Tier::Compiled), answer(&mut loader, seed, Tier::Bytecode), "seed {seed}");
    }
}

/// The handler of a guard reads the variables that the body assigned, so those cannot be moved into a vector, which never changes. There are no calls, since a
/// variable that a continuation could see is in a box.
#[test]
fn a_handler_sees_the_last_values_of_many_assigned_variables() {
    let (mut bindings, mut body, mut names) = (String::new(), String::new(), String::new());
    for number in 0..60 {
        bindings += &format!("(v{number} (+ x {number})) ");
        body += &format!("(set! v{number} (+ v{number} x 1000)) (if (= x {number}) (raise v{number})) ");
        names += &format!(" v{number}");
    }
    let source = format!(
        "(require scheme) (define (work x) (let* ({bindings}) (guard (e (#t (list e{names}))) {body} (list 'none{names}))))
         (map work '(0 1 2 31 32 33 34 58 59 60))"
    );
    let mut loader = Loader::scheme(HEAP);
    let compiled = answer_of(&mut loader, &source, Tier::Compiled);
    assert_eq!(compiled, answer_of(&mut loader, &source, Tier::Bytecode));
}

/// A handler gets back the `dynamic-wind` state from before its guard as its first step, so that cannot be moved either. The values that the outer handler reads
/// cannot be moved in the inner guard, which leaves few others.
#[test]
fn a_guard_among_many_values_restores_the_dynamic_wind_state() {
    let (mut bindings, mut outer, mut inner) = (String::new(), String::new(), String::new());
    for number in 0..40 {
        bindings += &format!("(v{number} (step x {number})) ");
        outer += &format!(" v{number}");
    }
    for number in 0..8 {
        bindings += &format!("(k{number} (step {number} x)) ");
        inner += &format!(" k{number}");
    }
    let source = format!(
        "{CALLED} (define notes '()) (define (note! what) (set! notes (cons what notes)))
         (define (work x)
           (let* ({bindings})
             (guard (outer (#t (list 'outer outer{outer})))
               (let ((got (guard (e ((odd? x) (list e{inner}))) (dynamic-wind (lambda () (note! 'in)) (lambda () (raise (step x 1))) (lambda () (note! 'out))))))
                 (step x 2)
                 (list got{inner}{outer})))))
         (list (map work '(1 2 3 4)) notes)"
    );
    let mut loader = Loader::scheme(HEAP);
    let compiled = answer_of(&mut loader, &source, Tier::Compiled);
    assert_eq!(compiled, answer_of(&mut loader, &source, Tier::Bytecode));
}

/// How often a program calls its procedure `work`, so that it is hot.
const OFTEN: usize = 3000;

/// Makes `body` the procedure `work` of a module and calls it `rounds` times.
fn program(body: &str, rounds: usize) -> String {
    format!("(require scheme) (define f #f) (set! f (lambda () 1)) (define work #f) (set! work (lambda (x) {body})) (define (warm n) (if (= n 0) 0 (begin (work 1) (warm (- n 1))))) (warm {rounds})")
}

/// Calls `f` for each of `count` variables, which are all used at the end.
fn all_at_once(count: usize) -> String {
    let (mut bindings, mut names) = (String::new(), String::new());
    for number in 0..count {
        bindings += &format!("(v{number} (f))");
        names += &format!(" v{number}");
    }
    program(&format!("(let* ({bindings}) (vector{names}))"), OFTEN)
}

/// Calls `f` often inside `depth` conditionals. The variables of each are used after it ends, so they cannot be moved into vectors inside it.
fn nested(depth: usize, calls: usize, rounds: usize) -> String {
    let mut body = format!("(begin {})", "(f)".repeat(calls));
    for level in 0..depth {
        body = format!("(let* ((a{level} (f)) (b{level} (f)) (c{level} (f))) (list a{level} b{level} c{level} (if (f) {body} 0)))");
    }
    program(&body, rounds)
}

/// Runs `source` as bytecode, and returns the size of the largest module that its hot functions become.
fn largest(source: &str) -> usize {
    let mut loader = Loader::scheme(HEAP);
    loader.options.tier = Tier::Auto;
    loader.last(source);
    let mut host = loader.runtime.host().expect("memory");
    let hot = host.hot_code().expect("the compile").expect("hot functions");
    host.hot_modules(&hot).expect("the modules").iter().map(Vec::len).max().expect("a module")
}

#[test]
fn the_code_of_a_function_grows_with_its_calls_and_not_with_its_values_too() {
    let (small, large) = (largest(&all_at_once(100)), largest(&all_at_once(400)));
    assert!(large < 6 * small, "100 variables: {small} bytes, 400 variables: {large} bytes");
}

#[test]
fn a_function_whose_code_would_be_out_of_proportion_stays_bytecode() {
    assert!(largest(&nested(10, 1000, OFTEN)) > 100_000, "a long function is compiled");
    assert!(largest(&nested(50, 1000, OFTEN)) < 100_000, "a deep one is not");
}

#[test]
fn a_load_pays_for_the_code_that_it_makes() {
    let source = nested(20, 300, 1);
    let mut loader = Loader::scheme(HEAP);
    // The program makes about 550 KB of code, which costs about 140,000 units. The rest of the load needs less than 50,000.
    let refused = loader.load_with("main", &[("main", source.as_str())], &[], 100_000);
    assert!(matches!(refused, Err(Fault::OutOfFuel)));
    let loaded = loader.load_with("main", &[("main", source.as_str())], &[], FUEL);
    assert!(matches!(loaded, Ok(Outcome::Ran { .. })));
}
