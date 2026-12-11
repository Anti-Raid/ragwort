//! The generators of programs.

use crate::names::Names;
use crate::rng::Rng;
use crate::tokens::{datum_end, is_atom, tokens};

/// A way to make a program from random numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Generator {
    /// Calls of library procedures and raw primitives with hostile arguments. Each call is guarded, and later calls get the
    /// results of earlier ones.
    Calls,
    /// Nested control operations that jump out of and back into each other.
    Control,
    /// Text that is mostly not a program.
    Text,
    /// A file of the corpus with a few tokens changed. Without a corpus, it changes a [`Generator::Control`] program.
    Mutate,
}

/// The sizes of generated strings, lists and numbers. Most are small. The large ones find operations that do not charge for
/// their work.
const SIZES: [usize; 10] = [0, 1, 2, 3, 7, 64, 1_000, 65_536, 300_000, 2_000_000];

/// Literals that take no part of the program to write.
const ATOMS: [&str; 30] = [
    "0",
    "1",
    "-1",
    "255",
    "4611686018427387903",
    "-4611686018427387904",
    "9223372036854775808",
    "-340282366920938463463374607431768211456",
    "1/3",
    "1.5",
    "-0.0",
    "+inf.0",
    "-inf.0",
    "+nan.0",
    "1e308",
    "#t",
    "#f",
    "'()",
    "(void)",
    "#\\a",
    "#\\x0",
    "#\\λ",
    "\"\"",
    "\"abc\"",
    "\"λx→ÿ\"",
    "'name",
    "'#:key",
    "car",
    "(lambda arguments 0)",
    "(lambda (one) one)",
];

/// The words of [`Generator::Text`].
const WORDS: [&str; 64] = [
    "(", "(", "(", ")", ")", ")", "[", "]", "{", "}", "'", "`", ",", ",@", ".", "#(", "#u8(", "#;", "#|", "|#", "#'", "#`", "#,", "#~\"a {x} }\"", "\"\\x41;\\q\"", "\"", "#\\x110000",
    "#\\space", "#e1e400", "1e999999", "#x-FF", "1/0", "#b102", "-", "...", "_", "#:key", "#t", "#nil", "#none", "x", "y", "define", "lambda", "let", "let*", "letrec",
    "define-syntax", "syntax-case", "syntax-rules", "quasiquote", "unquote", "if", "set!", "begin", "require", "provide", "scheme", "struct", "enum", "match", "rg/intr",
    "rg/loop", "case-lambda",
];

impl Generator {
    pub const ALL: [Generator; 4] = [Generator::Calls, Generator::Control, Generator::Text, Generator::Mutate];

    pub fn name(self) -> &'static str {
        match self {
            Generator::Calls => "calls",
            Generator::Control => "control",
            Generator::Text => "text",
            Generator::Mutate => "mutate",
        }
    }

    /// Returns the generator that [`Generator::name`] names `name`.
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|generator| generator.name() == name)
    }

    /// Makes a program. `corpus` holds the texts that [`Generator::Mutate`] changes.
    pub fn program(self, rng: &mut Rng, names: &Names, corpus: &[String]) -> String {
        let mut writer = Writer { rng, names, bound: 0 };
        match self {
            Generator::Calls => writer.calls(),
            Generator::Control => writer.control(),
            Generator::Text => writer.text(),
            Generator::Mutate => writer.mutated(corpus),
        }
    }
}

/// Writes one program.
struct Writer<'a> {
    rng: &'a mut Rng,
    names: &'a Names,
    /// How many variables `v0`, `v1`, ... the program has bound so far.
    bound: usize,
}

impl Writer<'_> {
    fn size(&mut self) -> usize {
        // The large sizes are the last ones. A second draw makes them rare.
        let index = self.rng.below(SIZES.len());
        if index >= 7 && !self.rng.one_in(3) {
            return SIZES[self.rng.below(7)];
        }
        SIZES[index]
    }

    /// Returns an expression for an argument. `depth` limits how deep the expression nests.
    fn value(&mut self, depth: usize) -> String {
        if self.bound > 0 && self.rng.one_in(3) {
            return format!("v{}", self.rng.below(self.bound));
        }
        let choice = if depth >= 3 {
            0
        } else {
            self.rng.below(20)
        };
        match choice {
            1 => format!("(expt 2 {})", self.size()),
            2 => format!("(- (expt 10 {}))", self.size().min(65_536)),
            3 => format!("(make-string {} #\\a)", self.size()),
            4 => format!("(make-string {} #\\λ)", self.size()),
            5 => format!("(make-vector {} {})", self.size(), self.value(depth + 1)),
            6 => format!("(make-bytevector {} 7)", self.size()),
            7 => format!("(vector->list (make-vector {} {}))", self.size(), self.value(depth + 1)),
            8 => format!("(list {} {})", self.value(depth + 1), self.value(depth + 1)),
            9 => format!("(cons {} {})", self.value(depth + 1), self.value(depth + 1)),
            10 => format!("(vector {} {})", self.value(depth + 1), self.value(depth + 1)),
            11 => format!("(box {})", self.value(depth + 1)),
            // Pairs cannot be changed, so a cycle goes through a vector.
            12 => "(let ((cycle (make-vector 2 0))) (vector-set! cycle 0 (list cycle cycle)) cycle)".to_owned(),
            13 => format!("(table 'key {} \"text\" {})", self.value(depth + 1), self.value(depth + 1)),
            14 => self.rng.pick(&self.names.procedures).clone(),
            15 => format!("(make-coroutine (lambda arguments {}))", self.value(depth + 1)),
            16 => format!("(string->symbol (make-string {} #\\s))", self.size().min(1_000)),
            _ => (*self.rng.pick(&ATOMS)).to_owned(),
        }
    }

    /// Returns a call of a library procedure through `apply`, so that a wrong number of arguments is an error of the run and not
    /// of the compile, or a call of a raw primitive.
    fn call(&mut self) -> String {
        if !self.names.primitives.is_empty() && self.rng.one_in(3) {
            let (name, count) = self.rng.pick(&self.names.primitives).clone();
            let mut call = format!("(rg/intr {name}");
            for _ in 0..count {
                call.push(' ');
                call.push_str(&self.value(0));
            }
            call.push(')');
            return call;
        }
        let name = self.rng.pick(&self.names.procedures).clone();
        let mut call = format!("(apply {name} (list");
        for _ in 0..self.rng.below(5) {
            call.push(' ');
            call.push_str(&self.value(0));
        }
        call.push_str("))");
        call
    }

    fn calls(&mut self) -> String {
        let mut program = String::from("(require scheme)\n(define (try thunk) (guard (raised (#t 'failed)) (thunk)))\n");
        for _ in 0..4 + self.rng.below(20) {
            let call = self.call();
            program.push_str(&format!("(define v{} (try (lambda () {call})))\n", self.bound));
            self.bound += 1;
        }
        program
    }

    /// Returns an expression of control operations. `depth` limits how deep it nests.
    fn flow(&mut self, depth: usize) -> String {
        let choice = if depth >= 5 {
            self.rng.below(10)
        } else {
            self.rng.below(32)
        };
        let number = self.rng.below(100);
        match choice {
            0 | 1 => format!("(note {number})"),
            2 => "(bump!)".to_owned(),
            3 => format!("(raise 'raised{number})"),
            4 => "(error \"failed\" 1 2)".to_owned(),
            5 => format!("(co/yield {number})"),
            6 => format!("(abort-current-continuation tag {number})"),
            // Enters a saved continuation again, a bounded number of times.
            7 => format!("(if (and saved (< (bump!) 6)) (saved {number}) {number})"),
            8 => "(car '())".to_owned(),
            9 => "(mark-value 'key 0)".to_owned(),
            10 | 11 => format!("(dynamic-wind (lambda () {}) (lambda () {}) (lambda () {}))", self.flow(depth + 2), self.flow(depth + 1), self.flow(depth + 2)),
            12 => format!("(call/cc (lambda (escape) (set! saved escape) {}))", self.flow(depth + 1)),
            13 => format!("(call/cc (lambda (escape) (begin {} (escape {}))))", self.flow(depth + 1), self.flow(depth + 1)),
            14 => format!("(call/ec (lambda (escape) (begin {} (escape {number}) {})))", self.flow(depth + 1), self.flow(depth + 1)),
            15 => format!("(call/1cc (lambda (escape) (set! saved escape) {}))", self.flow(depth + 1)),
            16 | 17 => format!("(guard (raised (#t {})) {})", self.flow(depth + 1), self.flow(depth + 1)),
            18 => format!("(guard (raised ((symbol? raised) {})) {})", self.flow(depth + 1), self.flow(depth + 1)),
            19 | 20 => format!("(call-with-continuation-prompt (lambda () {}) tag (lambda arguments {}))", self.flow(depth + 1), self.flow(depth + 1)),
            21 => format!("(call-with-composable-continuation (lambda (inner) (set! saved inner) {}) tag)", self.flow(depth + 1)),
            22 | 23 => format!(
                "(let ((inner (make-coroutine (lambda arguments {})))) (co/resume inner {number}) {} (co/status inner))",
                self.flow(depth + 1),
                self.resumed(depth + 1)
            ),
            24 => format!("(begin {} {})", self.flow(depth + 1), self.flow(depth + 1)),
            25 => format!("(if {} {} {})", self.flow(depth + 1), self.flow(depth + 1), self.flow(depth + 1)),
            26 => format!("(let loop ((left 3)) (if (> left 0) (begin {} (loop (- left 1))) 0))", self.flow(depth + 1)),
            27 => format!("(call-with-values (lambda () (values {} {})) (lambda arguments {}))", self.flow(depth + 1), self.flow(depth + 1), self.flow(depth + 1)),
            28 => format!("(call-with-mark 'key {number} (lambda () {}))", self.flow(depth + 1)),
            29 => format!("(for-each (lambda (item) {}) (list 1 2 3))", self.flow(depth + 1)),
            30 => format!("(map (lambda (item) {}) (list 1 2))", self.flow(depth + 1)),
            _ => format!("(apply (lambda arguments {}) (list {}))", self.flow(depth + 1), self.flow(depth + 1)),
        }
    }

    /// Returns a second operation on the coroutine `inner` of a [`Writer::flow`] expression.
    fn resumed(&mut self, depth: usize) -> String {
        match self.rng.below(6) {
            0 => "(co/resume inner)".to_owned(),
            1 => "(co/close inner)".to_owned(),
            2 => format!("(co/reset inner (lambda arguments {}))", self.flow(depth + 1)),
            3 => "(co/resume-error inner 'pushed)".to_owned(),
            4 => "(co/try-resume inner 1 2)".to_owned(),
            _ => "(begin (co/close inner) (co/resume inner))".to_owned(),
        }
    }

    fn control(&mut self) -> String {
        let mut program = String::from(
            "(require scheme)\n(define saved #f)\n(define count 0)\n(define notes '())\n(define tag (make-continuation-prompt-tag))\n\
             (define (note value) (set! notes (cons value notes)) value)\n(define (bump!) (set! count (+ count 1)) count)\n",
        );
        for _ in 0..1 + self.rng.below(4) {
            let flow = self.flow(0);
            if self.rng.one_in(4) {
                program.push_str(&format!("{flow}\n"));
            } else {
                program.push_str(&format!("(guard (raised (#t (note 'caught))) {flow})\n"));
            }
        }
        program.push_str("(list count (length notes))\n");
        program
    }

    fn text(&mut self) -> String {
        let mut program = String::new();
        if !self.rng.one_in(4) {
            program.push_str("(require scheme)\n");
        }
        let mut open = 0usize;
        for _ in 0..8 + self.rng.below(120) {
            let word = *self.rng.pick(&WORDS);
            // Most closing brackets without an opening one are skipped, so that more of the text gets past the reader.
            if word == ")" && open == 0 && !self.rng.one_in(8) {
                continue;
            }
            if word.ends_with('(') {
                open += 1;
            } else if word == ")" {
                open = open.saturating_sub(1);
            }
            program.push_str(word);
            program.push(' ');
        }
        if !self.rng.one_in(6) {
            program.push_str(&")".repeat(open));
        }
        program
    }

    fn mutated(&mut self, corpus: &[String]) -> String {
        let source = if corpus.is_empty() {
            self.control()
        } else {
            self.rng.pick(corpus).clone()
        };
        let mut tokens = tokens(&source);
        for _ in 0..1 + self.rng.below(6) {
            if tokens.is_empty() {
                break;
            }
            let at = self.rng.below(tokens.len());
            let other = self.rng.below(tokens.len());
            match self.rng.below(7) {
                0 => drop(tokens.remove(at)),
                1 => tokens.insert(at, tokens[other].clone()),
                2 => tokens.swap(at, other),
                // An atom takes the place of another atom, so the text still reads.
                3 | 4 => {
                    if is_atom(&tokens[at]) && is_atom(&tokens[other]) {
                        tokens[at] = tokens[other].clone();
                    } else if is_atom(&tokens[at]) {
                        tokens[at] = (*self.rng.pick(&ATOMS)).to_owned();
                    }
                }
                5 => drop(tokens.drain(at..datum_end(&tokens, at))),
                _ => {
                    let copy = tokens[other..datum_end(&tokens, other)].to_vec();
                    tokens.splice(at..at, copy);
                }
            }
        }
        tokens.join(" ")
    }
}
