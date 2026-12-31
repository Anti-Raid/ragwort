//! Several accesses to the fields of the same tables in one function, on both tiers. Compiled code reuses fields that it knows and checks a table once for several
//! accesses; bytecode does neither.

use super::*;
use super::lite::{LITE, lite_arena, on_both, written};
use ragwort::host::CompilerOptions;

/// A write is seen by later reads of the same table under any name, and by no others.
#[test]
fn a_write_is_seen_through_every_name_of_the_table() {
    let text = "(define f #f)
        (set! f (lambda (t u) (let ((before (list t.a u.a t.b))) (set! t.a (+ t.a 10)) (let ((between (list t.a u.a t.b u.b))) (set! u.b 'new) (list before between t.a u.a t.b u.b)))))
        (define (point) {'a 1 'b 2})
        (let ((same (point))) (list (f same same) (f (point) (point))))";
    assert_eq!(on_both(text), "(((1 1 2) (11 11 2 2) 11 11 new new) ((1 1 2) (11 1 2 2) 11 1 2 new))");
}

/// A write that adds a key gives a table another shape, and can move its values.
#[test]
fn a_table_that_gets_a_key_is_checked_again() {
    let text = "(define f #f)
        (set! f (lambda (t u) (let ((a t.a) (b u.b)) (set! t.c 3) (set! u.d 4) (let ((again (list t.a t.b u.a u.b))) (set! t.a 'x) (list a b again t.a t.b t.c t.d u.a u.d)))))
        (define (point) {'a 1 'b 2})
        (let ((same (point))) (list (f same same) (f (point) (point)) (f (point) (point))))";
    assert_eq!(on_both(text), "((1 2 (1 2 1 2) x 2 3 4 x 4) (1 2 (1 2 1 2) x 2 3 #nil 1 4) (1 2 (1 2 1 2) x 2 3 #nil 1 4))");
}

/// Other code can do anything to a table: a call, a guard's body that raises, and a write to a key that is known only at run time.
#[test]
fn what_other_code_did_to_a_table_is_seen() {
    let text = "(define call #f) (set! call (lambda (f t) (f t)))
        (define f #f)
        (set! f (lambda (t g key)
          (let ((a t.a))
            (call g t)
            (let ((b t.a))
              (table-set! t key 'keyed)
              (let ((c t.a))
                (guard (e (#t (set! t.b (list 'after t.a)))) (set! t.a 'inside) (call car 5))
                (list a b c t.a t.b))))))
        (list (f {'a 1 'b 2} (lambda (t) (set! t.a 'called)) 'a)
              (f {'a 1 'b 2} (lambda (t) (table-delete! t 'a)) 'z)
              (f {'a 1 'b 2} (lambda (t) (table-clear! t)) 'b))";
    assert_eq!(on_both(text), "((1 called keyed inside (after inside)) (1 #nil #nil inside (after inside)) (1 #nil #nil inside (after inside)))");
}

/// A default matters only while the table lacks the field, so a read with another one is a read of its own.
#[test]
fn a_read_with_another_default_is_not_reused() {
    let text = "(define f #f)
        (set! f (lambda (t) (let ((first (list (table-ref t 'a 1) (table-ref t 'a 2) t.a (table-ref t 'a 1)))) (set! t.a #nil) (list first (table-ref t 'a 1) t.a))))
        (list (f {'b 1}) (f {'a 'here}))";
    assert_eq!(on_both(text), "(((1 2 #nil 1) #nil #nil) ((here here here here) #nil #nil))");
}

/// A frozen table, one with a read-only key and a strict one raise for the same access on both tiers, also after other accesses to the table.
#[test]
fn accesses_that_fail_still_fail_after_others() {
    let text = "(define f #f)
        (set! f (lambda (t) (let ((sum (+ t.a t.b))) (set! t.a 5) (set! t.b 6) (list sum t.a t.b))))
        (define g #f)
        (set! g (lambda (t) (list t.a t.b t.c)))
        (define (try f t) (guard (e (#t (list (error-object-message e) t))) (f t)))
        (list (try f {'a 1 'b 2}) (try f (table-freeze! {'a 1 'b 2})) (try f (table-freeze! {'a 1 'b 2} 'b)) (try g (table-strict! {'a 1 'b 2})) (try g 5))";
    on_both(text);
}

/// The values of a table with more keys than a compact one holds are in another object.
#[test]
fn the_fields_of_a_large_table_are_read_and_written() {
    let mut fields = String::new();
    for field in 0..20 {
        fields.push_str(&format!(" 'f{field} {field}"));
    }
    let text = format!(
        "(define f #f)
         (set! f (lambda (t) (set! t.f3 (list t.f3 t.f19)) (set! t.f19 (list t.f0)) (rg/intr collect car (list 1)) (list t.f3 t.f19 t.f0 t.f18)))
         (define t {{{fields}}})
         (list (f t) (f t))"
    );
    on_both(&text.replace("(rg/intr collect car (list 1)) ", ""));
}

/// Runs `body`, which changes `t` or `u` only if `flag` is true. It runs without the change first, so its later accesses expect the tables as they were. The
/// tables have up to 18 fields, since the values of a table can move when it gets one more. Each is made by a literal and field by field, which keeps the values in
/// different objects.
fn change_on_some_calls(body: &str) {
    let mut runs = String::new();
    for fields in [2, 3, 4, 5, 8, 9, 15, 16, 17, 18] {
        let mut table = String::from("'a 1 'b 2");
        let mut writes = String::from("(set! t.a 1) (set! t.b 2)");
        for field in 2..fields {
            table.push_str(&format!(" 'f{field} {field}"));
            writes.push_str(&format!(" (set! t.f{field} {field})"));
        }
        for make in [format!("{{{table}}}"), format!("(let ((t {{}})) {writes} t)")] {
            runs.push_str(&format!(
                " (let ((make (lambda () {make})))
                    (run make #f) (run make #f) (let ((changed (run make #t))) (list changed (run make #f) (run make #t))))"
            ));
        }
    }
    on_both(&format!(
        "(define f #f)
         (set! f (lambda (t u flag) {body}))
         (define (run make flag)
           (let ((same (make)) (first (make)) (second (make)))
             (let ((one (f same same flag)) (two (f first second flag)))
               (list one same two first second (map table-length (list same first second))))))
         (list {runs})"
    ));
}

#[test]
fn a_table_that_changes_on_some_calls_is_checked_again() {
    // The table that gets the key is the one that is used after it, or has another name.
    change_on_some_calls("(let ((a t.a)) (if flag (set! t.new 1) #f) (set! t.b (list a)) (list t.a t.b))");
    change_on_some_calls("(let ((a t.a) (b u.a)) (if flag (set! u.new 1) #f) (set! t.b (list a b)) (list t.a t.b u.a u.b))");
    change_on_some_calls("(let ((a t.a)) (if flag (table-delete! t 'b) #f) (list a t.b (table-ref t 'b 'none)))");
    change_on_some_calls("(let ((a t.a)) (if flag (table-delete! t 'b) #f) (set! t.b 'again) (list a t.a t.b))");
    change_on_some_calls("(let ((a t.a)) (if flag (table-clear! u) #f) (set! t.b 'again) (list a t.a t.b u.b))");
    // Another call deleted the field.
    change_on_some_calls("(set! t.b t.a) (if flag (table-delete! t 'b) #f) (set! t.a 'again) (set! t.b 'new) (list t.a t.b)");
}

/// Only one way into the code after a branch has checked `t`, and the other one has checked `u`.
#[test]
fn a_table_that_one_branch_checked_is_checked_again() {
    change_on_some_calls("(let ((a (if flag t.a u.a))) (set! t.b 'first) (set! u.a 'second) (list a t.a t.b u.a u.b))");
    change_on_some_calls("(let ((a (if flag (list t.a) 'none))) (list a t.b u.b))");
}

/// The body of a guard has put back what a field held, but only if it did not raise before.
#[test]
fn a_handler_sees_what_the_body_wrote() {
    let text = "(define f #f)
        (set! f (lambda (t x) (set! t.a 7) (guard (e (#t (list 'caught t.a))) (set! t.a 'inside) (let ((first (car x))) (set! t.a 7) (list first t.a)))))
        (list (f {'a 1} (list 1)) (f {'a 1} 5) (f {'a 1} (list 2)) (f {'a 1} 5))";
    assert_eq!(on_both(text), "((1 7) (caught inside) (2 7) (caught inside))");
}

/// Makes programs that read and write the fields of two tables, which can be the same one.
struct Programs {
    state: u64,
    /// The next item of the log.
    notes: u32,
}

impl Programs {
    /// The items of the log, which a program can write over.
    const LOG: u32 = 48;

    fn roll(&mut self, sides: u64) -> u64 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state >> 11) % sides
    }

    fn table(&mut self) -> &'static str {
        ["t", "u"][self.roll(2) as usize]
    }

    fn field(&mut self) -> &'static str {
        // The last two are not in every table.
        ["a", "b", "c", "a", "b", "k", "z"][self.roll(7) as usize]
    }

    fn read(&mut self) -> String {
        let (table, field) = (self.table(), self.field());
        match self.roll(8) {
            0 => format!("(table-ref {table} '{field} 'none)"),
            1 => format!("{table}.n.{field}"),
            _ => format!("{table}.{field}"),
        }
    }

    fn value(&mut self) -> String {
        match self.roll(5) {
            0 | 1 => self.roll(100).to_string(),
            2 => format!("(list {})", self.roll(100)),
            3 => "\"a text that is an object\"".to_string(),
            _ => self.read(),
        }
    }

    fn statements(&mut self, depth: u32) -> String {
        let count = 2 + self.roll(5);
        let mut text = String::new();
        for _ in 0..count {
            text.push(' ');
            text.push_str(&self.statement(depth));
        }
        text
    }

    fn statement(&mut self, depth: u32) -> String {
        let (table, field) = (self.table(), self.field());
        let kind = self.roll(20);
        if depth > 0 && kind < 4 {
            let test = self.read();
            let (first, second) = (self.statements(depth - 1), self.statements(depth - 1));
            return match kind {
                0 => format!("(let loop{depth} ((i 0)) (if (< i 3) (begin{first} (loop{depth} (+ i 1))) #f))"),
                1 => format!("(guard (e (#t{second})){first} (if (pair? {test}) (raise 'out) #f))"),
                _ => format!("(if (pair? {test}) (begin{first}) (begin{second}))"),
            };
        }
        match kind {
            4 => format!("(poke {table})"),
            5 => format!("(table-set! {table} key {})", self.value()),
            6 => format!("(table-delete! {table} '{field})"),
            7..=11 => format!("(set! {table}.{field} {})", self.value()),
            _ => {
                self.notes = (self.notes + 1) % Self::LOG;
                let read = self.read();
                format!("(vector-set! log {} {read})", self.notes)
            }
        }
    }

    /// Returns a module that runs a program on tables of several kinds. A table can be frozen on the way, so a run can end with an error.
    fn program(&mut self) -> String {
        let body = self.statements(3);
        let mut function = format!("(lambda (t u key){body})");
        if self.roll(3) == 0 {
            function = format!("(lambda (t u key) ((id (lambda (){body}))))");
        }
        let poke = [
            "(set! t.k 'poked)",
            "(set! t.new 'poked)",
            "(table-delete! t 'a)",
            "(begin (set! t.b 'poked) (table-freeze! t))",
            "(table-clear! t)",
            "(table-freeze! t 'a)",
        ][self.roll(6) as usize];
        format!(
            "(define id #f) (set! id (lambda (x) x))
             (define pokes 0)
             (define poke #f)
             (set! poke (lambda (t) (set! pokes (+ pokes 1)) (if (and (= (bitwise-and pokes 3) 0) (table-has? t 'a)) {poke} (set! t.c pokes))))
             (define log (make-vector {log} #f))
             (define run #f)
             (set! run {function})
             (define (inner) {{'a 1 'b (list 2)}})
             (define (compact) {{'a 1 'b (list 2) 'c 3 'n (inner)}})
             (define (other) {{'c 1 'n (inner) 'b (list 2) 'a 3 'k 5}})
             (define (built) (let ((t {{}})) (set! t.b 1) (set! t.a (list 2)) (set! t.n (inner)) t))
             (define (mapped) (let ((t (compact))) (table-set! t 7 8) t))
             (define (large) (let ((t (compact))) (for-each (lambda (key) (table-set! t key 0)) '(q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 r0 r1 r2 r3 r4 r5 r6)) t))
             (define (all t u key)
               (vector-fill log)
               (let ((ended (guard (e (#t (if (error-object? e) (error-object-message e) e))) (run t u key) 'done)))
                 (list ended (vector->list log) t u)))
             (define (vector-fill v) (let loop ((i 0)) (if (< i (vector-length v)) (begin (vector-set! v i #f) (loop (+ i 1))) #f)))
             (define same (compact))
             (list (all same same 'a) (all (compact) (compact) 'b) (all (compact) (other) 'z) (all (built) (compact) 'a) (all (mapped) (built) 'b) (all (large) (other) 'k)
                   (all (other) (large) 'a) (all (compact) (built) 'c))",
            log = Self::LOG,
        )
    }
}

#[test]
fn random_accesses_give_the_same_on_both_tiers() {
    const PROGRAMS: u64 = 60;
    let (mut lite, mut full) = (lite_arena(1 << 25), arena());
    let mut done = 0;
    for seed in 1..=PROGRAMS {
        let text = Programs { state: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), notes: 0 }.program();
        let name = format!("program{seed}");
        let expected = written(&mut lite, &name, &text, &LITE);
        assert_eq!(written(&mut full, &name, &text, &CompilerOptions::DEFAULT), expected, "seed {seed}: {text}");
        done += expected.matches("(done ").count();
    }
    assert!(done as u64 > 2 * PROGRAMS, "only {done} runs came to their end");
}
