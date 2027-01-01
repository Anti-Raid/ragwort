//! Collections while compiled code runs. Compiled code holds values in Wasm locals, which no collection sees,
//! so it keeps the live ones below `sp` around each call that may collect (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18). Each program holds a
//! value across such calls, with a weak reference to it, and checks that the value was not freed.

use super::support::Loader;

/// The arena of each run: far less than the programs allocate.
const HEAP: u32 = 8 << 20;

/// A procedure that makes `rounds` lists of 2048 pairs that it does not keep. It is read from a vector, so the compiler does not
/// know what the program calls.
const CHURN: &str = "(define churn (rg/intr vector (lambda (rounds)
           (rg/loop round ((left rounds))
             (if (rg/intr = left 0)
                 (rg/break round 0)
                 (begin (rg/loop pair ((i 0) (list '())) (if (rg/intr = i 2048) (rg/break pair 0) (rg/continue pair (rg/intr + i 1) (rg/intr cons i list))))
                        (rg/continue round (rg/intr - left 1))))))))";

/// Runs every form of `source` in an arena of [`HEAP`] bytes, and returns the last form's result, a fixnum. `seed` is a variable
/// that the program assigns, so the compiler folds no pair of it into a constant, which no collection would free.
fn run(source: &str) -> i64 {
    Loader::bare(HEAP).number(source)
}

/// The result of a program that checks its kept value `keep`, through its weak reference `w`, and the garbage that the weak
/// reference `g` names: 1 if `keep` is alive and the garbage was freed, 2 if `keep` was freed, 3 if nothing collected.
const VERDICT: &str = "(if (rg/intr eq? (rg/intr weak/upgrade w) keep)
                           (if (rg/intr eq? (rg/intr weak/upgrade g) #nil) 1 3)
                           2)";

/// Nothing but the call holds the procedure while the list of its rest parameter is made. Each one is made between two vectors that are garbage, so that it shares no
/// line of memory with something that is alive. Only a stress build made with `RAGWORT_STRESS_INLINE` can fail here. The loop allocates little else than the lists, so
/// that many collections start while one is made.
#[test]
fn a_procedure_lives_while_its_rest_list_is_made() {
    let source = "(require scheme)
        (define made (make-vector 3000 #f))
        (define make #f)
        (set! make (lambda (n) (let ((held (list n))) (lambda (first . rest) (if (= (length rest) 5) (- (car held) first) 1)))))
        (define (fill i) (if (< i 3000) (begin (make-vector 64 0) (vector-set! made i (make i)) (make-vector 64 0) (fill (+ i 1))) #f))
        (define (take i) (let ((f (vector-ref made i))) (vector-set! made i #f) f))
        (define (go i wrong) (if (= i 3000) wrong (go (+ i 1) (if (eq? ((take i) i 1 2 3 4 5) 0) wrong (+ wrong 1)))))
        (define (rounds n wrong) (if (= n 0) wrong (begin (fill 0) (rounds (- n 1) (+ wrong (go 0 0))))))
        (rounds 3 0)";
    assert_eq!(Loader::scheme(HEAP).number(source), 0);
}

#[test]
fn a_call_that_allocates_past_the_arena_collects() {
    // About 64 MiB of pairs in an arena of 8 MiB: the call collects many times, and the value live across it stays.
    // `g` comes first; `a_call_record_keeps_no_stale_value_in_its_marks_slot` makes it last.
    let source = format!(
        "{CHURN}
         (define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((g (rg/intr make-weak (rg/intr cons seed 4)))
                  (keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep)))
             ((rg/intr vector-ref churn 0) 1000)
             {VERDICT}))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn a_call_record_keeps_no_stale_value_in_its_marks_slot() {
    // `g` is made last, by the runtime call just before the call, so its pair may be left at `sp` where the call stop's
    // record writes its header. The record writes its marks slot, so no stale pair stays there.
    let source = format!(
        "{CHURN}
         (define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep))
                  (g (rg/intr make-weak (rg/intr cons seed 4))))
             ((rg/intr vector-ref churn 0) 1000)
             {VERDICT}))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn values_live_across_allocating_intrinsics_survive_collections() {
    // One region with no charge between the calls, so nothing pauses: every collection here runs in a
    // call of an intrinsic, and only the values kept below `sp` keep `keep`, `w` and `g`.
    let mut lets = String::new();
    for index in 0..8 {
        lets.push_str(&format!("(s{index} (rg/intr string-length (rg/intr make-string 2000000 #\\a)))\n"));
    }
    let source = format!(
        "(define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep))
                  (g (rg/intr make-weak (rg/intr cons seed 4)))
                  {lets})
             (if (rg/intr = (rg/intr + s0 s7) 4000000) {VERDICT} 4)))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn large_vectors_made_in_one_region_are_freed() {
    // A hundred vectors of 160 KB, about 16 MB, in one region of an arena of 8 MiB: the vectors that nothing holds are
    // freed by collections inside the run, and `keep` stays.
    let mut lets = String::new();
    for index in 0..100 {
        lets.push_str(&format!("(v{index} (rg/intr vector-length (rg/intr make-vector 20000 0)))\n"));
    }
    let source = format!(
        "(define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep))
                  (g (rg/intr make-weak (rg/intr cons seed 4)))
                  {lets})
             (if (rg/intr = (rg/intr + v0 v99) 40000) {VERDICT} 4)))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn a_long_allocating_loop_keeps_the_values_it_carries() {
    // Each round makes two strings of 1 MB and conses a fixnum onto `acc`: the list and `keep` live across every call.
    let source = "(define seed 0)
                  (set! seed 1)
                  (define (probe n)
                    (let* ((keep (rg/intr cons seed 2))
                           (w (rg/intr make-weak keep)))
                      (rg/loop l ((i 0) (acc '()))
                        (if (rg/intr = i n)
                            (rg/break l
                              (if (rg/intr eq? (rg/intr weak/upgrade w) keep)
                                  (rg/loop s ((xs acc) (total 0))
                                    (if (rg/intr null? xs)
                                        (rg/break s total)
                                        (rg/continue s (rg/intr cdr xs) (rg/intr + total (rg/intr car xs)))))
                                  -1))
                            (let* ((a (rg/intr string-length (rg/intr make-string 1000000 #\\a)))
                                   (b (rg/intr string-length (rg/intr make-string 1000000 #\\b))))
                              (rg/continue l (rg/intr + i 1) (rg/intr cons (rg/intr - (rg/intr + a i) b) acc)))))))
                  (probe 60)";
    // The sum of 0 .. 59.
    assert_eq!(run(source), 1770);
}

#[test]
fn values_live_across_inline_vectors_and_typed_tables_survive_their_slow_paths() {
    // One region with no charge, so nothing pauses. The objects use up the room for inline allocation several times, and the
    // runtime then makes one of them. In a stress build that call collects, and only the values kept below `sp` keep `keep`, `w`
    // and `g`. The strings at the end make every build collect.
    for made in ["(rg/intr vector i i i i i i i i i i i i i i i i)", "(point i i i i i i i i i i i i i i i i)"] {
        let mut lets = String::new();
        let objects = format!("(set! sink {made})\n").repeat(100);
        for index in 0..8 {
            lets.push_str(&format!("(s{index} (rg/intr string-length (rg/intr make-string 2000000 #\\a)))\n"));
        }
        let source = format!(
            "(define-table-type point (a b c d e f g h i j k l m n o p))
             (define seed 0)
             (set! seed 1)
             (define sink #f)
             (define (probe i)
               (let* ((keep (rg/intr cons seed 2))
                      (w (rg/intr make-weak keep))
                      (g (rg/intr make-weak (rg/intr cons seed 4)))
                      (made (begin {objects} 0))
                      {lets})
                 (if (rg/intr = (rg/intr + s0 s7) 4000000) {VERDICT} 4)))
             (probe 7)"
        );
        assert_eq!(run(&source), 1, "{made}");
    }
}

#[test]
fn values_live_across_inline_pairs_and_closures_survive_their_slow_paths() {
    // As above: the objects use up the room for inline allocation, and in a stress build the call that makes the next one collects.
    for (made, count) in [("(rg/intr cons i i)", 1500), ("(lambda () (rg/intr vector i a b c d e f))", 300)] {
        let mut lets = String::new();
        let objects = format!("(set! sink {made})\n").repeat(count);
        for index in 0..8 {
            lets.push_str(&format!("(s{index} (rg/intr string-length (rg/intr make-string 2000000 #\\a)))\n"));
        }
        let source = format!(
            "(define seed 0)
             (set! seed 1)
             (define sink #f)
             (define (probe i a b c d e f)
               (let* ((keep (rg/intr cons seed 2))
                      (w (rg/intr make-weak keep))
                      (g (rg/intr make-weak (rg/intr cons seed 4)))
                      (made (begin {objects} 0))
                      {lets})
                 (if (rg/intr = (rg/intr + s0 s7) 4000000) {VERDICT} 4)))
             (probe 7 1 2 3 4 5 6)"
        );
        assert_eq!(run(&source), 1, "{made}");
    }
}

#[test]
fn a_loop_pauses_and_goes_on_with_any_number_of_live_values() {
    // The loop runs for several slices of work. A pause of up to 32 live values goes through a helper of the module.
    for count in [1, 2, 20, 29, 30, 31, 32, 33, 40] {
        let (mut binds, mut nexts, mut sum) = (String::new(), String::new(), String::from("0"));
        for index in 0..count {
            binds.push_str(&format!(" (v{index} {index})"));
            nexts.push_str(&format!(" (rg/intr + v{index} {index})"));
            sum = format!("(rg/intr + {sum} (rg/intr * {} v{index}))", index + 1);
        }
        let source = format!(
            "(define (probe n)
               (rg/loop l ((i 0){binds})
                 (if (rg/intr = i n)
                     (rg/break l {sum})
                     (rg/continue l (rg/intr + i 1){nexts}))))
             (probe 200000)"
        );
        let mut expected = 0;
        for index in 0..count {
            expected += (index + 1) * index * 200_001;
        }
        assert_eq!(run(&source), expected, "{count} values");
    }
}

#[test]
fn a_call_of_any_procedure_gets_every_argument_whatever_their_number() {
    // The compiler does not know the callees, and only the first takes a call with no helper.
    for count in [0, 1, 2, 7, 8, 9, 30, 31, 32, 40] {
        let (mut names, mut arguments, mut sum) = (String::new(), String::new(), String::from("0"));
        let mut expected = 0;
        for index in 1..=count {
            names.push_str(&format!(" a{index}"));
            arguments.push_str(&format!(" {index}"));
            sum = format!("(rg/intr + {sum} (rg/intr * {index} a{index}))");
            expected += index * index;
        }
        let mut with_rest = String::from("rest");
        if count > 0 {
            with_rest = format!("({names} . rest)");
        }
        let source = format!(
            "(define procedures (rg/intr vector
               (lambda ({names}) {sum})
               (case-lambda (({names}) {sum}) ((z{names}) -1))
               (lambda {with_rest} (if (rg/intr null? rest) {sum} -1))))
             (define (call index) ((rg/intr vector-ref procedures index){arguments}))
             (rg/intr + (call 0) (rg/intr + (call 1) (call 2)))"
        );
        assert_eq!(run(&source), 3 * expected, "{count} arguments");
    }
}

#[test]
fn every_value_live_across_a_slow_path_survives_it_whatever_their_number() {
    // Slow paths of up to 32 values go through a function that the module shares, and larger ones push their values in place.
    // Each of the pairs is live across every addition to the bignum. The 40 sums take 20 MiB, and no loop pauses between them, so
    // the collections run inside the additions.
    let mut additions = String::new();
    for number in 1..=40 {
        additions.push_str(&format!("(set! sum (rg/intr + seed {number})) "));
    }
    for pairs in [1, 5, 27, 28, 29, 30, 31, 32, 33, 40] {
        let (mut binds, mut weak, mut checks) = (String::new(), String::new(), String::from("0"));
        for index in 0..pairs {
            binds.push_str(&format!("(k{index} (rg/intr cons seed {index})) "));
            weak.push_str(&format!(" (rg/intr make-weak k{index})"));
            checks = format!("(rg/intr + {checks} (if (rg/intr eq? (rg/intr weak/upgrade (rg/intr vector-ref ws {index})) k{index}) 1 0))");
        }
        let source = format!(
            "(define seed 0)
             (define sum 0)
             (set! seed (rg/intr expt 2 4194304))
             (define (probe)
               (let* ({binds} (ws (rg/intr vector{weak})))
                 {additions}
                 {checks}))
             (probe)"
        );
        assert_eq!(run(&source), pairs, "{pairs} pairs");
    }
}

/// Strings of over 512 bytes are outside the arena. Memory that strings of one size used serves those of the next size.
#[test]
fn a_program_can_use_strings_of_one_size_after_another() {
    let source = "(require scheme)
        (define (fill size count)
          (let loop ((i 0) (all '()))
            (if (< i count) (loop (+ i 1) (cons (string-append (make-string size #\\a) \"b\") all)) (length all))))
        (define (go size rounds)
          (if (< size 1100) (begin (fill size (quotient 9000000 size)) (go (+ size 48) (+ rounds 1))) rounds))
        (go 515 0)";
    assert_eq!(Loader::scheme(48 << 20).number(source), 13);
}

#[test]
fn garbage_never_makes_a_large_string_run_out_of_memory() {
    // Small garbage goes unnoticed by the check before a call, so the large string is what finds the arena full.
    for vectors in [0, 100, 250, 1000] {
        let garbage = "(set! sink (rg/intr vector i i i i i i i i i i i i i i i i))\n".repeat(vectors);
        let mut lets = String::new();
        for index in 0..8 {
            lets.push_str(&format!("(s{index} (rg/intr string-length (rg/intr make-string 2000000 #\\a)))\n"));
        }
        let source = format!(
            "(define sink #f)
             (define (probe i)
               (let* ((made (begin {garbage} 0))
                      {lets})
                 (rg/intr + s0 s7)))
             (probe 7)"
        );
        assert_eq!(run(&source), 4_000_000, "{vectors} vectors");
    }
}
