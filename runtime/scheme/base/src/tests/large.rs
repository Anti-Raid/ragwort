//! Tests of functions so large that the code generator cuts them into several, against the same computation in Rust.

use std::fmt::Write;

use super::*;

/// Every number stays below this.
const MODULUS: i64 = 1_000_003;

/// Keeps a sum below [`MODULUS`].
const MASK: i64 = (1 << 19) - 1;

/// The values computed first, which stay live to the end of the function.
const KEPT: usize = 40;

/// One binding of a generated function, from the values with two earlier numbers.
enum Step {
    Add(usize, usize),
    /// Adds with two intrinsics, which compile without a branch.
    Plain(usize, usize),
    Smaller(usize, usize),
    /// Calls a procedure that the compiler does not know.
    Call(usize, usize),
    /// Reads a pair back that an unknown procedure allocated.
    Pair(usize, usize),
    /// Raises to a guard in the same function if the first value is the smaller one.
    Guard(usize, usize),
    /// Runs one of two lists of steps, each of which gives its last value.
    Branch(usize, usize, [Vec<Step>; 2]),
}

struct Generator {
    state: u64,
    /// The number of kinds of steps to choose from. The first two make no calls.
    kinds: u64,
}

impl Generator {
    fn below(&mut self, limit: u64) -> u64 {
        self.state = self.state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (self.state >> 33) % limit
    }

    /// Picks one of `count` values: one of the first ones or one of the last ones.
    fn operand(&mut self, count: usize) -> usize {
        if self.below(3) == 0 {
            self.below(count.min(KEPT) as u64) as usize
        } else {
            count - 1 - self.below(count.min(8) as u64) as usize
        }
    }

    /// Makes `len` additions that follow `count` values: a single block, long enough to be cut before the jump at its end.
    fn additions(&mut self, count: usize, len: usize) -> Vec<Step> {
        let mut steps = Vec::new();
        for index in 0..len {
            steps.push(Step::Plain(self.operand(count + index), self.operand(count + index)));
        }
        steps
    }

    /// Makes `len` steps that follow `count` values.
    fn steps(&mut self, count: usize, len: usize, nested: bool) -> Vec<Step> {
        let mut steps = Vec::new();
        for index in 0..len {
            let known = count + index;
            let (a, b) = (self.operand(known), self.operand(known));
            if !nested && self.below(20) == 0 {
                steps.push(Step::Branch(a, b, [self.steps(known, 12, true), self.additions(known, 60)]));
                continue;
            }
            steps.push(match self.below(self.kinds) {
                0 => Step::Add(a, b),
                1 => Step::Smaller(a, b),
                2 => Step::Call(a, b),
                3 => Step::Pair(a, b),
                _ => Step::Guard(a, b),
            });
        }
        steps
    }
}

/// Writes `steps` as bindings of a `let*`, numbered from `count`.
fn write_steps(steps: &[Step], count: usize, text: &mut String) {
    for (index, step) in steps.iter().enumerate() {
        write!(text, "(v{} ", count + index).expect("a string takes text");
        match step {
            Step::Add(a, b) => write!(text, "(remainder (+ (* v{a} 3) v{b} 1) {MODULUS})"),
            Step::Plain(a, b) => write!(text, "(rg/intr bitwise-and (rg/intr + v{a} v{b}) {MASK})"),
            Step::Smaller(a, b) => write!(text, "(if (< v{a} v{b}) v{a} v{b})"),
            Step::Call(a, b) => write!(text, "(mix v{a} v{b})"),
            Step::Pair(a, b) => write!(text, "(cdr (pair v{a} v{b}))"),
            Step::Guard(a, b) => write!(text, "(rg/guard e (if (< v{a} v{b}) (raise (mix v{b} v{a})) (mix v{a} v{a})) e)"),
            Step::Branch(a, b, arms) => {
                let inner = count + index;
                write!(text, "(if (< v{a} v{b})").expect("a string takes text");
                for arm in arms {
                    text.push_str(" (let* (");
                    write_steps(arm, inner, text);
                    write!(text, ") v{})", inner + arm.len() - 1).expect("a string takes text");
                }
                write!(text, ")")
            }
        }
        .expect("a string takes text");
        text.push_str(")\n");
    }
}

fn mix(a: i64, b: i64) -> i64 {
    (a * 5 + b + 2) % MODULUS
}

/// Runs `steps` after `values`, adding a value for each.
fn run_steps(steps: &[Step], values: &mut Vec<i64>) {
    for step in steps {
        let value = match step {
            Step::Add(a, b) => (values[*a] * 3 + values[*b] + 1) % MODULUS,
            Step::Plain(a, b) => (values[*a] + values[*b]) & MASK,
            Step::Smaller(a, b) => values[*a].min(values[*b]),
            Step::Call(a, b) => mix(values[*a], values[*b]),
            Step::Pair(_, b) => values[*b],
            Step::Guard(a, b) => {
                if values[*a] < values[*b] {
                    mix(values[*b], values[*a])
                } else {
                    mix(values[*a], values[*a])
                }
            }
            Step::Branch(a, b, arms) => {
                let arm = &arms[usize::from(values[*a] >= values[*b])];
                let mut inner = values.clone();
                run_steps(arm, &mut inner);
                inner[inner.len() - 1]
            }
        };
        values.push(value);
    }
}

/// Runs a loop whose body is `len` generated steps, and compares its result with the same steps in Rust.
fn check_large(seed: u64, kinds: u64, len: usize) {
    let steps = Generator { state: seed, kinds }.steps(1, len, false);
    let mut text = format!(
        "(define mix #f) (set! mix (lambda (a b) (remainder (+ (* a 5) b 2) {MODULUS})))
         (define pair #f) (set! pair (lambda (a b) (cons a b)))
         (define (large round v0) (if (= round 4) v0 (let* ("
    );
    write_steps(&steps, 1, &mut text);
    write!(text, ") (large (+ round 1) (remainder (+ v{len}").expect("a string takes text");
    for kept in 0..KEPT {
        write!(text, " (* v{kept} {})", kept + 1).expect("a string takes text");
    }
    write!(text, ") {MODULUS}))))) (large 0 11)").expect("a string takes text");
    let mut value = 11;
    for _ in 0..4 {
        let mut values = vec![value];
        run_steps(&steps, &mut values);
        value = values[len];
        for (index, kept) in values[..KEPT].iter().enumerate() {
            value += kept * (index as i64 + 1);
        }
        value %= MODULUS;
    }
    assert_eq!(eval_in(&mut arena_of(1 << 27), &text), Ok(Ok(value.to_string())), "seed {seed}, {kinds} kinds of steps");
}

#[test]
fn large_functions_without_calls_compute_the_right_values() {
    for seed in 1..=4 {
        check_large(seed, 2, 120);
    }
}

#[test]
fn large_functions_with_calls_and_guards_compute_the_right_values() {
    for seed in 1..=4 {
        check_large(seed, 5, 120);
    }
}
