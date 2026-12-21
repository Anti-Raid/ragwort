//! Benchmarks bignum arithmetic through the generic layer, from numbers just past the fixnum range to numbers of thousands of digits.

use std::hint::black_box;
use std::time::Instant;

use ragwort_common_types::gc::Arena;
use ragwort_common_types::num::{Integer, Ints, Nums};

fn big<'gc>(h: &Nums<'_, 'gc>, base: i64, e: u64) -> Integer<'gc> {
    Ints(h).expt(Ints(h).from_i64(base).expect("alloc"), e).expect("alloc")
}

/// Runs `n` operations in steps of `batch` operations. Each call of `f` performs one step. A minor
/// collection runs between steps.
fn run(arena: &mut Arena, n: usize, batch: usize, f: impl Fn(&Nums<'_, '_>, usize)) {
    for _ in 0..n / batch {
        arena.mutate(|mc| f(&Nums::new(mc), batch));
        arena.collect_minor();
    }
}

fn main() {
    /// Records the time since `start` as a run of `name`, keeping the best of its runs.
    fn record(best: &mut Vec<(&'static str, f64)>, name: &'static str, start: Instant) {
        let ms = start.elapsed().as_secs_f64() * 1e3;
        match best.iter_mut().find(|(n, _)| *n == name) {
            Some((_, b)) => *b = b.min(ms),
            None => best.push((name, ms)),
        }
    }
    let mut arena = Arena::new(256 << 20, 0);
    let mut best: Vec<(&str, f64)> = Vec::new();
    for _ in 0..5 {
        let start = Instant::now();
        run(&mut arena, 5_000_000, 50_000, |h, n| {
            let x = big(h, 2, 100);
            (0..n).for_each(|_| _ = black_box(Ints(h).add(black_box(x), black_box(x)).expect("add")));
        });
        record(&mut best, "2-digit add x 5M", start);
        let start = Instant::now();
        run(&mut arena, 5_000_000, 50_000, |h, n| {
            let x = big(h, 3, 70);
            (0..n).for_each(|_| _ = black_box(Ints(h).mul(black_box(x), black_box(x)).expect("mul")));
        });
        record(&mut best, "2-digit mul to 4 x 5M", start);
        let start = Instant::now();
        run(&mut arena, 50_000, 1_000, |h, n| {
            let x = big(h, 7, 1400);
            (0..n).for_each(|_| _ = black_box(Ints(h).mul(black_box(x), black_box(x)).expect("mul")));
        });
        record(&mut best, "64-digit mul x 50K", start);
        let start = Instant::now();
        run(&mut arena, 200_000, 2_000, |h, n| {
            let x = big(h, 3, 40_000);
            (0..n).for_each(|_| _ = black_box(Ints(h).add(black_box(x), black_box(x)).expect("add")));
        });
        record(&mut best, "1000-digit add x 200K", start);
        let start = Instant::now();
        run(&mut arena, 500, 50, |h, n| {
            let x = big(h, 3, 40_000);
            (0..n).for_each(|_| _ = black_box(Ints(h).mul(black_box(x), black_box(x)).expect("mul")));
        });
        record(&mut best, "1000-digit mul x 500", start);
        let start = Instant::now();
        run(&mut arena, 5_000, 250, |h, n| {
            let (x, y) = (big(h, 3, 20_000), big(h, 5, 6_900));
            (0..n).for_each(|_| _ = black_box(Ints(h).quotient_remainder(black_box(x), black_box(y)).expect("divide")));
        });
        record(&mut best, "500 by 250 digit divide x 5K", start);
        let start = Instant::now();
        {
            let text = "1234567890".repeat(300);
            run(&mut arena, 500, 50, |h, n| {
                for _ in 0..n {
                    let x = Ints(h).parse(black_box(text.as_bytes()), 10, false).expect("alloc").expect("parse");
                    black_box(Ints(h).to_string(x, 10).expect("print"));
                }
            });
        }
        record(&mut best, "3000-char parse + print x 500", start);
        let start = Instant::now();
        run(&mut arena, 500, 50, |h, n| (0..n).for_each(|_| _ = black_box(big(h, 3, 20_000))));
        record(&mut best, "3^20000 x 500", start);
    }
    for (name, ms) in best {
        println!("{name:40} {ms:>8.2} ms");
    }
}
