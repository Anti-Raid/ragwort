//! Measures what the number of modules given to a builder costs a compile. The program makes `given` modules, then compiles and
//! runs `rounds` times a module that is given all of them and requires only the last one:
//!
//! ```text
//! cargo build --release -p ragwort --example require_bench
//! /usr/bin/time -l target/release/examples/require_bench 100 2000
//! ```
//!
//! Run it with 0 rounds too, and subtract: the setup compiles every given module once.
use std::time::Instant;

use ragwort::{Bundle, EngineOptions, Limits, ModuleBuilder, Ragwort, SCHEME};

fn main() {
    let given: usize = std::env::args().nth(1).map_or(100, |given| given.parse().expect("a number of modules"));
    let rounds: usize = std::env::args().nth(2).map_or(2000, |rounds| rounds.parse().expect("a number of rounds"));
    let bundle = Bundle::build(&[&SCHEME], EngineOptions::DEFAULT).expect("bundle");
    let ragwort = Ragwort::new(bundle, Limits { heap: 64 << 20, fuel: 10_000_000, compile_fuel: 10_000_000, depth: Limits::DEPTH }).expect("runtime");
    let mut modules = Vec::with_capacity(given);
    for index in 0..given.max(1) {
        let builder = ModuleBuilder::new(format!("m{index}")).file("m.rg", "(require scheme) (provide f) (define (f) 1)");
        modules.push(builder.run(&ragwort).expect("a given module").0);
    }
    let last = modules.last().expect("one module").name().to_string();
    let text = format!("(require scheme {last}) (f)");
    let started = Instant::now();
    for _ in 0..rounds {
        let mut builder = ModuleBuilder::new("main").file("main.rg", text.clone());
        for module in &modules {
            builder = builder.require(module);
        }
        builder.run(&ragwort).expect("main");
    }
    if rounds > 0 {
        println!("{given} modules given: {:.1} µs per compile and run", started.elapsed().as_secs_f64() * 1e6 / rounds as f64);
    }
}
