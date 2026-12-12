use std::time::Duration;

use ragwort::Limits;

use crate::generate::Generator;
use crate::names::Names;
use crate::rng::Rng;
use crate::run::Runner;
use crate::tokens::{datum_end, tokens};

const LIMITS: Limits = Limits { heap: 16 << 20, fuel: 50_000, cleanup_fuel: 10_000, compile_fuel: 2_000_000, depth: Limits::DEPTH };

#[test]
fn a_seed_gives_the_same_program() {
    let names = Names::scheme();
    for generator in Generator::ALL {
        let first = generator.program(&mut Rng::new(7), &names, &[]);
        assert_eq!(first, generator.program(&mut Rng::new(7), &names, &[]));
        assert_ne!(first, generator.program(&mut Rng::new(8), &names, &[]));
    }
}

#[test]
fn the_tokenizer_keeps_strings_and_characters_whole() {
    let found = tokens("(a \"b ) c\" #\\( 'd) ; e\n[f]");
    assert_eq!(found, ["(", "a", "\"b ) c\"", "#\\(", "'", "d", ")", "[", "f", "]"]);
    assert_eq!(datum_end(&found, 0), 7);
    assert_eq!(datum_end(&found, 4), 6);
    let vector = tokens("(f #(a b) #u8(1) c)");
    assert_eq!(vector, ["(", "f", "#(", "a", "b", ")", "#u8(", "1", ")", "c", ")"]);
    assert_eq!(datum_end(&vector, 2), 6);
}

#[test]
fn the_libraries_give_names() {
    let names = Names::scheme();
    assert!(names.procedures.iter().any(|name| name == "call/cc"));
    assert!(names.procedures.iter().all(|name| !name.starts_with('%')));
    assert!(names.primitives.contains(&("make-coroutine".to_owned(), 1)));
}

/// The generators name only what exists: a program that does not compile tests little.
#[test]
fn programs_of_calls_and_control_compile() {
    let names = Names::scheme();
    let runner = Runner::new(LIMITS, Duration::from_secs(30));
    for generator in [Generator::Calls, Generator::Control] {
        for seed in 0..40 {
            let text = generator.program(&mut Rng::new(seed), &names, &[]);
            let report = runner.run(&text);
            assert_ne!(report.ending, "compile error", "seed {seed}, generator {}: {}\n{text}", generator.name(), report.detail);
            assert_eq!(report.finding, None, "seed {seed}, generator {}:\n{text}", generator.name());
        }
    }
}

#[test]
fn every_generator_runs_within_the_rules() {
    let names = Names::scheme();
    let runner = Runner::new(LIMITS, Duration::from_secs(30));
    for generator in [Generator::Text, Generator::Mutate] {
        for seed in 0..40 {
            let text = generator.program(&mut Rng::new(seed), &names, &[]);
            assert_eq!(runner.run(&text).finding, None, "seed {seed}, generator {}:\n{text}", generator.name());
        }
    }
}
