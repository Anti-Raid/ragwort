//! The kernel agrees with what Lean proves about its example programs.

mod common;

use common::programs::{PROGRAMS, Program, empty_kernel};

#[test]
fn the_kernel_agrees_with_lean() {
    let programs = Program::read_all(PROGRAMS).expect("the file is well formed");
    assert!(programs.len() > 200, "the file has too few programs");
    let mut failures = Vec::new();
    for program in &programs {
        if let Err(message) = program.run(&mut empty_kernel()) {
            failures.push(format!("{}: {message}", program.name));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Each part of a program is checked by some rule. So a program with nonsense in one place is always refused.
#[test]
fn each_part_of_a_program_is_checked() {
    let mut checked = 0;
    let mut accepted = Vec::new();
    for program in Program::read_all(PROGRAMS).expect("the file is well formed") {
        for damaged in program.damaged() {
            if let Some(is_accepted) = damaged.is_accepted(&mut empty_kernel()) {
                checked += 1;
                if is_accepted {
                    accepted.push(format!("{}: {}", damaged.name, damaged.show()));
                }
            }
        }
    }
    println!("{checked} damaged programs, {} accepted", accepted.len());
    assert!(accepted.is_empty(), "{} of {checked} damaged programs are accepted:\n{}", accepted.len(), accepted.join("\n"));
    assert!(checked > 4500, "only {checked} programs were damaged");
}
