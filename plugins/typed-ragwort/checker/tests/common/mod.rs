//! Helpers for the tests of the checker.

// Each test program uses only some of them.
#![allow(dead_code)]

use std::sync::OnceLock;

use ragwort_typechk::elab::{Confirmed, Definitions};
use ragwort_typechk::{Problems, read};

/// Checks `source` with the definition files, which are loaded once.
pub fn confirm(source: &str) -> Result<Confirmed, Problems> {
    static STANDARD: OnceLock<Definitions> = OnceLock::new();
    let definitions = STANDARD.get_or_init(|| Definitions::standard().expect("the definition files"));
    definitions.clone().check_module(&read(source, definitions)?)
}

/// Checks that the kernel confirms each program.
#[track_caller]
pub fn accepts(sources: &[&str]) {
    let mut wrong = String::new();
    for source in sources {
        if let Err(problems) = confirm(source) {
            wrong += &format!("\nrefused:\n{source}\n{problems}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// Checks that each program has an error whose message contains the text next to it.
#[track_caller]
pub fn rejects(cases: &[(&str, &str)]) {
    let mut wrong = String::new();
    for (source, message) in cases {
        match confirm(source) {
            Ok(_) => wrong += &format!("\naccepted, but expected `{message}`:\n{source}\n"),
            Err(problems) if problems.to_string().contains(message) => {}
            Err(problems) => wrong += &format!("\nexpected `{message}`:\n{source}\n{problems}\n"),
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// Checks `source` on a thread with the stack of a main program. An optimized build needs far less.
pub fn on_a_thread(source: String) -> Result<Confirmed, Problems> {
    let thread = std::thread::Builder::new().stack_size(64 << 20).spawn(move || confirm(&source));
    thread.expect("a thread").join().expect("the checker never panics")
}
