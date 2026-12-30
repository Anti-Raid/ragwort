//! Helpers for the tests of the checker.

// Each test program uses only some of them.
#![allow(dead_code)]

use ragwort_typechk::check_source;

/// Checks that each program has no type errors.
#[track_caller]
pub fn accepts(sources: &[&str]) {
    for source in sources {
        if let Err(problems) = check_source(source) {
            panic!("rejected:\n{source}\n\n{problems}");
        }
    }
}

/// Checks that each program has an error whose message contains the text next to it.
#[track_caller]
pub fn rejects(cases: &[(&str, &str)]) {
    for (source, message) in cases {
        match check_source(source) {
            Ok(_) => panic!("accepted, but expected `{message}`:\n{source}"),
            Err(problems) => assert!(problems.to_string().contains(message), "expected `{message}`:\n{source}\n\n{problems}"),
        }
    }
}
