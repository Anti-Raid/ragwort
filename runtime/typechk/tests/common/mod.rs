//! Helpers for the tests of the checker.

// Each test program uses only some of them.
#![allow(dead_code)]

use ragwort_typechk::{check_source, elaborate_source};

/// Checks that the elaborator and the kernel agree with the checker about a program, unless it has something that they do not support yet.
#[track_caller]
pub fn compare(source: &str) {
    let checked = check_source(source);
    match (elaborate_source(source), checked) {
        (Ok(_), Ok(_)) => {}
        // The checker asks for a type here that the elaborator finds.
        (Ok(_), Err(problems)) if problems.to_string().contains("the result type of loop") => {}
        (Ok(_), Err(problems)) => panic!("the kernel accepts what the checker rejects:\n{source}\n\n{problems}"),
        (Err(problems), checked) => {
            let text = problems.to_string();
            assert!(!text.contains("internal error"), "the kernel refuses what the elaborator wrote:\n{source}\n\n{text}");
            if checked.is_ok() {
                assert!(text.contains("not supported yet"), "only the elaborator rejects this:\n{source}\n\n{text}");
            }
        }
    }
}

/// Checks that each program has no type errors.
#[track_caller]
pub fn accepts(sources: &[&str]) {
    for source in sources {
        if let Err(problems) = check_source(source) {
            panic!("rejected:\n{source}\n\n{problems}");
        }
        compare(source);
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
        compare(source);
    }
}
