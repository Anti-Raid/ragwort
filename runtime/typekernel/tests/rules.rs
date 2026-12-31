//! The rules of the kernel are those of the Lean proofs.

use std::collections::BTreeSet;

use ragwort_typekernel::{NOT_NEEDED, Rule};

const LEAN: &str = include_str!("../../../proofs/typekernel/Typekernel/TypedEquality.lean");
const LEAN_HELPERS: &str = include_str!("../../../proofs/typekernel/Typekernel/Rules.lean");
const CHECK: &str = concat!(include_str!("../src/check.rs"), include_str!("../src/program.rs"), include_str!("../src/widen.rs"), include_str!("../src/declare.rs"));

/// The relations that have the rules, and what their names start with here.
const RELATIONS: &[(&str, &str, &str)] = &[
    (LEAN, "Ok", ""),
    (LEAN, "ParamsOk", "params"),
    (LEAN, "CtorOk", "ctor"),
    (LEAN, "FieldsOk", "fields"),
    (LEAN, "Recursive", "recursive"),
    (LEAN_HELPERS, "Covariant", "covariant"),
    (LEAN_HELPERS, "CovariantFields", "covariantFields"),
    (LEAN_HELPERS, "CovariantCtor", "covariantCtor"),
];

/// The names of all rules in Lean.
fn lean_rules() -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for (file, relation, prefix) in RELATIONS {
        let start = file.find(&format!("inductive {relation} ")).expect("Lean has this relation");
        // The rules end with the first line that belongs to something else.
        for line in file[start..].lines().skip(1) {
            if line.starts_with("/-") || line.starts_with("def ") || line.starts_with("inductive ") {
                break;
            }
            if let Some(rest) = line.strip_prefix("  | ") {
                let name: String = rest.chars().take_while(|character| character.is_alphanumeric()).collect();
                if prefix.is_empty() {
                    names.insert(name);
                } else {
                    let (first, rest) = name.split_at(1);
                    names.insert(format!("{prefix}{}{rest}", first.to_uppercase()));
                }
            }
        }
    }
    names
}

/// The relations that a Lean file defines.
fn relations(file: &str) -> Vec<&str> {
    let mut found = Vec::new();
    for line in file.lines() {
        if let Some(rest) = line.strip_prefix("inductive ") {
            found.extend(rest.split_whitespace().next());
        }
    }
    found
}

/// All relations in the Lean files are either read above or have a reason not to be.
#[test]
fn no_relation_is_forgotten() {
    // `Judg` lists the forms of judgments and has no rules.
    assert_eq!(relations(LEAN), ["Judg", "Ok", "Recursive", "FieldsOk", "CtorOk", "ParamsOk"]);
    let helpers = [
        // These say what another definition computes: the kernel has a function for each one, or none is needed.
        "Place", "Computes", "Narrows", "AnyTele", "FieldType", "PlainFieldType", "TotalType", "Order", "PartAt", "Equal",
        // The forms of `Recursive` and `Covariant`
        "Nested", "Covariance",
        "Covariant", "CovariantFields", "CovariantCtor",
    ];
    assert_eq!(relations(LEAN_HELPERS), helpers);
}

/// The name of a rule in Lean: `ArgsDone` is `argsDone`.
fn lean_name(rule: Rule) -> String {
    let name = format!("{rule:?}");
    let (first, rest) = name.split_at(1);
    format!("{}{rest}", first.to_lowercase())
}

#[test]
fn each_lean_rule_has_one_place() {
    let mut listed = BTreeSet::new();
    for rule in Rule::ALL {
        assert!(listed.insert(lean_name(*rule)), "{rule:?} is listed twice");
    }
    for name in NOT_NEEDED {
        assert!(listed.insert(name.to_string()), "{name} is listed twice");
    }
    let lean = lean_rules();
    let missing: Vec<_> = lean.difference(&listed).collect();
    let unknown: Vec<_> = listed.difference(&lean).collect();
    assert!(missing.is_empty(), "rules that Lean has and the kernel does not mention: {missing:?}");
    assert!(unknown.is_empty(), "rules that Lean does not have: {unknown:?}");
}

#[test]
fn each_rule_is_used_in_the_code() {
    for rule in Rule::ALL {
        assert!(CHECK.contains(&format!("Rule::{rule:?}")), "{rule:?} is never used");
    }
}
