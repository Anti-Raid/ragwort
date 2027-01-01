//! The kernel trusts the types of library procedures. A type with a list or a type variable says more than one of basic types, so each of those needs a reason.

use std::collections::BTreeSet;

use ragwort_typechk::builtins::{Builtins, Operation};
use ragwort_typechk::elaborate::elaborated_as_trusted;
use ragwort_typechk::elaborate_source;
use ragwort_typechk::ty::Types;

/// The procedures with a definition in `library_definitions.rg`.
const DEFINED: &[&str] = &[
    "length", "reverse", "list-copy", "append", "list-tail", "list-ref", "map", "for-each", "filter", "foldl", "foldr", "any", "every", "memq", "memv", "member", "assq", "assv", "assoc", "identity",
    "compose", "negate", "dynamic-wind", "call-with-mark",
];

/// Procedures that take a value of any type and say something about it in a basic type, or only print it.
const LOOK_AT_A_VALUE: &[&str] = &["display", "write", "eq?", "eqv?", "equal?", "type-of", "to-string", "table-frozen?", "table-sealed?", "table-strict?"];

/// Procedures on lists or procedures of basic types, which hold no value of another type.
const BASIC_PARTS: &[&str] = &["features", "string->list", "string-join", "list->string", "string-map", "string-for-each", "string-split"];

/// `callCc` in `Rules.lean` has the same type, and the escape continuations of `call/ec` can do less.
const PROVEN_IN_LEAN: &[&str] = &["call/cc", "call-with-current-continuation", "call/ec", "call-with-escape-continuation"];

/// The result of the handler is dropped, and then the error is raised again.
const DROPS_A_RESULT: &[&str] = &["call-with-exception-handler"];

/// Unsafe intrinsics. Their types hold if the program keeps what they ask for, which nothing checks.
const UNSAFE: &[&str] = &["dummy-unsafe"];

#[test]
fn each_trusted_type_has_a_reason() {
    let mut types = Types::new();
    let builtins = Builtins::load(&mut types).expect("`builtins.rgt` is well formed");
    let mut trusted = BTreeSet::new();
    for builtin in builtins.iter() {
        // These have steps of their own, or none yet.
        let is_special = builtin.operation.is_some_and(|operation| !matches!(operation, Operation::Arithmetic | Operation::NumberTest | Operation::Divide));
        if builtin.test.is_none() && !is_special && elaborated_as_trusted(&types, &builtin.scheme) {
            trusted.insert(builtin.name.as_str());
        }
    }
    let mut known = BTreeSet::new();
    for list in [DEFINED, LOOK_AT_A_VALUE, BASIC_PARTS, PROVEN_IN_LEAN, DROPS_A_RESULT, UNSAFE] {
        known.extend(list);
    }
    let missing: Vec<_> = trusted.difference(&known).collect();
    let unused: Vec<_> = known.difference(&trusted).collect();
    assert!(missing.is_empty(), "the kernel trusts these types, and nothing says why that is right: {missing:?}");
    assert!(unused.is_empty(), "the kernel does not trust these: {unused:?}");
}

#[test]
fn the_definitions_have_the_types() {
    let definitions = include_str!("library_definitions.rg");
    for structs in [
        "(struct: A ([a Int])) (struct: B ([b Int])) (struct: C ([c Int]))",
        // Values that untyped code cannot use.
        "(struct: A ([a Int #:mutable])) (struct: B ([b Int #:mutable])) (struct: C ([c Int #:mutable]))",
    ] {
        elaborate_source(&format!("{structs}\n{definitions}")).unwrap_or_else(|problems| panic!("{structs}\n{problems}"));
    }
    for name in DEFINED {
        // `memq` and `member` differ from `memv` only in the test, as do `assq` and `assoc` from `assv`.
        let name = match *name {
            "memq" | "member" => "memv",
            "assq" | "assoc" => "assv",
            name => name,
        };
        assert!(definitions.contains(&format!("(define: (my-{name} ")), "`{name}` has no definition");
    }
}
