use super::{Callable, Prim};
use ragwort_common_core::ExpectedArity;
use ragwort_common_core::host::{HostDef, HostFlags};

const TEXT: &[HostDef] = &[
    HostDef { name: "shout", arity: ExpectedArity::Exactly(1), flags: HostFlags::DISCARD },
    HostDef { name: "whisper", arity: ExpectedArity::Exactly(1), flags: HostFlags::empty() },
];
const MORE: &[HostDef] = &[HostDef { name: "sum", arity: ExpectedArity::AtLeast(0), flags: HostFlags::REORDER }];

#[test]
fn host_calls_are_numbered_across_the_libraries_in_order() {
    let callable = Callable::new(&[TEXT, MORE]);
    assert_eq!(callable.find("shout"), Some(Prim::Host { index: 0, arity: ExpectedArity::Exactly(1), flags: HostFlags::DISCARD }));
    assert_eq!(callable.find("sum"), Some(Prim::Host { index: 2, arity: ExpectedArity::AtLeast(0), flags: HostFlags::REORDER }));
    assert_eq!(callable.find("car"), None);
    assert_eq!(callable.def(1).map(|def| def.name), Some("whisper"));
    assert_eq!(callable.def(2).map(|def| def.name), Some("sum"));
    assert_eq!(callable.def(3), None);
    assert_eq!(Callable::NONE.find("shout"), None);
}

#[test]
fn host_calls_get_only_their_flags() {
    let shout = Callable::new(&[TEXT]).find("shout").expect("declared");
    assert!(shout.is_discardable() && !shout.is_reorderable() && !shout.is_pure_foldable());
    assert!(shout.calls(), "a host call can call into the program");
    let sum = Callable::new(&[MORE]).find("sum").expect("declared");
    assert!(sum.is_reorderable() && !sum.is_discardable());
}

#[test]
fn only_a_name_that_is_taken_clashes() {
    const STANDARD: &[HostDef] = &[HostDef { name: "string-append", arity: ExpectedArity::AtLeast(0), flags: HostFlags::empty() }];
    const REQUEST: &[HostDef] = &[HostDef { name: "call/cc", arity: ExpectedArity::Exactly(1), flags: HostFlags::empty() }];
    assert_eq!(Callable::new(&[TEXT, MORE]).clash(), None);
    // `rg/host` finds only host calls, so they can share a name with a primitive.
    assert_eq!(Callable::new(&[STANDARD, REQUEST]).clash(), None);
    assert_eq!(Callable::new(&[TEXT, TEXT]).clash(), Some("shout"));
}
