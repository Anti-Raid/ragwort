use super::{Callable, Core, Guard, Property, Prim};
use ragwort_common_types::gc::Value;
use ragwort_common_types::syntax::SyntaxSpan;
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

impl Core<'_> {
    /// Returns the same code with a property, and a property with only a place, around every expression.
    pub(crate) fn with_properties(mut self) -> Self {
        let mut todo = vec![&mut self];
        while let Some(core) = todo.pop() {
            let value = std::mem::replace(core, Core::Quote(Value::VOID));
            let placed = Core::Property(Box::new(Property { span: SyntaxSpan::default(), property: None, value }));
            *core = Core::Property(Box::new(Property { span: SyntaxSpan::default(), property: Some(Value::NULL), value: placed }));
            let Core::Property(outer) = core else { continue };
            let Core::Property(inner) = &mut outer.value else { continue };
            match &mut inner.value {
                Core::Quote(_) | Core::Ref(_) | Core::Import(_) => {}
                Core::Continue(_, parts, _) | Core::Intrinsic(_, parts, _) | Core::ApplyIntrinsic(_, parts, _) => todo.extend(parts),
                Core::Loop(_, binds, body) | Core::Let(binds, body) | Core::Letrec(binds, body) => {
                    todo.extend(binds.iter_mut().map(|(_, value)| value));
                    todo.push(body);
                }
                Core::Block(_, body) | Core::Break(_, body, _) | Core::Set(_, body) => todo.push(body),
                Core::Receive(_, producer, body) => todo.extend([&mut **producer, &mut **body]),
                Core::Guard(guard) => {
                    let Guard { body, handler, .. } = &mut **guard;
                    todo.extend([body, handler]);
                }
                Core::If(test, then, other) => todo.extend([&mut **test, &mut **then, &mut **other]),
                Core::Switch(index, arms, other) => {
                    todo.extend([&mut **index, &mut **other]);
                    todo.extend(arms);
                }
                Core::App(procedure, args, _) => {
                    todo.push(procedure);
                    todo.extend(args);
                }
                Core::Lambda(lambda) => todo.push(&mut lambda.body),
                Core::CaseLambda(case) => todo.extend(case.clauses.iter_mut().map(|clause| &mut *clause.body)),
                Core::OptionalLambda(lambda) => {
                    todo.extend(lambda.params.iter_mut().filter_map(|formal| formal.default.as_mut()));
                    todo.push(&mut lambda.body);
                }
                Core::Property(property) => todo.push(&mut property.value),
            }
        }
        self
    }
}
