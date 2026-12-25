use ragwort_common_types::gc::{Arena, Mutation, Value};

use super::*;
use crate::front::ir::Origins;
use crate::front::ir::l0::scope;
use crate::front::{CaseLambda, Core, Formal, Lambda, OptionalLambda, Place};

/// The kinds of node that a lowered form holds, before and after the `params` pass.
struct Kinds {
    before: Vec<&'static str>,
    after: Vec<&'static str>,
}

fn kind(node: Node<'_, '_>) -> &'static str {
    match node {
        Node::OptionalLambda(..) => "optional",
        Node::Lambda(..) => "lambda",
        _ => "other",
    }
}

/// Lowers `build`'s form and runs the `params` pass on it.
fn kinds(build: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Kinds {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let core = build(mc);
        scope(|mut tree| {
            let mut names = Origins::default();
            let (root, mut supply, _) = crate::front::lower::lower(mc, &mut tree, &core, &mut names, None, None).unwrap();
            let before = tree.deep(root).map(|id| kind(tree[id])).collect();
            run(&mut tree, root, &mut supply).unwrap();
            let after = tree.deep(root).map(|id| kind(tree[id])).collect();
            Kinds { before, after }
        })
    })
}

fn quote<'gc>(number: i64) -> Core<'gc> {
    Core::Quote(Value::fixnum(number).unwrap())
}

fn local<'gc>(var: u32) -> Core<'gc> {
    Core::Ref(Place::Local(Var(var)))
}

/// `(lambda (a [b 1]) b)`, with `a` and `b` as variables 1 and 2.
fn optional<'gc>() -> Core<'gc> {
    let params = vec![Formal { var: Var(1), default: None }, Formal { var: Var(2), default: Some(quote(1)) }];
    Core::OptionalLambda(OptionalLambda { id: 0, params, rest: None, body: Box::new(local(2)), name: None, at: None })
}

/// `lower` keeps optional lambdas as written, and `params` expands them all.
#[test]
fn lower_keeps_the_forms_and_params_expands_them() {
    fn by_let<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        Core::Let(vec![(Var(0), optional())], Box::new(Core::App(Box::new(local(0)), vec![quote(5)], None)))
    }
    let kinds_of_let = kinds(by_let);
    assert!(kinds_of_let.before.contains(&"optional"), "{:?}", kinds_of_let.before);
    assert!(!kinds_of_let.after.contains(&"optional") && kinds_of_let.after.contains(&"lambda"), "{:?}", kinds_of_let.after);
    // `(case-lambda [(x) x] [(x y) y])` is one lambda with two clauses, which the pass keeps.
    fn case<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let one = Lambda { id: 1, optional: 0, params: vec![Var(1)], rest: None, body: Box::new(local(1)), name: None, at: None };
        let two = Lambda { id: 2, optional: 0, params: vec![Var(2), Var(3)], rest: None, body: Box::new(local(3)), name: None, at: None };
        Core::CaseLambda(CaseLambda { id: 0, clauses: vec![one, two], name: None, at: None })
    }
    let kinds_of_case = kinds(case);
    let shapes: Vec<&str> = kinds_of_case.before.iter().copied().filter(|&kind| kind != "other").collect();
    assert_eq!(shapes, ["lambda"]);
    assert_eq!(kinds_of_case.before, kinds_of_case.after);
}
