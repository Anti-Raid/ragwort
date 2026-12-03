use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_types::string::Strings;
use ragwort_types::symbol::Symbols;

use super::*;
use crate::ir::Origins;
use crate::ir::l0::scope;
use crate::{Arg, CaseLambda, Core, Formal, Lambda, OptionalLambda};

/// The kinds of node that a lowered form holds, before and after the `params` pass.
struct Kinds {
    before: Vec<&'static str>,
    after: Vec<&'static str>,
}

fn kind(node: Node<'_, '_>) -> &'static str {
    match node {
        Node::OptionalLambda(..) => "optional",
        Node::KeywordApp(..) => "keyword call",
        Node::Case(..) => "case",
        Node::Lambda(..) => "lambda",
        Node::Intrinsic(Prim::Request(Request::KeywordApply), _) => "keyword-apply",
        Node::Intrinsic(Prim::Intrinsic(Intrinsic::MakeKeywordProcedure), _) => "keyword procedure",
        _ => "other",
    }
}

/// Lowers `build`'s form and runs the `params` pass on it.
fn kinds(build: for<'gc> fn(&Mutation<'gc>) -> Core<'gc>) -> Kinds {
    let mut arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let core = build(mc);
        scope(|mut tree| {
            let mut names = Origins::default();
            let (root, mut supply, mut calls) = crate::lower::lower(mc, &mut tree, &core, &mut names, None, None).unwrap();
            let before = tree.deep(root).map(|id| kind(tree[id])).collect();
            run(mc, &mut tree, root, &mut calls, &mut supply, None).unwrap();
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

/// `(lambda (a [b 1] #:k [k 2]) b)`, with `a`, `b` and `k` as variables 1, 2 and 3.
fn optional<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
    let symbols = Symbols::of_arena(mc).unwrap();
    let k = symbols.keyword(mc, symbols.intern_str(&Strings::new(mc), "k").unwrap()).unwrap();
    let params = vec![
        Formal { var: Var(1), keyword: None, default: None },
        Formal { var: Var(2), keyword: None, default: Some(quote(1)) },
        Formal { var: Var(3), keyword: Some(k), default: Some(quote(2)) },
    ];
    Core::OptionalLambda(OptionalLambda { id: 0, params, rest: None, body: Box::new(local(2)), name: None, at: None })
}

/// `(f 5 #:k 3)`, with `f` as variable 0.
fn keyword_call<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
    let symbols = Symbols::of_arena(mc).unwrap();
    let k = symbols.keyword(mc, symbols.intern_str(&Strings::new(mc), "k").unwrap()).unwrap();
    let args = vec![Arg { keyword: None, value: quote(5) }, Arg { keyword: Some(k), value: quote(3) }];
    Core::KeywordApp(Box::new(local(0)), args, None)
}

/// `lower` keeps the forms as written, and `params` expands them all. A keyword procedure bound by a `letrec` is called at its core.
#[test]
fn lower_keeps_the_forms_and_params_expands_them() {
    fn by_letrec<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
        Core::Letrec(vec![(Var(0), optional(mc))], Box::new(keyword_call(mc)))
    }
    let kinds_of_letrec = kinds(by_letrec);
    assert!(kinds_of_letrec.before.contains(&"optional") && kinds_of_letrec.before.contains(&"keyword call"), "{:?}", kinds_of_letrec.before);
    for unexpanded in ["optional", "keyword call", "keyword-apply"] {
        assert!(!kinds_of_letrec.after.contains(&unexpanded), "{:?}", kinds_of_letrec.after);
    }
    assert!(kinds_of_letrec.after.contains(&"keyword procedure"), "{:?}", kinds_of_letrec.after);
    // A `let` does not make the procedure known, so the call matches its keywords when it runs.
    fn by_let<'gc>(mc: &Mutation<'gc>) -> Core<'gc> {
        Core::Let(vec![(Var(0), optional(mc))], Box::new(keyword_call(mc)))
    }
    let kinds_of_let = kinds(by_let);
    assert!(kinds_of_let.after.contains(&"keyword-apply"), "{:?}", kinds_of_let.after);
    // `(case-lambda [(x) x] [(x y) y])` becomes one lambda that calls the lambda of each clause.
    fn case<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
        let one = Lambda { id: 1, optional: 0, params: vec![Var(1)], rest: None, body: Box::new(local(1)), name: None, at: None };
        let two = Lambda { id: 2, optional: 0, params: vec![Var(2), Var(3)], rest: None, body: Box::new(local(3)), name: None, at: None };
        Core::CaseLambda(CaseLambda { id: 0, clauses: vec![one, two], name: None, at: None })
    }
    let kinds_of_case = kinds(case);
    let shapes: Vec<&str> = kinds_of_case.before.iter().copied().filter(|&kind| kind != "other").collect();
    assert_eq!(shapes, ["case", "lambda", "lambda"]);
    assert!(!kinds_of_case.after.contains(&"case"), "{:?}", kinds_of_case.after);
    assert_eq!(kinds_of_case.after.iter().filter(|&&kind| kind == "lambda").count(), 3);
}
