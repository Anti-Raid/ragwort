//! Compares `builtins.rgt` with the sources of ragwort's libraries.

use std::collections::BTreeSet;
use std::path::PathBuf;

use ragwort_typechk::builtins::Builtins;
use ragwort_typechk::sexpr::{SExpr, SExprKind};
use ragwort_typechk::ty::{TyKind, Types};

/// Libraries of `builtins.rgt` that are no part of ragwort's.
const OTHER: [&str; 2] = ["repl", "unsafe"];

/// The numbers of arguments that one clause of a procedure takes.
struct Clause {
    required: usize,
    optional: usize,
    rest: bool,
}

impl Clause {
    fn read(params: &SExpr) -> Self {
        let SExprKind::List(_, items, tail) = &params.kind else {
            return Self { required: 0, optional: 0, rest: true };
        };
        let optional = items.iter().filter(|item| item.items().is_some()).count();
        Self { required: items.len() - optional, optional, rest: tail.is_some() }
    }

    fn takes(&self, count: usize) -> bool {
        count >= self.required && (self.rest || count <= self.required + self.optional)
    }

    /// Finds the clauses of the procedure that a definition binds. A `letrec` around it has helper procedures.
    fn all(value: &SExpr) -> Vec<Self> {
        match value.call() {
            Some(("lambda", [params, ..])) => vec![Self::read(params)],
            Some(("case-lambda", clauses)) => clauses.iter().filter_map(|clause| Some(Self::read(clause.items()?.first()?))).collect(),
            Some(("letrec", [_, body])) => Self::all(body),
            _ => Vec::new(),
        }
    }
}

fn libraries() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../runtime/scheme/base/prelude")
}

#[test]
fn each_library_procedure_has_an_entry_with_the_same_arguments() {
    let mut types = Types::new();
    let builtins = Builtins::load(&mut types).expect("`builtins.rgt` is well formed");
    let mut compared = 0;
    let mut known = BTreeSet::new();
    for file in std::fs::read_dir(libraries()).expect("the libraries are next to this crate") {
        let path = file.expect("a readable folder").path();
        if path.extension().is_none_or(|extension| extension != "rg") {
            continue;
        }
        let name = path.file_stem().expect("a file name").to_string_lossy();
        let library = format!("scheme/{name}");
        let source = std::fs::read_to_string(&path).expect("a readable file");
        for form in SExpr::read_all(&source).unwrap_or_else(|problem| panic!("{library}: {problem}")) {
            let Some(("define", [target, value])) = form.call() else { continue };
            let Some(defined) = target.symbol().filter(|name| !name.starts_with('%')) else { continue };
            let entry = builtins.iter().find(|builtin| builtin.name == defined);
            let entry = entry.unwrap_or_else(|| panic!("`{defined}` of `{library}` has no entry"));
            assert_eq!(entry.library, library, "`{defined}` is in another library");
            known.insert(entry.name.clone());
            let clauses = Clause::all(value);
            let signatures = match types.kind(entry.scheme.body) {
                TyKind::Fn(signature) => vec![signature.clone()],
                TyKind::CaseFn(signatures) => signatures.clone(),
                _ => continue,
            };
            // A signature can leave out numbers of arguments that the procedure takes, but not add any.
            for count in 0..8 {
                let accepted = signatures.iter().any(|signature| signature.takes(count));
                let taken = clauses.is_empty() || clauses.iter().any(|clause| clause.takes(count));
                assert!(!accepted || taken, "`{defined}` does not take {count} arguments");
            }
            compared += usize::from(!clauses.is_empty());
        }
    }
    for builtin in builtins.iter() {
        assert!(known.contains(&builtin.name) || OTHER.contains(&builtin.library.as_str()), "`{}` is in no library", builtin.name);
    }
    assert!(compared > 300, "only {compared} procedures were compared");
}
