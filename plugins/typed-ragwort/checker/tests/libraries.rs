//! Compares the definition files with the sources of ragwort's libraries.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use ragwort_typechk::elab::Definitions;
use ragwort_typechk::sexpr::{SExpr, SExprKind};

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

/// What the definition files say about a name.
struct Entry {
    library: String,
    /// Empty if the form does not say how many arguments the procedure takes.
    clauses: Vec<Clause>,
}

impl Entry {
    /// Reads the files. An alternative of an overloaded procedure is no entry of its own.
    fn all() -> BTreeMap<String, Self> {
        let mut entries: BTreeMap<String, Self> = BTreeMap::new();
        for (file, source) in Definitions::FILES {
            let mut library = String::new();
            for form in SExpr::read_all(source).unwrap_or_else(|problem| panic!("{file}.rg: {problem}")) {
                let (kind, rest) = form.call().expect("a definition");
                let mut names = Vec::new();
                let mut clauses = Vec::new();
                match (kind, rest) {
                    ("library", [name]) => {
                        library = Self::name(name);
                        // The files that use each other can come back to a library.
                        continue;
                    }
                    ("overload:", [name, alternatives @ ..]) => {
                        let mut is_open = false;
                        for alternative in alternatives {
                            match &alternative.kind {
                                SExprKind::Keyword(keyword) => is_open |= keyword == "fold" || keyword == "chain",
                                SExprKind::Symbol(name) => clauses.extend(entries.remove(name).into_iter().flat_map(|entry| entry.clauses)),
                                _ => {}
                            }
                        }
                        if is_open {
                            clauses.clear();
                        }
                        names.push(Self::name(name));
                    }
                    ("untyped:", untyped) => names.extend(untyped.iter().map(Self::name)),
                    ("primitive:", [name, ty]) => {
                        names.push(Self::name(name));
                        clauses.push(Self::takes(ty));
                    }
                    ("define:" | "total:", [header, ..]) => {
                        let (name, params) = header.call().expect("a header");
                        names.push(name.to_string());
                        let required = params.len() - usize::from(Self::has_variables(params));
                        clauses.push(Clause { required, optional: 0, rest: false });
                    }
                    ("inline:", [target, _]) => {
                        let (name, params) = target.call().expect("a name");
                        names.push(name.to_string());
                        clauses.push(Clause { required: params.len(), optional: 0, rest: false });
                    }
                    ("test:", [target, _]) => {
                        names.push(target.call().map_or_else(|| Self::name(target), |(name, _)| name.to_string()));
                        clauses.push(Clause { required: 1, optional: 0, rest: false });
                    }
                    ("kernel:" | "refuse:" | "primitive-each:", [name, ..]) => names.push(Self::name(name)),
                    _ => continue,
                }
                for name in names {
                    let before = entries.insert(name.clone(), Self { library: library.clone(), clauses: std::mem::take(&mut clauses) });
                    assert!(before.is_none(), "`{name}` is in the files twice");
                }
            }
        }
        entries
    }

    fn name(form: &SExpr) -> String {
        form.symbol().expect("a name").to_string()
    }

    /// Returns whether the first part of a header is `[a b]`, the type variables. They are single letters, and no type has such a name.
    fn has_variables(params: &[SExpr]) -> bool {
        let Some(items) = params.first().and_then(SExpr::items) else { return false };
        items.iter().all(|item| item.symbol().is_some_and(|name| name.len() == 1))
    }

    /// Returns how many arguments a procedure of this type takes.
    fn takes(ty: &SExpr) -> Clause {
        let function = match ty.call() {
            Some(("forall", [_, function])) => function,
            _ => ty,
        };
        let Some(("->" | "=>", [params, _])) = function.call() else { panic!("no type of a procedure") };
        let mut clause = Clause { required: 0, optional: 0, rest: false };
        let mut section = "";
        for param in params.items().expect("the parameters") {
            match (&param.kind, section) {
                (SExprKind::Keyword(keyword), _) => section = keyword,
                (_, "opt") => clause.optional += 1,
                (_, "rest") => clause.rest = true,
                _ => clause.required += 1,
            }
        }
        clause
    }
}

/// Procedures in the files that no source of a library defines: they are in the module `repl`, or are no procedures.
const OTHER: [&str; 2] = ["repl", "unsafe"];

/// Names that stand for a form of the language, or for a helper of other definitions.
const HELPERS: [&str; 1] = ["reverse-onto"];

#[test]
fn each_library_procedure_has_an_entry_with_the_same_arguments() {
    let entries = Entry::all();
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
        // The templates of `scheme/typed` have properties, which this reader does not know. Without them, only the templates are different.
        let source = source.replace("#^", "#'");
        for form in SExpr::read_all(&source).unwrap_or_else(|problem| panic!("{library}: {problem}")) {
            let Some(("define", [target, value])) = form.call() else { continue };
            let Some(defined) = target.symbol().filter(|name| !name.starts_with('%')) else { continue };
            let entry = entries.get(defined).unwrap_or_else(|| panic!("`{defined}` of `{library}` has no entry"));
            assert_eq!(entry.library, library, "`{defined}` is in another library");
            known.insert(defined.to_string());
            let clauses = Clause::all(value);
            // A type can leave out numbers of arguments that the procedure takes, but not add any.
            for count in 0..8 {
                let accepted = entry.clauses.iter().any(|clause| clause.takes(count));
                let taken = clauses.is_empty() || clauses.iter().any(|clause| clause.takes(count));
                assert!(!accepted || taken, "`{defined}` does not take {count} arguments");
            }
            compared += usize::from(!clauses.is_empty() && !entry.clauses.is_empty());
        }
    }
    for (name, entry) in &entries {
        assert!(known.contains(name) || OTHER.contains(&entry.library.as_str()) || HELPERS.contains(&name.as_str()), "`{name}` is in no library");
    }
    assert!(compared > 250, "only {compared} procedures were compared");
}
