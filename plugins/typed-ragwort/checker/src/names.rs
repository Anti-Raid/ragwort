//! Types as source code writes them.

use crate::sexpr::{SExpr, SExprKind};
use crate::term::{Problem, SignatureExpr, Span, TypeExpr, TypeExprKind};

impl TypeExpr {
    pub fn read(form: &SExpr) -> Result<Self, Problem> {
        let span = form.span;
        if let Some(name) = form.symbol() {
            return match name.strip_suffix('?') {
                Some(inner) if !inner.is_empty() => Err(Self::short_nullable(inner, span)),
                _ => Ok(Self { kind: TypeExprKind::Named(name.to_string()), span }),
            };
        }
        let Some((head, args)) = form.call() else {
            return Err(form.problem("expected a type"));
        };
        let kind = match (head, args) {
            ("->", [params, ret]) => TypeExprKind::Fn(SignatureExpr::read(params, ret)?),
            ("->", _) => return Err(form.problem("expected `(-> (P ...) R)`")),
            ("case->", clauses) => {
                let mut read = Vec::with_capacity(clauses.len());
                for clause in clauses {
                    match clause.items() {
                        Some([params, arrow, ret]) if arrow.symbol() == Some("->") => read.push(SignatureExpr::read(params, ret)?),
                        _ => return Err(clause.problem("expected `((P ...) -> R)`")),
                    }
                }
                TypeExprKind::CaseFn(read)
            }
            ("Values", items) => TypeExprKind::Values(Self::read_all(items)?),
            ("Nullable", [inner]) => TypeExprKind::Nullable(Box::new(Self::read(inner)?)),
            ("forall", [vars, body]) => {
                let Some(vars) = vars.items() else {
                    return Err(vars.problem("expected the type variables `(a ...)`"));
                };
                let mut names = Vec::with_capacity(vars.len());
                for var in vars {
                    names.push(var.name("a type variable")?);
                }
                TypeExprKind::Forall(names, Box::new(Self::read(body)?))
            }
            ("Record", fields) => {
                let (mut names, mut types) = (Vec::with_capacity(fields.len()), Vec::with_capacity(fields.len()));
                for field in fields {
                    let Some([name, ty]) = field.items() else {
                        return Err(field.problem("expected `[name Type]`"));
                    };
                    names.push(name.name("a name")?);
                    types.push(Self::read(ty)?);
                }
                TypeExprKind::Record(names, types)
            }
            ("forall", _) => return Err(form.problem("expected `(forall (a ...) T)`")),
            (name, args) => TypeExprKind::Apply(name.to_string(), Self::read_all(args)?),
        };
        Ok(Self { kind, span })
    }

    /// Returns the error for `T?`, which could also be the name of the test for `T`.
    pub fn short_nullable(name: &str, span: Span) -> Problem {
        Problem { message: format!("unknown type `{name}?`: write `(Nullable {name})`"), span }
    }

    fn read_all(forms: &[SExpr]) -> Result<Vec<Self>, Problem> {
        let mut read = Vec::with_capacity(forms.len());
        for form in forms {
            read.push(Self::read(form)?);
        }
        Ok(read)
    }
}

impl SignatureExpr {
    /// Reads `(P ... #:opt P ... #:rest P)` and the result type.
    fn read(params: &SExpr, ret: &SExpr) -> Result<Self, Problem> {
        let Some(items) = params.items() else {
            return Err(params.problem("expected the parameter types `(P ...)`"));
        };
        let mut signature = Self { params: Vec::new(), optional: 0, rest: None, ret: Box::new(TypeExpr::read(ret)?) };
        let mut optional = false;
        let mut items = items.iter();
        while let Some(item) = items.next() {
            match &item.kind {
                SExprKind::Keyword(name) if name == "opt" && !optional => optional = true,
                SExprKind::Keyword(name) if name == "rest" => {
                    let (Some(rest), None) = (items.next(), items.next()) else {
                        return Err(item.problem("expected one type after `#:rest`"));
                    };
                    signature.rest = Some(Box::new(TypeExpr::read(rest)?));
                    break;
                }
                _ => {
                    signature.params.push(TypeExpr::read(item)?);
                    signature.optional += usize::from(optional);
                }
            }
        }
        Ok(signature)
    }
}
