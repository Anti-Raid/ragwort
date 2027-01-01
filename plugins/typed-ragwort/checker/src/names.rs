//! Types as source code writes them: reading them from data, and finding what their names mean.

use std::collections::HashMap;

use crate::sexpr::{SExpr, SExprKind};
use crate::term::{Problem, SignatureExpr, Span, TypeExpr, TypeExprKind};
use crate::ty::{Limit, Prim, Scheme, Signature, TyKind, TyVarId, TypeId, Types};

/// Why a type cannot be used.
#[derive(Clone, Debug)]
pub enum TypeFailure {
    Problem(Problem),
    Limit(Limit),
}

impl From<Limit> for TypeFailure {
    fn from(limit: Limit) -> Self {
        Self::Limit(limit)
    }
}

impl From<Problem> for TypeFailure {
    fn from(problem: Problem) -> Self {
        Self::Problem(problem)
    }
}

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

/// The types that names stand for in a module.
#[derive(Debug)]
pub struct TypeNames {
    names: HashMap<String, TypeId>,
    /// The type of each declaration of the module that has one, by position. See [`TypeExprKind::Struct`].
    declared: Vec<TypeId>,
}

impl TypeNames {
    pub fn new() -> Self {
        let mut names = HashMap::from([("Any".to_string(), Types::ANY), ("Never".to_string(), Types::NEVER)]);
        for prim in Prim::ALL {
            names.insert(prim.as_str().to_string(), Types::prim(prim));
        }
        Self { names, declared: Vec::new() }
    }

    /// Adds the type of the next declaration of the module.
    pub fn declare(&mut self, ty: TypeId) {
        self.declared.push(ty);
    }

    /// Returns `false` if the name is in use already.
    pub fn add(&mut self, name: &str, ty: TypeId) -> bool {
        if self.names.contains_key(name) {
            return false;
        }
        self.names.insert(name.to_string(), ty);
        true
    }

    pub fn get(&self, name: &str) -> Option<TypeId> {
        self.names.get(name).copied()
    }

    /// Returns the type of a definition, which can be a `forall`.
    pub fn scheme(&self, types: &mut Types, expr: &TypeExpr, scope: &[(TyVarId, String)]) -> Result<Scheme, TypeFailure> {
        let TypeExprKind::Forall(names, body) = &expr.kind else {
            return Ok(Scheme::mono(self.resolve(types, expr, scope)?));
        };
        let mut vars = Vec::with_capacity(names.len());
        for name in names {
            vars.push((types.fresh_var(), name.clone()));
        }
        let mut inner = scope.to_vec();
        inner.extend_from_slice(&vars);
        let body = self.resolve(types, body, &inner)?;
        Ok(Scheme { vars, body })
    }

    /// Returns the type that `expr` means where the type variables of `scope` are known.
    pub fn resolve(&self, types: &mut Types, expr: &TypeExpr, scope: &[(TyVarId, String)]) -> Result<TypeId, TypeFailure> {
        let kind = match &expr.kind {
            TypeExprKind::Named(name) => {
                if let Some((var, _)) = scope.iter().rev().find(|(_, known)| known == name) {
                    TyKind::Var(*var)
                } else if let Some(ty) = self.get(name) {
                    return Ok(ty);
                } else {
                    return Err(Self::problem(expr.span, format!("unknown type `{name}`")));
                }
            }
            TypeExprKind::Nullable(inner) => TyKind::Nullable(self.resolve(types, inner, scope)?),
            TypeExprKind::Fn(signature) => TyKind::Fn(self.signature(types, signature, scope)?),
            TypeExprKind::CaseFn(clauses) => {
                let mut resolved = Vec::with_capacity(clauses.len());
                for clause in clauses {
                    resolved.push(self.signature(types, clause, scope)?);
                }
                TyKind::CaseFn(resolved)
            }
            TypeExprKind::Values(items) => TyKind::Values(self.all(types, items, scope)?),
            TypeExprKind::Record(..) => return Err(Self::problem(expr.span, "not supported yet: the type `Record`".to_string())),
            TypeExprKind::Struct(position) => match self.declared.get(*position as usize) {
                Some(ty) => return Ok(*ty),
                None => return Err(Self::problem(expr.span, "unknown struct".to_string())),
            },
            TypeExprKind::Forall(..) => {
                return Err(Self::problem(expr.span, "`forall` can only be the outermost part of the type of a definition".to_string()));
            }
            TypeExprKind::Apply(name, args) => {
                let resolved = self.all(types, args, scope)?;
                match (name.as_str(), resolved.as_slice()) {
                    ("List", [item]) => TyKind::List(*item),
                    ("Pair", [head, tail]) => TyKind::Pair(*head, *tail),
                    ("FrozenVector", [item]) => TyKind::FrozenVector(*item),
                    ("FrozenTable", [key, value]) => TyKind::FrozenTable(*key, *value),
                    ("Vector", [item]) => TyKind::Vector(*item),
                    ("Box", [item]) => TyKind::Box(*item),
                    ("Table", [key, value]) => TyKind::Table(*key, *value),
                    ("Effect", [req, res]) => TyKind::Effect { req: *req, res: *res },
                    ("Coro", [ret]) => TyKind::Coro(*ret),
                    _ => return Err(Self::problem(expr.span, format!("unknown type `({name} ...)` with {} arguments", args.len()))),
                }
            }
        };
        Ok(types.intern(kind)?)
    }

    fn all(&self, types: &mut Types, exprs: &[TypeExpr], scope: &[(TyVarId, String)]) -> Result<Vec<TypeId>, TypeFailure> {
        let mut resolved = Vec::with_capacity(exprs.len());
        for expr in exprs {
            resolved.push(self.resolve(types, expr, scope)?);
        }
        Ok(resolved)
    }

    fn signature(&self, types: &mut Types, expr: &SignatureExpr, scope: &[(TyVarId, String)]) -> Result<Signature, TypeFailure> {
        let rest = match &expr.rest {
            Some(rest) => Some(self.resolve(types, rest, scope)?),
            None => None,
        };
        Ok(Signature { params: self.all(types, &expr.params, scope)?, optional: expr.optional, rest, ret: self.resolve(types, &expr.ret, scope)? })
    }

    fn problem(span: Span, message: String) -> TypeFailure {
        TypeFailure::Problem(Problem { message, span })
    }
}

impl Default for TypeNames {
    fn default() -> Self {
        Self::new()
    }
}
