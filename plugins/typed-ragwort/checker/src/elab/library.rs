//! The library procedures that no definition file has yet. Their types come from `builtins.rgt`, which the older checker uses too.

use std::rc::Rc;

use ragwort_typekernel::{Base, Count, Prim, Term};

use super::{Definitions, Elab, Failure, Name, Overload, TypeName};
use crate::sexpr::{SExpr, SExprKind, Shape};
use crate::term::{Problem, Span};

/// The parameters of a procedure, as `builtins.rgt` writes them.
#[derive(Default)]
struct Params {
    required: Vec<SExpr>,
    optional: Vec<SExpr>,
    rest: Option<SExpr>,
}

impl Params {
    /// A procedure with a rest parameter gets a type for each number of arguments up to this.
    const MOST: usize = 8;

    fn read(forms: &[SExpr]) -> Option<Self> {
        let mut params = Self::default();
        let mut section = "";
        for form in forms {
            if let SExprKind::Keyword(keyword) = &form.kind {
                section = keyword;
                continue;
            }
            match section {
                "" => params.required.push(form.clone()),
                "opt" => params.optional.push(form.clone()),
                "rest" => params.rest = Some(form.clone()),
                _ => return None,
            }
        }
        Some(params)
    }

    fn most(&self) -> usize {
        if self.rest.is_some() {
            Self::MOST
        } else {
            self.required.len() + self.optional.len()
        }
    }

    /// Returns the types of the first `count` parameters.
    fn first(&self, count: usize) -> Vec<SExpr> {
        let mut types: Vec<SExpr> = self.required.iter().chain(&self.optional).take(count).cloned().collect();
        if let Some(rest) = &self.rest {
            types.resize(count, rest.clone());
        }
        types
    }
}

impl Definitions {
    /// Adds each library procedure of `source` that has no definition yet.
    pub fn load_signatures(&mut self, source: &str) -> Result<(), Problem> {
        for form in SExpr::read_all(source)? {
            let Some((kind, rest)) = form.call() else { continue };
            let result = match (kind, rest) {
                ("library", [name]) => {
                    self.library = name.name("a library")?;
                    Ok(())
                }
                ("declare", [name, ty]) => self.signature(&name.name("a name")?, ty, form.span),
                ("predicate", [name, ty, rest @ ..]) => self.predicate(&name.name("a name")?, ty, rest.is_empty(), form.span),
                ("untyped", names) => self.untyped(names, form.span),
                ("untyped-only", [name]) => {
                    let name = name.name("a name")?;
                    let text = self.problem("untyped-only", &[("name", name.clone())], form.span).message;
                    self.bind(&name, Name::Refused(text), form.span)
                }
                _ => Err(form.problem("unknown entry").into()),
            };
            if let Err(failure) = self.located(result, form.span) {
                return Err(self.as_problem(failure, form.span));
            }
        }
        Ok(())
    }

    fn untyped(&mut self, names: &[SExpr], span: Span) -> Elab<()> {
        let any = self.add(Term::Base(Base::Any))?;
        for name in names {
            let name = name.name("a name")?;
            if !self.names.contains_key(&name) {
                let context = self.kernel.assume(self.scope.context, Count::Many, any)?;
                self.bind_variable(&name, context, span)?;
            }
        }
        Ok(())
    }

    fn predicate(&mut self, name: &str, ty: &SExpr, is_exact: bool, span: Span) -> Elab<()> {
        if self.names.contains_key(name) {
            return Ok(());
        }
        if is_exact
            && let Some(TypeName::Base(ty)) = ty.symbol().and_then(|name| self.types.get(name)).copied()
            && let Term::Base(base) = self.kernel.store.get(ty)
        {
            let test = self.add(Term::Prim(Prim::Is(base)))?;
            return self.bind(name, Name::Constant(test), span);
        }
        // What a true answer says about the value is not known here.
        let any_value = SExpr::read_all("(forall (a) (=> (a) Bool))")?;
        self.signature(name, &any_value[0], span)
    }

    fn signature(&mut self, name: &str, ty: &SExpr, span: Span) -> Elab<()> {
        if self.names.contains_key(name) {
            return Ok(());
        }
        let (vars, function) = match ty.call() {
            Some(("forall", [vars, function])) => (Some(vars), function),
            _ => (None, ty),
        };
        let params = match function.call() {
            Some(("->" | "=>", [params, _])) => params.items().and_then(Params::read),
            _ => None,
        };
        let Some(params) = params else {
            return self.bind_unsupported(name, span);
        };
        let mut alternatives = Vec::new();
        for count in params.required.len()..=params.most() {
            let scope = self.scope.clone();
            let ty = match self.ty(&scope, &Self::with_types(vars, function, params.first(count))) {
                Ok(ty) => ty,
                Err(Failure::Refusal(refusal)) => return Err(refusal.into()),
                // It has a type that no file has yet, such as a vector.
                Err(Failure::Problem(_)) => return self.bind_unsupported(name, span),
            };
            let context = self.kernel.assume(scope.context, Count::Many, ty)?;
            let alternative = format!("{name}/{count}");
            self.bind_variable(&alternative, context, span)?;
            alternatives.push(alternative);
        }
        self.bind(name, Name::Overload(Rc::new(Overload { alternatives, fold: false, chain: false, otherwise: None })), span)
    }

    fn bind_unsupported(&mut self, name: &str, span: Span) -> Elab<()> {
        let text = self.problem("unsupported", &[("what", format!("`{name}`"))], span).message;
        self.bind(name, Name::Refused(text), span)
    }

    fn with_types(vars: Option<&SExpr>, function: &SExpr, params: Vec<SExpr>) -> SExpr {
        let mut items: Vec<SExpr> = function.items().unwrap_or_default().to_vec();
        items[1] = SExpr { kind: SExprKind::List(Shape::Round, params, None), span: function.span };
        let function = Self::with_long_nullables(&SExpr { kind: SExprKind::List(Shape::Round, items, None), span: function.span });
        match vars {
            Some(vars) => {
                let forall = SExpr { kind: SExprKind::Symbol("forall".to_string()), span: function.span };
                SExpr { span: function.span, kind: SExprKind::List(Shape::Round, vec![forall, vars.clone(), function], None) }
            }
            None => function,
        }
    }

    /// Writes each `T?` as `(Nullable T)`.
    fn with_long_nullables(ty: &SExpr) -> SExpr {
        match &ty.kind {
            SExprKind::Symbol(name) => match name.strip_suffix('?') {
                Some(inner) if !inner.is_empty() => {
                    let words = ["Nullable", inner].map(|word| SExpr { kind: SExprKind::Symbol(word.to_string()), span: ty.span });
                    SExpr { kind: SExprKind::List(Shape::Round, words.to_vec(), None), span: ty.span }
                }
                _ => ty.clone(),
            },
            SExprKind::List(shape, items, tail) => {
                let items = items.iter().map(Self::with_long_nullables).collect();
                SExpr { kind: SExprKind::List(*shape, items, tail.clone()), span: ty.span }
            }
            _ => ty.clone(),
        }
    }
}
