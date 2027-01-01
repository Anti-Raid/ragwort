//! The library procedures that no definition file has yet. Their types come from `builtins.rgt`, which the older checker uses too.

use std::sync::Arc;

use ragwort_typekernel::{self as kernel, Base, Count, Prim};

use super::{Definitions, Elab, Failure, Name, Overload, TypeName};
use crate::sexpr::{SExpr, SExprKind, Shape};
use crate::term::{Module, Problem, Span, Term};

/// The parameters of a procedure, as `builtins.rgt` writes them.
#[derive(Default)]
pub(super) struct Params {
    required: Vec<SExpr>,
    optional: Vec<SExpr>,
    /// The types of the rest arguments. With several, they take turns, as the keys and values of `table` do.
    rest: Vec<SExpr>,
}

impl Params {
    /// A procedure with a rest parameter gets a type for each number of arguments up to this. [`Definitions::define_calls`] adds the larger ones that a module needs.
    const MOST: usize = 8;

    /// Returns whether a type has optional or rest parameters.
    pub(super) fn has_sections(ty: &SExpr) -> bool {
        let (_, function) = Self::split(ty);
        match function.call() {
            Some(("->" | "=>", [params, _])) => params.items().is_some_and(|params| params.iter().any(|param| matches!(param.kind, SExprKind::Keyword(_)))),
            _ => false,
        }
    }

    /// Splits a type into its type variables and the rest.
    fn split(ty: &SExpr) -> (Option<&SExpr>, &SExpr) {
        match ty.call() {
            Some(("forall", [vars, function])) => (Some(vars), function),
            _ => (None, ty),
        }
    }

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
                "rest" => params.rest.push(form.clone()),
                _ => return None,
            }
        }
        Some(params)
    }

    fn most(&self) -> usize {
        if !self.rest.is_empty() {
            Self::MOST
        } else {
            self.required.len() + self.optional.len()
        }
    }

    /// Returns whether a call can have `count` arguments. Rest arguments that take turns have to be complete.
    fn takes(&self, count: usize) -> bool {
        let fixed = self.required.len() + self.optional.len();
        count <= fixed || (count - fixed).checked_rem(self.rest.len()) == Some(0)
    }

    /// Returns the types of the first `count` parameters.
    fn first(&self, count: usize) -> Vec<SExpr> {
        let mut types: Vec<SExpr> = self.required.iter().chain(&self.optional).take(count).cloned().collect();
        let fixed = types.len();
        for rest in self.rest.iter().cycle().take(count - fixed) {
            types.push(rest.clone());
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
        let any = self.add(kernel::Term::Base(Base::Any))?;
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
            && let kernel::Term::Base(base) = self.kernel.store.get(ty)
        {
            let test = self.add(kernel::Term::Prim(Prim::Is(base)))?;
            return self.bind(name, Name::Constant(test), span);
        }
        // What a true answer says about the value is not known here.
        let any_value = SExpr::read_all("(forall (a) (=> (a) Bool))")?;
        self.signature(name, &any_value[0], span)
    }

    pub(super) fn signature(&mut self, name: &str, ty: &SExpr, span: Span) -> Elab<()> {
        if self.names.contains_key(name) {
            return Ok(());
        }
        let (vars, function) = Params::split(ty);
        let params = match function.call() {
            Some(("->" | "=>", [params, _])) => params.items().and_then(Params::read),
            _ => None,
        };
        let Some(params) = params else {
            return self.bind_unsupported(name, span);
        };
        if !params.rest.is_empty() {
            self.variadic.insert(name.to_string(), ty.clone());
        }
        let mut alternatives = Vec::new();
        for count in (params.required.len()..=params.most()).filter(|count| params.takes(*count)) {
            match self.define_call(name, &Self::with_types(vars, function, params.first(count)), count, span) {
                Ok(alternative) => alternatives.push(alternative),
                // It has a type that no file has yet.
                Err(Failure::Problem(_)) => return self.bind_unsupported(name, span),
                Err(refusal) => return Err(refusal),
            }
        }
        self.bind(name, Name::Overload(Arc::new(Overload { alternatives, fold: false, chain: false, any: None, otherwise: None })), span)
    }

    /// Adds the type of a procedure for calls with `count` arguments, and returns its name.
    fn define_call(&mut self, name: &str, ty: &SExpr, count: usize, span: Span) -> Elab<String> {
        let scope = self.scope.clone();
        let ty = self.ty(&scope, ty)?;
        let context = self.kernel.assume(scope.context, Count::Many, ty)?;
        let alternative = format!("{name}/{count}");
        self.bind_variable(&alternative, context, span)?;
        Ok(alternative)
    }

    /// Adds the types for the calls in `module` that have more arguments than [`Params::MOST`].
    pub(super) fn define_calls(&mut self, module: &Module) -> Elab<()> {
        for term in module.terms() {
            let Term::Call(callee, arguments) = term else { continue };
            let Term::Builtin(id) = module.term(*callee) else { continue };
            let (name, count) = (self.builtin_name(*id).to_string(), arguments.len());
            if count <= Params::MOST || self.names.contains_key(&format!("{name}/{count}")) {
                continue;
            }
            let Some(ty) = self.variadic.get(&name).cloned() else { continue };
            let (vars, function) = Params::split(&ty);
            let Some(("->" | "=>", [params, _])) = function.call() else { continue };
            let Some(params) = params.items().and_then(Params::read).filter(|params| params.takes(count)) else { continue };
            let alternative = self.define_call(&name, &Self::with_types(vars, function, params.first(count)), count, ty.span)?;
            if let Some(Name::Overload(overload)) = self.names.get_mut(&name) {
                Arc::make_mut(overload).alternatives.push(alternative);
            }
        }
        Ok(())
    }

    fn bind_unsupported(&mut self, name: &str, span: Span) -> Elab<()> {
        let text = self.problem("unsupported", &[("what", format!("`{name}`"))], span).message;
        self.bind(name, Name::Refused(text), span)
    }

    fn with_types(vars: Option<&SExpr>, function: &SExpr, params: Vec<SExpr>) -> SExpr {
        let mut items: Vec<SExpr> = function.items().unwrap_or_default().to_vec();
        items[1] = SExpr { kind: SExprKind::List(Shape::Round, params, None), span: function.span };
        let function = SExpr { kind: SExprKind::List(Shape::Round, items, None), span: function.span };
        match vars {
            Some(vars) => {
                let forall = SExpr { kind: SExprKind::Symbol("forall".to_string()), span: function.span };
                SExpr { span: function.span, kind: SExprKind::List(Shape::Round, vec![forall, vars.clone(), function], None) }
            }
            None => function,
        }
    }
}
