//! Library procedures with optional or rest parameters, and those without a type.

use std::sync::Arc;

use ragwort_typekernel::{self as kernel, Base, Count};

use super::{Definitions, Elab, Name, Overload};
use crate::sexpr::{SExpr, SExprKind, Shape};
use crate::term::{Module, Range, Span, Term, TypeExpr};

/// The parameters of a procedure, as the definition files write them.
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
    /// Adds procedures that are only known as an `Any`.
    pub(super) fn untyped(&mut self, names: &[String], span: Span) -> Elab<()> {
        let any = self.add(kernel::Term::Base(Base::Any))?;
        for name in names {
            let context = self.kernel.assume(self.scope.context, Count::Many, any)?;
            self.bind_variable(name, context, span)?;
        }
        Ok(())
    }

    /// `(primitive: name type)` with optional or rest parameters: a trusted type for each number of arguments.
    pub(super) fn signature(&mut self, name: &str, ty: &SExpr, span: Span) -> Elab<()> {
        let (vars, function) = Params::split(ty);
        let params = match function.call() {
            Some(("->" | "=>", [params, _])) => params.items().and_then(Params::read),
            _ => None,
        };
        let Some(params) = params else {
            return Err(ty.problem("expected `(-> (Type ... #:opt Type ... #:rest Type ...) Type)`").into());
        };
        if !params.rest.is_empty() {
            self.variadic.insert(name.to_string(), ty.clone());
        }
        let mut alternatives = Vec::new();
        for count in (params.required.len()..=params.most()).filter(|count| params.takes(*count)) {
            alternatives.push(self.define_call(name, &Self::with_types(vars, function, params.first(count)), count, span)?);
        }
        self.bind(name, Name::Overload(Arc::new(Overload { alternatives, fold: false, chain: false, any: None, otherwise: None, whole: None })), span)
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
            let Term::Builtin(name) = module.term(*callee) else { continue };
            let count = arguments.len();
            if count <= Params::MOST || self.names.contains_key(&format!("{name}/{count}")) {
                continue;
            }
            let Some(ty) = self.variadic.get(name).cloned() else { continue };
            let (vars, function) = Params::split(&ty);
            let Some(("->" | "=>", [params, _])) = function.call() else { continue };
            let Some(params) = params.items().and_then(Params::read).filter(|params| params.takes(count)) else { continue };
            let alternative = self.define_call(name, &Self::with_types(vars, function, params.first(count)), count, ty.span)?;
            if let Some(Name::Overload(overload)) = self.names.get_mut(name) {
                Arc::make_mut(overload).alternatives.push(alternative);
            }
        }
        Ok(())
    }

    /// Adds the whole type of each procedure with a rest parameter that `module` uses as a value.
    pub(super) fn define_wholes(&mut self, module: &Module) -> Elab<()> {
        let mut used = std::collections::BTreeMap::new();
        for term in module.terms() {
            match term {
                Term::Builtin(name) if self.variadic.contains_key(name) => *used.entry(name.clone()).or_insert(0) += 1,
                Term::Call(callee, _) => {
                    if let Term::Builtin(name) = module.term(*callee)
                        && self.variadic.contains_key(name)
                    {
                        *used.entry(name.clone()).or_insert(0) -= 1;
                    }
                }
                _ => {}
            }
        }
        for (name, _) in used.into_iter().filter(|(_, count)| *count > 0) {
            let Some(ty) = self.variadic.get(&name).cloned() else { continue };
            let (_, function) = Params::split(&ty);
            let Some(("->", [params, _])) = function.call() else { continue };
            if params.items().and_then(Params::read).is_none_or(|params| params.rest.len() != 1) {
                continue;
            }
            let scope = self.scope.clone();
            let whole = self.written(&scope, &TypeExpr::read(&ty)?)?;
            let context = self.kernel.assume(scope.context, Count::Many, whole)?;
            let alternative = format!("{name}/rest");
            self.bind_variable(&alternative, context, ty.span)?;
            if let Some(Name::Overload(overload)) = self.names.get_mut(&name) {
                Arc::make_mut(overload).whole = Some(alternative);
            }
        }
        Ok(())
    }

    /// Returns the numbers of arguments of a library procedure with a rest parameter, if that has one type and no parameter is optional.
    pub(super) fn open_range(&self, name: &str) -> Option<Range> {
        let (_, function) = Params::split(self.variadic.get(name)?);
        let (_, [params, _]) = function.call()? else { return None };
        let params = Params::read(params.items()?)?;
        let count = params.required.len();
        if params.optional.is_empty() && params.rest.len() == 1 {
            Some(Range { required: count, most: count, has_rest: true })
        } else {
            None
        }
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
