//! Formals with optional parameters, as in Racket's `lambda`. A parameter `[x default]` is optional, and `x` is required. A lambda
//! with optional parameters expands to [`Core::OptionalLambda`], which the compiler lowers to a plain lambda.

use crate::expander::Expand;
use ragwort_compiler::front::steps::Step;
use ragwort_compiler::front::{Core, Formal, OptionalLambda, Position};

use crate::expand::{Ex, Expander};
use crate::scope::Scope;
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// A parameter of formals. The parameters are kept in the order they are written.
struct Param {
    id: Stx,
    default: Option<Stx>,
}

/// Parsed formals that have optional parameters.
pub(crate) struct Formals {
    params: Vec<Param>,
    rest: Option<Stx>,
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Returns whether `formals` are plain: a single identifier, or a list of identifiers that can have an identifier as its tail.
    pub(crate) fn plain_formals(&mut self, formals: Stx) -> Result<bool, ExpandError> {
        self.check_no_property(formals)?;
        Ok(match self.engine.tree.view(formals)? {
            View::Id => true,
            View::List(ids, rest) => ids.iter().chain(&rest).all(|&id| self.is_id(id)),
            _ => false,
        })
    }

    /// Parses `formals` that have optional parameters.
    pub(crate) fn formals(&mut self, formals: Stx) -> Result<Formals, ExpandError> {
        self.check_not_dotted(formals)?;
        let View::List(items, rest) = self.engine.tree.view(formals)? else { return Err(self.error(ExpandErrorKind::BadSyntax, formals)) };
        let mut params: Vec<Param> = Vec::new();
        for at in items {
            self.check_no_property(at)?;
            let (id, default) = match self.engine.tree.view(at)? {
                View::Id => (at, None),
                View::List(parts, None) if matches!(*parts, [id, _] if self.is_id(id)) => (parts[0], Some(parts[1])),
                _ => return Err(self.not_a_name(at)),
            };
            // As in Racket, a required parameter can't follow an optional one.
            if default.is_none() && params.iter().any(|param| param.default.is_some()) {
                return Err(self.error(ExpandErrorKind::BadSyntax, at));
            }
            params.push(Param { id, default });
        }
        if let Some(rest) = rest
            && !self.is_id(rest)
        {
            return Err(self.error(ExpandErrorKind::BadSyntax, rest));
        }
        Ok(Formals { params, rest })
    }

    /// Expands a lambda with optional parameters and passes the result to `then`. `formals` already has `scope` added, and `scope` is added to `body` too.
    ///
    /// Defaults are expanded in written order. Each default can refer only to earlier parameters.
    pub(crate) fn optional_lambda(
        &mut self,
        stx: Stx,
        formals: Formals,
        body: Vec<Stx>,
        scope: Scope,
        then: impl FnOnce(&mut Self, OptionalLambda<'gc>) -> Result<Ex<'a, 'gc>, ExpandError> + 'a,
    ) -> Result<Ex<'a, 'gc>, ExpandError> {
        let ids: Vec<Stx> = formals.params.iter().map(|param| param.id).chain(formals.rest).collect();
        self.distinct(&ids)?;
        let params = Vec::with_capacity(formals.params.len());
        let lambda = Optional { stx, left: formals.params.into_iter(), rest: formals.rest, body, scope, params };
        self.defaults(lambda, Box::new(then))
    }

    /// Binds the remaining parameters of an optional lambda, then expands the body. A default is expanded before its parameter is bound.
    fn defaults(&mut self, mut lambda: Optional<'gc>, then: Made<'a, 'gc>) -> Result<Ex<'a, 'gc>, ExpandError> {
        while let Some(param) = lambda.left.next() {
            let Some(default) = param.default else {
                let var = self.local(param.id)?;
                lambda.params.push(Formal { var, default: None });
                continue;
            };
            return Self::expr(default, move |this, default| {
                let var = this.local(param.id)?;
                lambda.params.push(Formal { var, default: Some(default) });
                this.defaults(lambda, then)
            });
        }
        let rest = lambda.rest.map(|id| self.local(id)).transpose()?;
        let body = self.scoped(&lambda.body, lambda.scope)?;
        Self::body_then(lambda.stx, body, move |this, body| {
            let at = Position::of(this.engine.mc, this.engine.tree.span(lambda.stx));
            let id = this.lambda_id();
            then(this, OptionalLambda { id, params: lambda.params, rest, body: Box::new(body), name: None, at })
        })
    }

    /// Expands a `lambda` whose `formals` are not plain.
    pub(crate) fn lambda_with(&mut self, stx: Stx, formals: Stx, body: Vec<Stx>, scope: Scope) -> Result<Ex<'a, 'gc>, ExpandError> {
        let formals = self.formals(formals)?;
        self.optional_lambda(stx, formals, body, scope, |_, lambda| Ok(Step::Done(Core::OptionalLambda(lambda))))
    }
}

/// The state of expanding a lambda with optional parameters: the parameters still to bind, and the parameters bound so far.
struct Optional<'gc> {
    stx: Stx,
    left: std::vec::IntoIter<Param>,
    rest: Option<Stx>,
    body: Vec<Stx>,
    scope: Scope,
    params: Vec<Formal<'gc>>,
}

/// The continuation that receives the expanded optional lambda.
type Made<'a, 'gc> = Box<dyn FnOnce(&mut Expander<'a, 'gc>, OptionalLambda<'gc>) -> Result<Ex<'a, 'gc>, ExpandError> + 'a>;

