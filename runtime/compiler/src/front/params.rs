//! The `params` pass: expands the lambdas with optional parameters that `lower` keeps as written into plain [`L0`]. It always runs,
//! right after `lower`, so no other pass and no back end sees them.

use ragwort_common_types::gc::Value;
use ragwort_common_intrinsics::Intrinsic;

use crate::front::ir::Supply;
use crate::front::ir::l0::{self, Clause, Id, L0, Node};
use crate::front::{CompileError, Prim, Var};

#[cfg(test)]
#[path = "tests/params.rs"]
mod tests;

/// Expands the optional lambdas of the form at `root`.
pub(crate) fn run<'id, 'gc>(tree: &mut L0<'id, 'gc>, root: Id<'id>, supply: &mut Supply) -> Result<(), CompileError> {
    let optionals: Vec<Id<'id>> = tree.deep(root).filter(|&id| matches!(tree[id], Node::OptionalLambda(..))).collect();
    let mut pass = Params { tree, supply };
    for at in optionals {
        pass.optional(at)?;
    }
    Ok(())
}

struct Params<'p, 'id, 'gc> {
    tree: &'p mut L0<'id, 'gc>,
    supply: &'p mut Supply,
}

impl<'id, 'gc> Params<'_, 'id, 'gc> {
    /// Sets the source site of the nodes added from now on to that of `id`.
    fn at(&mut self, id: Id<'id>) {
        let site = self.tree.site(id);
        self.tree.at(site);
    }

    /// Expands the optional lambda at `at` into a plain lambda.
    ///
    /// A parameter with a default is received in a fresh variable. The body is wrapped in a `let` that binds the parameter: to its
    /// default if the received value is unsupplied, and to the received value otherwise. These `let`s nest in written order, so a
    /// default can refer to earlier parameters.
    ///
    /// For `(lambda (a [b (+ a 1)]) body)` the result is `(lambda (a b0) (let ([b (if (eq? b0 #<unsupplied>) (+ a 1) b0)]) body))`.
    fn optional(&mut self, at: Id<'id>) -> Result<(), CompileError> {
        let Node::OptionalLambda(fun, formals) = self.tree[at] else { return Ok(()) };
        self.at(at);
        let id = self.tree[fun].id;
        let Clause { params, rest, mut body, .. } = self.tree.single(fun).expect("an optional lambda has one clause");
        let written: Vec<Var> = self.tree[params].to_vec();
        let formals: Vec<l0::Formal<'id>> = self.tree[formals].to_vec();
        // A parameter with a default is received in a fresh variable. Any other parameter is received in its own variable.
        let mut raws = Vec::with_capacity(written.len());
        for (formal, &var) in formals.iter().zip(&written) {
            let raw = if formal.default.is_some() {
                self.supply.fresh_var()
            } else {
                var
            };
            raws.push(raw);
        }
        for ((formal, &var), &raw) in formals.iter().zip(&written).zip(&raws).rev() {
            let Some(default) = formal.default else { continue };
            let operands = [self.tree.add(Node::Ref(raw)), self.tree.add(Node::Quote(Value::UNSUPPLIED))];
            let operands = self.tree.list(operands);
            let missing = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
            let given = self.tree.add(Node::Ref(raw));
            let value = self.tree.add(Node::If(missing, default, given));
            let binds = self.tree.list([(var, value)]);
            body = self.tree.add(Node::Let(binds, body));
        }
        let optional = formals.iter().filter(|formal| formal.default.is_some()).count();
        let optional = u32::try_from(optional).map_err(|_| CompileError::TooManyOptional(id))?;
        let params = self.tree.list(raws);
        self.tree[fun].clauses = self.tree.list([Clause { params, optional, rest, body }]);
        self.tree.set(at, Node::Lambda(fun));
        Ok(())
    }

}
