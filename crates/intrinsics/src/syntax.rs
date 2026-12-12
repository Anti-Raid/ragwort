//! Syntax-object intrinsics.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::syntax::Syntax;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::Fault;

use super::{CoreIntrinsic, Operands};
use ragwort_vm_core::syntax::SyntaxObjects;
use ragwort_vm_core::syntax_case::SyntaxCase;

/// The intrinsics of this area.
pub(super) trait SyntaxOps {
    fn syntax<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl SyntaxOps for CoreIntrinsic {
    /// Evaluates a syntax-object intrinsic on `operands`.
    #[inline(never)]
    fn syntax<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::IsSyntax => Value::boolean(Syntax::of(operands.get(0)).is_some()),
            CoreIntrinsic::IsIdentifier => Value::boolean(SyntaxObjects(mc).is_identifier(operands.get(0))),
            CoreIntrinsic::SyntaxMatch => {
                let matched = SyntaxCase(mc).matched(operands.get(0), operands.get(1), fuel)?;
                fuel.made(mc, matched)
            }
            CoreIntrinsic::SyntaxBuild if operands.count() == 0 => return Err(Fault::Arity),
            CoreIntrinsic::SyntaxBuild => {
                let values: Vec<_> = operands.from(1).collect();
                let built = SyntaxCase(mc).build(operands.get(0), &values, fuel)?;
                fuel.made(mc, built)
            }
            _ => unreachable!("{self:?} isn't a syntax procedure"),
        })
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `syntax`.
    pub enum SyntaxGroup in "syntax" number 9 calls SyntaxGroup::dispatch {
        /// `(syntax-e stx)`: unwraps the immediate syntax layer of `stx`, returning an interned symbol,
        /// list/vector of syntax objects, or literal datum.
        SyntaxE = value("syntax-e", 1),
        /// `(syntax->datum stx)`: recursively unwraps syntax object `stx` and all nested syntax
        /// wrappers, producing a pure Scheme datum.
        SyntaxToDatum = value("syntax->datum", 1),
        /// `(datum->syntax context datum)`: wraps `datum` as a syntax object inheriting lexical scopes
        /// and source spans from `context` (or empty scopes if `context` is `#f`); existing nested
        /// syntax objects retain their original scoping.
        DatumToSyntax = value("datum->syntax", 2),
        /// `(bound-identifier=? a b)`: returns `#t` if identifiers `a` and `b` share identical symbolic
        /// names and identical lexical scope sets, meaning a binding for `a` would capture `b`.
        BoundIdentifierEq = value("bound-identifier=?", 2),
        /// `(free-identifier=? a b)`: returns `#t` if identifiers `a` and `b` resolve to the same lexical
        /// or top-level binding in their respective lexical environments.
        FreeIdentifierEq = value("free-identifier=?", 2),
        /// `(generate-temporaries list name)`: generates a list of fresh temporary identifiers
        /// corresponding to the elements of `list`, each tagged with a unique scope to prevent
        /// unintended capture; identifiers take their base symbol from the corresponding element (if an
        /// identifier) or default to `name`.
        GenerateTemporaries = value("generate-temporaries", 2),
    }
}

impl SyntaxGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        self.run_syntax(cx.mc, operands, &mut *cx.fuel)
    }

    /// Evaluates a syntax-object intrinsic on `operands`.
    #[inline(always)]
    fn run_syntax<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            SyntaxGroup::SyntaxE => SyntaxObjects(mc).unwrap(operands.get(0))?,
            SyntaxGroup::SyntaxToDatum => SyntaxObjects(mc).to_datum(operands.get(0), fuel)?,
            SyntaxGroup::DatumToSyntax => {
                let syntax = SyntaxObjects(mc).to_syntax(operands.get(0), operands.get(1), fuel)?;
                fuel.made(mc, syntax)
            }
            SyntaxGroup::BoundIdentifierEq => Value::boolean(SyntaxObjects(mc).same_identifier(operands.get(0), operands.get(1), fuel)?),
            SyntaxGroup::FreeIdentifierEq => Value::boolean(SyntaxObjects(mc).same_binding(operands.get(0), operands.get(1))?),
            SyntaxGroup::GenerateTemporaries => {
                let temporaries = SyntaxObjects(mc).temporaries(operands.get(0), operands.get(1), fuel)?;
                fuel.made(mc, temporaries)
            }
        })
    }
}
