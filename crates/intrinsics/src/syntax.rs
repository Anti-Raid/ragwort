//! Syntax-object intrinsics.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::syntax::Syntax;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::Fault;

use super::{CoreIntrinsic, Operands, boolean, made};

/// The intrinsics of this area.
pub(super) trait SyntaxOps {
    fn syntax<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl SyntaxOps for CoreIntrinsic {
    /// Evaluates a syntax-object intrinsic on `operands`.
    #[inline(never)]
    fn syntax<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::IsSyntax => boolean(Syntax::of(operands.get(0)).is_some()),
            CoreIntrinsic::IsIdentifier => boolean(ragwort_vm_core::syntax::is_identifier(mc, operands.get(0))),
            CoreIntrinsic::SyntaxMatch => {
                let matched = crate::syntax_case::matched(mc, operands.get(0), operands.get(1), fuel)?;
                made(mc, fuel, matched)
            }
            CoreIntrinsic::SyntaxBuild if operands.count() == 0 => return Err(Fault::Arity),
            CoreIntrinsic::SyntaxBuild => {
                let values: Vec<_> = operands.from(1).collect();
                let built = crate::syntax_case::build(mc, operands.get(0), &values, fuel)?;
                made(mc, fuel, built)
            }
            _ => unreachable!("{self:?} isn't a syntax procedure"),
        })
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `syntax`.
    pub enum SyntaxGroup in "syntax" calls run {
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

/// Runs operation `op` of the group.
#[inline(always)]
fn run<'gc>(op: SyntaxGroup, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    run_syntax(op, cx.mc, operands, &mut *cx.fuel)
}

/// Evaluates a syntax-object intrinsic on `operands`.
#[inline(always)]
fn run_syntax<'gc>(op: SyntaxGroup, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    Ok(match op {
        SyntaxGroup::SyntaxE => ragwort_vm_core::syntax::unwrap(mc, operands.get(0))?,
        SyntaxGroup::SyntaxToDatum => ragwort_vm_core::syntax::to_datum(mc, operands.get(0), fuel)?,
        SyntaxGroup::DatumToSyntax => {
            let syntax = ragwort_vm_core::syntax::to_syntax(mc, operands.get(0), operands.get(1), fuel)?;
            made(mc, fuel, syntax)
        }
        SyntaxGroup::BoundIdentifierEq => boolean(ragwort_vm_core::syntax::same_identifier(mc, operands.get(0), operands.get(1), fuel)?),
        SyntaxGroup::FreeIdentifierEq => boolean(ragwort_vm_core::syntax::same_binding(mc, operands.get(0), operands.get(1))?),
        SyntaxGroup::GenerateTemporaries => {
            let temporaries = ragwort_vm_core::syntax::temporaries(mc, operands.get(0), operands.get(1), fuel)?;
            made(mc, fuel, temporaries)
        }
    })
}
