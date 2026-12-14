//! Syntax-object intrinsics.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::syntax::Syntax;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::Fault;

use ragwort_types::pair::Pairs;
use ragwort_vm_core::CoreIntrinsic;
use ragwort_vm_core::kind::Kind;
use ragwort_vm_state::report::Failure;

use crate::objects::Condition;

use super::{Operands, facts};
use ragwort_vm_core::syntax::SyntaxObjects;
use ragwort_vm_core::syntax_case::SyntaxCase;

impl SyntaxGroup {
    /// Evaluates a syntax-object intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn syntax<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            SyntaxGroup::IsSyntax => Value::boolean(Syntax::of(operands.get(0)).is_some()),
            SyntaxGroup::IsIdentifier => Value::boolean(SyntaxObjects(mc).is_identifier(operands.get(0))),
            SyntaxGroup::SyntaxMatch => {
                let matched = SyntaxCase(mc).matched(operands.get(0), operands.get(1), fuel)?;
                fuel.made(mc, matched)
            }
            SyntaxGroup::SyntaxBuild if operands.count() == 0 => return Err(Fault::Arity),
            SyntaxGroup::SyntaxBuild => {
                let values: Vec<_> = operands.from(1).collect();
                let built = SyntaxCase(mc).build(operands.get(0), &values, fuel)?;
                fuel.made(mc, built)
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Evaluates an error-object intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn condition<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            SyntaxGroup::MakeSyntaxError if operands.count() < 2 => return Err(Fault::Arity),
            SyntaxGroup::MakeSyntaxError => {
                let pairs = Pairs::new(mc);
                let mut irritants = Value::NULL;
                for i in (1..operands.count()).rev() {
                    irritants = pairs.cons(operands.get(i), irritants)?.value(mc);
                }
                fuel.made(mc, Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault: Fault::Syntax, operation: None })?, operands.get(0), irritants, Value::FALSE)?))
            }
            _ => return Err(Fault::Malformed),
        })
    }
}

/// The operations of the group `syntax`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "syntax", number = 9, calls = SyntaxGroup::dispatch)]
pub enum SyntaxGroup {
    /// `(syntax-e stx)`: unwraps the immediate syntax layer of `stx`, returning an interned symbol,
    /// list/vector of syntax objects, or literal datum.
    #[op("syntax-e", 1)] SyntaxE,
    /// `(syntax->datum stx)`: recursively unwraps syntax object `stx` and all nested syntax
    /// wrappers, producing a pure Scheme datum.
    #[op("syntax->datum", 1)] SyntaxToDatum,
    /// `(datum->syntax context datum)`: wraps `datum` as a syntax object inheriting lexical scopes
    /// and source spans from `context` (or empty scopes if `context` is `#f`); existing nested
    /// syntax objects retain their original scoping.
    #[op("datum->syntax", 2)] DatumToSyntax,
    /// `(bound-identifier=? a b)`: returns `#t` if identifiers `a` and `b` share identical symbolic
    /// names and identical lexical scope sets, meaning a binding for `a` would capture `b`.
    #[op("bound-identifier=?", 2)] BoundIdentifierEq,
    /// `(free-identifier=? a b)`: returns `#t` if identifiers `a` and `b` resolve to the same lexical
    /// or top-level binding in their respective lexical environments.
    #[op("free-identifier=?", 2)] FreeIdentifierEq,
    /// `(generate-temporaries list name)`: generates a list of fresh temporary identifiers
    /// corresponding to the elements of `list`, each tagged with a unique scope to prevent
    /// unintended capture; identifiers take their base symbol from the corresponding element (if an
    /// identifier) or default to `name`.
    #[op("generate-temporaries", 2)] GenerateTemporaries,
    /// `(make-syntax-error message form subform ...)`: constructs a macro syntax error condition
    /// with explanatory `message`, identifying malformed `form` and relevant `subform` context.
    #[op("make-syntax-error", -3, TRUTHY)] MakeSyntaxError,
    /// `(syntax? x)`: returns `#t` if `x` is a syntax object, and `#f` otherwise.
    #[op("syntax?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Syntax))] IsSyntax,
    /// `(identifier? x)`: returns `#t` if syntax object `x` wraps a symbol, and `#f` otherwise.
    #[op("identifier?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Syntax, CoreIntrinsic::IsSyntax))] IsIdentifier,
    /// `(syntax-match pattern input)`: matches syntax `input` against compiled
    /// [`SyntaxPattern`](crate::objects::SyntaxPattern), returning a vector of matched pattern
    /// variable bindings on success, or `#f` if the pattern does not match.
    #[op("syntax-match", 2)] SyntaxMatch,
    /// `(syntax-build template value ...)`: instantiates
    /// [`SyntaxTemplate`](crate::objects::SyntaxTemplate) using the vector/list of pattern variable
    /// bindings `value ...` to construct a new syntax object.
    #[op("syntax-build", -2)] SyntaxBuild,
}

impl SyntaxGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            SyntaxGroup::IsSyntax | SyntaxGroup::IsIdentifier | SyntaxGroup::SyntaxMatch | SyntaxGroup::SyntaxBuild => self.syntax(cx.mc, operands, &mut *cx.fuel),
            SyntaxGroup::MakeSyntaxError => self.condition(cx.mc, operands, &mut *cx.fuel),
            _ => self.run_syntax(cx.mc, operands, &mut *cx.fuel),
        }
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
            _ => return Err(Fault::Malformed),
        })
    }
}
