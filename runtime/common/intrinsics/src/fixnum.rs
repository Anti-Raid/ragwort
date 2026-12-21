//! The fixnum intrinsic: `fixnum?`, which holds for any fixnum.

use ragwort_common_types::gc::Value;
use ragwort_common_core::HostContext;

use crate::Fault;

use super::Operands;
use crate::Intrinsic;

/// Runs the operations of the area `fixnum`.
pub(crate) struct FixnumArea;

impl FixnumArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, _: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        if op == Intrinsic::IsFixnum {
            return Ok(Value::boolean(operands.get(0).is_fixnum()));
        }
        Err(Fault::Malformed)
    }
}
