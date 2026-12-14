//! String builder and string buffer intrinsics. The operations themselves are in [`ragwort_common_core::builder`], which the Wasm
//! runtime shares.

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_core::HostContext;
use ragwort_common_core::builder::Builders;

use crate::objects::{StringBuffer, StringBufferFields, StringBuilder};
use crate::Fuel;
use crate::Fault;


use super::{Operands, Argument};
use crate::Intrinsic;

impl BuilderArea {
    /// Evaluates a string builder intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn builder<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeStringBuilder => {
                let builder = Builders(mc).make_builder(operands.get(0).as_index()?)?;
                fuel.made(mc, Value::object(mc, builder))
            }
            Intrinsic::IsStringBuilder => Value::boolean(operands.get(0).downcast::<StringBuilder>(mc).is_some()),
            Intrinsic::StringBuilderLengthAfter => {
                let length = operands.get(0).as_index()?;
                Value::fixnum((length + Builders(mc).bytes_of(operands.get(1))?) as i64).ok_or(Fault::OutOfRange)?
            }
            Intrinsic::MakeStringBuffer => {
                let buffer = Builders(mc).make_buffer(operands.get(0).as_index()?)?;
                fuel.made(mc, Value::object(mc, buffer))
            }
            Intrinsic::IsStringBuffer => Value::boolean(operands.get(0).downcast::<StringBuffer>(mc).is_some()),
            _ => return Err(Fault::Malformed),
        })
    }
}

/// Runs the operations of the area `builder`.
pub(crate) struct BuilderArea;

impl BuilderArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::MakeStringBuilder | Intrinsic::IsStringBuilder | Intrinsic::StringBuilderLengthAfter | Intrinsic::MakeStringBuffer | Intrinsic::IsStringBuffer => Self::builder(op, cx.mc, operands, &mut *cx.fuel),
            _ => Self::run_builder(op, cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Evaluates a string builder intrinsic on `operands`.
    #[inline(always)]
    fn run_builder<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::StringBuilderAdd => {
                let builders = Builders(mc);
                let builder = builders.builder_of(operands.get(0))?;
                let length = builders.length_in(builder, operands.get(1).as_index()?)?;
                let target = builders.add(builder, length, operands.get(2), fuel)?.unwrap_or(builder);
                fuel.made(mc, Value::object(mc, target))
            }
            Intrinsic::StringBuilderToString => {
                let builders = Builders(mc);
                let builder = builders.builder_of(operands.get(0))?;
                let length = builders.length_in(builder, operands.get(1).as_index()?)?;
                let string = builders.builder_to_string(builder, length, fuel)?;
                fuel.made(mc, string)
            }
            Intrinsic::StringBufferAdd => {
                let builders = Builders(mc);
                builders.buffer_add(builders.buffer_of(operands.get(0))?, operands.get(1), fuel)?;
                fuel.made(mc, Value::VOID)
            }
            Intrinsic::StringBufferLength => {
                let buffer = Builders(mc).buffer_of(operands.get(0))?;
                Value::fixnum(buffer.chars(mc) as i64).expect("lengths are fixnums")
            }
            Intrinsic::StringBufferToString => {
                let builders = Builders(mc);
                let string = builders.buffer_to_string(builders.buffer_of(operands.get(0))?, fuel)?;
                fuel.made(mc, string)
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
