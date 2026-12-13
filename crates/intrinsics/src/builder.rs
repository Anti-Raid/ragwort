//! String builder and string buffer intrinsics. The operations themselves are in [`ragwort_vm_core::builder`], which the Wasm
//! runtime shares.

use ragwort_types::gc::{Mutation, Value};
use ragwort_vm_core::HostContext;
use ragwort_vm_core::builder::Builders;

use crate::objects::{StringBuffer, StringBufferFields, StringBuilder};
use crate::op::Fuel;
use crate::Fault;

use super::{CoreIntrinsic, Operands, Argument};

/// The intrinsics of this area.
pub(super) trait BuilderOps {
    fn builder<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl BuilderOps for CoreIntrinsic {
    /// Evaluates a string builder intrinsic on `operands`.
    #[inline(never)]
    fn builder<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::MakeStringBuilder => {
                let builder = Builders(mc).make_builder(operands.get(0).as_index()?)?;
                fuel.made(mc, Value::object(mc, builder))
            }
            CoreIntrinsic::IsStringBuilder => Value::boolean(operands.get(0).downcast::<StringBuilder>(mc).is_some()),
            CoreIntrinsic::StringBuilderLengthAfter => {
                let length = operands.get(0).as_index()?;
                Value::fixnum((length + Builders(mc).bytes_of(operands.get(1))?) as i64).ok_or(Fault::OutOfRange)?
            }
            CoreIntrinsic::MakeStringBuffer => {
                let buffer = Builders(mc).make_buffer(operands.get(0).as_index()?)?;
                fuel.made(mc, Value::object(mc, buffer))
            }
            CoreIntrinsic::IsStringBuffer => Value::boolean(operands.get(0).downcast::<StringBuffer>(mc).is_some()),
            _ => unreachable!("{self:?} isn't a string builder procedure"),
        })
    }
}

/// The operations of the group `builder`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "builder", number = 4, calls = BuilderGroup::dispatch)]
pub enum BuilderGroup {
    /// `(string-builder-add! builder length x)`: appends character or string `x` to the first `length` bytes of `builder`.
    /// Returns the builder that holds the result: `builder` itself if `length` is all it holds and it has room, or else a new one.
    /// So the first `length` bytes of a builder never change, and a loop that a continuation enters again builds the right string.
    #[op("string-builder-add!", 3, TRUTHY)] StringBuilderAdd,
    /// `(string-builder->string builder length)`: returns the string of the first `length` bytes of `builder`.
    #[op("string-builder->string", 2, TRUTHY)] StringBuilderToString,
    /// `(string-buffer-add! buffer x)`: appends character or string `x` to string buffer `buffer`.
    #[op("string-buffer-add!", 2, TRUTHY)] StringBufferAdd,
    /// `(string-buffer-length buffer)`: returns the number of characters in string buffer `buffer`.
    #[op("string-buffer-length", 1, REORDER | TRUTHY)] StringBufferLength,
    /// `(string-buffer->string buffer)`: returns the string of the characters in string buffer `buffer`. The buffer can still be
    /// added to. That does not change the string.
    #[op("string-buffer->string", 1, TRUTHY)] StringBufferToString,
}

impl BuilderGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        self.run_builder(cx.mc, operands, &mut *cx.fuel)
    }

    /// Evaluates a string builder intrinsic on `operands`.
    #[inline(always)]
    fn run_builder<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            BuilderGroup::StringBuilderAdd => {
                let builders = Builders(mc);
                let builder = builders.builder_of(operands.get(0))?;
                let length = builders.length_in(builder, operands.get(1).as_index()?)?;
                let target = builders.add(builder, length, operands.get(2), fuel)?.unwrap_or(builder);
                fuel.made(mc, Value::object(mc, target))
            }
            BuilderGroup::StringBuilderToString => {
                let builders = Builders(mc);
                let builder = builders.builder_of(operands.get(0))?;
                let length = builders.length_in(builder, operands.get(1).as_index()?)?;
                let string = builders.builder_to_string(builder, length, fuel)?;
                fuel.made(mc, string)
            }
            BuilderGroup::StringBufferAdd => {
                let builders = Builders(mc);
                builders.buffer_add(builders.buffer_of(operands.get(0))?, operands.get(1), fuel)?;
                fuel.made(mc, Value::VOID)
            }
            BuilderGroup::StringBufferLength => {
                let buffer = Builders(mc).buffer_of(operands.get(0))?;
                Value::fixnum(buffer.chars(mc) as i64).expect("lengths are fixnums")
            }
            BuilderGroup::StringBufferToString => {
                let builders = Builders(mc);
                let string = builders.buffer_to_string(builders.buffer_of(operands.get(0))?, fuel)?;
                fuel.made(mc, string)
            }
        })
    }
}
