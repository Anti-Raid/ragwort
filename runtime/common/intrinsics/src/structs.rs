//! Struct intrinsics.

use ragwort_common_types::gc::{Mutation, ScratchVec, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::table::Table;
use ragwort_common_types::vector::AnyVector;
use ragwort_common_core::HostContext;

use crate::Fuel;
use crate::Fault;
use crate::objects::{self, StructFields, StructTypeFields};


use super::{Argument, Operands};
use ragwort_common_core::structs::Structs;
use crate::Intrinsic;

impl StructsArea {
    /// Evaluates a struct-related intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn structs<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeStructType => fuel.made(mc, Value::object(mc, Structs(mc).make_type(operands.get(0), operands.get(1), operands.get(2), operands.get(3), operands.get(4), Value::FALSE)?)),
            Intrinsic::MakeStruct if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::MakeStruct => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                fuel.made(mc, Value::object(mc, Structs(mc).make(kind, operands.from(1))?))
            }
            Intrinsic::IsStruct => Value::boolean(operands.get(0).downcast::<objects::Struct>(mc).is_some()),
            Intrinsic::IsStructType => Value::boolean(operands.get(0).downcast::<objects::StructType>(mc).is_some()),
            Intrinsic::StructSet => {
                let kind = Structs(mc).type_of(operands.get(1))?;
                let fields = Structs(mc).of(operands.get(0), kind).ok_or(Fault::WrongType)?.items(mc);
                // An instance of this struct type is guaranteed to have allocated at least as
                // many fields as specified by the type descriptor.
                let field = operands.get(2).as_index()?;
                if field >= kind.fields(mc) as usize {
                    return Err(Fault::OutOfRange);
                }
                if !Structs(mc).is_assignable(kind, field) {
                    return Err(Fault::Immutable);
                }
                fields.set(mc, field, operands.get(3));
                Value::VOID
            }
            Intrinsic::SetStructFieldCheck => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).set_field_check(kind, operands.get(1).as_index()?, operands.get(2))?;
                fuel.made(mc, Value::VOID)
            }
            Intrinsic::SetStructMeta => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).set_meta(kind, operands.get(1))?;
                Value::VOID
            }
            Intrinsic::StructMeta => Structs(mc).meta(Structs(mc).meta_type(operands.get(0))?),
            Intrinsic::StructMetaRef => {
                let kind = Structs(mc).meta_type(operands.get(0))?;
                let key = operands.get(1);
                // Hashing a string key reads all its characters.
                let strings = ragwort_common_types::string::Strings::new(mc);
                if let Some(text) = strings.string(key) {
                    fuel.spend_work(mc, ragwort_common_types::string::len(&strings, text) as u64)?;
                }
                Structs(mc).meta_entry(kind, key)?.0
            }
            Intrinsic::StructFieldCheck => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).field_check(kind, operands.get(1).as_index()?)
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Evaluates `dot-ref` or `dot-set!`: `v.name` on a table or a struct.
    #[inline(never)]
    pub(super) fn dot<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let (value, name, owner) = (operands.get(0), operands.get(1), operands.get(2));
        if let Some(table) = Table::of(value) {
            crate::TablesArea::charge(mc, table, name, fuel)?;
            let result = if op == Intrinsic::DotRef {
                table.get(mc, name)?.unwrap_or(Value::NIL)
            } else {
                table.set(mc, name, operands.get(3))?;
                Value::VOID
            };
            return Ok(fuel.made(mc, result));
        }
        let instance = value.downcast::<objects::Struct>(mc).ok_or(Fault::WrongType)?;
        let kind = instance.kind(mc).ok_or(Fault::WrongType)?;
        let field = Structs(mc).field_named(kind, name, owner).ok_or(Fault::NoField)?;
        let fields = instance.items(mc);
        if op == Intrinsic::DotRef {
            return Ok(fields.get(field));
        }
        Structs(mc).dot_assignable(kind, field)?;
        fields.set(mc, field, operands.get(3));
        Ok(Value::VOID)
    }
}

/// Runs the operations of the area `structs`.
pub(crate) struct StructsArea;

impl StructsArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::MakeStructType | Intrinsic::MakeStruct | Intrinsic::IsStruct | Intrinsic::IsStructType | Intrinsic::StructSet | Intrinsic::SetStructFieldCheck | Intrinsic::SetStructMeta | Intrinsic::StructMeta | Intrinsic::StructMetaRef | Intrinsic::StructFieldCheck => {
                Self::structs(op, cx.mc, operands, &mut *cx.fuel)
            }
            Intrinsic::DotRef | Intrinsic::DotSet => Self::dot(op, cx.mc, operands, &mut *cx.fuel),
            _ => Self::run_root(op, cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::IsStructDerivedFrom => Value::boolean(Structs(mc).of(operands.get(0), Structs(mc).type_of(operands.get(1))?).is_some()),
            Intrinsic::VariantIndex => Structs(mc).variant_index(operands.get(0), operands.get(1))?,
            Intrinsic::StructRef => Structs(mc).field_of(operands.get(0), operands.get(1), operands.get(2).as_index()?)?,
            Intrinsic::StructField | Intrinsic::StructFixedField => Structs(mc).field(operands.get(0), operands.get(1).as_index()?)?,
            // Reflection leaves private fields out.
            Intrinsic::StructFields => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                let names = AnyVector::of(kind.names(mc)).ok_or(Fault::Malformed)?;
                fuel.spend_work(mc, names.len(mc) as u64)?;
                let mut listed = ScratchVec::new(mc);
                for i in 0..names.len(mc) {
                    if !Structs(mc).is_private(kind, i) {
                        listed.push(names.get(mc, i).ok_or(Fault::Malformed)?)?;
                    }
                }
                fuel.made(mc, Pairs::new(mc).list(&listed)?)
            }
            Intrinsic::IsStructFieldMutable => {
                // The position counts the fields that `struct-fields` lists.
                let kind = Structs(mc).type_of(operands.get(0))?;
                let field = Structs(mc).public_field(kind, operands.get(1).as_index()?).ok_or(Fault::OutOfRange)?;
                Value::boolean(Structs(mc).is_mutable(kind, field))
            }
            Intrinsic::IsStructFieldWritable => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                let field = Structs(mc).public_field(kind, operands.get(1).as_index()?).ok_or(Fault::OutOfRange)?;
                Value::boolean(Structs(mc).is_assignable(kind, field))
            }
            Intrinsic::StructType => {
                let made_as = operands.get(0).downcast::<objects::Struct>(mc).and_then(|instance| instance.kind(mc)).ok_or(Fault::WrongType)?;
                Value::object(mc, made_as)
            }
            Intrinsic::StructToList => {
                let instance = operands.get(0).downcast::<objects::Struct>(mc).ok_or(Fault::WrongType)?;
                let (kind, fields) = (instance.kind(mc).ok_or(Fault::Malformed)?, instance.items(mc));
                fuel.spend_work(mc, fields.len() as u64)?;
                let mut listed = ScratchVec::new(mc);
                for i in 0..fields.len() {
                    if !Structs(mc).is_private(kind, i) {
                        listed.push(fields.get(i))?;
                    }
                }
                fuel.made(mc, Pairs::new(mc).list(&listed)?)
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
