//! Struct intrinsics.

use ragwort_types::gc::{Mutation, ScratchVec, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::table::Table;
use ragwort_types::vector::AnyVector;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::Fault;
use crate::objects::{self, StructFields, StructTypeFields};

use super::{Argument, CoreIntrinsic, Operands, TablesGroup};
use ragwort_vm_core::structs::Structs;

/// The intrinsics of this area.
pub(super) trait StructsOps {
    fn structs<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
    fn dot<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl StructsOps for CoreIntrinsic {
    /// Evaluates a struct-related intrinsic on `operands`.
    #[inline(never)]
    fn structs<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::MakeStructType => fuel.made(mc, Value::object(mc, Structs(mc).make_type(operands.get(0), operands.get(1), operands.get(2), operands.get(3), operands.get(4), Value::FALSE)?)),
            CoreIntrinsic::MakeStruct if operands.count() == 0 => return Err(Fault::Arity),
            CoreIntrinsic::MakeStruct => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                fuel.made(mc, Value::object(mc, Structs(mc).make(kind, operands.from(1))?))
            }
            CoreIntrinsic::IsStruct => Value::boolean(operands.get(0).downcast::<objects::Struct>(mc).is_some()),
            CoreIntrinsic::IsStructType => Value::boolean(operands.get(0).downcast::<objects::StructType>(mc).is_some()),
            CoreIntrinsic::StructSet => {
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
            CoreIntrinsic::SetStructFieldCheck => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).set_field_check(kind, operands.get(1).as_index()?, operands.get(2))?;
                fuel.made(mc, Value::VOID)
            }
            CoreIntrinsic::SetStructMeta => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).set_meta(kind, operands.get(1))?;
                Value::VOID
            }
            CoreIntrinsic::StructMeta => Structs(mc).meta(Structs(mc).meta_type(operands.get(0))?),
            CoreIntrinsic::StructMetaRef => {
                let kind = Structs(mc).meta_type(operands.get(0))?;
                let key = operands.get(1);
                // Hashing a string key reads all its characters.
                let strings = ragwort_types::string::Strings::new(mc);
                if let Some(text) = strings.string(key) {
                    fuel.spend_work(mc, ragwort_types::string::len(&strings, text) as u64)?;
                }
                Structs(mc).meta_entry(kind, key)?.0
            }
            CoreIntrinsic::StructFieldCheck => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).field_check(kind, operands.get(1).as_index()?)
            }
            _ => unreachable!("{self:?} isn't a struct procedure"),
        })
    }

    /// Evaluates `dot-ref` or `dot-set!`: `v.name` on a table or a struct.
    #[inline(never)]
    fn dot<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let (value, name, owner) = (operands.get(0), operands.get(1), operands.get(2));
        if let Some(table) = Table::of(value) {
            TablesGroup::charge(mc, table, name, fuel)?;
            let result = if self == CoreIntrinsic::DotRef {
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
        if self == CoreIntrinsic::DotRef {
            return Ok(fields.get(field));
        }
        Structs(mc).dot_assignable(kind, field)?;
        fields.set(mc, field, operands.get(3));
        Ok(Value::VOID)
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `structs`.
    pub enum StructsGroup in "structs" number 7 calls StructsGroup::dispatch {
        /// `(struct-fields type)`: returns a list of symbols representing field names declared by
        /// `type`, ordering inherited supertype fields before subtype fields. Private fields are left out.
        StructFields = value("struct-fields", 1, TRUTHY),
        /// `(struct-field-mutable? type k)`: returns `#t` if the field at position `k` of
        /// `(struct-fields type)` is declared mutable, and `#f` otherwise.
        IsStructFieldMutable = value("struct-field-mutable?", 2, FOLD | REORDER),
        /// `(struct-type s)`: returns the struct type descriptor associated with struct instance `s`.
        StructType = value("struct-type", 1, FOLD | REORDER | TRUTHY),
        /// `(struct->list s)`: returns a newly allocated list containing the field values of struct
        /// instance `s`, ordered according to `(struct-fields (struct-type s))`. Private fields are left out.
        StructToList = value("struct->list", 1, TRUTHY),
        /// `(struct-field-writable? type k)`: returns `#t` if a program can assign the field at position `k` of
        /// `(struct-fields type)`, and `#f` otherwise. A mutable field that only the host writes is not writable.
        IsStructFieldWritable = value("struct-field-writable?", 2, FOLD | REORDER),
    }
}

impl StructsGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        self.run_root(cx.mc, operands, &mut *cx.fuel)
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            // Reflection leaves private fields out.
            StructsGroup::StructFields => {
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
            StructsGroup::IsStructFieldMutable => {
                // The position counts the fields that `struct-fields` lists.
                let kind = Structs(mc).type_of(operands.get(0))?;
                let field = Structs(mc).public_field(kind, operands.get(1).as_index()?).ok_or(Fault::OutOfRange)?;
                Value::boolean(Structs(mc).is_mutable(kind, field))
            }
            StructsGroup::IsStructFieldWritable => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                let field = Structs(mc).public_field(kind, operands.get(1).as_index()?).ok_or(Fault::OutOfRange)?;
                Value::boolean(Structs(mc).is_assignable(kind, field))
            }
            StructsGroup::StructType => {
                let made_as = operands.get(0).downcast::<objects::Struct>(mc).and_then(|instance| instance.kind(mc)).ok_or(Fault::WrongType)?;
                Value::object(mc, made_as)
            }
            StructsGroup::StructToList => {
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
        })
    }
}
