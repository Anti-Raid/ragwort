//! Struct intrinsics.

use ragwort_types::gc::{Mutation, ScratchVec, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::table::Table;
use ragwort_types::vector::AnyVector;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::{Fault, equal};
use crate::objects::{self, StructFields, StructTypeFields};

use super::{CoreIntrinsic, Operands, boolean, index, made, tables};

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
            CoreIntrinsic::MakeStructType => made(mc, fuel, Value::object(mc, ragwort_vm_core::structs::make_type(mc, operands.get(0), operands.get(1), operands.get(2), operands.get(3), operands.get(4), Value::FALSE)?)),
            CoreIntrinsic::MakeStruct if operands.count() == 0 => return Err(Fault::Arity),
            CoreIntrinsic::MakeStruct => {
                let kind = ragwort_vm_core::structs::type_of(mc, operands.get(0))?;
                made(mc, fuel, Value::object(mc, ragwort_vm_core::structs::make(mc, kind, operands.from(1))?))
            }
            CoreIntrinsic::IsStruct => boolean(operands.get(0).downcast::<objects::Struct>(mc).is_some()),
            CoreIntrinsic::IsStructType => boolean(operands.get(0).downcast::<objects::StructType>(mc).is_some()),
            CoreIntrinsic::StructSet => {
                let kind = ragwort_vm_core::structs::type_of(mc, operands.get(1))?;
                let fields = ragwort_vm_core::structs::of(mc, operands.get(0), kind).ok_or(Fault::WrongType)?.items(mc);
                // An instance of this struct type is guaranteed to have allocated at least as
                // many fields as specified by the type descriptor.
                let field = index(operands.get(2))?;
                if field >= kind.fields(mc) as usize {
                    return Err(Fault::OutOfRange);
                }
                if !ragwort_vm_core::structs::is_mutable(mc, kind, field) {
                    return Err(Fault::Immutable);
                }
                fields.set(mc, field, operands.get(3));
                Value::VOID
            }
            CoreIntrinsic::SetStructFieldCheck => {
                let kind = ragwort_vm_core::structs::type_of(mc, operands.get(0))?;
                ragwort_vm_core::structs::set_field_check(mc, kind, index(operands.get(1))?, operands.get(2))?;
                made(mc, fuel, Value::VOID)
            }
            CoreIntrinsic::SetStructMeta => {
                let kind = ragwort_vm_core::structs::type_of(mc, operands.get(0))?;
                ragwort_vm_core::structs::set_meta(mc, kind, operands.get(1))?;
                Value::VOID
            }
            CoreIntrinsic::StructMeta => ragwort_vm_core::structs::meta(mc, ragwort_vm_core::structs::meta_type(mc, operands.get(0))?),
            CoreIntrinsic::StructMetaRef => {
                let kind = ragwort_vm_core::structs::meta_type(mc, operands.get(0))?;
                let key = operands.get(1);
                // Hashing a string key reads all its characters.
                let strings = ragwort_types::string::Strings::new(mc);
                if let Some(text) = strings.string(key) {
                    fuel.spend(ragwort_types::string::len(&strings, text) as u64 / equal::PER_FUEL)?;
                }
                ragwort_vm_core::structs::meta_entry(mc, kind, key)?.0
            }
            CoreIntrinsic::StructFieldCheck => {
                let kind = ragwort_vm_core::structs::type_of(mc, operands.get(0))?;
                ragwort_vm_core::structs::field_check(mc, kind, index(operands.get(1))?)
            }
            _ => unreachable!("{self:?} isn't a struct procedure"),
        })
    }

    /// Evaluates `dot-ref` or `dot-set!`: `v.name` on a table or a struct.
    #[inline(never)]
    fn dot<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let (value, name, owner) = (operands.get(0), operands.get(1), operands.get(2));
        if let Some(table) = Table::of(value) {
            tables::charge(mc, table, name, fuel)?;
            let result = if self == CoreIntrinsic::DotRef {
                table.get(mc, name)?.unwrap_or(Value::NIL)
            } else {
                table.set(mc, name, operands.get(3))?;
                Value::VOID
            };
            return Ok(made(mc, fuel, result));
        }
        let instance = value.downcast::<objects::Struct>(mc).ok_or(Fault::WrongType)?;
        let kind = instance.kind(mc).ok_or(Fault::WrongType)?;
        let field = ragwort_vm_core::structs::field_named(mc, kind, name, owner).ok_or(Fault::NoField)?;
        let fields = instance.items(mc);
        if self == CoreIntrinsic::DotRef {
            return Ok(fields.get(field));
        }
        ragwort_vm_core::structs::dot_assignable(mc, kind, field)?;
        fields.set(mc, field, operands.get(3));
        Ok(Value::VOID)
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `structs`.
    pub enum StructsGroup in "structs" calls run {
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
    }
}

/// Runs operation `op` of the group.
#[inline(always)]
fn run<'gc>(op: StructsGroup, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    run_root(op, cx.mc, operands, &mut *cx.fuel)
}

/// Runs the operations of the group that have no function of their own.
#[inline(always)]
fn run_root<'gc>(op: StructsGroup, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    Ok(match op {
        // Reflection leaves private fields out.
        StructsGroup::StructFields => {
            let kind = ragwort_vm_core::structs::type_of(mc, operands.get(0))?;
            let names = AnyVector::of(kind.names(mc)).ok_or(Fault::Malformed)?;
            fuel.spend(names.len(mc) as u64 / equal::PER_FUEL)?;
            let mut listed = ScratchVec::new(mc);
            for i in 0..names.len(mc) {
                if !ragwort_vm_core::structs::is_private(mc, kind, i) {
                    listed.push(names.get(mc, i).ok_or(Fault::Malformed)?)?;
                }
            }
            made(mc, fuel, Pairs::new(mc).list(&listed)?)
        }
        StructsGroup::IsStructFieldMutable => {
            // The position counts the fields that `struct-fields` lists.
            let kind = ragwort_vm_core::structs::type_of(mc, operands.get(0))?;
            let field = ragwort_vm_core::structs::public_field(mc, kind, index(operands.get(1))?).ok_or(Fault::OutOfRange)?;
            boolean(ragwort_vm_core::structs::is_mutable(mc, kind, field))
        }
        StructsGroup::StructType => {
            let made_as = operands.get(0).downcast::<objects::Struct>(mc).and_then(|instance| instance.kind(mc)).ok_or(Fault::WrongType)?;
            Value::object(mc, made_as)
        }
        StructsGroup::StructToList => {
            let instance = operands.get(0).downcast::<objects::Struct>(mc).ok_or(Fault::WrongType)?;
            let (kind, fields) = (instance.kind(mc).ok_or(Fault::Malformed)?, instance.items(mc));
            fuel.spend(fields.len() as u64 / equal::PER_FUEL)?;
            let mut listed = ScratchVec::new(mc);
            for i in 0..fields.len() {
                if !ragwort_vm_core::structs::is_private(mc, kind, i) {
                    listed.push(fields.get(i))?;
                }
            }
            made(mc, fuel, Pairs::new(mc).list(&listed)?)
        }
    })
}
