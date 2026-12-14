//! Struct intrinsics.

use ragwort_types::gc::{Mutation, ScratchVec, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::table::Table;
use ragwort_types::vector::AnyVector;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::Fault;
use crate::objects::{self, StructFields, StructTypeFields};

use ragwort_vm_core::kind::Kind;

use super::{Argument, Operands, TablesGroup, facts};
use ragwort_vm_core::structs::Structs;

impl StructsGroup {
    /// Evaluates a struct-related intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn structs<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            StructsGroup::MakeStructType => fuel.made(mc, Value::object(mc, Structs(mc).make_type(operands.get(0), operands.get(1), operands.get(2), operands.get(3), operands.get(4), Value::FALSE)?)),
            StructsGroup::MakeStruct if operands.count() == 0 => return Err(Fault::Arity),
            StructsGroup::MakeStruct => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                fuel.made(mc, Value::object(mc, Structs(mc).make(kind, operands.from(1))?))
            }
            StructsGroup::IsStruct => Value::boolean(operands.get(0).downcast::<objects::Struct>(mc).is_some()),
            StructsGroup::IsStructType => Value::boolean(operands.get(0).downcast::<objects::StructType>(mc).is_some()),
            StructsGroup::StructSet => {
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
            StructsGroup::SetStructFieldCheck => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).set_field_check(kind, operands.get(1).as_index()?, operands.get(2))?;
                fuel.made(mc, Value::VOID)
            }
            StructsGroup::SetStructMeta => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).set_meta(kind, operands.get(1))?;
                Value::VOID
            }
            StructsGroup::StructMeta => Structs(mc).meta(Structs(mc).meta_type(operands.get(0))?),
            StructsGroup::StructMetaRef => {
                let kind = Structs(mc).meta_type(operands.get(0))?;
                let key = operands.get(1);
                // Hashing a string key reads all its characters.
                let strings = ragwort_types::string::Strings::new(mc);
                if let Some(text) = strings.string(key) {
                    fuel.spend_work(mc, ragwort_types::string::len(&strings, text) as u64)?;
                }
                Structs(mc).meta_entry(kind, key)?.0
            }
            StructsGroup::StructFieldCheck => {
                let kind = Structs(mc).type_of(operands.get(0))?;
                Structs(mc).field_check(kind, operands.get(1).as_index()?)
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Evaluates `dot-ref` or `dot-set!`: `v.name` on a table or a struct.
    #[inline(never)]
    pub(super) fn dot<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let (value, name, owner) = (operands.get(0), operands.get(1), operands.get(2));
        if let Some(table) = Table::of(value) {
            TablesGroup::charge(mc, table, name, fuel)?;
            let result = if self == StructsGroup::DotRef {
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
        if self == StructsGroup::DotRef {
            return Ok(fields.get(field));
        }
        Structs(mc).dot_assignable(kind, field)?;
        fields.set(mc, field, operands.get(3));
        Ok(Value::VOID)
    }
}

/// The operations of the group `structs`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "structs", number = 7, calls = StructsGroup::dispatch)]
pub enum StructsGroup {
    /// `(struct-fields type)`: returns a list of symbols representing field names declared by
    /// `type`, ordering inherited supertype fields before subtype fields. Private fields are left out.
    #[op("struct-fields", 1, TRUTHY)] StructFields,
    /// `(struct-field-mutable? type k)`: returns `#t` if the field at position `k` of
    /// `(struct-fields type)` is declared mutable, and `#f` otherwise.
    #[op("struct-field-mutable?", 2, FOLD | REORDER)] IsStructFieldMutable,
    /// `(struct-type s)`: returns the struct type descriptor associated with struct instance `s`.
    #[op("struct-type", 1, FOLD | REORDER | TRUTHY)] StructType,
    /// `(struct->list s)`: returns a newly allocated list containing the field values of struct
    /// instance `s`, ordered according to `(struct-fields (struct-type s))`. Private fields are left out.
    #[op("struct->list", 1, TRUTHY)] StructToList,
    /// `(struct-field-writable? type k)`: returns `#t` if a program can assign the field at position `k` of
    /// `(struct-fields type)`, and `#f` otherwise. A mutable field that only the host writes is not writable.
    #[op("struct-field-writable?", 2, FOLD | REORDER)] IsStructFieldWritable,
    /// `(make-struct-type name parent fields field-flags flags)`: internal compiler intrinsic
    /// constructing a new struct type descriptor; see [`crate::structs::Structs::make_type`]. Flagged as
    /// [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("make-struct-type", 5, TRUTHY | COMPILER_ONLY)] MakeStructType,
    /// `(make-struct type v ...)`: internal compiler intrinsic allocating an instance of struct
    /// `type`, supplying field values corresponding to all declared fields. Flagged as
    /// [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("make-struct", -2, TRUTHY | COMPILER_ONLY)] MakeStruct,
    /// `(struct? v)`: returns `#t` if `v` is an instance of any struct type, and `#f` otherwise.
    #[op("struct?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Struct))] IsStruct,
    /// `(struct-type? v)`: returns `#t` if `v` is a struct type descriptor (e.g. `struct:name`),
    /// and `#f` otherwise.
    #[op("struct-type?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::StructType))] IsStructType,
    /// `(struct-derived-from? v type)`: returns `#t` if `v` is an instance of `type` or any
    /// descendant subtype in its inheritance hierarchy, and `#f` otherwise.
    #[op("struct-derived-from?", 2, FOLD | REORDER)] IsStructDerivedFrom,
    /// `(variant-index v type)`: returns `v`'s 0-based variant index within enum `type`, or `#f` if `v` is not an instance of `type`. See [`crate::structs::Structs::variant_index`].
    #[op("variant-index", 2, FOLD | REORDER)] VariantIndex,
    /// `(struct-ref s type k)`: internal compiler intrinsic reading field index `k` of struct
    /// instance `s`, validating that `s` instantiates `type`. Flagged as
    /// [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("struct-ref", 3, REORDER | COMPILER_ONLY)] StructRef,
    /// `(struct-field s k)`: unchecked field accessor emitted by the compiler when the instance
    /// type and field offset `k` have been statically verified. Flagged as
    /// [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("struct-field", 2, DISCARD | COMPILER_ONLY)] StructField,
    /// `(struct-fixed-field s k)`: unchecked immutable field accessor emitted by the compiler
    /// for statically verified struct types and immutable fields, enabling common subexpression
    /// elimination. Flagged as [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("struct-fixed-field", 2, DISCARD | COMPILER_ONLY)] StructFixedField,
    /// `(struct-set! s type k v)`: internal compiler intrinsic mutating field index `k` of struct
    /// instance `s` to `v`, validating `type` conformance and raising [`Fault::Immutable`](crate::Fault::Immutable) if the
    /// field is not mutable. Flagged as [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("struct-set!", 4, COMPILER_ONLY)] StructSet,
    /// `(set-struct-field-check! type k predicate)`: sets the predicate of field `k`, which `type` declares with one. The code
    /// of a `struct` form calls it once for each such field.
    #[op("set-struct-field-check!", 3, COMPILER_ONLY)] SetStructFieldCheck,
    /// `(set-struct-meta! type meta)`: sets the meta table of `type` to the table `meta`, and freezes `meta`. With `#f`, `type`
    /// has none. The code of a `struct` or `enum` form with `#:meta` calls it once.
    #[op("set-struct-meta!", 2, COMPILER_ONLY)] SetStructMeta,
    /// `(struct-meta v)`: returns the meta table of `v`, a struct type or an instance of one, or `#f` if it has none. A type
    /// without `#:meta` has the meta table of its nearest supertype with `#:meta`. The compiler folds it on a value of known type.
    #[op("struct-meta", 1)] StructMeta,
    /// `(struct-meta-ref v key)`: returns the entry for `key` in the meta table of `v`, a struct type or an instance of one, or `#f`
    /// if it has no meta table or the table has no such key. With a constant key it is emitted as `Op::StructMetaRefHinted`.
    #[op("struct-meta-ref", 2)] StructMetaRef,
    /// `(struct-field-check type k)`: returns the predicate of field `k` of `type`, or `#f`. A constructor of a subtype gets the
    /// predicates of the fields that it inherits this way.
    #[op("struct-field-check", 2, REORDER | COMPILER_ONLY)] StructFieldCheck,
    /// `(dot-ref v name owner)`: evaluates `v.name`. For tables, returns the entry for `name` or `#nil` if absent. For structs, returns field `name` (using module token `owner` to permit private field access; see [`crate::structs::Structs::field_named`]), failing with [`Fault::NoField`](crate::Fault::NoField) if absent. Flagged as [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("dot-ref", 3, REORDER | COMPILER_ONLY)] DotRef,
    /// `(dot-set! v name owner value)`: sets `v.name` to `value` using the same lookup rules as `dot-ref`, inserting missing keys into tables and requiring mutable fields on structs. Flagged as [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only).
    #[op("dot-set!", 4, TRUTHY | COMPILER_ONLY)] DotSet,
}

impl StructsGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            StructsGroup::MakeStructType | StructsGroup::MakeStruct | StructsGroup::IsStruct | StructsGroup::IsStructType | StructsGroup::StructSet | StructsGroup::SetStructFieldCheck | StructsGroup::SetStructMeta | StructsGroup::StructMeta | StructsGroup::StructMetaRef | StructsGroup::StructFieldCheck => {
                self.structs(cx.mc, operands, &mut *cx.fuel)
            }
            StructsGroup::DotRef | StructsGroup::DotSet => self.dot(cx.mc, operands, &mut *cx.fuel),
            _ => self.run_root(cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            StructsGroup::IsStructDerivedFrom => Value::boolean(Structs(mc).of(operands.get(0), Structs(mc).type_of(operands.get(1))?).is_some()),
            StructsGroup::VariantIndex => Structs(mc).variant_index(operands.get(0), operands.get(1))?,
            StructsGroup::StructRef => Structs(mc).field_of(operands.get(0), operands.get(1), operands.get(2).as_index()?)?,
            StructsGroup::StructField | StructsGroup::StructFixedField => Structs(mc).field(operands.get(0), operands.get(1).as_index()?)?,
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
            _ => return Err(Fault::Malformed),
        })
    }
}
