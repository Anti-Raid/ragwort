//! Struct facts in cp0: what tests and field reads tell about a value's struct type, and the struct rules that use them.

use super::*;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Returns the struct type descriptor if `expr` evaluates to a constant struct type object.
    pub(super) fn struct_type(&self, expr: Id<'d>) -> Option<Gc<'gc, StructType>> {
        match self.out[expr] {
            Node::Quote(kind) => kind.downcast::<StructType>(self.mc),
            _ => None,
        }
    }

    /// Returns the subject and the struct type of `test`, if it is `(struct-derived-from? subject 'type)`.
    pub(super) fn struct_test(&self, test: Id<'d>) -> Option<(Subject, Gc<'gc, StructType>)> {
        let Node::Intrinsic(prim, args) = self.out[test] else { return None };
        match (prim, &self.out[args]) {
            (Prim::Core(CoreIntrinsic::IsStructDerivedFrom), &[tested, kind]) => Some((self.subject(tested)?, self.struct_type(kind)?)),
            _ => None,
        }
    }

    /// Returns the subject and the enum's variants if `index` is `(variant-index subject 'enum)`.
    pub(super) fn switched(&self, index: Id<'d>) -> Option<(Subject, Vec<Gc<'gc, StructType>>)> {
        let Node::Intrinsic(Prim::Core(CoreIntrinsic::VariantIndex), args) = self.out[index] else { return None };
        let [tested, kind] = self.out[args] else { return None };
        Some((self.subject(tested)?, Structs(self.mc).variants(self.struct_type(kind)?)))
    }

    /// Encodes a statically known `variant-index` result (fixnum index or `#f`).
    pub(super) fn variant_value(&mut self, position: Option<usize>) -> Option<Id<'d>> {
        let value = match position {
            Some(position) => Value::fixnum(i64::try_from(position).ok()?)?,
            None => Value::FALSE,
        };
        Some(self.quote(value))
    }

    /// Identifies the tracking subject (an unassigned local variable or a module slot) accessed by expression `expr`.
    pub(super) fn subject(&self, expr: Id<'d>) -> Option<Subject> {
        match self.out[expr] {
            Node::Ref(var) if !self.assigned.contains(&var) => Some(Subject::Local(var)),
            Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), _) => Some(Subject::Slot(slot)),
            _ => None,
        }
    }

    pub(super) fn known(&self, subject: Subject) -> Option<&Known<'gc>> {
        match subject {
            Subject::Local(var) => self.derived.get(&var),
            Subject::Slot(slot) => self.slot_derived.get(&slot),
        }
    }

    pub(super) fn known_mut(&mut self, subject: Subject) -> Option<&mut Known<'gc>> {
        match subject {
            Subject::Local(var) => self.derived.get_mut(&var),
            Subject::Slot(slot) => self.slot_derived.get_mut(&slot),
        }
    }

    /// Records along the current control path that `subject` is an instance of `kind` (if `is` is true) or is not an instance (if `is` is false).
    pub(super) fn learn(&mut self, subject: Subject, kind: Gc<'gc, StructType>, is: bool) {
        if self.derives(subject, kind).is_some() {
            return;
        }
        let known = match subject {
            Subject::Local(var) => self.derived.or_default(var),
            Subject::Slot(slot) => self.slot_derived.entry(slot).or_default(),
        };
        if is {
            known.is.push(kind);
        } else {
            known.isnt.push(kind);
        }
        self.learned.push((subject, is));
    }

    /// Queries whether `subject` is known to instantiate or not instantiate struct type `kind`.
    pub(super) fn derives(&self, subject: Subject, kind: Gc<'gc, StructType>) -> Option<bool> {
        let mc = self.mc;
        if let Subject::Local(var) = subject
            && let Some(&(made_as, _)) = self.known_structs.get(&var)
        {
            return Some(Structs(mc).derives(made_as, kind));
        }
        let known = self.known(subject)?;
        // If a value is not an instance of a base type, it cannot be an instance of any subtype deriving from that base type.
        if known.isnt.iter().any(|&isnt| Structs(mc).derives(kind, isnt)) {
            return Some(false);
        }
        known.is.iter().find_map(|&is| {
            if Structs(mc).derives(is, kind) {
                Some(true)
            } else if Structs(mc).derives(kind, is) {
                None
            } else {
                // Under single-inheritance struct hierarchies, two types can only overlap if one is an ancestor of the other; disjoint branches imply the value cannot be both.
                Some(false)
            }
        })
    }

    /// Returns the builtin struct that `expr` is an instance of, if `expr` is a call of an operation that builds one. See
    /// [`Prim::builds`]. [`Cp0::learn_made`] learns the same of a variable bound to such a call.
    ///
    /// The instance is of the struct itself, and not of a subtype. The code of `#[derive(Group)]` checks each result for it.
    pub(super) fn built(&self, expr: Id<'d>) -> Option<Gc<'gc, StructType>> {
        let Node::Intrinsic(maker, _) = self.out[expr] else { return None };
        Structs(self.mc).builtin(maker.builds()?).ok()
    }

    /// Returns the exact concrete struct type of `expr` (from a constructor call, bound constructor,
    /// or sealed variantless type). Other type facts allow subtypes that could shadow field names.
    pub(super) fn exact_type(&self, expr: Id<'d>) -> Option<Gc<'gc, StructType>> {
        let mc = self.mc;
        if let Some(built) = self.built(expr) {
            return Some(built);
        }
        let subject = self.subject(expr);
        if let Some(Subject::Local(var)) = subject
            && let Some(&(made_as, _)) = self.known_structs.get(&var)
        {
            return Some(made_as);
        }
        if let Some((made_as, _)) = self.out.made_struct(mc, expr) {
            return Some(made_as);
        }
        let known = self.known(subject?)?;
        known.is.iter().copied().find(|&kind| Structs(mc).type_flags(kind).contains(structs::TypeFlags::SEALED) && Structs(mc).variants(kind).is_empty())
    }

    /// Returns the type whose meta table `expr` has, if known: a constant type or instance, an exact type, or an enum, whose
    /// variants have the enum's meta table.
    pub(super) fn meta_type(&self, expr: Id<'d>) -> Option<Gc<'gc, StructType>> {
        let mc = self.mc;
        if let Node::Quote(value) = self.out[expr] {
            return Structs(mc).meta_type(value).ok();
        }
        if let Some(exact) = self.exact_type(expr) {
            return Some(exact);
        }
        let known = self.known(self.subject(expr)?)?;
        known.is.iter().copied().find(|&kind| !Structs(mc).variants(kind).is_empty())
    }

    /// Extracts a constant non-negative field index from `expr`.
    pub(super) fn index(&self, expr: Id<'d>) -> Option<usize> {
        match self.out[expr] {
            Node::Quote(value) => value.as_fixnum().and_then(|number| usize::try_from(number).ok()),
            _ => None,
        }
    }

    /// Simplifies struct-related intrinsic operations on `args` (type checks or field accesses) using known struct facts and constructor arguments.
    pub(super) fn struct_rules(&mut self, intrinsic: CoreIntrinsic, args: &[Id<'d>]) -> Option<Id<'d>> {
        let mc = self.mc;
        match (intrinsic, args) {
            (CoreIntrinsic::IsStructDerivedFrom, &[tested, kind]) => {
                let kind = self.struct_type(kind)?;
                if let Some(subject) = self.subject(tested) {
                    return self.derives(subject, kind).map(|known| self.truth(known));
                }
                // The call still runs, for its effects and its errors.
                if let Some(built) = self.built(tested) {
                    let res = self.truth(Structs(mc).derives(built, kind));
                    return Some(self.seq_all(vec![tested], res));
                }
                let (made_as, made) = self.out.made_struct(mc, tested)?;
                let res = self.truth(Structs(mc).derives(made_as, kind));
                Some(self.seq_all(self.out[made][1..].to_vec(), res))
            }
            // A meta table that exists at compile time is final: frozen and set once. So `struct-meta` and `struct-meta-ref` with a
            // constant key fold on a value of known type.
            (CoreIntrinsic::StructMeta | CoreIntrinsic::StructMetaRef, &[tested, ..]) => {
                let meta = Structs(mc).known_meta(self.meta_type(tested)?)?;
                let folded = match args {
                    [_] => meta,
                    &[_, key] => {
                        let Node::Quote(key) = self.out[key] else { return None };
                        match Table::of(meta) {
                            Some(table) => table.get(mc, key).ok()?.unwrap_or(Value::FALSE),
                            None => Value::FALSE,
                        }
                    }
                    _ => return None,
                };
                let folded = self.quote(folded);
                if matches!(self.out[tested], Node::Quote(_)) || self.subject(tested).is_some() {
                    return Some(folded);
                }
                let (_, made) = self.out.made_struct(mc, tested)?;
                Some(self.seq_all(self.out[made][1..].to_vec(), folded))
            }
            // Fold `variant-index` when the subject is statically known to be one variant or none of them.
            (CoreIntrinsic::VariantIndex, &[tested, kind]) => {
                let variants = Structs(mc).variants(self.struct_type(kind)?);
                if variants.is_empty() {
                    return None;
                }
                let mut found = None;
                if let Some(subject) = self.subject(tested) {
                    for (position, &variant) in variants.iter().enumerate() {
                        if self.derives(subject, variant)? {
                            found = Some(position);
                        }
                    }
                    return self.variant_value(found);
                }
                let (made_as, made) = self.out.made_struct(mc, tested)?;
                for (position, &variant) in variants.iter().enumerate() {
                    if Structs(mc).derives(made_as, variant) {
                        found = Some(position);
                    }
                }
                let res = self.variant_value(found)?;
                Some(self.seq_all(self.out[made][1..].to_vec(), res))
            }
            // Fold `#:fold-const` struct constructors with all-constant arguments at compile time.
            (CoreIntrinsic::MakeStruct, [kind, values @ ..]) => {
                let kind = self.struct_type(*kind)?;
                if !Structs(mc).type_flags(kind).contains(structs::TypeFlags::FOLD_CONST) || values.len() != kind.fields(mc) as usize {
                    return None;
                }
                let mut constants = Vec::with_capacity(values.len());
                for &value in values {
                    let Node::Quote(constant) = self.out[value] else { return None };
                    constants.push(constant);
                }
                let made = Structs(mc).make(kind, constants.into_iter()).ok()?;
                Some(self.quote(Value::object(mc, made)))
            }
            // Lower `dot-ref`/`dot-set!` on an exact struct type to `struct-ref`/`struct-set!` (leaving missing or immutable fields to fail at runtime).
            (CoreIntrinsic::DotRef | CoreIntrinsic::DotSet, &[read, name, owner, ..]) => {
                let exact = self.exact_type(read)?;
                let (Node::Quote(name), Node::Quote(owner)) = (self.out[name], self.out[owner]) else { return None };
                let field = Structs(mc).field_named(exact, name, owner)?;
                let position = Value::fixnum(i64::try_from(field).ok()?)?;
                let set = intrinsic == CoreIntrinsic::DotSet;
                // A field with a predicate is assigned by its mutator only, which checks the value.
                if set && Structs(mc).dot_assignable(exact, field).is_err() {
                    return None;
                }
                let (kind, at) = (self.quote(Value::object(mc, exact)), self.quote(position));
                if set {
                    let value = *args.get(3)?;
                    return Some(self.opt_intrinsic(Prim::Core(CoreIntrinsic::StructSet), vec![read, kind, at, value]));
                }
                Some(self.opt_intrinsic(Prim::Core(CoreIntrinsic::StructRef), vec![read, kind, at]))
            }
            // An immutable field read on a variable bound to a newly constructed struct resolves directly to the field value supplied at construction.
            (CoreIntrinsic::StructField | CoreIntrinsic::StructFixedField, &[read, at]) => {
                let (Node::Ref(var), position) = (self.out[read], self.index(at)?) else { return None };
                let (made_as, parts) = self.known_structs.get(&var)?;
                if Structs(mc).is_mutable(*made_as, position) {
                    return None;
                }
                let part = *parts.get(position)?;
                Some(self.out.add(part))
            }
            (CoreIntrinsic::StructRef, &[read, kind, at]) => {
                let (kind, position) = (self.struct_type(kind)?, self.index(at)?);
                if position >= kind.fields(mc) as usize {
                    return None;
                }
                let mut known = None;
                if let Some(subject) = self.subject(read) {
                    known = Some(self.derives(subject, kind) == Some(true));
                } else if let Some(built) = self.built(read) {
                    // A call of an operation that builds the struct gives an instance, with no variable to hold the fact.
                    known = Some(Structs(mc).derives(built, kind));
                }
                if let Some(known) = known {
                    if !known {
                        return None;
                    }
                    // Because the struct type is statically verified, replace the checked accessor with an unchecked field read; immutable fields return constant values.
                    let unchecked = if Structs(mc).is_mutable(kind, position) {
                        CoreIntrinsic::StructField
                    } else {
                        CoreIntrinsic::StructFixedField
                    };
                    return Some(self.opt_intrinsic(Prim::Core(unchecked), vec![read, at]));
                }
                // When an ephemeral struct is constructed solely to read a single field, extract that field directly and sequence remaining field expressions for effects.
                let (made_as, made) = self.out.made_struct(mc, read)?;
                if !Structs(mc).derives(made_as, kind) {
                    return None;
                }
                let (mut binds, mut field) = (Vec::new(), None);
                for (i, &value) in self.out[made][1..].to_vec().iter().enumerate() {
                    let mut part = value;
                    if !self.copyable(value) {
                        let bound = self.supply.fresh_var();
                        binds.push(Bind::Val(bound, value));
                        part = self.out.add(Node::Ref(bound));
                    }
                    if i == position {
                        field = Some(part);
                    }
                }
                let field = field.expect("a value for each field");
                if binds.is_empty() {
                    return Some(field);
                }
                let binds = self.out.list(binds);
                Some(self.out.add(Node::Let(binds, field)))
            }
            _ => None,
        }
    }
}
