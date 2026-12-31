//! The forms that define types of tables with fixed keys: `define-table-type`, with the short name `struct`, and `enum`.
//!
//! ```text
//! (define-table-type point (x (y #:mutable)))
//!
//! (define p (point 1 2))
//! p.x              ; 1
//! (set! p.y 5)
//! (point? p)       ; #t
//! (match p [(point x y) (+ x y)])
//! ```
//!
//! The form defines the constructor `point`, the predicate `point?` and the type `point-type`. A field is its name, or `(name #:mutable)` if it can change.
//! After the fields come the options:
//!
//! - `#:mutable`: every field can change.
//! - `#:meta table`: every table of the type has this meta table.
//! - `#:no-constructor`: the form defines no constructor, and `point` is the type itself. It still is the name in a pattern. `(make-typed-table point-type 1 2)` makes a
//!   table, so a module can define a constructor of its own, for example one that checks its arguments.
//!
//! An instance is an ordinary table, with the rules of [`ragwort_common_types::table`]: its keys are fixed, and only a mutable field can be set. The compiler makes
//! the type (see [`ragwort_compiler::front::table_types`]). `match` takes the constructor's name as a pattern with one pattern for each field.
//!
//! `(struct point (x (y #:mutable)))` is the same form. `(struct-copy point p (y 9))` makes a new table with the fields of `p`, except for those given.
//!
//! # Enums
//!
//! ```text
//! (enum Shape (Circle radius) (Rect width height) Empty)
//!
//! (define (area s)
//!   (match s
//!     [(Shape:Circle r) (* 3 r r)]
//!     [(Shape:Rect w h) (* w h)]
//!     [Shape:Empty 0]))
//! ```
//!
//! Each variant is a type of its own, with the bindings `Shape:Circle`, `Shape:Circle?` and `Shape:Circle-type`. Its fields cannot change. A variant without
//! fields has one table, which `Shape:Empty` is. `Shape?` is true for a table of any variant, and `Shape` is the enum as a table type. The option
//! `#:meta table` after the variants gives every table the same meta table, and `#:no-constructor` leaves out the constructors of all variants with fields.
//!
//! A `match` whose patterns are all variants of one enum must cover every variant (see `matching`).

use ragwort_common_types::gc::{OutOfMemory, Value};
use ragwort_common_types::string::chars;
use ragwort_common_types::table::Shape;
use ragwort_compiler::front::Core;
use ragwort_compiler::front::table_types::{Declaration, Declared, Member, Planned};

use crate::expand::{Binding, Expander};
use crate::core_data::Field;
use crate::expander::Expand;
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// The parsed parts of an `enum` form.
struct EnumForm {
    name: Stx,
    /// The name of each variant, and its fields.
    variants: Vec<(Stx, Vec<Stx>)>,
    /// The expression of `#:meta`, if the form has one.
    meta: Option<Stx>,
    /// `false` with `#:no-constructor`.
    constructor: bool,
}

/// The parsed parts of a `define-table-type` form.
struct Form {
    name: Stx,
    /// The fields, and whether each can change.
    fields: Vec<(Stx, bool)>,
    /// The expression of `#:meta`, if the form has one.
    meta: Option<Stx>,
    /// `false` with `#:no-constructor`.
    constructor: bool,
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Returns the name of `stx` if it is a keyword. The name does not include the `#:` prefix.
    pub(crate) fn keyword_name(&self, stx: Stx) -> Option<String> {
        let keyword = self.engine.tree.keyword(stx)?;
        Some(chars(&self.engine.strings, keyword.symbol(self.engine.mc).name(self.engine.mc)).collect())
    }

    /// Creates an identifier named `name` with the scopes and the span of `from`. A form that binds
    /// `from` uses it for a derived name that the form also binds, such as `point?` for `point`.
    pub(crate) fn named_after(&mut self, from: Stx, name: &str) -> Result<Stx, ExpandError> {
        let (symbol, scopes) = (self.symbol(name)?, self.engine.tree.scopes_of(from)?);
        Ok(self.engine.tree.id(symbol, scopes, self.engine.tree.span(from))?)
    }

    /// Fails if `stx`, which stands where a form introduces a name, is not a name.
    fn check_name(&mut self, stx: Stx) -> Result<(), ExpandError> {
        if self.is_id(stx) {
            Ok(())
        } else {
            Err(self.not_a_name(stx))
        }
    }

    /// Parses `form`, a `define-table-type` form.
    fn type_form(&mut self, form: Stx) -> Result<Form, ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let items = self.proper(form)?;
        let &[_, name, list, ref options @ ..] = items.as_slice() else { return Err(self.error(BAD, form)) };
        self.check_name(name)?;
        self.check_no_property(list)?;
        let specs = match self.engine.tree.view(list)? {
            View::List(specs, None) => specs,
            View::Datum(Value::NULL) => Vec::new(),
            _ => return Err(self.error(BAD, list)),
        };
        let (mut fields, mut ids) = (Vec::with_capacity(specs.len()), Vec::with_capacity(specs.len()));
        for spec in specs {
            self.check_no_property(spec)?;
            let (id, mutable) = if self.is_id(spec) {
                (spec, false)
            } else {
                match *self.proper(spec)?.as_slice() {
                    [name, option] if self.keyword_name(option).as_deref() == Some("mutable") => {
                        self.check_name(name)?;
                        (name, true)
                    }
                    _ => return Err(self.not_a_name(spec)),
                }
            };
            fields.push((id, mutable));
            ids.push(id);
        }
        self.distinct(&ids)?;
        let (mut meta, mut constructor) = (None, true);
        let mut options = options.iter().copied();
        while let Some(option) = options.next() {
            match self.keyword_name(option).as_deref() {
                Some("mutable") => {
                    for field in &mut fields {
                        field.1 = true;
                    }
                }
                Some("no-constructor") if constructor => constructor = false,
                Some("meta") if meta.is_none() => {
                    let Some(expr) = options.next() else { return Err(self.error(BAD, option)) };
                    meta = Some(expr);
                }
                _ => return Err(self.error(BAD, option)),
            }
        }
        Ok(Form { name, fields, meta, constructor })
    }

    /// Declares the bindings of `form`, a `define-table-type` form that is the module's top-level form `index`, and makes the type. Returns the expression of
    /// `#:meta` too, for [`Expander::lower_type`].
    ///
    /// Each binding has the scopes of the type's name. So a form that a macro writes keeps its bindings private to that macro.
    pub(crate) fn declare_type(&mut self, form: Stx, index: u32) -> Result<(Declared<'gc>, Option<Stx>), ExpandError> {
        let parts = self.type_form(form)?;
        let mc = self.engine.mc;
        let mut fields = Vec::with_capacity(parts.fields.len());
        for &(field, mutable) in &parts.fields {
            let name = self.engine.tree.symbol(field).expect("an identifier").value(mc);
            fields.push(Declaration { name, mutable });
        }
        let name = self.engine.tree.symbol(parts.name).expect("an identifier").value(mc);
        let planned = Planned::new(mc, name, &fields, parts.constructor).map_err(|error| self.module_error(error, form))?;
        let mut fields = Vec::with_capacity(parts.fields.len());
        for (field, mutable) in parts.fields {
            fields.push(Field { name: field, mutable });
        }
        Ok((self.define_members(planned, &[parts.name], vec![fields], index)?, parts.meta))
    }

    /// Defines the bindings of `planned` in the top-level form `index`. `names` holds the name of each type as the form writes it, and `fields` the fields of each. The properties on a
    /// name go to the variable that the name is.
    fn define_members(&mut self, planned: Planned<'gc>, names: &[Stx], fields: Vec<Vec<Field>>, index: u32) -> Result<Declared<'gc>, ExpandError> {
        let mut slots = Vec::with_capacity(planned.members.len());
        for (name, number, _) in &planned.members {
            let id = self.named_after(names[*number], name)?;
            slots.push(self.define_variable(id, index)?);
        }
        // A property can name any of the variables.
        for (&slot, &(_, number, member)) in slots.iter().zip(&planned.members) {
            if matches!(member, Member::Name | Member::Make) {
                let properties = self.properties_on(names[number])?;
                self.add_slot_properties(slot, &properties)?;
            }
            self.add_defined_properties(slot)?;
        }
        self.written.declared(&planned, &slots, fields);
        Ok(planned.declare(&mut self.engine.module, slots))
    }

    /// Parses `form`, an `enum` form.
    fn enum_parts(&mut self, form: Stx) -> Result<EnumForm, ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let items = self.proper(form)?;
        let &[_, name, ref rest @ ..] = items.as_slice() else { return Err(self.error(BAD, form)) };
        self.check_name(name)?;
        let (mut variants, mut names) = (Vec::with_capacity(rest.len()), Vec::with_capacity(rest.len()));
        let mut rest = rest.iter().copied().peekable();
        while let Some(variant) = rest.next_if(|&item| self.engine.tree.keyword(item).is_none()) {
            let (id, fields) = if self.is_id(variant) {
                (variant, Vec::new())
            } else {
                self.check_no_property(variant)?;
                self.check_not_dotted(variant)?;
                let mut parts = self.proper(variant)?;
                if parts.is_empty() {
                    return Err(self.error(BAD, variant));
                }
                let mut fields = Vec::with_capacity(parts.len() - 1);
                for part in parts.split_off(1) {
                    self.check_name(part)?;
                    fields.push(part);
                }
                self.check_name(parts[0])?;
                self.distinct(&fields)?;
                (parts[0], fields)
            };
            names.push(id);
            variants.push((id, fields));
        }
        if variants.is_empty() {
            return Err(self.error(BAD, form));
        }
        self.distinct(&names)?;
        let (mut meta, mut constructor) = (None, true);
        while let Some(option) = rest.next() {
            match self.keyword_name(option).as_deref() {
                Some("no-constructor") if constructor => constructor = false,
                Some("meta") if meta.is_none() => {
                    let Some(expr) = rest.next() else { return Err(self.error(BAD, option)) };
                    meta = Some(expr);
                }
                _ => return Err(self.error(BAD, option)),
            }
        }
        Ok(EnumForm { name, variants, meta, constructor })
    }

    /// Declares the bindings of `form`, an `enum` form, as [`Expander::declare_type`] does. The bindings of a variant have the scopes of the variant's name.
    pub(crate) fn declare_enum(&mut self, form: Stx, index: u32) -> Result<(Declared<'gc>, Option<Stx>), ExpandError> {
        let parts = self.enum_parts(form)?;
        let mc = self.engine.mc;
        let prefix = self.text(parts.name).expect("an identifier");
        let enum_name = parts.name;
        let (mut names, mut variants) = (vec![parts.name], Vec::with_capacity(parts.variants.len()));
        // The enum itself has no fields.
        let mut marked = vec![Vec::new()];
        for (named, fields) in parts.variants {
            let text = self.text(named).expect("an identifier");
            let (mut symbols, mut kept) = (Vec::with_capacity(fields.len()), Vec::with_capacity(fields.len()));
            for field in fields {
                symbols.push(self.engine.tree.symbol(field).expect("an identifier").value(mc));
                kept.push(Field { name: field, mutable: false });
            }
            variants.push((self.symbol(&format!("{prefix}:{text}"))?.value(mc), symbols));
            names.push(named);
            marked.push(kept);
        }
        let name = self.engine.tree.symbol(enum_name).expect("an identifier").value(mc);
        let planned = Planned::enumeration(mc, name, &variants, parts.constructor).map_err(|error| self.module_error(error, form))?;
        Ok((self.define_members(planned, &names, marked, index)?, parts.meta))
    }

    /// Returns the code of a declared `define-table-type` or `enum` form, which defines each of its variables.
    pub(crate) fn lower_type(&mut self, declared: Declared<'gc>, meta: Option<Stx>) -> Result<Core<'gc>, ExpandError> {
        let meta = match meta {
            Some(meta) => Some(self.expand_now(meta)?),
            None => None,
        };
        Ok(declared.define(&mut self.engine.module, meta))
    }

    /// Returns the type of a variant without fields whose table `id` names, if it names one. Such a name is a pattern that matches the variant.
    pub(crate) fn unit_variant(&mut self, id: Stx) -> Result<Option<Shape<'gc>>, ExpandError> {
        let mc = self.engine.mc;
        Ok(self.table_type(id)?.filter(|kind| kind.is_empty(mc) && kind.enum_of(mc).is_some()))
    }

    /// Returns the types of all variants of an enum, in order. `id` names the enum or one of its variants.
    pub(crate) fn variants_of(&mut self, id: Stx) -> Result<Vec<Shape<'gc>>, ExpandError> {
        let mc = self.engine.mc;
        let mut variants = Vec::new();
        match self.resolve(id)? {
            Binding::Slot(slot) => {
                let module = &self.engine.module;
                for &holder in module.type_def(slot).iter().flat_map(|(def, _)| def.variants.iter()) {
                    variants.extend(module.held_type(holder).and_then(|kind| Shape::of_type(mc, kind)));
                }
            }
            Binding::Import(import) => {
                for &holder in import.type_def(mc).iter().flat_map(|(def, _)| def.variants.iter()) {
                    variants.extend(import.variable(mc, holder).and_then(|kind| Shape::of_type(mc, kind)));
                }
            }
            _ => {}
        }
        Ok(variants)
    }

    /// Expands `(struct-copy name expr (field value) ...)` to `(let ((t expr)) (let ((v value)) ... (if (table-of-type? t type) (make-typed-table type part ...)
    /// (wrong-type 'struct-copy t))))`. Each part is the `v` given for the field, or a read of the field from `t`.
    pub(crate) fn struct_copy(&mut self, stx: Stx, name: Stx, expr: Stx, updates: &[Stx]) -> Result<Stx, ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let mc = self.engine.mc;
        // An enum has no fields of its own, and a variant without fields has nothing to copy.
        let copied = self.table_type(name)?.filter(|kind| !kind.is_enum(mc) && (kind.enum_of(mc).is_none() || !kind.is_empty(mc)));
        let Some(kind) = copied else { return Err(self.error(BAD, name)) };
        let source = self.introduce("t", stx)?;
        let mut given: Vec<Option<Stx>> = vec![None; kind.len(mc)];
        let mut binds = Vec::with_capacity(updates.len());
        for (number, &update) in updates.iter().enumerate() {
            let &[field, value] = self.proper(update)?.as_slice() else { return Err(self.error(BAD, update)) };
            let key = self.engine.tree.symbol(field).filter(|_| self.is_id(field));
            let position = match key {
                Some(key) => kind.position(mc, key.value(mc)).map_err(|error| self.error(ExpandErrorKind::Arena(error), field))?,
                None => None,
            };
            let Some(position) = position else { return Err(self.error(BAD, field)) };
            if given[position].is_some() {
                return Err(self.error(ExpandErrorKind::Duplicate, field));
            }
            let temp = self.introduce(&format!("v{number}"), stx)?;
            given[position] = Some(temp);
            binds.push((temp, value));
        }
        let quoted = self.quoted_value(kind.value(mc), stx)?;
        let mut parts = vec![quoted];
        for (position, given) in given.into_iter().enumerate() {
            let part = match given {
                Some(temp) => temp,
                None => {
                    let key = self.quoted_value(kind.key(mc, position).unwrap_or(Value::BROKEN), stx)?;
                    self.build(stx, "table-ref", &[&[source, key]])?
                }
            };
            parts.push(part);
        }
        let (test, made) = (self.build(stx, "table-of-type?", &[&[source, quoted]])?, self.build(stx, "make-typed-table", &[&parts])?);
        let who = self.symbol("struct-copy")?.value(mc);
        let who = self.quoted_value(who, stx)?;
        let refused = self.build(stx, "wrong-type", &[&[who, source]])?;
        let mut body = self.build(stx, "if", &[&[test, made, refused]])?;
        for (temp, value) in binds.into_iter().rev() {
            body = self.with_temp(stx, temp, value, body)?;
        }
        self.with_temp(stx, source, expr, body)
    }

    /// Returns the table type whose constructor `id` names, or the enum that it names, if it names one.
    pub(crate) fn table_type(&mut self, id: Stx) -> Result<Option<Shape<'gc>>, ExpandError> {
        if !self.is_id(id) {
            return Ok(None);
        }
        let mc = self.engine.mc;
        let kind = match self.resolve(id)? {
            Binding::Slot(slot) => self.engine.module.type_def(slot).map(|(_, kind)| kind),
            Binding::Import(import) => import.type_def(mc).map(|(_, kind)| kind),
            _ => None,
        };
        Ok(kind.and_then(|kind| Shape::of_type(mc, kind)))
    }

    /// Returns the expression `(quote value)` with the span of `at`.
    pub(crate) fn quoted_value(&mut self, value: Value<'gc>, at: Stx) -> Result<Stx, ExpandError> {
        let datum = self.value(value, at)?;
        self.quoted(datum, at)
    }

    /// Returns the index of the top-level form after `count` others, of which the first has the index `first`.
    pub(crate) fn next_index(&self, count: usize, first: u32, form: Stx) -> Result<u32, ExpandError> {
        u32::try_from(count).ok().and_then(|count| first.checked_add(count)).ok_or_else(|| self.error(OutOfMemory, form))
    }
}
