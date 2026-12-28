//! The form `define-table-type`, which defines a type of tables with fixed keys.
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
//!
//! An instance is an ordinary table, with the rules of [`ragwort_common_types::table`]: its keys are fixed, and only a mutable field can be set. The compiler makes
//! the type (see [`ragwort_compiler::front::table_types`]). `match` takes the constructor's name as a pattern with one pattern for each field.

use ragwort_common_types::gc::{OutOfMemory, Value};
use ragwort_common_types::string::chars;
use ragwort_common_types::table::Shape;
use ragwort_compiler::front::Core;
use ragwort_compiler::front::table_types::{Declaration, Declared, Planned};

use crate::expand::{Binding, Expander};
use crate::expander::Expand;
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// The parsed parts of a `define-table-type` form.
struct Form {
    name: Stx,
    /// The fields, and whether each can change.
    fields: Vec<(Stx, bool)>,
    /// The expression of `#:meta`, if the form has one.
    meta: Option<Stx>,
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Returns the name of `stx` if it is a keyword. The name does not include the `#:` prefix.
    pub(crate) fn keyword_name(&self, stx: Stx) -> Option<String> {
        let keyword = self.engine.tree.keyword(stx)?;
        Some(chars(&self.engine.strings, keyword.symbol(self.engine.mc).name(self.engine.mc)).collect())
    }

    /// Creates an identifier named `name` with the scopes and the span of `from`. A form that binds
    /// `from` uses it for a derived name that the form also binds, such as `point?` for `point`.
    fn named_after(&mut self, from: Stx, name: &str) -> Result<Stx, ExpandError> {
        let (symbol, scopes) = (self.symbol(name)?, self.engine.tree.scopes_of(from)?);
        Ok(self.engine.tree.id(symbol, scopes, self.engine.tree.span(from))?)
    }

    /// Parses `form`, a `define-table-type` form.
    fn type_form(&mut self, form: Stx) -> Result<Form, ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let items = self.proper(form)?;
        let &[_, name, list, ref options @ ..] = items.as_slice() else { return Err(self.error(BAD, form)) };
        if !self.is_id(name) {
            return Err(self.error(BAD, name));
        }
        let specs = match self.engine.tree.view(list)? {
            View::List(specs, None) => specs,
            View::Datum(Value::NULL) => Vec::new(),
            _ => return Err(self.error(BAD, list)),
        };
        let (mut fields, mut ids) = (Vec::with_capacity(specs.len()), Vec::with_capacity(specs.len()));
        for spec in specs {
            let (id, mutable) = if self.is_id(spec) {
                (spec, false)
            } else {
                match *self.proper(spec)?.as_slice() {
                    [id, option] if self.is_id(id) && self.keyword_name(option).as_deref() == Some("mutable") => (id, true),
                    _ => return Err(self.error(BAD, spec)),
                }
            };
            fields.push((id, mutable));
            ids.push(id);
        }
        self.distinct(&ids)?;
        let mut meta = None;
        let mut options = options.iter().copied();
        while let Some(option) = options.next() {
            match self.keyword_name(option).as_deref() {
                Some("mutable") => {
                    for field in &mut fields {
                        field.1 = true;
                    }
                }
                Some("meta") if meta.is_none() => {
                    let Some(expr) = options.next() else { return Err(self.error(BAD, option)) };
                    meta = Some(expr);
                }
                _ => return Err(self.error(BAD, option)),
            }
        }
        Ok(Form { name, fields, meta })
    }

    /// Declares the bindings of `form`, a `define-table-type` form that is the module's top-level form `index`, and makes the type. Returns the expression of
    /// `#:meta` too, for [`Expander::lower_type`].
    ///
    /// Each binding has the scopes of the type's name. So a form that a macro writes keeps its bindings private to that macro.
    pub(crate) fn declare_type(&mut self, form: Stx, index: u32) -> Result<(Declared<'gc>, Option<Stx>), ExpandError> {
        let parts = self.type_form(form)?;
        let mc = self.engine.mc;
        let mut fields = Vec::with_capacity(parts.fields.len());
        for &(id, mutable) in &parts.fields {
            let name = self.engine.tree.symbol(id).expect("an identifier").value(mc);
            fields.push(Declaration { name, mutable });
        }
        let name = self.engine.tree.symbol(parts.name).expect("an identifier").value(mc);
        let planned = Planned::new(mc, name, &fields).map_err(|error| self.module_error(error, form))?;
        let mut slots = Vec::with_capacity(planned.members.len());
        for (name, _) in &planned.members {
            let id = self.named_after(parts.name, name)?;
            slots.push(self.define_top(id, index)?);
        }
        Ok((planned.declare(&mut self.engine.module, slots), parts.meta))
    }

    /// Returns the code of a declared `define-table-type` form, which defines each of its variables.
    pub(crate) fn lower_type(&mut self, declared: Declared<'gc>, meta: Option<Stx>) -> Result<Core<'gc>, ExpandError> {
        let meta = match meta {
            Some(meta) => Some(self.expand_now(meta)?),
            None => None,
        };
        Ok(declared.define(&mut self.engine.module, meta))
    }

    /// Returns the table type whose constructor `id` names, if it names one.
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
