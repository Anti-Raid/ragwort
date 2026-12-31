//! The syntax of typed code: `define:`, `typed-lambda`, `struct:` and `the`. See `docs/typed-ragwort/SPEC.md`.
//!
//! ```text
//! (struct: Point ([x Int] [y Int #:mutable]))
//! (define: (scale [p Point] [by Int]) -> Int (let (([z Int] (* p.x by))) (the Int z)))
//! ```
//!
//! The expander finds the types and leaves them out, so the code runs as if it had none. Nothing here or later checks a type, and the runtime must not rely on one. The
//! type checker is a program of its own (`runtime/typechk`), which no crate of the runtime depends on. It gets the types as data, see [`crate::core_data`].
//!
//! `[name x]` is a parameter with a default in `lambda`. In typed code it is one with a type if `x` is written as a type, see [`Expander::is_type`]. Typed code is the value of
//! a `define:` and a `typed-lambda`, with everything in it.

use crate::core_data::LambdaTypes;
use crate::expand::{Call, Ex, Expander};
use crate::expander::Expand;
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};
use ragwort_common_types::gc::Value;
use ragwort_compiler::front::Noted;
use ragwort_compiler::front::steps::Step;

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Returns whether `stx` is written as a type: a name that starts with a capital letter, or a list that starts with such a name or with `->`, `case->` or `forall`.
    fn is_type(&mut self, stx: Stx) -> Result<bool, ExpandError> {
        let head = if self.is_id(stx) {
            stx
        } else {
            match self.engine.tree.first(stx)? {
                Some(head) if self.is_id(head) => head,
                _ => return Ok(false),
            }
        };
        let name = self.text(head).unwrap_or_default();
        Ok(matches!(name.as_str(), "->" | "case->" | "forall") || name.starts_with(|first: char| first.is_ascii_uppercase()))
    }

    /// Returns whether the code that is being expanded has types. Code that runs during expansion never does.
    fn has_types(&self) -> bool {
        self.typed && !self.engine.compile_time
    }

    /// Returns the name and the type if `stx` is `[name Type]`.
    fn typed_name(&mut self, stx: Stx) -> Result<Option<(Stx, Stx)>, ExpandError> {
        if self.is_id(stx) {
            return Ok(None);
        }
        let View::List(parts, None) = self.engine.tree.view(stx)? else { return Ok(None) };
        match *parts.as_slice() {
            [name, ty] if self.is_id(name) && self.is_type(ty)? => Ok(Some((name, ty))),
            _ => Ok(None),
        }
    }

    /// Returns the name that a binding of a `let` has, and its type: the parts of `target` if it is `[name Type]` in typed code, else `target` itself.
    pub(crate) fn bound_name(&mut self, target: Stx) -> Result<(Stx, Option<Stx>), ExpandError> {
        if !self.has_types() {
            return Ok((target, None));
        }
        match self.typed_name(target)? {
            Some((name, ty)) => Ok((name, Some(ty))),
            None => Ok((target, None)),
        }
    }

    /// Returns the formals and the body of a `lambda` without their types, and the types. The result type stands before the body, after `->`.
    pub(crate) fn without_types(&mut self, formals: Stx, body: Vec<Stx>) -> Result<(Stx, Vec<Stx>, LambdaTypes<'gc>), ExpandError> {
        let mut types = LambdaTypes::default();
        if !self.has_types() {
            return Ok((formals, body, types));
        }
        let body = match *body.as_slice() {
            [arrow, result, _, ..] if self.is_id(arrow) && self.text(arrow).as_deref() == Some("->") => {
                types.result = self.type_data(Some(result))?;
                body[2..].to_vec()
            }
            _ => body,
        };
        let View::List(params, rest) = self.engine.tree.view(formals)? else { return Ok((formals, body, types)) };
        let mut plain = Vec::with_capacity(params.len());
        for param in params {
            let (param, ty) = self.without_type(param)?;
            plain.push(param);
            types.params.push(self.type_data(ty)?);
        }
        let span = self.engine.tree.span(formals);
        Ok((self.engine.tree.list(&plain, rest, span)?, body, types))
    }

    /// Returns a parameter without its type, and the type: `name` for `[name Type]`, and `[name default]` for `[name Type default]`.
    fn without_type(&mut self, param: Stx) -> Result<(Stx, Option<Stx>), ExpandError> {
        if let Some((name, ty)) = self.typed_name(param)? {
            return Ok((name, Some(ty)));
        }
        if let View::List(parts, None) = self.engine.tree.view(param)?
            && let [name, ty, default] = *parts.as_slice()
            && self.is_id(name)
            && self.is_type(ty)?
        {
            return Ok((self.list(&[name, default], param)?, Some(ty)));
        }
        Ok((param, None))
    }

    /// Returns the identifier that `form`, a `define:` form, binds, the expression for its value, and the type if the form has one for the variable. The form is `(define: (f [x Type] ...) -> Type body ...)`,
    /// `(define: [name Type] value)`, `(define: name Type value)` or `(define: name value)`. Expand the value as typed code.
    pub(crate) fn typed_definition(&mut self, form: Stx) -> Result<(Stx, Stx, Option<Stx>), ExpandError> {
        match *self.proper(form)?.as_slice() {
            [_, name, ty, value] if self.is_id(name) => return Ok((name, value, Some(ty))),
            [_, target, value] if !self.is_id(target) => {
                if let Some((name, ty)) = self.typed_name(target)? {
                    return Ok((name, value, Some(ty)));
                }
            }
            _ => {}
        }
        let (name, value) = self.definition(form)?;
        Ok((name, value, None))
    }

    pub(crate) fn typed_lambda(&mut self, stx: Stx, formals: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc>, ExpandError> {
        let outer = std::mem::replace(&mut self.typed, true);
        Ok(Step::then(Call::Run(Box::new(move |this: &mut Self| this.lambda(stx, formals, body))), move |this: &mut Self, lambda| {
            this.typed = outer;
            if outer || !this.engine.has_notes() {
                return Ok(Step::Done(lambda));
            }
            Ok(Step::Done(this.noted(stx, Noted::Typed, lambda)))
        }))
    }

    /// Expands `value`, to which the form `stx` gives the type `ty` with `the`.
    pub(crate) fn typed_value(&mut self, stx: Stx, ty: Stx, value: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        let Some(ty) = self.type_data(Some(ty))? else { return Ok(Step::Tail(Call::Expr(value))) };
        Self::expr(value, move |this, value| Ok(Step::Done(this.noted(stx, Noted::Type(ty), value))))
    }

    /// Returns the `struct` form for `form`, a `struct:` form, and the types of its fields. The form is `(struct: Name ([field Type] [field Type #:mutable] ...))`.
    pub(crate) fn plain_struct(&mut self, form: Stx) -> Result<(Stx, Vec<Stx>), ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let &[head, name, fields] = self.proper(form)?.as_slice() else { return Err(self.error(BAD, form)) };
        let specs = match self.engine.tree.view(fields)? {
            View::List(specs, None) => specs,
            View::Datum(Value::NULL) => Vec::new(),
            _ => return Err(self.error(BAD, fields)),
        };
        let (mut plain, mut types) = (Vec::with_capacity(specs.len()), Vec::with_capacity(specs.len()));
        for spec in specs {
            let (field, ty) = match *self.proper(spec)?.as_slice() {
                [field, ty] => (field, ty),
                [field, ty, option] => (self.list(&[field, option], spec)?, ty),
                _ => return Err(self.error(BAD, spec)),
            };
            plain.push(field);
            types.push(ty);
        }
        let fields = self.list(&plain, fields)?;
        Ok((self.list(&[head, name, fields], form)?, types))
    }
}
