//! The `struct` form.
//!
//! ```text
//! (struct name (field ...) option ...)
//! (struct name super (field ...) option ...)
//! ```
//!
//! The second form makes a subtype of the struct `super`. Its instances have `super`'s fields
//! followed by its own.
//!
//! A field is written as its name, or as `(name option ...)`, or with a [predicate](#field-predicates) after the name. The field
//! options are:
//!
//! - `#:mutable`: the field can be set.
//! - `#:private`: only the module that declares the struct sees the field by name. See
//!   [Private fields](#private-fields).
//!
//! # Field predicates
//!
//! A field can have a predicate: `[name predicate option ...]`. The predicate is any expression that gives a procedure of one
//! argument. It runs once, when the struct is defined.
//!
//! ```text
//! (struct user ([name string?] [age integer?] [nick (or/c string? none?) #:mutable]))
//! ```
//!
//! - Every value of the field is tested: by each constructor, by `struct-copy`, by the mutator, and by the constructor of a
//!   subtype, in any module. A value that the predicate refuses raises an error such as
//!   `user.age: value rejected by field predicate`, with the value.
//! - `(set! u.nick v)` is refused for a field with a predicate, since it would skip the test. The mutator `set-user-nick!` tests.
//! - A call of the constructor is still expanded where it is written. A predicate that is a type predicate of the prelude, such
//!   as `integer?`, is tested in place. Any other predicate is called.
//! - `or/c`, `and/c` and `not/c` combine predicates. A predicate written `(or string? none?)` is `string?` alone, and gets a
//!   warning.
//! - A struct with a field predicate cannot be `#:fold-const`.
//!
//! A field of an `enum` variant takes a predicate the same way: `(enum Shape (Circle [r number?]))`.
//!
//! The form only goes at a module's top level, as `require` and `provide` do. So every struct
//! type exists before any code runs, and the compiler knows each one where it's used.
//!
//! # What it defines
//!
//! For `(struct point (x (y #:mutable)))`:
//!
//! - `struct:point`: the struct type.
//! - `point`: the constructor. It takes a value for every field, the supertype's fields first.
//! - `point?`: the predicate. It is true for a `point` and for an instance of any subtype.
//! - `point-x`, `point-y`: an accessor for each field the form declares.
//! - `set-point-y!`: a mutator for each mutable field.
//!
//! # Options
//!
//! - `#:mutable`: every field the form declares is mutable.
//! - `#:identity-eq?`: an instance is `equal?` only to itself. Without it, two instances of the
//!   same type are `equal?` when their fields are. Subtypes inherit this option.
//! - `#:constructor-name id` and `#:extra-constructor-name id`: also define `id` as a
//!   constructor. The struct's own name stays a constructor either way.
//! - `#:sealed`: the struct cannot be the supertype of another.
//! - `#:fold-const`: an instance has no identity of its own. The compiler may then make a constant of a call of the constructor
//!   whose arguments are all constants, and the call allocates nothing when it runs. Whether two such instances are `eq?` is
//!   not specified: `(eq? (origin) (origin))` can be true or false for `(define (origin) (point 0 0))`. Without the option, every
//!   call of a constructor gives a new instance. The struct must have no mutable field, its own or inherited, and cannot be
//!   `#:identity-eq?`. A subtype does not inherit the option.
//! - `#:transparent`: accepted and ignored, since every struct is already printed with its
//!   fields.
//! - `#:meta expr`: `expr` is the type's meta table, such as `{'iter point-iter}`. It runs once, when the form runs, and the table
//!   is frozen then. So it can only use procedures defined above the form. `(struct-meta v)` returns it for the type or an
//!   instance. A subtype without `#:meta` has its supertype's, and one with `#:meta #f` has none.
//!
//! # Where a struct's name is used
//!
//! The name works in the module that defines the struct and in any module that requires it:
//!
//! - As the supertype in another `struct` form.
//! - In a `match` pattern such as `(point px py)`, with one sub-pattern per field, the
//!   supertype's fields first. It matches an instance of the struct or of a subtype. One
//!   sub-pattern can be followed by `...` to stand for the fields the others leave:
//!   `(point px _ ...)` looks at `x` alone.
//! - In `(struct-copy point p (y 5))`, which makes a new `point` with the fields of `p` except
//!   the ones given.
//!
//! # Dot access
//!
//! `p.x` reads the field `x` of the struct `p`, and `(set! p.y 5)` sets a mutable field. A
//! chain such as `u.profile.name` reads one field after another. The reader turns `p.x` into
//! `(rg/dot p x)`, and `rg/dot` also takes any expression: `(rg/dot (make-point) x)`.
//!
//! The field is found by name when the code runs, so one `p.x` works on any struct with an `x`
//! field. It works on tables too: `t.x` reads the key `'x`, and is `#nil` if the table has no
//! such key. An instance of a subtype with a field of the same name as its supertype's has the
//! subtype's field read. A struct without the field is a `no-field` error.
//!
//! Each `p.x` remembers the types it has seen, so a read of the same type again costs about as
//! much as an accessor.
//!
//! # Private fields
//!
//! For `(struct user (name (token #:private)))`, in modules other than the one that defines it:
//!
//! - `u.token` is a `no-field` error, and `(set! u.token v)` is too.
//! - A `match` pattern lists only the fields that are not private: `(user name)`.
//! - The procedures that work on any struct leave `token` out.
//!
//! `(struct-out user)` leaves out the accessor and mutator of a private field. It also leaves
//! out the constructors, as `#:omit-constructor` does, since a constructor takes a value for
//! every field. So another module cannot make a `user`, copy one with `struct-copy` or declare a
//! subtype of it. It makes one with what else the module provides:
//!
//! ```text
//! (provide (struct-out user) make-user)
//! (struct user (name (token #:private)))
//! (define (make-user name) (user name (new-token)))
//! ```
//!
//! The module can still provide the accessor, the mutator or the constructor by name. Then they
//! work wherever they are provided. The printer leaves private fields out, in any module.
//!
//! # Providing a struct
//!
//! `(provide (struct-out point))` exports everything the form defines.
//!
//! `(provide (struct-out point #:omit-constructor))` exports everything but the constructors.
//! A module that requires it can still test, read and match a `point`, but can't make one
//! except through what else the module provides:
//!
//! ```text
//! (provide (struct-out user #:omit-constructor) make-user)
//! (struct user (name age))
//! (define (make-user name age)
//!   (unless (string? name) (raise 'bad-name))
//!   (user name age))
//! ```
//!
//! In a module that requires this one:
//!
//! - `(match u [(user name age) ...])` works, as do `user?` and `user-name`.
//! - `(user "ann" 3)`, `user` as a value and `(struct-copy user u ...)` are errors, since each
//!   would make a `user` that `make-user` hasn't checked.
//! - `user` can't be a supertype, since a subtype's constructor would do the same.
//!
//! # Procedures that work on any struct
//!
//! These look at a struct as a whole and never change one. They leave private fields out:
//!
//! - `(struct? v)`: whether `v` is an instance of any struct type.
//! - `(struct-type? v)`: whether `v` is a struct type, such as `struct:point`.
//! - `(struct-derived-from? v type)`: whether `v` is an instance of `type` or of a subtype.
//! - `(struct-type s)`: the type `s` was made as.
//! - `(struct-fields type)`: the list of `type`'s field names, the supertype's first.
//! - `(struct->list s)`: a new list of the values of the fields of `s`, in the order
//!   `(struct-fields (struct-type s))` names them.
//! - `(struct-field-mutable? type k)`: whether the field at position `k` of
//!   `(struct-fields type)` is mutable.
//! - `(struct-meta v)`: the meta table of `v`, a struct type or an instance, or `#f`.
//! - `(struct-meta-ref v key)`: the entry for `key` in the meta table of `v`, or `#f` if there is none. With a constant key, each
//!   place that calls it remembers the entries of the last few types it saw, so a repeated lookup costs about a field read.
//!
//! Together they describe any struct without knowing its type:
//!
//! ```text
//! (define (struct->alist s)
//!   (map cons (struct-fields (struct-type s)) (struct->list s)))
//!
//! (struct->alist (point 1 2))   ; ((x . 1) (y . 2))
//! ```
//!
//! Nothing else makes a struct, reads one field or sets one: only the constructor, accessors
//! and mutators the form defines do. Code that needs to build or update structs of a type it
//! is handed takes the constructor or a mutator as an argument, as in `(apply point fields)`.
//!
//! A struct has no guard or contract of its own. To check the values a struct is made with,
//! write a procedure that checks them and then calls the constructor, and provide that with
//! the struct's constructor left out, as above.
//!
//! # Enums
//!
//! ```text
//! (enum name variant ... option ...)
//! ```
//!
//! An enum is a type whose values are its variants. The options are `#:fold-const`, as for a struct, for every variant with fields,
//! and `#:meta expr`, as for a struct: the variants inherit the meta table. A variant is written as its name, or as
//! `(name field ...)`. `(name)` with no fields is the same as `name`: a variant with one value.
//! A variant's fields are immutable. Like `struct`, the form only goes at a module's top level.
//!
//! A variant's name starts with the enum's name and a colon. For
//! `(enum Shape (Circle radius) (Rect width height) Empty)`:
//!
//! - `Shape`: the enum's type. `Shape?` is true for any of its variants. No struct can extend it.
//! - `Shape:Circle`, `Shape:Circle?`, `Shape:Circle-radius` and `struct:Shape:Circle`: what a
//!   `struct` form defines for a sealed struct `Shape:Circle`. `Shape:Rect` is the same.
//! - `Shape:Empty`: the variant's one value. `(eq? Shape:Empty Shape:Empty)` is true.
//!   `Shape:Empty?` and `struct:Shape:Empty` are defined too.
//!
//! The bare names `Circle`, `Rect` and `Empty` are not defined. So two enums can have variants of
//! the same name.
//!
//! A variant is printed as it is made: `(Shape:Circle 1)`, `Shape:Empty`.
//!
//! In `match`, `(Shape:Circle r)` matches a circle, and `Shape:Empty` or `(Shape:Empty)` matches
//! `Shape:Empty`. A match whose clauses each name variants of one enum must handle every variant,
//! or have a clause such as `_` that matches any value. Otherwise it does not compile:
//!
//! ```text
//! (define (area s)
//!   (match s
//!     [(Shape:Circle r) (* 3 r r)]
//!     [(Shape:Rect w h) (* w h)]
//!     [Shape:Empty 0]))
//! ```
//!
//! A variant counts as handled only by a clause without a guard whose sub-patterns match anything.
//! So `[(Shape:Circle 0) 0]` alone leaves `Shape:Circle` unhandled, and so does
//! `[(Shape:Rect x x) x]`, which tests that both fields are equal. `(Shape)` handles every variant.
//! `(and s (Shape:Circle r))` handles what `(Shape:Circle r)` does. The error names the variants
//! that are not handled.
//!
//! `struct-copy` takes a variant with fields. An enum's type and a variant without fields are
//! refused.
//!
//! A pattern that is a plain name binds a variable unless the name is a variant without fields.
//! So a misspelled or unimported variant matches every value. The compiler warns about a pattern
//! variable whose name starts with a capital letter. `(var Name)` binds one on purpose.
//!
//! `(provide (enum-out Shape))` exports everything the form defines.
//!
//! # How it is built
//!
//! The struct types are in [`ragwort_vm::structs`]. The code a form defines is built by
//! [`ragwort_front::structs`]. The form's type is
//! created once, when its module is expanded.

use ragwort_front::module::{Field, ModuleError, StructDef};
use ragwort_front::structs::{self, Declaration, Declared, Named, Supertype};
use ragwort_vm::objects::{Struct, StructFields, StructType, StructTypeFields};
use ragwort_expander::Expand;
use ragwort_front::Core;
use ragwort_types::gc::{OutOfMemory, Value};
use ragwort_types::string::chars;
use ragwort_types::syntax::SyntaxSpan;
use ragwort_vm::structs::TypeFlags;

use crate::expand::{Binding, Expander};
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// One of the procedures of the prelude that combine predicates. See [`Expander::combined_predicate`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Combinator {
    Or,
    And,
    Not,
}

/// The predicates of a struct's fields: the field's index, the variant's index for an enum, and the predicate's expression.
pub(crate) type Predicates = Vec<(usize, u32, Stx)>;

/// A field declaration of a `struct` form.
pub(crate) struct FieldSpec {
    id: Stx,
    mutable: bool,
    private: bool,
    /// The expression for the field's predicate, if the field has one.
    pub(crate) check: Option<Stx>,
    /// The predicate, if the expression names a core type predicate such as `integer?`.
    predicate: Option<ragwort_vm::CoreIntrinsic>,
}

/// The parsed parts of a `struct` form. `constructors` holds the names of the extra constructors, and
/// `flags` holds the flags that the options set.
pub(crate) struct Form {
    name: Stx,
    parent: Option<Stx>,
    pub(crate) fields: Vec<FieldSpec>,
    constructors: Vec<Stx>,
    flags: TypeFlags,
    /// The expression of `#:meta`, if the form has one.
    pub(crate) meta: Option<Stx>,
}

/// A struct type, as known through the name of its constructor. `fields` holds all fields, with the
/// supertype's fields first.
#[derive(Clone, Debug)]
pub(crate) struct Info<'gc> {
    pub(crate) kind: Value<'gc>,
    pub(crate) fields: Vec<Field>,
    sealed: bool,
    /// Whether the struct's module provides it without its constructor. The name is then valid only in a `match` pattern.
    match_only: bool,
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

    /// Parses `form`, a `struct` form.
    pub(crate) fn struct_form(&mut self, form: Stx) -> Result<Form, ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let items = self.proper(form)?;
        let mut rest = items[1..].iter().copied();
        let Some(name) = rest.next().filter(|&name| self.is_id(name)) else { return Err(self.error(BAD, form)) };
        let Some(mut next) = rest.next() else { return Err(self.error(BAD, form)) };
        let mut parent = None;
        if self.is_id(next) {
            parent = Some(next);
            next = rest.next().ok_or_else(|| self.error(BAD, form))?;
        }
        let specs = match self.engine.tree.view(next)? {
            View::List(specs, None) => specs,
            View::Datum(Value::NULL) => Vec::new(),
            _ => return Err(self.error(BAD, next)),
        };
        let mut fields = Vec::with_capacity(specs.len());
        for spec in specs {
            if self.is_id(spec) {
                fields.push(FieldSpec { id: spec, mutable: false, private: false, check: None, predicate: None });
                continue;
            }
            let parts = self.proper(spec)?;
            let mut options = parts.iter().copied().peekable();
            let Some(id) = options.next().filter(|&id| self.is_id(id)) else { return Err(self.error(BAD, spec)) };
            let mut field = FieldSpec { id, mutable: false, private: false, check: None, predicate: None };
            // What follows the name is the predicate, unless it is an option.
            if let Some(&check) = options.peek()
                && self.keyword_name(check).is_none()
            {
                options.next();
                let check = self.combined_predicate(check)?;
                (field.check, field.predicate) = (Some(check), self.field_predicate(check)?);
            }
            for option in options {
                match self.keyword_name(option).as_deref() {
                    Some("mutable") => field.mutable = true,
                    Some("private") => field.private = true,
                    _ => return Err(self.error(BAD, spec)),
                }
            }
            fields.push(field);
        }
        self.distinct(&fields.iter().map(|field| field.id).collect::<Vec<_>>())?;
        let (mut constructors, mut flags) = (Vec::new(), TypeFlags::empty());
        let mut fold = None;
        let mut meta = None;
        while let Some(option) = rest.next() {
            match self.keyword_name(option).as_deref() {
                Some("mutable") => fields.iter_mut().for_each(|field| field.mutable = true),
                Some("identity-eq?") => flags |= TypeFlags::IDENTITY,
                Some("sealed") => flags |= TypeFlags::SEALED,
                Some("fold-const") => {
                    flags |= TypeFlags::FOLD_CONST;
                    fold = Some(option);
                }
                Some("transparent") => {}
                Some("meta") if meta.is_none() => {
                    let Some(expr) = rest.next() else { return Err(self.error(BAD, option)) };
                    meta = Some(expr);
                }
                Some("constructor-name" | "extra-constructor-name") => {
                    let Some(id) = rest.next().filter(|&id| self.is_id(id)) else { return Err(self.error(BAD, option)) };
                    constructors.push(id);
                }
                _ => return Err(self.error(BAD, option)),
            }
        }
        // An instance that can change, or that is equal only to itself, has an identity. An inherited field is checked when the
        // type is made.
        if let Some(option) = fold
            && (flags.contains(TypeFlags::IDENTITY) || fields.iter().any(|field| field.mutable))
        {
            return Err(self.error(BAD, option));
        }
        Ok(Form { name, parent, fields, constructors, flags, meta })
    }

    /// Returns the struct type that `id` names, if `id` is an identifier bound to the constructor of a struct.
    pub(crate) fn struct_info(&mut self, id: Stx) -> Result<Option<Info<'gc>>, ExpandError> {
        if !self.is_id(id) {
            return Ok(None);
        }
        fn info<'gc>(def: &StructDef, kind: Value<'gc>) -> Info<'gc> {
            Info { kind, fields: def.fields.to_vec(), sealed: def.sealed, match_only: def.match_only }
        }
        Ok(match self.resolve(id)? {
            Binding::Slot(slot) => self.engine.module.struct_def(slot).map(|(def, kind)| info(def, kind)),
            Binding::Import(import) => import.struct_def(self.engine.mc).map(|(def, kind)| info(def, kind)),
            _ => None,
        })
    }

    /// Converts the parsed `form` into the compiler's struct declaration. `whole` is the syntax of the entire form. Names become symbols with their spans.
    fn struct_item(&self, form: &Form, whole: Stx) -> structs::Form<'gc> {
        structs::Form {
            name: self.symbol_and_span(form.name),
            span: self.engine.tree.span(whole),
            parent: form.parent.map(|parent| self.symbol_and_span(parent)),
            fields: form.fields.iter().map(|field| Declaration { name: self.symbol_and_span(field.id).0, mutable: field.mutable, private: field.private, checked: field.check.is_some(), predicate: field.predicate }).collect(),
            flags: form.flags,
            constructors: form.constructors.iter().map(|&id| self.symbol_and_span(id)).collect(),
        }
    }

    /// Returns the symbol of the identifier `id` and its span.
    fn symbol_and_span(&self, id: Stx) -> (Value<'gc>, SyntaxSpan<'gc>) {
        (self.engine.tree.symbol(id).expect("an identifier").value(self.engine.mc), self.engine.tree.span(id))
    }

    /// Declares the bindings of `form`, a `struct` form that is the module's top-level form `index`.
    /// Also creates the struct type, which the module's code refers to as a constant.
    ///
    /// The compiler plans the declaration: it creates the type and lists the bindings. This method does the two steps that depend on scopes:
    /// - It resolves the supertype's identifier.
    /// - It defines each binding as an identifier with the scopes of the struct's name. A `struct` form written by a macro therefore keeps its bindings private to that macro.
    ///
    /// Also returns the form's field predicates, for [`Expander::lower_struct`]: the index of the type (0), the index of the field among
    /// all fields of the type, and the predicate's expression.
    ///
    /// `parts` is the form as [`Expander::struct_form`] parsed it. The caller has made a definition of each predicate that is no
    /// identifier, and put the definition's name in its place. See `Expander::hidden_predicate`.
    pub(crate) fn declare_struct(&mut self, parts: Form, form: Stx, index: u32) -> Result<(Declared, Predicates), ExpandError> {
        let parent = match parts.parent {
            None => None,
            Some(id) => match self.struct_info(id)? {
                Some(info) => Some(Supertype { kind: info.kind, fields: info.fields, sealed: info.sealed }),
                None => return Err(self.error(ExpandErrorKind::BadSyntax, id)),
            },
        };
        let inherited = parent.as_ref().map_or(0, |parent| parent.fields.len());
        let mut predicates = Vec::new();
        for (position, field) in parts.fields.iter().enumerate() {
            if let Some(check) = field.check {
                let at = u32::try_from(inherited + position).map_err(|_| self.error(OutOfMemory, form))?;
                predicates.push((0, at, check));
            }
        }
        let owner = self.engine.module.owner(self.engine.mc)?;
        let planned = self.struct_item(&parts, form).plan(self.engine.mc, parent, owner).map_err(|error| match (error, parts.parent) {
            (ModuleError::Supertype, Some(id)) => self.error(ExpandErrorKind::BadSyntax, id),
            _ => self.module_error(error, form),
        })?;
        let mut slots = Vec::with_capacity(planned.members.len());
        for (named, _) in &planned.members {
            let id = match named {
                Named::Own => parts.name,
                Named::Constructor(i) => parts.constructors[*i],
                Named::Derived(name) => self.named_after(parts.name, name)?,
            };
            slots.push(self.define_top(id, index)?);
        }
        Ok((planned.declare(&mut self.engine.module, slots), predicates))
    }

    /// Returns the predicate expression `check` as a `lambda`, if it is a use of `or/c`, `and/c` or `not/c` of the prelude.
    /// Otherwise returns `check`. The `lambda` tests as the call's result does, and the compiler sees into it:
    ///
    /// ```text
    /// (or/c string? (and/c integer? positive?))
    ///   =>   (lambda (v) (if (string? v) #t (if (if (integer? v) (if (positive? v) #t #f) #f) #t #f)))
    /// ```
    ///
    /// An argument is a name, a `lambda`, or another use of the three. With any other argument `check` is returned as it is, since
    /// the argument must run once and not at every test.
    pub(crate) fn combined_predicate(&mut self, check: Stx) -> Result<Stx, ExpandError> {
        if self.combinator(check)?.is_none() {
            return Ok(check);
        }
        enum Task {
            Visit(Stx),
            Build(Combinator, usize),
        }
        let value = self.introduce("v", check)?;
        let (yes, no) = (self.value(Value::TRUE, check)?, self.value(Value::FALSE, check)?);
        let mut todo = vec![Task::Visit(check)];
        // The test of each part that is done, as an expression of `value`.
        let mut tests: Vec<Stx> = Vec::new();
        while let Some(task) = todo.pop() {
            match task {
                Task::Visit(part) => match self.combinator(part)? {
                    Some((combinator, predicates)) => {
                        todo.push(Task::Build(combinator, predicates.len()));
                        todo.extend(predicates.into_iter().rev().map(Task::Visit));
                    }
                    None => {
                        if !self.is_id(part) && !self.is_lambda(part)? {
                            return Ok(check);
                        }
                        tests.push(self.list(&[part, value], check)?);
                    }
                },
                Task::Build(combinator, count) => {
                    let parts = tests.split_off(tests.len() - count);
                    let mut body = if combinator == Combinator::And {
                        yes
                    } else {
                        no
                    };
                    for test in parts.into_iter().rev() {
                        let (then, other) = match combinator {
                            Combinator::Or => (yes, body),
                            Combinator::And => (body, no),
                            Combinator::Not => (no, yes),
                        };
                        body = self.build(check, "if", &[&[test, then, other]])?;
                    }
                    tests.push(body);
                }
            }
        }
        let body = tests.pop().expect("the form's test is built last");
        let formals = self.list(&[value], check)?;
        self.build(check, "lambda", &[&[formals, body]])
    }

    /// Returns the combinator and the arguments of `stx`, if `stx` is a use of `or/c`, `and/c` or `not/c` of the prelude with at
    /// least one argument, and one only for `not/c`.
    fn combinator(&mut self, stx: Stx) -> Result<Option<(Combinator, Vec<Stx>)>, ExpandError> {
        let Some(head) = self.engine.tree.first(stx)? else { return Ok(None) };
        if !self.is_id(head) {
            return Ok(None);
        }
        let Binding::Import(import) = self.resolve(head)? else { return Ok(None) };
        if !self.is_core(import) {
            return Ok(None);
        }
        let combinator = match import.name {
            "or/c" => Combinator::Or,
            "and/c" => Combinator::And,
            "not/c" => Combinator::Not,
            _ => return Ok(None),
        };
        let View::List(items, None) = self.engine.tree.view(stx)? else { return Ok(None) };
        let predicates = items[1..].to_vec();
        if predicates.is_empty() || (combinator == Combinator::Not && predicates.len() != 1) {
            return Ok(None);
        }
        Ok(Some((combinator, predicates)))
    }

    /// Returns whether `stx` is a `lambda` form.
    fn is_lambda(&mut self, stx: Stx) -> Result<bool, ExpandError> {
        let Some(head) = self.engine.tree.first(stx)? else { return Ok(false) };
        if !self.is_id(head) {
            return Ok(false);
        }
        Ok(matches!(self.resolve(head)?, Binding::Keyword(crate::expand::Keyword::Form(crate::expand::Form::Lambda))))
    }

    /// Returns the predicate expressions of the fields of `form`, an `enum` form, in the order of the form. A predicate written
    /// with `or/c`, `and/c` or `not/c` is returned as [`Expander::combined_predicate`] rewrites it.
    pub(crate) fn enum_predicates(&mut self, form: Stx) -> Result<Vec<Stx>, ExpandError> {
        let mut found = Vec::new();
        let (_, variants, _) = self.enum_parts(form)?;
        for variant in variants {
            if self.is_id(variant) {
                continue;
            }
            for &spec in self.proper(variant)?.iter().skip(1) {
                if self.is_id(spec) {
                    continue;
                }
                if let &[_, check] = self.proper(spec)?.as_slice() {
                    found.push(self.combined_predicate(check)?);
                }
            }
        }
        Ok(found)
    }

    /// Returns the core type predicate that the predicate expression `check` names, if it names one: an identifier that the module
    /// imports, bound to a procedure that only applies such a predicate. Warns if `check` is written with `or` or `and`.
    fn field_predicate(&mut self, check: Stx) -> Result<Option<ragwort_vm::CoreIntrinsic>, ExpandError> {
        if self.is_id(check) {
            return Ok(match self.resolve(check)? {
                Binding::Import(import) => import.export.inline.as_ref().and_then(|inline| inline.as_type_predicate()),
                _ => None,
            });
        }
        if let Some(head) = self.engine.tree.first(check)?
            && self.is_id(head)
            && matches!(self.resolve(head)?, Binding::Keyword(crate::expand::Keyword::Macro(crate::expand::Macro::Or | crate::expand::Macro::And)))
        {
            self.engine.warn(ragwort_front::module::WarningKind::CombinedPredicate, check);
        }
        Ok(None)
    }

    /// Declares the bindings of `form`, an `enum` form that is the module's top-level form `index`. Also creates the enum's types and the
    /// instances of its variants without fields.
    ///
    /// Each binding is defined with the scopes of the name it is derived from: the enum's name for `Option?`, a variant's name for
    /// `Option:Some` and `Option:Some-value`.
    ///
    /// A field of a variant is its name, or `[name predicate]`. Also returns the field predicates, as [`Expander::declare_struct`]
    /// does. The type of variant `i` has the index `i + 1`.
    ///
    /// `checks` holds the field predicates in the order of the form, as [`Expander::enum_predicates`] lists them. The caller has put
    /// a definition's name in the place of each one that is no identifier.
    pub(crate) fn declare_enum(&mut self, form: Stx, index: u32, checks: &[Stx]) -> Result<(Declared, Predicates, Option<Stx>), ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let (name, variants, options) = self.enum_parts(form)?;
        let (mut fold, mut meta) = (false, None);
        let mut options = options.into_iter();
        while let Some(option) = options.next() {
            match self.keyword_name(option).as_deref() {
                Some("fold-const") if !fold => fold = true,
                Some("meta") if meta.is_none() => {
                    let Some(expr) = options.next() else { return Err(self.error(BAD, option)) };
                    meta = Some(expr);
                }
                _ => return Err(self.error(BAD, option)),
            }
        }
        if variants.is_empty() {
            return Err(self.error(BAD, form));
        }
        let mut names = Vec::with_capacity(variants.len());
        let mut declared = Vec::with_capacity(variants.len());
        let mut predicates = Vec::new();
        for variant in variants {
            let mut fields = Vec::new();
            let id = if self.is_id(variant) {
                variant
            } else {
                let parts = self.proper(variant)?;
                let Some((&id, specs)) = parts.split_first().filter(|&(&id, _)| self.is_id(id)) else { return Err(self.error(BAD, variant)) };
                let mut ids = Vec::with_capacity(specs.len());
                for &spec in specs {
                    let mut field = Declaration { name: Value::VOID, mutable: false, private: false, checked: false, predicate: None };
                    let name = if self.is_id(spec) {
                        spec
                    } else {
                        let &[name, _] = self.proper(spec)?.as_slice() else { return Err(self.error(BAD, spec)) };
                        if !self.is_id(name) {
                            return Err(self.error(BAD, spec));
                        }
                        let Some(&check) = checks.get(predicates.len()) else { return Err(self.error(BAD, spec)) };
                        let at = u32::try_from(fields.len()).map_err(|_| self.error(OutOfMemory, form))?;
                        predicates.push((declared.len() + 1, at, check));
                        (field.checked, field.predicate) = (true, self.field_predicate(check)?);
                        name
                    };
                    field.name = self.symbol_and_span(name).0;
                    ids.push(name);
                    fields.push(field);
                }
                self.distinct(&ids)?;
                id
            };
            declared.push(structs::Variant { name: self.symbol_and_span(id), fields });
            names.push(id);
        }
        self.distinct(&names)?;
        let whole = structs::Enum { name: self.symbol_and_span(name), span: self.engine.tree.span(form), variants: declared, fold };
        let planned = whole.plan(self.engine.mc).map_err(|error| self.module_error(error, form))?;
        let mut slots = Vec::with_capacity(planned.parts.len());
        for (i, part) in planned.parts.iter().enumerate() {
            let own = match i {
                0 => name,
                _ => names[i - 1],
            };
            let mut part_slots = Vec::with_capacity(part.members.len());
            for (named, _) in &part.members {
                let id = match named {
                    Named::Derived(derived) => self.named_after(own, derived)?,
                    Named::Own | Named::Constructor(_) => own,
                };
                part_slots.push(self.define_top(id, index)?);
            }
            slots.push(part_slots);
        }
        Ok((planned.declare(&mut self.engine.module, slots), predicates, meta))
    }

    /// Splits `form`, an `enum` form, into its name, its variants, and its options: the keywords from the first one on, with
    /// the values of those that take one.
    fn enum_parts(&mut self, form: Stx) -> Result<(Stx, Vec<Stx>, Vec<Stx>), ExpandError> {
        let items = self.proper(form)?;
        let Some((&name, rest)) = items[1..].split_first().filter(|&(&name, _)| self.is_id(name)) else {
            return Err(self.error(ExpandErrorKind::BadSyntax, form));
        };
        let options = rest.iter().position(|&item| self.keyword_name(item).is_some()).unwrap_or(rest.len());
        Ok((name, rest[..options].to_vec(), rest[options..].to_vec()))
    }

    /// Returns the instance of a variant without fields that the identifier `id` refers to, if it refers to one. Such a name is
    /// a pattern that matches that instance.
    pub(crate) fn unit_variant(&mut self, id: Stx) -> Result<Option<Value<'gc>>, ExpandError> {
        if !self.is_id(id) {
            return Ok(None);
        }
        let mc = self.engine.mc;
        let value = match self.resolve(id)? {
            Binding::Slot(slot) => self.engine.module.unit(slot),
            Binding::Import(import) => match import.reference(mc) {
                Ok(Core::Quote(value)) => Some(value),
                _ => None,
            },
            _ => None,
        };
        let unit = value.filter(|value| {
            let kind = value.downcast::<Struct>(mc).and_then(|made| made.kind(mc));
            kind.is_some_and(|kind| ragwort_vm::structs::variant_of(mc, kind).is_some() && kind.fields(mc) == 0)
        });
        Ok(unit)
    }

    /// Returns the code of a declared `struct` or `enum` form. The code defines each of the form's variables. `predicates` are the
    /// form's field predicates. Each is an expression that runs once, before the constructors are defined.
    pub(crate) fn lower_struct(&mut self, declared: Declared, predicates: Predicates, meta: Option<Stx>) -> Result<Core<'gc>, ExpandError> {
        // The meta table is set before the constructors are defined.
        let meta = match meta {
            Some(meta) => {
                let expanded = self.expand_now(meta)?;
                let (_, kind) = self.engine.module.struct_def(declared.constructor()).expect("a declared type has its definition");
                let set = Core::Intrinsic(ragwort_front::Prim::Core(ragwort_vm::CoreIntrinsic::SetStructMeta), vec![Core::Quote(kind), expanded], None);
                Some((self.engine.module.locals().fresh(), set))
            }
            None => None,
        };
        let mut code = Vec::with_capacity(predicates.len());
        for (kind, field, check) in predicates {
            let expanded = self.expand_now(check)?;
            // A definition that `hidden_predicate` made is assigned by nothing, and neither is an import of a variable that its
            // module does not assign.
            let constant = match &expanded {
                Core::Ref(ragwort_front::Place::Slot { slot, .. }) => self.hidden_predicates.contains(slot),
                Core::Import(import) => !import.export.mutable,
                _ => false,
            };
            code.push((kind, field, expanded, constant));
        }
        let defined = declared.define(self.engine.mc, &mut self.engine.module, code)?;
        match meta {
            Some(set) => Ok(Core::Let(vec![set], Box::new(defined))),
            None => Ok(defined),
        }
    }

    /// Returns the indices of the fields of `info` that the module's code sees: all but the private fields of types that other modules
    /// declare. See [`ragwort_vm::structs::is_visible`].
    pub(crate) fn visible_fields(&mut self, info: &Info<'gc>) -> Result<Vec<usize>, ExpandError> {
        let mc = self.engine.mc;
        let all = (0..info.fields.len()).collect();
        let Some(kind) = info.kind.downcast::<StructType>(mc) else { return Ok(all) };
        // A module gets its owner token only if it needs one.
        if !info.fields.iter().any(|field| field.private) {
            return Ok(all);
        }
        let owner = self.engine.module.owner(mc)?;
        let mut visible = Vec::with_capacity(info.fields.len());
        for index in 0..info.fields.len() {
            if ragwort_vm::structs::is_visible(mc, kind, index, owner) {
                visible.push(index);
            }
        }
        Ok(visible)
    }

    /// Returns an expression for the struct type of `info`, with the span of `at`.
    pub(crate) fn struct_type(&mut self, info: &Info<'gc>, at: Stx) -> Result<Stx, ExpandError> {
        let kind = self.value(info.kind, at)?;
        self.quoted(kind, at)
    }

    /// Expands `(struct-copy name expr [field value] ...)` to `(let ((t expr)) (let ((v value)) ... (name field
    /// ...)))`. The body calls the struct's constructor. Each argument is the `v` given for the field, or a read of that field
    /// from `t`. A field read checks that `t` is an instance of the type.
    pub(crate) fn struct_copy(&mut self, stx: Stx, name: Stx, expr: Stx, updates: &[Stx]) -> Result<Stx, ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let Some(info) = self.struct_info(name)? else { return Err(self.error(BAD, name)) };
        if info.match_only {
            return Err(self.error(ExpandErrorKind::NoConstructor, name));
        }
        // An enum has no constructor, and a variant without fields has nothing to copy.
        let mc = self.engine.mc;
        let kind = info.kind.downcast::<StructType>(mc);
        if kind.is_some_and(|kind| !ragwort_vm::structs::variants(mc, kind).is_empty() || ragwort_vm::structs::variant_of(mc, kind).is_some() && kind.fields(mc) == 0) {
            return Err(self.error(BAD, name));
        }
        let (is, get) = ("struct-derived-from?", self.internal("struct-ref", stx)?);
        let kind = self.struct_type(&info, stx)?;
        let source = self.introduce("t", stx)?;
        let visible = self.visible_fields(&info)?;
        let mut given: Vec<Option<Stx>> = vec![None; info.fields.len()];
        let mut binds = Vec::with_capacity(updates.len());
        for (i, &update) in updates.iter().enumerate() {
            let &[field, value] = self.proper(update)?.as_slice() else { return Err(self.error(BAD, update)) };
            let named = if self.is_id(field) {
                self.text(field)
            } else {
                None
            };
            // If several types in the supertype chain have a field of this name, the name refers to the field of the most derived type.
            // A private field of another module's type cannot be given. The copy still gets its value.
            let Some(index) = named.and_then(|named| visible.iter().rev().copied().find(|&index| *info.fields[index].name == *named)) else { return Err(self.error(BAD, field)) };
            if given[index].is_some() {
                return Err(self.error(ExpandErrorKind::Duplicate, field));
            }
            let temp = self.introduce(&format!("v{i}"), stx)?;
            given[index] = Some(temp);
            binds.push((temp, value));
        }
        let all_given = given.iter().all(Option::is_some);
        let mut fields = Vec::with_capacity(given.len());
        for (index, given) in given.into_iter().enumerate() {
            fields.push(match given {
                Some(temp) => temp,
                None => {
                    let index = self.value(Value::fixnum(index as i64).ok_or_else(|| self.error(OutOfMemory, stx))?, stx)?;
                    self.list(&[get, source, kind, index], stx)?
                }
            });
        }
        let mut body = self.list(&[&[name], fields.as_slice()].concat(), stx)?;
        // Every field is given, so no field read has checked the type of the source. Test it here. If the test fails, read field 0, which raises the type error.
        if all_given {
            let zero = self.value(Value::fixnum(0).expect("zero is a fixnum"), stx)?;
            let (test, not_one) = (self.build(stx, is, &[&[source, kind]])?, self.list(&[get, source, kind, zero], stx)?);
            body = self.build(stx, "if", &[&[test, body, not_one]])?;
        }
        for (temp, value) in binds.into_iter().rev() {
            body = self.with_temp(stx, temp, value, body)?;
        }
        self.with_temp(stx, source, expr, body)
    }
}
