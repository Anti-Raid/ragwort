//! Properties: what a program says about its code without changing what the code does.
//!
//! ```text
//! #^"Adds one."                          ; short for #^(doc "Adds one.")
//! (define (inc #^(type Int) n)           ; on a name
//!   #^(inline always) (add n 1))         ; on an expression
//! ```
//!
//! A property is `(key)` or `(key datum)`. The datum is syntax, which nothing evaluates. No key has a meaning here. The types of typed code are properties with the key `type`, which the macros
//! of the library `scheme/typed` write.
//!
//! A property is a part of the syntax that it is on, whatever that is: a name, a list, a vector or a literal ([`Tree::properties`](crate::tree::Tree::properties)). So a macro sees the same form
//! with a property and without one, and can read and add properties. The properties on a macro use go to what the macro makes. On a definition, a property goes to each variable that the form defines. A macro
//! that takes a list apart and makes a new one of its items loses the properties on the list, but not those on the items.
//!
//! A property on a list that only holds a name, such as `(f x)` in a `define`, is an error, since nothing would read it.
//!
//! A form that binds a name gives the variable the properties on the name, so all uses of the variable have them. If several properties have the same key, the outermost one counts, which is
//! the one that was added last.
//!
//! Properties have two readers:
//!
//! - A macro gets those of its input with `(syntax-property stx 'key)`, and for a name also those of its variable. The binding value of an identifier carries the ones of its variable, see [`Engine::add_slot_property`], so a load keeps them until
//!   its forms are compiled, and with the module for the variables that it provides.
//! - A host gets all of them with [`crate::core_data`], also those of expressions, which a load leaves out.
//!
//! A load drops all properties when it ends, except for those on the variables that the module provides and on the names in those properties. It keeps them as plain data ([`Engine::settle_properties`]), and
//! `syntax-property` makes syntax of a property when a macro asks for it.
//!
//! Nothing checks a property, so a reader must not trust it.

use std::fmt;

use ragwort_common_types::gc::{OutOfMemory, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::syntax::{Syntax, SyntaxKind, SyntaxMeta, SyntaxSpan};
use ragwort_common_types::vector::{AnyVector, Vectors};
use ragwort_compiler::front::steps::Step;
use ragwort_compiler::front::Var;

use crate::expand::{Call, Ex, Expander};
use crate::expander::{Binding, Engine, Expand};
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// The units of work that each part of a property counts as. See [`ragwort_common_types::gc::Mutation::spend_work`].
const PART_WORK: u64 = 8;

/// A property of the source.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Property<'gc> {
    /// A symbol.
    pub key: Value<'gc>,
    pub datum: Option<Stx>,
}

/// A step of making a property's data. The steps stand on a stack, so a deeply nested datum does not recurse.
enum DataStep {
    Part(Stx),
    /// Replaces the last parts made, as many as the number says, with their list. With `true`, the last of them is the list's tail.
    List(usize, bool),
}

impl<'a, 'gc, K: Copy + PartialEq + fmt::Debug> Engine<'a, 'gc, K> {
    /// Reads `(key)` or `(key datum)`.
    pub(crate) fn read_property(&mut self, stx: Stx) -> Result<Property<'gc>, ExpandError> {
        let (key, datum) = match *self.proper(stx)?.as_slice() {
            [key] => (key, None),
            [key, datum] => (key, Some(datum)),
            _ => return Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        };
        match self.tree.symbol(key) {
            Some(symbol) => Ok(Property { key: symbol.value(self.mc), datum }),
            None => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        }
    }

    /// Returns the properties that are written on `stx` itself, outermost first.
    pub(crate) fn properties_on(&mut self, stx: Stx) -> Result<Vec<Property<'gc>>, ExpandError> {
        let Some(list) = self.tree.properties(stx)? else { return Ok(Vec::new()) };
        let mut properties = Vec::new();
        for property in self.proper(list)? {
            properties.push(self.read_property(property)?);
        }
        Ok(properties)
    }

    /// Adds `properties`, outermost first, to the local variable `var`. Call it before the code that can see `var` is expanded.
    pub(crate) fn add_local_properties(&mut self, var: Var, properties: &[Property<'gc>]) -> Result<(), ExpandError> {
        for &property in properties.iter().rev() {
            if self.core_has_properties() {
                let data = self.property_data(property)?;
                self.local_properties.entry(var).or_default().push(data);
            }
            self.add_local_property(var, property.key, property.datum)?;
        }
        Ok(())
    }

    /// Returns `property` as data: `(key)` or `(key datum)`, where each name in the datum says what it refers to.
    pub(crate) fn property_data(&mut self, property: Property<'gc>) -> Result<Value<'gc>, ExpandError> {
        let mc = self.mc;
        let Some(datum) = property.datum else { return Ok(Pairs::new(mc).list(&[property.key])?) };
        let datum = self.resolved(datum)?;
        Ok(Pairs::new(mc).list(&[property.key, datum])?)
    }

    /// Returns `datum` as data, where each name says what it refers to.
    fn resolved(&mut self, datum: Stx) -> Result<Value<'gc>, ExpandError> {
        let mc = self.mc;
        let (mut todo, mut made) = (vec![DataStep::Part(datum)], Vec::new());
        while let Some(step) = todo.pop() {
            mc.spend_work(PART_WORK).map_err(|_| self.error(ragwort_common_types::Error::OutOfWork, datum))?;
            match step {
                DataStep::Part(part) => match self.tree.view(part)? {
                    View::Id => made.push(self.resolved_name(part)?),
                    View::Datum(value) => made.push(value),
                    View::Vector(_) => made.push(self.strip(part)?),
                    View::List(items, tail) => {
                        todo.push(DataStep::List(items.len() + usize::from(tail.is_some()), tail.is_some()));
                        todo.extend(tail.map(DataStep::Part));
                        todo.extend(items.into_iter().rev().map(DataStep::Part));
                    }
                },
                DataStep::List(count, dotted) => {
                    let mut items = made.split_off(made.len() - count);
                    let tail = items.pop_if(|_| dotted).unwrap_or(Value::NULL);
                    made.push(Pairs::new(mc).list_with_tail(items, tail)?);
                }
            }
        }
        made.pop().ok_or_else(|| self.error(ExpandErrorKind::BadSyntax, datum))
    }

    /// Returns the data of a name. It is the symbol if nothing in the program binds the name, and else a vector: see `docs/EXPANDED-MODULES.md`.
    fn resolved_name(&mut self, id: Stx) -> Result<Value<'gc>, ExpandError> {
        let mc = self.mc;
        let text = self.text(id).unwrap_or_default();
        let symbol = self.symbol(&text)?.value(mc);
        let (module, slot) = match self.resolve(id)? {
            Binding::Free | Binding::Keyword(_) | Binding::Core(_) => return Ok(symbol),
            Binding::Slot(slot) => (Value::TRUE, slot),
            Binding::Import(import) => (ragwort_common_core::objects::ModuleFields::name(import.module, mc), import.export.slot),
            _ => return Ok(Vectors::new(mc).immutable_from_slice(&[symbol, Value::FALSE, Value::FALSE])?.value(mc)),
        };
        let slot = Value::fixnum(i64::from(slot)).unwrap_or(Value::FALSE);
        Ok(Vectors::new(mc).immutable_from_slice(&[symbol, module, slot])?.value(mc))
    }
}

impl<'a, 'gc, K: Copy + PartialEq + fmt::Debug> Engine<'a, 'gc, K> {
    /// Drops the properties on the module's variables, but for those that [`ModuleBuilder::keeps_property`](module::ModuleBuilder::keeps_property) names, which become plain data. Syntax takes several times
    /// the memory. Call it once all forms are expanded.
    pub(crate) fn settle_properties(&mut self) -> Result<(), OutOfMemory> {
        let mc = self.mc;
        for (slot, properties) in self.module.all_properties() {
            let mut kept = Vec::new();
            for property in Pairs::new(mc).elements(properties).filter_map(Pair::of) {
                if self.module.keeps_property(slot, property.head(mc)) {
                    let datum = self.packed(property.tail(mc))?;
                    kept.push(Pairs::new(mc).cons(property.head(mc), datum)?.value(mc));
                }
            }
            let kept = Pairs::new(mc).list(&kept)?;
            self.replace_properties(slot, kept);
        }
        Ok(())
    }

    /// Returns the syntax `datum` of a property as plain data, where a symbol is a name that nothing in the module binds. Any other name stays an identifier.
    fn packed(&mut self, datum: Value<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        let mc = self.mc;
        // `#t` stands for no datum.
        if datum == Value::TRUE || Syntax::of(datum).is_some_and(|syntax| syntax.datum(mc) == Value::TRUE) {
            return Ok(datum);
        }
        let (mut todo, mut made) = (vec![PackStep::Part(datum)], Vec::new());
        while let Some(step) = todo.pop() {
            mc.spend_work(PART_WORK).map_err(|_| OutOfMemory)?;
            let part = match step {
                PackStep::Part(part) => part,
                PackStep::List(count, dotted) => {
                    let mut items = made.split_off(made.len() - count);
                    let tail = items.pop_if(|_| dotted).unwrap_or(Value::NULL);
                    made.push(Pairs::new(mc).list_with_tail(items, tail)?);
                    continue;
                }
                PackStep::Vector(count) => {
                    let items = made.split_off(made.len() - count);
                    made.push(Vectors::new(mc).immutable_from_slice(&items)?.value(mc));
                    continue;
                }
            };
            let value = match Syntax::of(part) {
                Some(syntax) if syntax.kind(mc) == Some(SyntaxKind::Identifier) => {
                    made.push(self.packed_name(syntax)?);
                    continue;
                }
                Some(syntax) => syntax.datum(mc),
                None => part,
            };
            if Pair::of(value).is_some() {
                let (mut rest, mut parts) = (value, Vec::new());
                while let Some(pair) = Pair::of(rest) {
                    parts.push(PackStep::Part(pair.head(mc)));
                    rest = pair.tail(mc);
                }
                let dotted = rest != Value::NULL;
                if dotted {
                    parts.push(PackStep::Part(rest));
                }
                todo.push(PackStep::List(parts.len(), dotted));
                todo.extend(parts.into_iter().rev());
            } else if let Some(vector) = AnyVector::of(value) {
                let len = vector.len(mc);
                todo.push(PackStep::Vector(len));
                todo.extend((0..len).rev().filter_map(|index| vector.get(mc, index)).map(PackStep::Part));
            } else {
                made.push(value);
            }
        }
        made.pop().ok_or(OutOfMemory)
    }

    /// Returns the name `id` of a property for [`Engine::packed`].
    fn packed_name(&mut self, id: Syntax<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        let mc = self.mc;
        let binding = id.binding(mc);
        if let Some(vector) = binding.and_then(AnyVector::of).filter(|vector| vector.len(mc) == 3)
            && let (Some(module), Some(name)) = (vector.get(mc, 0), vector.get(mc, 1))
        {
            let own = module == self.module.name() && (name.as_fixnum().is_some() || self.module.binding(name).is_some() || self.module.defines_macro(name));
            if !own && Symbol::of(module).is_some() {
                return Ok(id.datum(mc));
            }
        }
        // The scopes say nothing to another module, and take memory.
        let meta = match self.plain_id {
            Some(meta) => meta,
            None => SyntaxMeta::new(mc, SyntaxKind::Identifier, None, None)?,
        };
        self.plain_id = Some(meta);
        Ok(Syntax::bound(mc, id.datum(mc), SyntaxSpan::default(), Some(meta), binding)?.value(mc))
    }
}

/// A step of [`Engine::packed`], as [`DataStep`] is one of [`Engine::property_data`].
enum PackStep<'gc> {
    Part(Value<'gc>),
    List(usize, bool),
    Vector(usize),
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Adds `properties`, outermost first, to the module variable in `slot`.
    pub(crate) fn add_slot_properties(&mut self, slot: u32, properties: &[Property<'gc>]) -> Result<(), ExpandError> {
        for &property in properties.iter().rev() {
            // Many properties can be around many definitions.
            self.engine.tree.scopes.charge(size_of::<(u32, Property)>())?;
            self.written.variable(slot, property);
            self.engine.add_slot_property(slot, property.key, property.datum)?;
        }
        Ok(())
    }

    /// Expands `stx`, an expression with properties, and puts them on its core form.
    pub(crate) fn marked_expression(&mut self, stx: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        let mut properties = Vec::new();
        for property in self.properties_on(stx)? {
            properties.push(self.property_data(property)?);
        }
        // A macro at the head of `stx` gets it with its properties.
        let bare = Call::Run(Box::new(move |this: &mut Self| {
            let view = this.engine.tree.view(stx)?;
            this.bare(stx, view)
        }));
        Ok(Step::then(bare, move |this: &mut Self, mut core| {
            for property in properties.into_iter().rev() {
                core = this.marked(stx, property, core);
            }
            Ok(Step::Done(core))
        }))
    }

    /// Returns the property that the macro `name` made an expression.
    fn macro_property(&mut self, name: Stx) -> Result<Value<'gc>, ExpandError> {
        let (key, name) = (self.symbol("macro")?.value(self.engine.mc), self.strip(name)?);
        Ok(Pairs::new(self.engine.mc).list(&[key, name])?)
    }

    /// Expands `made`, what the use `stx` of the macro `name` expands to.
    pub(crate) fn made_by_macro(&mut self, stx: Stx, name: Stx, made: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        if !self.engine.core_has_properties() {
            return Ok(Step::Tail(Call::Expr(made)));
        }
        let property = self.macro_property(name)?;
        Self::expr(made, move |this, core| {
            let core = this.with_place(stx, core);
            Ok(Step::Done(this.marked(stx, property, core)))
        })
    }

    /// Returns the expression `value` with the property `(macro name)`, for a form of a body that is expanded before its expressions are.
    pub(crate) fn with_macro_property(&mut self, name: Stx, value: Stx) -> Result<Stx, ExpandError> {
        let name = self.strip(name)?;
        let (key, name) = (self.introduce("macro", value)?, self.value(name, value)?);
        let property = self.list(&[key, name], value)?;
        Ok(self.engine.tree.with_property(value, property)?)
    }
}
