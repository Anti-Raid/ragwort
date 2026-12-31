//! Conversion between the expander's tree and the arena's syntax objects. Macro transformers
//! take and return syntax objects. The syntax object of an identifier holds its scopes. The syntax object of a list holds a list of syntax objects. Each
//! syntax object created from the tree is mapped back to its node. So when a transformer returns a part of
//! its input unchanged, converting that part back takes one lookup.

use std::fmt;

use ragwort_common_types::gc::{OutOfMemory, Value};
use ragwort_common_types::kind::Basic;
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::syntax::{Syntax, SyntaxContext, SyntaxItems, SyntaxKind, SyntaxMeta, SyntaxScope, SyntaxSpan};
use ragwort_common_types::vector::{AnyVector, Vectors};

use ragwort_compiler::front::{Var, module};

use crate::expander::engine::{Binding, Engine, Found, Stamp, internal_name};
use crate::expander::scope::{Scope, Set, TOP};
use crate::expander::tree::{Stx, View};
use crate::expander::{ExpandError, ExpandErrorKind};

impl<'a, 'gc, K: Copy + PartialEq + fmt::Debug> Engine<'a, 'gc, K> {
    /// Converts `root` to a syntax object. The traversal uses an explicit stack, and builds each
    /// list or vector from the syntax objects of its items.
    pub fn wrap(&mut self, root: Stx) -> Result<Value<'gc>, ExpandError> {
        enum Task {
            Visit(Stx),
            /// Builds the list or vector of a node from the last `count` syntax objects created. The
            /// syntax object of a list's tail, if the list has one, is on the stack above them.
            Make(Stx, usize, bool, SyntaxKind),
            /// Puts the properties of a node on its syntax object. Both were created last, the properties after the object.
            Property(Stx, SyntaxKind),
        }
        let mc = self.mc;
        let (mut todo, mut done) = (vec![Task::Visit(root)], Vec::new());
        // The metadata of the last node, since neighbors mostly have the same scopes.
        let mut last: Option<(Set, SyntaxKind, SyntaxMeta)> = None;
        while let Some(task) = todo.pop() {
            let (stx, datum, kind) = match task {
                Task::Property(stx, kind) => {
                    let properties = done.pop().and_then(Syntax::of).map_or(Value::NULL, |properties| properties.datum(mc));
                    let syntax = done.pop().and_then(Syntax::of).expect("a syntax object");
                    let marked = syntax.with_properties(mc, properties)?.value(mc);
                    if self.keeps_node(kind) {
                        self.keep_unwrapped(marked, stx)?;
                    }
                    done.push(marked);
                    continue;
                }
                Task::Visit(stx) => match self.tree.view(stx)? {
                    View::Id => (stx, self.tree.symbol(stx).expect("an identifier").value(mc), SyntaxKind::Identifier),
                    View::Datum(value) => (stx, value, SyntaxKind::Literal),
                    View::List(items, tail) => {
                        todo.push(Task::Make(stx, items.len(), tail.is_some(), SyntaxKind::List));
                        todo.extend(tail.map(Task::Visit));
                        todo.extend(items.into_iter().rev().map(Task::Visit));
                        continue;
                    }
                    View::Vector(items) => {
                        todo.push(Task::Make(stx, items.len(), false, SyntaxKind::Vector));
                        todo.extend(items.into_iter().rev().map(Task::Visit));
                        continue;
                    }
                },
                Task::Make(stx, count, tail, kind) => {
                    let tail = if tail {
                        done.pop().expect("a tail")
                    } else {
                        Value::NULL
                    };
                    let items = done.split_off(done.len() - count);
                    let datum = if kind == SyntaxKind::Vector {
                        Vectors::new(mc).immutable_from_slice(&items)?.value(mc)
                    } else {
                        Pairs::new(mc).list_with_tail(items, tail)?
                    };
                    (stx, datum, kind)
                }
            };
            let stx = if self.pruning { self.pruned(stx)? } else { stx };
            let meta = match kind {
                SyntaxKind::Literal => None,
                _ => {
                    let set = self.tree.scopes_of(stx)?;
                    let meta = match last {
                        Some((last_set, last_kind, meta)) if last_set == set && last_kind == kind => meta,
                        _ => self.meta(set, kind)?,
                    };
                    last = Some((set, kind, meta));
                    Some(meta)
                }
            };
            let binding = if kind == SyntaxKind::Identifier {
                self.binding_value(stx)?
            } else {
                None
            };
            let value = Syntax::bound(mc, datum, self.tree.span(stx), meta, binding)?.value(mc);
            // The syntax object of a node with properties is made from this one.
            if let Some(properties) = self.tree.properties(stx)? {
                done.push(value);
                todo.extend([Task::Property(stx, kind), Task::Visit(properties)]);
                continue;
            }
            if self.keeps_node(kind) {
                self.keep_unwrapped(value, stx)?;
            }
            done.push(value);
        }
        Ok(done.pop().expect("the root's wrapped"))
    }

    /// Returns whether `unwrap` can give back the node of a syntax object of `kind` that is made now. A pruned list's own node keeps the scopes of its items, which pruning took from each
    /// of them. So `unwrap` rebuilds it from its items.
    fn keeps_node(&self, kind: SyntaxKind) -> bool {
        !self.pruning || matches!(kind, SyntaxKind::Identifier | SyntaxKind::Literal)
    }

    /// Converts `root` to a syntax object, but leaves out the items of a list or vector: see [`Syntax::unopened`]. The transformer that gets it must keep nothing
    /// ([`Engine::keeps_nothing`]), since the items can only be made while the nodes of the tree exist.
    pub fn wrap_outside(&mut self, root: Stx) -> Result<Value<'gc>, ExpandError> {
        let kind = match self.tree.shape(root) {
            Some(kind) => kind,
            None => return self.wrap(root),
        };
        let set = self.tree.scopes_of(root)?;
        let meta = self.meta(set, kind)?;
        let mut syntax = Syntax::unopened(self.mc, self.tree.span(root), meta)?;
        if let Some(properties) = self.tree.properties(root)? {
            let properties = Syntax::of(self.wrap(properties)?).map_or(Value::NULL, |properties| properties.datum(self.mc));
            syntax = syntax.with_properties(self.mc, properties)?;
        }
        let value = syntax.value(self.mc);
        self.keep_unwrapped(value, root)?;
        Ok(value)
    }

    /// Returns the datum of `syntax`, a part of the output of a transformer.
    fn opened(&mut self, syntax: Syntax<'gc>) -> Result<Value<'gc>, ExpandError> {
        if !syntax.is_unopened(self.mc) {
            return Ok(syntax.datum(self.mc));
        }
        let datum = self.items_of(syntax)?;
        syntax.set_items(self.mc, datum);
        Ok(datum)
    }

    /// Records that the syntax object `value` was made from `stx`.
    fn keep_unwrapped(&mut self, value: Value<'gc>, stx: Stx) -> Result<(), ExpandError> {
        self.tree.scopes.charge(size_of::<(u64, Stx)>())?;
        self.unwrapped.insert(value.to_bits(), stx);
        Ok(())
    }

    /// Converts `root` to a syntax object that becomes part of the code, such as a template. Records the bindings of the module that `root` refers
    /// to, so the module can keep them for another module that gets the syntax.
    pub fn quote(&mut self, root: Stx) -> Result<Value<'gc>, ExpandError> {
        self.quoting = true;
        let wrapped = self.wrap(root);
        self.quoting = false;
        wrapped
    }

    /// Converts `root` as [`Engine::quote`] does, for `syntax` and `quote-syntax`: each identifier and list loses the scopes of the
    /// binding forms of the code that runs during expansion around it. See [`Engine::pruned`].
    pub fn quote_pruned(&mut self, root: Stx) -> Result<Value<'gc>, ExpandError> {
        self.pruning = true;
        let quoted = self.quote(root);
        self.pruning = false;
        quoted
    }

    /// Returns the metadata for syntax of `kind` with the scope set `set`. It is created once for each such pair and cached.
    pub fn meta(&mut self, set: Set, kind: SyntaxKind) -> Result<SyntaxMeta<'gc>, ExpandError> {
        let tag = match kind {
            SyntaxKind::Identifier => 0,
            SyntaxKind::List => 1,
            SyntaxKind::Vector => 2,
            _ => 3,
        };
        if let Some(&meta) = self.metas.get(&(set, tag)) {
            return Ok(meta);
        }
        let context = match self.contexts.get(&set) {
            Some(&context) => context,
            None => {
                let numbers = self.tree.scopes.scopes(set).to_vec();
                let scopes = numbers.into_iter().map(|scope| self.scope_object(scope)).collect::<Result<Vec<_>, _>>()?;
                let context = SyntaxContext::new(self.mc, &scopes)?;
                self.contexts.insert(set, context);
                context
            }
        };
        let meta = SyntaxMeta::new(self.mc, kind, Some(context), None)?;
        self.tree.scopes.charge(size_of::<((Set, usize), SyntaxMeta)>())?;
        self.metas.insert((set, tag), meta);
        Ok(meta)
    }

    /// Adds the property `key` with `datum` to the module variable in `slot`, for `syntax-property`. The properties stand in the binding value, so every identifier that refers to the
    /// variable has them, also one that exists already.
    pub fn add_slot_property(&mut self, slot: u32, key: Value<'gc>, datum: Option<Stx>) -> Result<(), ExpandError> {
        let mc = self.mc;
        let (module, name) = (self.module.name(), self.slot_name(slot));
        let stamp = Stamp::Named(module.to_bits(), name.to_bits());
        let known = self.binding_values.get(&stamp).and_then(|&value| Vectors::new(mc).mutable(value));
        let binding = match known {
            Some(binding) => binding,
            None => {
                let binding = Vectors::new(mc).from_slice(&[module, name, Value::NULL])?;
                self.keep_binding_value(stamp, binding.value(mc))?;
                binding
            }
        };
        let properties = self.with_property(binding.items(mc).get(2), key, datum)?;
        binding.items(mc).set(mc, 2, properties);
        self.module.set_properties(slot, properties);
        Ok(())
    }

    /// Returns the name of the variable in `slot` in its binding value: a symbol, or the slot for a variable that no name of the module refers to.
    fn slot_name(&self, slot: u32) -> Value<'gc> {
        let name = self.module.variables()[slot as usize];
        match self.module.binding(name) {
            Some(module::Binding::Slot(bound)) if bound == slot => name,
            _ => Value::fixnum(i64::from(slot)).expect("slots are fixnums"),
        }
    }

    /// Sets the list of all properties on the module variable in `slot`.
    pub(crate) fn replace_properties(&mut self, slot: u32, properties: Value<'gc>) {
        let stamp = Stamp::Named(self.module.name().to_bits(), self.slot_name(slot).to_bits());
        if let Some(binding) = self.binding_values.get(&stamp).and_then(|&value| Vectors::new(self.mc).mutable(value)) {
            binding.items(self.mc).set(self.mc, 2, properties);
        }
        self.module.set_properties(slot, properties);
    }

    /// Adds the property `key` with `datum` to the local variable `var`, for `syntax-property`. No syntax object may refer to `var` yet, unless `var` has a property already.
    pub fn add_local_property(&mut self, var: Var, key: Value<'gc>, datum: Option<Stx>) -> Result<(), ExpandError> {
        let mc = self.mc;
        let stamp = Stamp::Own(0, var.0);
        let known = self.binding_values.get(&stamp).and_then(|&value| Vectors::new(mc).mutable(value));
        match known {
            Some(binding) => {
                let properties = self.with_property(binding.items(mc).get(0), key, datum)?;
                binding.items(mc).set(mc, 0, properties);
            }
            None => {
                let properties = self.with_property(Value::NULL, key, datum)?;
                self.keep_binding_value(stamp, Vectors::new(mc).from_slice(&[properties])?.value(mc))?;
            }
        }
        Ok(())
    }

    /// Returns the list `properties` with another property in front.
    fn with_property(&mut self, properties: Value<'gc>, key: Value<'gc>, datum: Option<Stx>) -> Result<Value<'gc>, ExpandError> {
        let datum = match datum {
            Some(datum) => self.wrap(datum)?,
            None => Value::TRUE,
        };
        let pairs = Pairs::new(self.mc);
        let property = pairs.cons(key, datum)?.value(self.mc);
        Ok(pairs.cons(property, properties)?.value(self.mc))
    }

    fn keep_binding_value(&mut self, stamp: Stamp, value: Value<'gc>) -> Result<(), ExpandError> {
        self.tree.scopes.charge(size_of::<(Stamp, Value)>())?;
        self.binding_values.insert(stamp, value);
        Ok(())
    }

    /// Returns the binding value for the syntax object of the identifier `id`, or `None` if `id` is ambiguous.
    /// `free-identifier=?` compares these values.
    ///
    /// - The value of a keyword is the identifier's symbol. The value of a core form is the form's index in [`CoreForm::ALL`](crate::expander::forms::CoreForm::ALL) as a fixnum.
    /// - A [`Stamp::Named`] binding has a mutable vector of three items: the module that binds the name, the name, and the list of the properties on the variable. For a name of the module being
    ///   expanded, the first item is the module's name until [`Sealed::patch`](crate::expander::Sealed::patch) replaces it with the module.
    /// - A local variable with properties has a mutable vector of one item, the list of its properties.
    /// - Any other [`Stamp::Own`] binding has a fresh `SyntaxScope` object. The object is not used as a scope. It only serves as a unique value that is compared by identity.
    ///
    /// An identifier that a macro of another module introduced keeps the binding value that it came with.
    pub fn binding_value(&mut self, id: Stx) -> Result<Option<Value<'gc>>, ExpandError> {
        let mc = self.mc;
        let symbol = self.tree.symbol(id).expect("an identifier");
        let set = self.tree.scopes_of(id)?;
        let origin = self.origin(id, set);
        // A macro of another file of the module has the binding value of a name that the module binds.
        let binding = match self.find(symbol, set, origin) {
            Ok(Found::Bound(binding)) => binding,
            Ok(Found::ModuleMacro(_) | Found::ModuleCompileTime(_)) => Binding::Free,
            Err(_) => return Ok(None),
        };
        if let Some(origin) = origin
            && !matches!(binding, Binding::Local(_) | Binding::Macro(_) | Binding::Pattern { .. } | Binding::Slot(_) | Binding::CompileTime(_))
        {
            // The origin can be a binding of this module, from a file in another language.
            if self.quoting
                && let Some(named) = AnyVector::of(origin).filter(|vector| vector.len(mc) == 3)
                && named.get(mc, 0) == Some(self.module.name())
                && let Some(key) = named.get(mc, 1)
            {
                self.quoted.push(key);
            }
            return Ok(Some(origin));
        }
        let (stamp, name) = match binding {
            Binding::Keyword(_) => return Ok(Some(symbol.value(mc))),
            Binding::Core(form) => return Ok(Some(Value::fixnum(form.index() as i64).expect("form indexes are fixnums"))),
            Binding::Local(var) => (Stamp::Own(0, var.0), None),
            Binding::Macro(macro_index) => match self.macro_names[macro_index as usize] {
                Some((module, name)) => (Stamp::Named(module.to_bits(), name.to_bits()), Some((module, name))),
                None => (Stamp::Own(1, macro_index), None),
            },
            Binding::Pattern { var, .. } => (Stamp::Own(2, var.0), None),
            Binding::CompileTime(index) => (Stamp::Own(3, index), None),
            Binding::Slot(slot) if !matches!(self.module.binding(symbol.value(mc)), Some(module::Binding::Slot(bound)) if bound == slot) => {
                let (module, slot) = (self.module.name(), Value::fixnum(i64::from(slot)).expect("slots are fixnums"));
                (Stamp::Named(module.to_bits(), slot.to_bits()), Some((module, slot)))
            }
            Binding::Slot(_) | Binding::Free => {
                let module = self.module.name();
                (Stamp::Named(module.to_bits(), symbol.value(mc).to_bits()), Some((module, symbol.value(mc))))
            }
            Binding::Import(import) => {
                let (module, name) = (Value::object(mc, import.module), internal_name(mc, import));
                (Stamp::Named(module.to_bits(), name.to_bits()), Some((module, name)))
            }
        };
        if self.quoting
            && let Some((module, key)) = name
            && module == self.module.name()
        {
            self.quoted.push(key);
        }
        if let Some(&value) = self.binding_values.get(&stamp) {
            return Ok(Some(value));
        }
        let value = match name {
            Some((module, name)) => {
                let properties = match binding {
                    Binding::Import(import) => import.properties(mc),
                    _ => None,
                };
                Vectors::new(mc).from_slice(&[module, name, properties.unwrap_or(Value::NULL)])?.value(mc)
            }
            None => SyntaxScope::new(mc)?.value(),
        };
        self.keep_binding_value(stamp, value)?;
        Ok(Some(value))
    }

    /// Returns the `SyntaxScope` object that represents `scope` in syntax objects. It is created on first use.
    pub fn scope_object(&mut self, scope: Scope) -> Result<SyntaxScope<'gc>, OutOfMemory> {
        if let Some(&object) = self.scope_objects.get(&scope) {
            return Ok(object);
        }
        let object = SyntaxScope::new(self.mc)?;
        self.tree.scopes.charge(size_of::<(Scope, SyntaxScope)>() + size_of::<(u64, Scope)>())?;
        self.scope_objects.insert(scope, object);
        self.scope_numbers.insert(object.value().to_bits(), scope);
        Ok(object)
    }

    /// Returns the scope set of `context`. A scope object that this load has not seen gets a fresh
    /// scope number. Such an object comes from another load or was created at run time.
    pub fn set_of(&mut self, context: Option<SyntaxContext<'gc>>) -> Result<Set, OutOfMemory> {
        let Some(context) = context else { return Ok(Set::EMPTY) };
        let mut scopes = Vec::with_capacity(context.scopes(self.mc).len());
        for object in context.scopes(self.mc) {
            let scope = match self.scope_numbers.get(&object.value().to_bits()) {
                Some(&scope) => scope,
                None => {
                    let scope = self.tree.scopes.fresh()?;
                    self.tree.scopes.charge(size_of::<(Scope, SyntaxScope)>() + size_of::<(u64, Scope)>())?;
                    self.scope_objects.insert(scope, object);
                    self.scope_numbers.insert(object.value().to_bits(), scope);
                    scope
                }
            };
            scopes.push(scope);
        }
        self.tree.scopes.set(scopes)
    }

    /// Converts `value`, the output of a transformer, into the tree. A part that is not a syntax
    /// object is treated as syntax with the span of `at`, the macro use. A bare symbol is an error. The traversal uses an explicit stack, and creates the items of a list or
    /// vector before it. The stack is charged to the arena's budget as it grows. Otherwise cyclic data
    /// would grow the stack without limit.
    pub fn unwrap(&mut self, value: Value<'gc>, at: Stx) -> Result<Stx, ExpandError> {
        enum Task<'gc> {
            Visit(Value<'gc>),
            /// Builds a list or vector from the last `count` nodes created. The node of a list's tail, if the list has one, is on the stack above them.
            Make(SyntaxSpan<'gc>, usize, bool, bool),
            /// Puts the last node created, a list of properties, on the one before it.
            Property,
        }
        let mc = self.mc;
        let (mut todo, mut done) = (vec![Task::Visit(value)], Vec::new());
        while let Some(task) = todo.pop() {
            let value = match task {
                Task::Visit(value) => value,
                Task::Property => {
                    let (properties, on) = (done.pop(), done.pop().expect("what the properties are on"));
                    done.push(self.tree.with_properties(on, properties)?);
                    continue;
                }
                Task::Make(span, count, tail, vector) => {
                    let tail = if tail {
                        done.pop()
                    } else {
                        None
                    };
                    let items = done.split_off(done.len() - count);
                    let made = if vector {
                        self.tree.vector(&items, span)?
                    } else {
                        self.tree.list(&items, tail, span)?
                    };
                    done.push(made);
                    continue;
                }
            };
            if let Some(&stx) = self.unwrapped.get(&value.to_bits()) {
                done.push(stx);
                continue;
            }
            self.tree.scopes.charge(size_of::<Task<'gc>>())?;
            let origin = Syntax::of(value).and_then(|syntax| syntax.binding(mc));
            // The tasks of `value` itself come above these, so they run first.
            let properties = Syntax::of(value).map_or(Value::NULL, |syntax| syntax.properties(mc));
            if properties != Value::NULL {
                todo.extend([Task::Property, Task::Visit(properties)]);
            }
            let (datum, span, kind, context) = match Syntax::of(value) {
                Some(syntax) => {
                    // Syntax from another source is what a macro of another file put into its output. An error in it is reported
                    // at the macro use, where the position names a place in the file being expanded.
                    let here = self.tree.span(at);
                    let span = if syntax.span(mc).source() == here.source() {
                        syntax.span(mc)
                    } else {
                        here
                    };
                    (syntax.datum(mc), span, syntax.kind(mc).ok_or_else(|| self.error(ExpandErrorKind::BadSyntax, at))?, syntax.context(mc))
                }
                None if value == Value::NULL || Pair::of(value).is_some() => (value, self.tree.span(at), SyntaxKind::List, None),
                None if AnyVector::of(value).is_some() => (value, self.tree.span(at), SyntaxKind::Vector, None),
                None if Symbol::of(value).is_some() => return Err(self.error(ExpandErrorKind::BadSyntax, at)),
                None => (value, self.tree.span(at), SyntaxKind::Literal, None),
            };
            match kind {
                SyntaxKind::Identifier => {
                    let symbol = Symbol::of(datum).ok_or_else(|| self.error(ExpandErrorKind::BadSyntax, at))?;
                    let set = self.set_of(context)?;
                    let id = self.tree.id(symbol, set, span)?;
                    // An identifier without the `TOP` scope was not read from this module's source. Its binding value says what it refers to.
                    if let Some(origin) = origin
                        && !self.tree.scopes.contains(set, TOP)
                    {
                        self.tree.set_origin(id, origin)?;
                    }
                    done.push(id);
                }
                SyntaxKind::List => {
                    let (mut items, mut rest) = (Vec::new(), datum);
                    loop {
                        if let Some(pair) = Pair::of(rest) {
                            self.tree.scopes.charge(size_of::<Task<'gc>>())?;
                            items.push(Task::Visit(pair.head(mc)));
                            rest = pair.tail(mc);
                        } else if let Some(list) = Syntax::of(rest).filter(|syntax| syntax.kind(mc) == Some(SyntaxKind::List)) {
                            // A tail that is the syntax object of a list continues the list with its items.
                            rest = self.opened(list)?;
                        } else {
                            break;
                        }
                    }
                    let tail = rest != Value::NULL;
                    todo.push(Task::Make(span, items.len(), tail, false));
                    if tail {
                        todo.push(Task::Visit(rest));
                    }
                    todo.extend(items.into_iter().rev());
                }
                SyntaxKind::Vector => {
                    let vector = AnyVector::of(datum).ok_or_else(|| self.error(ExpandErrorKind::BadSyntax, at))?;
                    let items: Vec<_> = (0..vector.len(mc)).filter_map(|i| vector.get(mc, i)).collect();
                    self.tree.scopes.charge(items.len() * size_of::<Task<'gc>>())?;
                    todo.push(Task::Make(span, items.len(), false, true));
                    todo.extend(items.into_iter().rev().map(Task::Visit));
                }
                SyntaxKind::Literal if Symbol::of(datum).is_none() => {
                    if !is_syntax_datum(datum) {
                        return Err(self.error(ExpandErrorKind::ThreeDSyntax, at));
                    }
                    done.push(self.tree.datum(datum, span)?);
                }
                _ => return Err(self.error(ExpandErrorKind::BadSyntax, at)),
            }
        }
        Ok(done.pop().expect("the root's made"))
    }
}

impl<'a, 'gc, K: Copy + PartialEq + fmt::Debug> SyntaxItems<'gc> for Engine<'a, 'gc, K> {
    fn items_of(&mut self, syntax: Syntax<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        let mc = self.mc;
        // Only `wrap_outside` makes unopened objects, and it records each.
        let &stx = self.unwrapped.get(&syntax.value(mc).to_bits()).ok_or(OutOfMemory)?;
        let (items, tail, vector) = match self.tree.view(stx)? {
            View::List(items, tail) => (items, tail, false),
            View::Vector(items) => (items, None, true),
            View::Id | View::Datum(_) => return Err(OutOfMemory),
        };
        let mut made = Vec::with_capacity(items.len());
        for item in items {
            made.push(self.wrap_outside(item).map_err(|_| OutOfMemory)?);
        }
        if vector {
            return Ok(Vectors::new(mc).immutable_from_slice(&made)?.value(mc));
        }
        let tail = match tail {
            Some(tail) => self.wrap_outside(tail).map_err(|_| OutOfMemory)?,
            None => Value::NULL,
        };
        Pairs::new(mc).list_with_tail(made, tail)
    }
}

/// Returns whether `value` is a plain 2D syntax datum allowed in macro output.
///
/// Live runtime and VM control objects (procedures, continuations, coroutines, boxes, tables,
/// externals, etc.) are 3D syntax and rejected here so they cannot appear as L5 constants.
fn is_syntax_datum(value: Value<'_>) -> bool {
    matches!(
        Basic::of(value),
        Basic::Boolean
            | Basic::Null
            | Basic::Nil
            | Basic::None
            | Basic::Void
            | Basic::Number
            | Basic::Char
            | Basic::String
            | Basic::Keyword
            | Basic::Bytevector
    )
}
