//! Compiler representations and builder infrastructure for modules.
//!
//! This module provides:
//! - [`ModuleBuilder`]: Used by language front ends to lower source files into compiled top-level forms
//!   that assemble a [`Module`].
//! - [`Interface`]: Specifies a compiled module's exported definitions for downstream consumers.
//!
//! A module's top-level variables occupy numbered slots in its runtime storage. Variable accesses are emitted
//! as unchecked loads when the front end can verify prior initialization (for instance, when defined in an earlier
//! top-level form, or when referenced self-recursively inside its own initializing lambda). Exports that are never
//! mutated within the module are treated as immutable: importing modules may directly embed (quote) their values or,
//! for small lambdas capturing only parameters and other immutable module slots, inline their call sites directly.
//! Mutable exports are accessed dynamically at runtime via `module-ref`.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;

use crate::front::hash::{HashMap, HashSet};

use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::string::{Strings, chars, to_string};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::syntax::SyntaxSpan;
use ragwort_common_types::vector::{AnyVector, Vectors};
use ragwort_common_core::objects::{Module, ModuleFields};
use ragwort_common_core::PrinterDef;
use ragwort_common_intrinsics::Intrinsic;

use crate::front::table_types::Call;
use crate::front::template::Inline;
use crate::Compiler;
use crate::front::{Callable, CompileError, Core, Place, Prim, Var, compile_in};
use crate::passes::Cp0Passes;
use ragwort_common_core::printer::Printers;
use ragwort_common_core::module::Modules;

/// Returns whether `name` is private (starts with `%`), excluding it from `all-defined-out` and `all-var-defined-out`.
/// Private definitions can still be exported explicitly by name.
pub fn is_private_name(name: &str) -> bool {
    name.starts_with('%')
}

/// Export table of a compiled module, mapping public export names to their descriptors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interface {
    exports: HashMap<Box<str>, Export>,
    /// Internal bindings referenced by exported macro syntax, keyed by the module's internal name
    /// (covers unexported bindings and bindings exported only under a different name).
    locals: HashMap<Box<str>, Export>,
    /// Re-exports forwarded from other modules, keyed by export name.
    forwards: HashMap<Box<str>, Forward>,
    /// Macro-introduced unnamed top-level bindings referenced by exported syntax, keyed by slot as `(display_name, export)`. Also
    /// the variables that are not exported and that kept templates call. See [`Interface::at_slot`].
    hidden: HashMap<u32, (Box<str>, Export)>,
    /// The export names of the exported variables that kept templates call, by slot.
    named: HashMap<u32, Box<str>>,
    /// The variable that holds a vector of the properties on the exported variables, and the position there of those on each, by slot. See [`Import::properties`].
    properties: Option<(u32, HashMap<u32, u32>)>,
}

/// Re-export forwarded from another module stored in `holder` under its original export `name`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forward {
    pub holder: u32,
    pub name: Box<str>,
}

impl Interface {
    pub fn get(&self, name: &str) -> Option<&Export> {
        self.exports.get(name)
    }

    /// Looks up a binding by its internal module name (exported or not), used when resolving macro-introduced identifiers.
    pub fn internal(&self, name: &str) -> Option<(&str, &Export)> {
        self.locals.get_key_value(name).or_else(|| self.exports.get_key_value(name)).map(|(name, export)| (&**name, export))
    }

    /// Looks up an unnamed macro-introduced binding by `slot`, returning `(display_name, export)`.
    pub fn hidden(&self, slot: u32) -> Option<(&str, &Export)> {
        self.hidden.get(&slot).map(|(name, export)| (&**name, export))
    }

    /// Returns the name and the export of variable `slot`, if an exported template calls it, directly or through other such
    /// variables. So an expansion of an imported procedure can expand its calls of the module's other procedures.
    pub fn at_slot(&self, slot: u32) -> Option<(&str, &Export)> {
        if let Some(name) = self.named.get(&slot) {
            return self.exports.get_key_value(name).map(|(name, export)| (&**name, export));
        }
        self.hidden(slot)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &Export)> {
        self.exports.iter().map(|(name, export)| (&**name, export))
    }
}

/// Describes an exported module variable and its inlining/structure metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Export {
    pub slot: u32,
    /// Indicates whether this variable is mutated within the defining module, requiring dynamic reads via `module-ref`.
    pub mutable: bool,
    /// Optional inlining template used when calls to this export can be inlined directly at call sites.
    pub inline: Option<Inline>,
    /// The table type whose constructor this export is, or the enum that it names.
    pub table_type: Option<Box<TypeDef>>,
    /// Language tag if this export is a macro; `slot` then holds its transformer closure (not a runtime value).
    /// Only modules with a matching language tag can expand the macro.
    pub transformer: Option<u8>,
    /// Whether this export is a compile-time variable, which `define-for-syntax` defines. `slot` then holds the variable's box, and
    /// only code that runs during expansion can use the export.
    pub for_syntax: bool,
    /// Whether this export is a procedure, the transformer of a macro or a compile-time procedure that keeps nothing of what it gets. See
    /// [`Core::keeps_nothing`](super::Core::keeps_nothing).
    pub keeps_nothing: bool,
}

/// A table type that a `define-table-type` or `enum` form defines, as the code of a module knows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDef {
    /// The module variable that holds the type.
    pub kind: u32,
    /// The names of its fields, in order.
    pub fields: Box<[Box<str>]>,
    /// The module variables that hold the variants' types, for an enum and for each of its variants.
    pub variants: Rc<[u32]>,
}

/// Retrieves the compiled [`Interface`] of `module`, if compilation has completed.
pub fn interface<'gc>(mc: &Mutation<'gc>, module: Gc<'gc, Module>) -> Option<&'gc Interface> {
    Modules(mc).interface(module)
}

/// Resolves imported module names to compiled [`Module`] instances.
pub trait Resolver<'gc> {
    /// Resolves module `name` imported by `from`. The target module must have already executed so that its immutable exports are fully initialized; circular dependencies return `None`.
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, from: Value<'gc>) -> Option<Gc<'gc, Module>>;
}

/// A compiled module and its sequence of top-level zero-argument initialization thunks, which must be executed in order before the module can be resolved by downstream modules.
/// `warnings` lists the code that compiled but is likely a mistake.
#[derive(Clone, Debug)]
pub struct Loaded<'gc> {
    pub module: Gc<'gc, Module>,
    pub thunks: Vec<Value<'gc>>,
    pub warnings: Vec<Warning<'gc>>,
}

/// Non-fatal compiler warning attached to `span`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Warning<'gc> {
    pub kind: WarningKind,
    pub span: SyntaxSpan<'gc>,
}

/// Category of a [`Warning`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WarningKind {
    /// A `match` clause is shadowed by an earlier catch-all clause.
    UnreachableClause,
    /// A capitalized pattern variable is not a unit variant in scope and matches all values.
    CapitalizedVariable,
    /// An enum `match` mixes non-variant clauses and cannot be exhaustiveness-checked.
    UncheckedMatch,
    /// A `case` on `(type-of x)` contains a datum that is not a valid `Kind` name.
    UnknownKind,
}

impl std::fmt::Display for WarningKind {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            WarningKind::UnreachableClause => "unreachable match clause: an earlier clause already matches all values",
            WarningKind::CapitalizedVariable => "capitalized pattern variable matches all values (no unit variant of this name is in scope); use (var Name) to silence",
            WarningKind::UncheckedMatch => "enum match is not exhaustiveness-checked because it mixes non-variant clauses; add a `_` clause or match only variants",
            WarningKind::UnknownKind => "unknown type-of kind: this datum will never match",
        })
    }
}

impl<'gc> Warning<'gc> {
    /// Formats the warning as `name:line:column: warning: message`, omitting the location if unavailable.
    pub fn describe(&self, mc: &Mutation<'gc>) -> String {
        let place = self.span.source().and_then(|source| {
            let name = String::from_utf8_lossy(source.name(mc)?.bytes(mc)).into_owned();
            let location = source.location(mc, self.span.start())?;
            Some(format!("{name}:{}:{}: ", location.line, location.column))
        });
        format!("{}warning: {}", place.unwrap_or_default(), self.kind)
    }
}

/// A specific export imported from a required module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Import<'gc> {
    pub module: Gc<'gc, Module>,
    pub export: &'gc Export,
    /// The name the module exports the binding under.
    pub name: &'gc str,
}

/// Explains why an imported identifier cannot be evaluated as an expression value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unusable {
    /// The imported identifier is an immutable export that was never initialized by its defining module.
    Uninitialized,
}

impl<'gc> Import<'gc> {
    /// Returns what `module` exports as `name`. An export that the module passes on is the one of the module that defines it.
    pub fn named(mc: &Mutation<'gc>, module: Gc<'gc, Module>, name: &str) -> Option<Self> {
        let interface = interface(mc, module)?;
        if let Some((name, export)) = interface.exports.get_key_value(name) {
            return Some(Import { module, export, name });
        }
        let forward = interface.forwards.get(name)?;
        let origin = module.items(mc).get(forward.holder as usize).downcast::<Module>(mc)?;
        let (name, export) = self::interface(mc, origin)?.exports.get_key_value(&forward.name)?;
        Some(Import { module: origin, export, name })
    }

    /// Returns the properties on the exported variable, as the binding values of the expander hold them, if it has any.
    pub fn properties(self, mc: &Mutation<'gc>) -> Option<Value<'gc>> {
        let (holder, positions) = interface(mc, self.module)?.properties.as_ref()?;
        let position = *positions.get(&self.export.slot)?;
        AnyVector::of(self.module.items(mc).get(*holder as usize))?.get(mc, position as usize)
    }

    /// Returns the value of the exported variable as it is now. Returns `None` for a macro, a compile-time variable, and a variable that is not defined yet.
    pub fn value(self, mc: &Mutation<'gc>) -> Option<Value<'gc>> {
        let export = self.export;
        if export.transformer.is_some() || export.for_syntax {
            return None;
        }
        self.variable(mc, export.slot)
    }

    fn same(self, other: Self) -> bool {
        self.module == other.module && self.export.slot == other.export.slot && self.export.table_type == other.export.table_type
    }

    /// Emits a reference to the imported binding: either an inlined constant quote for immutable arena-resident slots,
    /// or a dynamic `module-ref` intrinsic for mutable slots.
    pub fn reference(self, mc: &Mutation<'gc>) -> Result<Core<'gc>, Unusable> {
        let slot = self.export.slot;
        if self.export.mutable {
            let index = Value::fixnum(i64::from(slot)).expect("slots are fixnums");
            let read = vec![Core::Quote(Value::object(mc, self.module)), Core::Quote(index)];
            return Ok(Core::Intrinsic(Prim::Intrinsic(Intrinsic::ModuleRef), read, None));
        }
        self.variable(mc, slot).map(Core::Quote).ok_or(Unusable::Uninitialized)
    }

    /// Verifies that this import can be evaluated as a runtime value (called by front ends before emitting [`Core::Import`]).
    pub fn usable(self, mc: &Mutation<'gc>) -> Result<(), Unusable> {
        self.reference(mc).map(|_| ())
    }

    /// Verifies that a call to this import with `args` arguments can be compiled (either inlined or usable as a value).
    pub fn callable(self, mc: &Mutation<'gc>, args: usize) -> Result<(), Unusable> {
        if self.template(mc, args).is_some() {
            Ok(())
        } else {
            self.usable(mc)
        }
    }

    /// Returns the template for a call with `args` arguments, and the procedure that it was made from, whose code holds the
    /// template's constants. Returns `None` if the template does not take `args`, or if the template's constants or variables
    /// are unavailable (for instance, a REPL module that stopped partway through).
    pub fn template(self, mc: &Mutation<'gc>, args: usize) -> Option<(&'gc Inline, Value<'gc>)> {
        let inline = self.export.inline.as_ref().filter(|inline| inline.takes(args))?;
        let procedure = self.variable(mc, self.export.slot)?;
        if inline.slots().all(|slot| self.variable(mc, slot).is_some()) {
            Some((inline, procedure))
        } else {
            None
        }
    }

    /// Returns the table type whose constructor this import is, or the enum that it names, and the type itself.
    pub fn type_def(self, mc: &Mutation<'gc>) -> Option<(&'gc TypeDef, Value<'gc>)> {
        let def = self.export.table_type.as_deref()?;
        Some((def, self.variable(mc, def.kind)?))
    }

    /// Retrieves the value stored in the module's variable `slot`, returning `None` if the slot is out of bounds or still undefined.
    pub fn variable(self, mc: &Mutation<'gc>, slot: u32) -> Option<Value<'gc>> {
        let items = self.module.items(mc);
        if slot as usize >= items.len() {
            return None;
        }
        let value = items.get(slot as usize);
        if value == Value::UNDEFINED {
            None
        } else {
            Some(value)
        }
    }
}

/// A collection of resolved imports mapped to local binding names, transformed by import filters (such as `only`, `except`, `prefix`, and `rename`).
#[derive(Clone, Debug, Default)]
pub struct Imports<'gc>(pub Vec<(String, Import<'gc>)>);

impl<'gc> Imports<'gc> {
    /// Imports all public definitions exported by `module` under their original export names.
    pub fn all(mc: &Mutation<'gc>, module: Gc<'gc, Module>) -> Option<Self> {
        let interface = interface(mc, module)?;
        let mut imports: Vec<_> = interface.iter().map(|(name, export)| (name.to_owned(), Import { module, export, name })).collect();
        // Forwarded re-exports resolve directly to their originating module.
        for (name, forward) in &interface.forwards {
            let origin = module.items(mc).get(forward.holder as usize).downcast::<Module>(mc)?;
            let (origin_name, export) = self::interface(mc, origin)?.exports.get_key_value(&forward.name)?;
            imports.push((name.to_string(), Import { module: origin, export, name: origin_name }));
        }
        imports.sort_by(|left, right| left.0.cmp(&right.0));
        Some(Self(imports))
    }

    pub fn prefix(self, prefix: &str) -> Self {
        Self(self.0.into_iter().map(|(name, import)| (format!("{prefix}{name}"), import)).collect())
    }

    /// Retains imports in `names` when `listed` is true, or excludes them when false (without checking for missing names).
    fn keep<L>(self, names: &[(String, L)], listed: bool) -> Self {
        Self(self.0.into_iter().filter(|(name, _)| names.iter().any(|(wanted, _)| wanted == name) == listed).collect())
    }

    /// Renames imports per `(old, new, loc)` entries without checking for missing names.
    fn renamed<L>(self, renames: &[(String, String, L)]) -> Self {
        let renamed = self.0.into_iter().map(|(name, import)| match renames.iter().find(|(old, _, _)| *old == name) {
            Some((_, new, _)) => (new.clone(), import),
            None => (name, import),
        });
        Self(renamed.collect())
    }
}

/// Import specification annotated with source locations `L`, encoded as a postfix stack program
/// (e.g. `(prefix-in p: [a (only-in b x)])` => `Module(a), Module(b), Filter(Only(x)), Group(2), Filter(Prefix(p:))`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RequireSpec<L> {
    pub steps: Vec<RequireStep<L>>,
}

/// One postfix operation in a [`RequireSpec`], operating on a stack of import sets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RequireStep<L> {
    /// Pushes all exports of the named module.
    Module(String, L),
    /// Pops and merges the top `usize` import sets into one.
    Group(usize),
    /// Applies a filter to the top import set.
    Filter(Filter<L>),
}

/// Filtering or renaming operations applied to a set of imports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Filter<L> {
    Only(Vec<(String, L)>),
    Except(Vec<(String, L)>),
    Prefix(String),
    /// Renames imported identifiers from `(old_name, new_name, source_location)`.
    Rename(Vec<(String, String, L)>),
}

/// Errors encountered while evaluating an import specification, paired with source locations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecError<L> {
    /// The requested module could not be found by the resolver or was never constructed.
    Resolve(L),
    /// The specified identifier is not exported by the target module.
    NotProvided(L),
}

impl<L: Copy> RequireSpec<L> {
    /// Builds a spec for module `name` wrapped in `filters` (innermost first).
    pub fn module(name: String, at: L, filters: Vec<Filter<L>>) -> Self {
        let mut steps = vec![RequireStep::Module(name, at)];
        steps.extend(filters.into_iter().map(RequireStep::Filter));
        Self { steps }
    }

    /// Evaluates this spec against `resolver` for module `from`, returning `(written_module_name, Imports)` pairs.
    /// Group filters apply across all member modules.
    pub fn imports<'gc>(&self, mc: &Mutation<'gc>, resolver: &mut dyn Resolver<'gc>, from: Value<'gc>) -> Result<Vec<(String, Imports<'gc>)>, SpecError<L>> {
        /// Returns `SpecError::NotProvided` for the first name absent from all `parts`.
        fn missing<'gc, L: Copy>(parts: &[(String, Imports<'gc>)], names: &[(String, L)]) -> Option<SpecError<L>> {
            names.iter().find(|(name, _)| !parts.iter().any(|(_, imports)| imports.0.iter().any(|(imported, _)| imported == name))).map(|&(_, at)| SpecError::NotProvided(at))
        }
        let mut stack: Vec<Vec<(String, Imports<'gc>)>> = Vec::new();
        for step in &self.steps {
            match step {
                RequireStep::Module(name, at) => {
                    let module = resolver.resolve(mc, name, from).ok_or(SpecError::Resolve(*at))?;
                    stack.push(vec![(name.clone(), Imports::all(mc, module).ok_or(SpecError::Resolve(*at))?)]);
                }
                RequireStep::Group(count) => {
                    let members = stack.split_off(stack.len() - count);
                    stack.push(members.into_iter().flatten().collect());
                }
                RequireStep::Filter(filter) => {
                    let parts = stack.pop().expect("a filter is around a spec");
                    let wanted: Vec<(String, L)> = match filter {
                        Filter::Only(names) | Filter::Except(names) => names.clone(),
                        Filter::Prefix(_) => Vec::new(),
                        Filter::Rename(renames) => renames.iter().map(|(old, _, at)| (old.clone(), *at)).collect(),
                    };
                    if let Some(error) = missing(&parts, &wanted) {
                        return Err(error);
                    }
                    let mut filtered = Vec::with_capacity(parts.len());
                    for (module, imports) in parts {
                        let imports = match filter {
                            Filter::Only(names) => imports.keep(names, true),
                            Filter::Except(names) => imports.keep(names, false),
                            Filter::Prefix(prefix) => imports.prefix(prefix),
                            Filter::Rename(renames) => imports.renamed(renames),
                        };
                        filtered.push((module, imports));
                    }
                    stack.push(filtered);
                }
            }
        }
        Ok(stack.pop().expect("a spec has a module"))
    }
}

/// Interns `name` as a symbol or keyword in the arena's symbol table.
pub(crate) fn interned<'gc>(mc: &Mutation<'gc>, name: &str, keyword: bool) -> Option<Value<'gc>> {
    let symbols = Symbols::of_arena(mc).ok()?;
    let symbol = symbols.intern_str(&Strings::new(mc), name).ok()?;
    if keyword {
        Some(symbols.keyword(mc, symbol).ok()?.value(mc))
    } else {
        Some(symbol.value(mc))
    }
}

/// Errors encountered during module construction, reported with source locations by the language front end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleError {
    /// An identifier was defined multiple times or exported multiple times.
    Duplicate,
    /// Identifier collision: an identifier was both defined and imported, or imported from conflicting sources.
    Conflict,
    /// Attempted to export an identifier that is not defined in the module.
    NotDefined,
    /// Attempted to mutate an immutable definition, such as a table type.
    Immutable,
    /// A table type could not be made (e.g. too many fields).
    Type,
    OutOfMemory,
}

impl From<OutOfMemory> for ModuleError {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

/// The top-level resolution of an identifier in a module.
#[derive(Clone, Copy, Debug)]
pub enum Binding<'gc> {
    /// A variable slot defined locally within this module.
    Slot(u32),
    Import(Import<'gc>),
}

/// The kind of definition exported under an export name.
#[derive(Clone, Copy)]
pub enum Provided<'gc> {
    /// Exports a module variable slot.
    Variable(u32),
    /// Exports macro transformer `(slot, language_tag)`.
    Macro(u32, u8),
    /// Exports the compile-time variable whose box is in the slot.
    CompileTime(u32),
    /// Re-exports `Import` via holder module slot `.1`.
    Forward(Import<'gc>, u32),
}

/// Per-module allocator for unique local variable IDs and lambda IDs.
///
/// Registering source bindings via [`Locals::named`] lets the compiler automatically name lambdas
/// bound in `let`/`letrec` for error reports.
#[derive(Default)]
pub struct Locals<'gc> {
    /// Symbol name per `Var`, or `#f` for unnamed variables.
    names: Vec<Value<'gc>>,
    lambdas: u32,
}

impl<'gc> Locals<'gc> {
    /// Allocates an unnamed local variable.
    pub fn fresh(&mut self) -> Var {
        self.named(Value::FALSE)
    }

    /// Allocates a local variable with symbol `name`.
    pub fn named(&mut self, name: Value<'gc>) -> Var {
        let var = Var(u32::try_from(self.names.len()).expect("fewer than 2^32 variables"));
        self.names.push(name);
        var
    }

    /// Allocates a unique lambda ID.
    pub fn lambda(&mut self) -> u32 {
        let id = self.lambdas;
        self.lambdas = self.lambdas.checked_add(1).expect("fewer than 2^32 lambdas");
        id
    }

    /// Returns the symbol that names `var`, or `None` for an unnamed variable.
    pub fn name(&self, var: Var) -> Option<Value<'gc>> {
        self.names.get(var.0 as usize).copied().filter(|&name| name != Value::FALSE)
    }
}

/// Top-level form with module bindings already resolved to slots, compiled by [`ModuleBuilder::compile`].
pub enum Form<'gc> {
    /// Defines module variable `slot` with the given initializer expression.
    Define(u32, Core<'gc>),
    /// Top-level expression evaluated for its effects.
    Expr(Core<'gc>),
}

impl<'gc> Form<'gc> {
    /// Returns the form's expression.
    pub fn core(&self) -> &Core<'gc> {
        match self {
            Form::Define(_, core) | Form::Expr(core) => core,
        }
    }
}

/// Per-form compilation context used during lowering to resolve module bindings and the procedures of table types.
pub struct Unit<'b, 'gc> {
    builder: &'b ModuleBuilder<'b, 'gc>,
    form: u32,
    defining: Option<u32>,
    /// The variable whose procedure gets a template, if the form stores a lambda in it.
    template: Option<u32>,
    /// Frozen constant tables defined by this form, merged into the builder after compilation.
    frozen: RefCell<Vec<(u32, FrozenTable<'gc>)>>,
    /// The template nodes that the module's forms expanded for calls of its own procedures so far, this form's included, merged
    /// into the builder after compilation.
    own_nodes: Cell<u32>,
}

impl<'b, 'gc> Unit<'b, 'gc> {
    /// Returns the declarations of the host libraries that the module's code calls, in order. See [`Callable`].
    pub fn hosts(&self) -> &'static [&'static [ragwort_common_core::host::HostDef]] {
        self.builder.callable.hosts
    }

    /// Returns the module that the form belongs to, once it exists.
    pub fn module(&self) -> Option<Gc<'gc, Module>> {
        self.builder.module
    }

    /// Returns the name of module variable `slot`, if the module records one.
    pub fn slot_name(&self, mc: &Mutation<'gc>, slot: u32) -> Option<Value<'gc>> {
        let names = AnyVector::of(self.builder.module?.names(mc))?;
        names.get(mc, slot as usize)
    }

    /// Returns the symbol name of local variable `var`, if named.
    pub(crate) fn local_name(&self, var: Var) -> Option<Value<'gc>> {
        self.builder.locals.name(var)
    }

    /// Returns the compile-time constant for `slot` if initialized before this form (a table type).
    pub fn constant(&self, slot: u32) -> Option<Value<'gc>> {
        self.builder.constant(slot, self.form)
    }

    /// Returns the [`Place`] for accessing `slot` in this form (unchecked if already defined).
    pub fn place(&self, slot: u32) -> Place {
        self.builder.place(slot, self.form, self.defining)
    }

    /// Returns the [`FrozenTable`] for `slot` if defined by an earlier form and known immutable
    /// (requires [`ModuleBuilder::settle`] to have been called).
    pub fn frozen_table(&self, slot: u32) -> Option<&FrozenTable<'gc>> {
        let builder = self.builder;
        if !builder.settled || builder.assigned.contains(&slot) {
            return None;
        }
        builder.frozen_tables.get(&slot).filter(|table| table.form < self.form)
    }

    /// Records that this form defines `slot` as a frozen constant table with `shape` and `values`.
    /// Ignored unless this form is the defining form of `slot`.
    pub fn defines_frozen_table(&self, slot: u32, shape: Value<'gc>, values: Vec<Value<'gc>>) {
        if self.builder.defined_by.get(slot as usize) == Some(&self.form) {
            self.frozen.borrow_mut().push((slot, FrozenTable { form: self.form, shape, values }));
        }
    }

    /// Returns whether no code assigns the variable in `slot` after its definition. That is known once [`ModuleBuilder::settle`] has been called.
    pub fn is_fixed(&self, slot: u32) -> bool {
        self.builder.settled && !self.builder.assigned.contains(&slot)
    }

    /// Returns the template of the module's procedure in variable `slot` for a call with `args` arguments.
    ///
    /// Returns `None` if the variable is assigned, if its form is not compiled yet, or if its template loses traceback entries. See
    /// [`Own`].
    pub fn own_template(&self, slot: u32, args: usize) -> Option<Own<'_, 'gc>> {
        let builder = self.builder;
        let &defining = builder.defined_by.get(slot as usize)?;
        if builder.assigned.contains(&slot) || defining == self.form {
            return None;
        }
        let &procedure = builder.own_inlines.get(&slot)?;
        let inline = builder.inlines.get(&slot).filter(|inline| inline.takes(args))?;
        // A variable that no program can assign holds the procedure that the template was made from.
        let guarded = !builder.settled && !builder.type_slots.contains(&slot);
        if guarded && procedure.is_none() {
            return None;
        }
        // A form before the callee's definition can run the call before that definition. Reading the variable first makes such a
        // call fail as an undefined variable, as the call itself would. A guard reads it anyway.
        let check = defining > self.form && !guarded;
        Some(Own { inline, procedure, guarded, check })
    }

    /// Returns how many template nodes the module's forms expanded for calls of its own procedures so far. A compiler bounds the
    /// cost of those calls with it.
    pub fn own_nodes(&self) -> u32 {
        self.own_nodes.get()
    }

    /// Records that the module's forms expanded `nodes` template nodes for calls of its own procedures so far, this form's included.
    pub fn set_own_nodes(&self, nodes: u32) {
        self.own_nodes.set(nodes);
    }

    /// Returns whether `value` is a procedure that a template of the module was made from. Only a guarded integration compares a
    /// procedure with one (see [`Own::guarded`]).
    pub fn is_own_procedure(&self, value: Value<'gc>) -> bool {
        self.builder.own_inlines.values().any(|&procedure| procedure == Some(value))
    }

    /// Returns the variable whose procedure gets a template, if the form stores a lambda in it.
    pub fn template(&self) -> Option<u32> {
        self.template
    }

    /// Returns the inline expansion of a call with `args` arguments of `slot`, if it holds a constructor or a predicate of a table type.
    pub fn type_call(&self, slot: u32, args: usize) -> Option<Call<'gc>> {
        self.builder.type_call(slot, self.form).filter(|call| call.takes(args))
    }
}

/// The work charged for each node that [`ModuleBuilder::forms_read`] visits: a quarter of a unit of fuel.
pub const GRAPH_WORK: u64 = 256;

/// Converts a variable index into a `u32` slot number.
fn bound_slot(slot: usize) -> u32 {
    u32::try_from(slot).expect("a module has fewer than 2^32 variables")
}

/// Binding imported by a `require`: external name and interned symbol.
#[derive(Clone)]
struct Required<'gc> {
    external: Box<str>,
    name: Value<'gc>,
}

/// Reachable macros and referenced bindings retained by [`ModuleBuilder::finish`].
struct Reached<'gc> {
    /// Macro slots whose transformers must be kept.
    macros: HashSet<u32>,
    /// Named bindings referenced by reachable syntax.
    names: Vec<Value<'gc>>,
    /// Unnamed slots referenced by reachable syntax.
    slots: Vec<u32>,
}

/// Incremental module builder for language front ends.
/// Front ends first declare imports, definitions, and exports; call [`ModuleBuilder::start`] to allocate the module;
/// sequentially lower and compile top-level forms via [`ModuleBuilder::compile`]; and finally call [`ModuleBuilder::finish`]
/// to publish the module's [`Interface`].
pub struct ModuleBuilder<'b, 'gc> {
    name: Symbol<'gc>,
    name_value: Value<'gc>,
    /// The host calls that the module's code can make (see [`ModuleBuilder::set_callable`]).
    callable: Callable,
    compiler: &'b Compiler<'b>,
    /// Printer definition for interpolated strings, if configured.
    printer: Option<&'static PrinterDef>,
    /// Lazily allocated [`Printer`](ragwort_common_core::objects::Printer) shared by this module's interpolated strings.
    printer_object: Option<Value<'gc>>,
    /// Names of module variables and the index of the top-level form that defines each.
    names: Vec<Value<'gc>>,
    defined_by: Vec<u32>,
    /// The variables that the form in `defined_by` assigns, in place of being their definition. They have no value before.
    defined_by_set: HashSet<u32>,
    /// Top-level bindings declared by definitions and explicit imports, as well as fallback implicit imports shadowed by them.
    bindings: HashMap<u64, Binding<'gc>>,
    implicit: HashMap<u64, Import<'gc>>,
    /// Implicitly required modules.
    implicit_modules: Vec<Gc<'gc, Module>>,
    /// Bindings from each explicit `require`, keyed by the written module name.
    required: Vec<(Box<str>, Vec<Required<'gc>>)>,
    exports: Vec<(Box<str>, Provided<'gc>)>,
    assigned: HashSet<u32>,
    /// Boxed, since a module may hold thousands and an `Inline` is large.
    inlines: HashMap<u32, Box<Inline>>,
    /// The table types of the module and the tables of enum variants without fields, by the variable that holds each.
    kinds: HashMap<u32, Value<'gc>>,
    /// The definitions of the table types, by the variable of the constructor or of the enum's name.
    types: HashMap<u32, TypeDef>,
    /// The variables that `define-table-type` and `enum` forms define. A program cannot assign them.
    type_slots: HashSet<u32>,
    /// The constructors and predicates of table types: the inline template and the type, by variable.
    procedures: HashMap<u32, (Inline, Value<'gc>)>,
    /// Suppressed export names and whether each matched an export (see [`ModuleBuilder::except`]).
    excepted: Vec<(Box<str>, bool)>,
    /// Named macros keyed by symbol bits -> `(transformer_slot, language_tag)`.
    macros: HashMap<u64, (u32, u8)>,
    /// Unnamed macros keyed by `transformer_slot` -> `language_tag`.
    private_macros: HashMap<u32, u8>,
    /// The slots of the macros whose transformers keep nothing of what they get.
    keep_nothing: HashSet<u32>,
    /// The bits of the boxes of the compile-time procedures that keep nothing of what they get.
    compile_keep_nothing: HashSet<u64>,
    /// The variables whose procedures keep nothing themselves, each with the variables that its procedure reads others from. [`ModuleBuilder::finish`] leaves only those that keep nothing.
    procedures_keep_nothing: HashMap<u32, Box<[u32]>>,
    /// Whether code of the module assigns a compile-time variable. A transformer that calls the procedure in one then calls an unknown one.
    assigns_compile_time: bool,
    /// `(slot, transformer)` pairs installed by [`ModuleBuilder::finish`] if reachable.
    presets: Vec<(u32, Value<'gc>)>,
    /// Bindings (symbol names or slot fixnums) referenced by each macro's output, keyed by transformer slot.
    macro_refs: HashMap<u32, Vec<Value<'gc>>>,
    /// Origin modules for forwarded re-exports paired with their hidden holder slots.
    holders: Vec<(Gc<'gc, Module>, u32)>,
    /// Named bindings referenced by quoted syntax (see [`ModuleBuilder::refer`]).
    referenced: Vec<Value<'gc>>,
    /// Unnamed slots referenced by quoted syntax (see [`ModuleBuilder::refer_slot`]).
    referenced_slots: Vec<u32>,
    /// The compile-time variables that the module binds by name, keyed by symbol bits: the slot of each and its box. The files of the
    /// module share them, and the module can export them.
    compile_vars: HashMap<u64, (u32, Value<'gc>)>,
    /// Module bindings (symbol names or slot fixnums) that the quoted syntax of compile-time definitions refers to.
    compile_refs: Vec<Value<'gc>>,
    locals: Locals<'gc>,
    module: Option<Gc<'gc, Module>>,
    /// Whether `assigned` is complete (see [`ModuleBuilder::settle`]).
    settled: bool,
    /// Slots defined as frozen constant tables (see [`FrozenTable`]).
    frozen_tables: HashMap<u32, FrozenTable<'gc>>,
    /// Same-module inlineable procedure slots mapped to their known closure value, if any (see [`Unit::own_template`]).
    own_inlines: HashMap<u32, Option<Value<'gc>>>,
    /// The template nodes that its compiled forms expanded for calls of its own procedures (see [`Unit::own_nodes`]).
    own_nodes: u32,
    /// The variables whose procedures get no template. See [`ModuleBuilder::skip_unnamed_templates`].
    unnamed: HashSet<u32>,
    /// The properties on each variable that has any, and the variable that will hold those of the exports. See [`Import::properties`].
    properties: HashMap<u32, Value<'gc>>,
    property_holder: Option<u32>,
    /// The keys of the properties that stay, by variable. See [`ModuleBuilder::keep_properties`].
    kept_properties: HashMap<u32, Vec<Value<'gc>>>,
}

/// The template of a procedure of the module, for a call (see [`Unit::own_template`]).
pub struct Own<'u, 'gc> {
    pub inline: &'u Inline,
    /// The procedure that the template was made from, if it was made at compile time. Its code holds the template's constants.
    pub procedure: Option<Value<'gc>>,
    /// Whether a program can still assign the variable. An integrated call then runs only if the variable holds `procedure`.
    pub guarded: bool,
    /// Whether an integrated call without a guard reads the variable first, as a checked read: the template is of a later form.
    pub check: bool,
}

/// Inline metadata collected when compiling a procedure definition (see [`Unit::own_template`]).
pub(crate) struct Defined {
    /// The variable that the procedure is stored in.
    pub(crate) slot: u32,
    pub(crate) inline: Inline,
    /// True if `inline` preserves all traceback entries of the procedure body.
    pub(crate) whole: bool,
}

/// Compile-time metadata for a module variable defined as a frozen table of constant keys and values
/// (e.g. `(define colors (table-freeze! {'red 1 'blue 2}))`).
///
/// Once [`ModuleBuilder::settle`] confirms the variable is never reassigned, later forms fold
/// constant-key lookups into compile-time constants.
pub struct FrozenTable<'gc> {
    /// Defining form index; only subsequent forms may fold lookups.
    form: u32,
    /// Table shape holding the keys.
    pub shape: Value<'gc>,
    /// Values aligned with `shape`'s key order.
    pub values: Vec<Value<'gc>>,
}

impl<'b, 'gc> ModuleBuilder<'b, 'gc> {
    /// Sets the properties on the variable in `slot`. Call it before [`ModuleBuilder::start`].
    pub fn set_properties(&mut self, slot: u32, properties: Value<'gc>) {
        self.properties.insert(slot, properties);
    }

    /// Returns the properties that [`ModuleBuilder::set_properties`] set, by slot.
    pub fn all_properties(&self) -> Vec<(u32, Value<'gc>)> {
        self.properties.iter().map(|(&slot, &properties)| (slot, properties)).collect()
    }

    /// Keeps the properties with the `keys` on the variables among the exports from number `first` on, for other modules.
    pub fn keep_properties(&mut self, first: usize, keys: &[Value<'gc>]) {
        for (_, provided) in &self.exports[first..] {
            if let Provided::Variable(slot) = provided {
                self.kept_properties.entry(*slot).or_default().extend(keys);
            }
        }
    }

    /// Returns whether the module keeps the property `key` on the variable in `slot` once it is loaded. Nothing else decides that.
    pub fn keeps_property(&self, slot: u32, key: Value<'gc>) -> bool {
        self.kept_properties.get(&slot).is_some_and(|keys| keys.contains(&key))
    }

    /// Returns the names of the module's variables, by slot.
    pub fn variables(&self) -> &[Value<'gc>] {
        &self.names
    }

    /// Returns whether a form lowered so far assigns the variable in `slot`.
    pub fn is_assigned(&self, slot: u32) -> bool {
        self.assigned.contains(&slot)
    }

    /// Returns what the module provides, in the order of its `provide` forms, each with the name that other modules use.
    pub fn provided(&self) -> impl Iterator<Item = (&str, Provided<'gc>)> {
        self.exports.iter().map(|(name, provided)| (&**name, *provided))
    }

    /// Returns the back end that compiles the module's forms.
    pub fn compiler(&self) -> &'b Compiler<'b> {
        self.compiler
    }

    /// Creates a new `ModuleBuilder` for a module named `name`.
    pub fn new(mc: &Mutation<'gc>, name: Symbol<'gc>, compiler: &'b Compiler<'b>) -> Self {
        Self {
            name,
            name_value: name.value(mc),
            callable: Callable::NONE,
            compiler,
            printer: None,
            printer_object: None,
            names: Vec::new(),
            defined_by: Vec::new(),
            defined_by_set: HashSet::default(),
            bindings: HashMap::default(),
            implicit: HashMap::default(),
            implicit_modules: Vec::new(),
            required: Vec::new(),
            exports: Vec::new(),
            assigned: HashSet::default(),
            inlines: HashMap::default(),
            kinds: HashMap::default(),
            types: HashMap::default(),
            type_slots: HashSet::default(),
            procedures: HashMap::default(),
            excepted: Vec::new(),
            macros: HashMap::default(),
            private_macros: HashMap::default(),
            keep_nothing: HashSet::default(),
            compile_keep_nothing: HashSet::default(),
            procedures_keep_nothing: HashMap::default(),
            assigns_compile_time: false,
            presets: Vec::new(),
            macro_refs: HashMap::default(),
            holders: Vec::new(),
            referenced: Vec::new(),
            referenced_slots: Vec::new(),
            compile_vars: HashMap::default(),
            compile_refs: Vec::new(),
            locals: Locals::default(),
            module: None,
            settled: false,
            frozen_tables: HashMap::default(),
            own_inlines: HashMap::default(),
            own_nodes: 0,
            properties: HashMap::default(),
            property_holder: None,
            kept_properties: HashMap::default(),
            unnamed: HashSet::default(),
        }
    }

    /// Marks module assignments as complete: every [`ModuleBuilder::assign`] was made.
    ///
    /// Once settled, immutable [`FrozenTable`] variables can be constant-folded and same-module inlined calls
    /// need no runtime identity guard. Drivers with all forms upfront call this before compiling; streaming
    /// drivers defer the forms that read the module's own variables, or only those where [`ModuleBuilder::reads_frozen_table`] is
    /// true, then call `settle` before compiling those deferred forms.
    pub fn settle(&mut self) {
        self.settled = true;
    }

    /// Adds to `out` the forms other than `form` that define the module variables that `core` reads, each once. A driver compiles
    /// those first, so that `core`'s calls of their procedures can be inlined. Returns whether `core` also reads a variable that `form` defines, as a
    /// procedure that calls itself does. Charges [`GRAPH_WORK`] for each node of `core`.
    pub fn forms_read(&self, mc: &Mutation<'gc>, form: u32, core: &Core<'gc>, out: &mut Vec<u32>) -> Result<bool, CompileError> {
        let mut reads_own = false;
        let mut seen: HashSet<u32> = out.iter().copied().collect();
        let mut todo = vec![core];
        while let Some(core) = todo.pop() {
            mc.spend_work(GRAPH_WORK)?;
            let slot = match core {
                Core::Ref(Place::Slot { slot, .. }) => Some(*slot),
                _ => None,
            };
            if let Some(&defining) = slot.and_then(|slot| self.defined_by.get(slot as usize)) {
                if defining == form {
                    reads_own = true;
                } else if seen.insert(defining) {
                    out.push(defining);
                }
            }
            core.parts(&mut todo);
        }
        Ok(reads_own)
    }

    /// Returns whether `core` reads a variable defined as a frozen constant table, for a driver that defers only those forms until
    /// [`ModuleBuilder::settle`]. Charges [`GRAPH_WORK`] for each node of `core`.
    pub fn reads_frozen_table(&self, mc: &Mutation<'gc>, core: &Core<'gc>) -> Result<bool, CompileError> {
        if self.frozen_tables.is_empty() {
            return Ok(false);
        }
        let mut todo = vec![core];
        while let Some(core) = todo.pop() {
            mc.spend_work(GRAPH_WORK)?;
            let slot = match core {
                Core::Ref(Place::Slot { slot, .. }) => Some(*slot),
                _ => None,
            };
            if let Some(slot) = slot
                && self.frozen_tables.contains_key(&slot)
            {
                return Ok(true);
            }
            core.parts(&mut todo);
        }
        Ok(false)
    }

    pub fn name(&self) -> Value<'gc> {
        self.name_value
    }

    /// Sets the host calls that the module's code can make.
    pub fn set_callable(&mut self, callable: Callable) {
        self.callable = callable;
    }

    /// Returns the host calls that the module's code can make.
    pub fn callable(&self) -> Callable {
        self.callable
    }

    /// Sets the printer for interpolated strings (`None` requires all interpolated values to be strings).
    pub fn set_printer(&mut self, printer: Option<&'static PrinterDef>) {
        self.printer = printer;
    }

    /// Returns the module's lazily allocated [`Printer`](ragwort_common_core::objects::Printer) object, or `#f` if none is configured.
    pub fn printer(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        let Some(printer) = self.printer else { return Ok(Value::FALSE) };
        if let Some(object) = self.printer_object {
            return Ok(object);
        }
        let object = Printers(mc).make(printer)?;
        self.printer_object = Some(object);
        Ok(object)
    }

    /// Returns the allocator of local variables and lambda IDs for this module.
    pub fn locals(&mut self) -> &mut Locals<'gc> {
        &mut self.locals
    }

    /// Gives no template to a procedure whose name appears once in `names`, the identifiers of the module's source, and that the
    /// module does not export. Only its own definition names it, so no form can call it by name. Call after the exports are known.
    ///
    /// A template costs memory and compile time, and a module may define thousands of procedures. A call whose identifier a macro
    /// builds from a string is still made, but not inlined.
    pub fn skip_unnamed_templates(&mut self, names: impl Iterator<Item = u64>) {
        let mut counts: HashMap<u64, u32> = HashMap::default();
        for name in names {
            let count = counts.entry(name).or_default();
            *count = count.saturating_add(1);
        }
        let mut exported = HashSet::default();
        for (_, provided) in &self.exports {
            if let Provided::Variable(slot) = *provided {
                exported.insert(slot);
            }
        }
        for (&name, binding) in &self.bindings {
            if let Binding::Slot(slot) = *binding
                && !exported.contains(&slot)
                && counts.get(&name).copied().unwrap_or(0) < 2
            {
                self.unnamed.insert(slot);
            }
        }
    }

    /// Declares a module variable named `name` in top-level form `form`, returning its assigned slot index.
    pub fn define(&mut self, name: Value<'gc>, form: u32) -> Result<u32, ModuleError> {
        match self.bindings.get(&name.to_bits()) {
            Some(Binding::Slot(_)) => return Err(ModuleError::Duplicate),
            Some(Binding::Import(_)) => return Err(ModuleError::Conflict),
            None => {}
        }
        let slot = self.define_private(name, form)?;
        self.bindings.insert(name.to_bits(), Binding::Slot(slot));
        Ok(slot)
    }

    /// Declares an anonymous or hygienic module variable (such as one generated by a macro) with display name `name`, returning its assigned slot index.
    pub fn define_private(&mut self, name: Value<'gc>, form: u32) -> Result<u32, ModuleError> {
        let slot = u32::try_from(self.names.len()).map_err(|_| ModuleError::OutOfMemory)?;
        self.names.push(name);
        self.defined_by.push(form);
        Ok(slot)
    }

    /// Declares a named macro `name` with `language` tag and `transformer` closure, returning its slot.
    /// Later definitions with the same name overwrite earlier ones.
    pub fn define_macro(&mut self, name: Value<'gc>, form: u32, language: u8, transformer: Value<'gc>) -> Result<u32, ModuleError> {
        let slot = self.define_private(name, form)?;
        self.macros.insert(name.to_bits(), (slot, language));
        self.presets.push((slot, transformer));
        Ok(slot)
    }

    /// Declares an unnamed/hygienic macro (e.g. introduced by another macro) with display `name`, returning its slot.
    pub fn define_private_macro(&mut self, name: Value<'gc>, form: u32, language: u8, transformer: Value<'gc>) -> Result<u32, ModuleError> {
        let slot = self.define_private(name, form)?;
        self.private_macros.insert(slot, language);
        self.presets.push((slot, transformer));
        Ok(slot)
    }

    /// Declares the compile-time variable `name`, whose value is in the box `cell`, and returns its slot. A later definition of the
    /// name replaces an earlier one.
    pub fn define_compile_time(&mut self, name: Value<'gc>, form: u32, cell: Value<'gc>) -> Result<u32, ModuleError> {
        let slot = self.define_private(name, form)?;
        self.compile_vars.insert(name.to_bits(), (slot, cell));
        Ok(slot)
    }

    /// Returns the slot of the compile-time variable `name`, if the module binds one by that name.
    pub fn compile_time_named(&self, name: Value<'gc>) -> Option<u32> {
        self.compile_vars.get(&name.to_bits()).map(|&(slot, _)| slot)
    }

    /// Returns the box of the compile-time variable in `slot`.
    pub fn compile_time_at(&self, slot: u32) -> Option<Value<'gc>> {
        self.compile_vars.values().find(|&&(held, _)| held == slot).map(|&(_, cell)| cell)
    }

    /// Records the module bindings that the quoted syntax of a compile-time definition refers to. [`ModuleBuilder::finish`] keeps
    /// them if the module exports a macro or a compile-time variable, since the output of either can hold that syntax.
    pub fn compile_refers(&mut self, to: Vec<Value<'gc>>) {
        self.compile_refs.extend(to);
    }

    /// Returns whether the module defines a named macro `name`.
    pub fn defines_macro(&self, name: Value<'gc>) -> bool {
        self.macros.contains_key(&name.to_bits())
    }

    /// Returns the transformer slot for named macro `name` (used to share macros across files in a module).
    pub fn macro_named(&self, name: Value<'gc>) -> Option<u32> {
        self.macros.get(&name.to_bits()).map(|&(slot, _)| slot)
    }

    /// Records that the transformer of the macro in `slot` keeps nothing of what it gets.
    pub fn set_macro_keeps_nothing(&mut self, slot: u32) {
        self.keep_nothing.insert(slot);
    }

    /// Returns whether the transformer of the macro in `slot` is known to keep nothing of what it gets.
    pub fn macro_keeps_nothing(&self, slot: u32) -> bool {
        !self.assigns_compile_time && self.keep_nothing.contains(&slot)
    }

    /// Records that the procedure in `cell`, the box of a compile-time variable, keeps nothing of what it gets.
    pub fn set_compile_time_keeps_nothing(&mut self, cell: Value<'gc>) {
        self.compile_keep_nothing.insert(cell.to_bits());
    }

    /// Returns whether the procedure in `cell`, the box of a compile-time variable of this module, is known to keep nothing of what it gets.
    pub fn compile_time_keeps_nothing(&self, cell: Value<'gc>) -> bool {
        !self.assigns_compile_time && self.compile_keep_nothing.contains(&cell.to_bits())
    }

    /// Leaves only the variables in `procedures_keep_nothing` whose procedures call no others. The program can assign a variable after its definition, and procedures can call each other, so
    /// this is only known at the end.
    fn settle_procedures(&mut self) {
        let mut callers: HashMap<u32, Vec<u32>> = HashMap::default();
        let mut todo = Vec::new();
        for (&slot, callees) in &self.procedures_keep_nothing {
            if self.assigned.contains(&slot) {
                todo.push(slot);
            }
            for &callee in callees {
                if self.procedures_keep_nothing.contains_key(&callee) {
                    callers.entry(callee).or_default().push(slot);
                } else {
                    todo.push(slot);
                }
            }
        }
        while let Some(slot) = todo.pop() {
            if self.procedures_keep_nothing.remove(&slot).is_some() {
                todo.extend(callers.remove(&slot).unwrap_or_default());
            }
        }
    }

    /// Records that code of the module assigns a compile-time variable.
    pub fn assign_compile_time(&mut self) {
        self.assigns_compile_time = true;
    }

    /// Returns whether code of the module assigns a compile-time variable.
    pub fn assigns_compile_time(&self) -> bool {
        self.assigns_compile_time
    }

    /// Returns `(language, transformer)` for the macro stored in `slot`, if any.
    pub fn macro_at(&self, slot: u32) -> Option<(u8, Value<'gc>)> {
        let named = self.macros.values().find(|&&(held, _)| held == slot).map(|&(_, language)| language);
        let language = named.or_else(|| self.private_macros.get(&slot).copied())?;
        let &(_, transformer) = self.presets.iter().find(|&&(preset, _)| preset == slot)?;
        Some((language, transformer))
    }

    /// Marks unnamed binding `slot` as referenced by quoted syntax so [`ModuleBuilder::finish`] retains it.
    pub fn refer_slot(&mut self, slot: u32) {
        self.referenced_slots.push(slot);
    }

    /// Records the module bindings (symbol names or slot fixnums) referenced by macro `slot`'s output;
    /// retained by [`ModuleBuilder::finish`] if `slot` is reachable from outside the module.
    pub fn macro_refers(&mut self, slot: u32, to: Vec<Value<'gc>>) {
        self.macro_refs.insert(slot, to);
    }

    /// Marks named binding `name` as referenced by quoted syntax so [`ModuleBuilder::finish`] retains it.
    pub fn refer(&mut self, name: Value<'gc>) {
        self.referenced.push(name);
    }

    /// Binds symbol `name` to an imported definition.
    pub fn import(&mut self, name: Value<'gc>, import: Import<'gc>) -> Result<(), ModuleError> {
        match self.bindings.get(&name.to_bits()) {
            Some(&Binding::Import(other)) if other.same(import) => Ok(()),
            Some(_) => Err(ModuleError::Conflict),
            None => {
                self.bindings.insert(name.to_bits(), Binding::Import(import));
                Ok(())
            }
        }
    }

    /// Binds all exported names in `imports` into the module's top-level scope.
    ///
    /// `from` is the name of the required module, as the code wrote it. [`ModuleBuilder::provide_all_from`] finds the imports by that name.
    pub fn require(&mut self, mc: &Mutation<'gc>, symbols: Symbols<'gc>, from: &str, imports: Imports<'gc>) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        let mut names = Vec::with_capacity(imports.0.len());
        for (name, import) in imports.0 {
            let symbol = symbols.intern_str(&strings, &name).map_err(|_| ModuleError::OutOfMemory)?;
            self.import(symbol.value(mc), import)?;
            names.push(Required { external: name.into_boxed_str(), name: symbol.value(mc) });
        }
        match self.required.iter_mut().find(|(module, _)| **module == *from) {
            // A module that is required again adds only the names that are new, so the list does not grow with each require.
            Some((_, required)) => {
                let known: HashSet<u64> = required.iter().map(|entry| entry.name.to_bits()).collect();
                required.extend(names.into_iter().filter(|entry| !known.contains(&entry.name.to_bits())));
            }
            None => self.required.push((from.into(), names)),
        }
        Ok(())
    }

    /// Implicitly imports all exports of `module` (such as a base language prelude), allowing explicit definitions and imports to shadow them.
    pub fn require_implicitly(&mut self, mc: &Mutation<'gc>, symbols: Symbols<'gc>, module: Gc<'gc, Module>) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        for (name, import) in Imports::all(mc, module).unwrap_or_default().0 {
            let symbol = symbols.intern_str(&strings, &name).map_err(|_| ModuleError::OutOfMemory)?;
            self.implicit.insert(symbol.value(mc).to_bits(), import);
        }
        self.implicit_modules.push(module);
        Ok(())
    }

    /// Re-exports every binding imported from `from` (explicit or implicit) under its local name
    /// (preserving require filters such as prefixes). Skips bindings already re-exported identically.
    /// Must be called after all requires are declared and before [`ModuleBuilder::start`].
    pub fn provide_all_from(&mut self, mc: &Mutation<'gc>, symbols: Symbols<'gc>, from: &str) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        let explicit = self.required.iter().find(|(module, _)| **module == *from).map(|(_, names)| names.clone());
        // An explicit require may bind zero names after filtering, so check presence in `self.required`.
        let implicit = explicit.is_none();
        let mut names: Vec<Required<'gc>> = explicit.unwrap_or_default();
        if implicit {
            // Only re-export implicit bindings that are not shadowed by local definitions or explicit requires.
            let named = self.implicit_modules.iter().copied().find(|module| Symbol::of(module.name(mc)).is_some_and(|name| chars(&strings, name.name(mc)).eq(from.chars())));
            let Some(module) = named else { return Err(ModuleError::NotDefined) };
            for (name, import) in Imports::all(mc, module).unwrap_or_default().0 {
                let symbol = symbols.intern_str(&strings, &name).map_err(|_| ModuleError::OutOfMemory)?.value(mc);
                if matches!(self.binding(symbol), Some(Binding::Import(bound)) if bound.same(import)) {
                    names.push(Required { external: name.into_boxed_str(), name: symbol });
                }
            }
        }
        for Required { external, name } in names {
            let Some(Binding::Import(import)) = self.binding(name) else { continue };
            let passed_on = self.exports.iter().any(|&(ref exported, provided)| **exported == *external && matches!(provided, Provided::Forward(other, _) if other.same(import)));
            if !passed_on {
                self.provide(&external, name)?;
            }
        }
        Ok(())
    }

    /// Exports local variable, macro, or re-exported import `name` under public name `external`.
    /// Must be called before [`ModuleBuilder::start`].
    pub fn provide(&mut self, external: &str, name: Value<'gc>) -> Result<(), ModuleError> {
        if let Some(&(slot, language)) = self.macros.get(&name.to_bits()) {
            return self.provide_as(external, Provided::Macro(slot, language));
        }
        if let Some(&(slot, _)) = self.compile_vars.get(&name.to_bits()) {
            return self.provide_as(external, Provided::CompileTime(slot));
        }
        match self.binding(name) {
            Some(Binding::Slot(slot)) => self.provide_as(external, Provided::Variable(slot)),
            Some(Binding::Import(import)) => {
                let holder = self.holder(import.module)?;
                self.provide_as(external, Provided::Forward(import, holder))
            }
            None => Err(ModuleError::NotDefined),
        }
    }

    /// Returns (or allocates) the hidden slot holding `module` for forwarded re-exports.
    fn holder(&mut self, module: Gc<'gc, Module>) -> Result<u32, ModuleError> {
        if let Some(&(_, holder)) = self.holders.iter().find(|(held, _)| *held == module) {
            return Ok(holder);
        }
        let holder = self.define_private(self.name_value, 0)?;
        self.holders.push((module, holder));
        Ok(holder)
    }

    fn provide_as(&mut self, external: &str, provided: Provided<'gc>) -> Result<(), ModuleError> {
        if let Some(entry) = self.excepted.iter_mut().find(|(name, _)| **name == *external) {
            entry.1 = true;
            return Ok(());
        }
        if self.exports.iter().any(|(name, _)| **name == *external) {
            return Err(ModuleError::Duplicate);
        }
        self.exports.push((external.into(), provided));
        Ok(())
    }

    /// Suppresses exports matching public names in `names` until [`ModuleBuilder::end_except`] (for `except-out`).
    pub fn except(&mut self, names: Vec<String>) {
        self.excepted = names.into_iter().map(|name| (name.into_boxed_str(), false)).collect();
    }

    /// Ends an [`ModuleBuilder::except`] scope, returning the index of the first name that matched no export.
    pub fn end_except(&mut self) -> Option<usize> {
        std::mem::take(&mut self.excepted).iter().position(|&(_, used)| !used)
    }

    /// Exports the type, the constructor and the predicate of the table type with the constructor in `constructor`. For the variable of an enum, exports
    /// the enum with its predicate and all its variants.
    pub fn provide_type(&mut self, mc: &Mutation<'gc>, constructor: u32) -> Result<(), ModuleError> {
        let def = self.types.get(&constructor).ok_or(ModuleError::NotDefined)?;
        let mut holders = HashSet::default();
        holders.insert(def.kind);
        if !def.variants.contains(&def.kind) {
            holders.extend(def.variants.iter().copied());
        }
        let mut kinds = HashSet::default();
        for holder in &holders {
            kinds.extend(self.kinds.get(holder).map(|kind| kind.to_bits()));
        }
        let mut members: BTreeSet<u32> = BTreeSet::new();
        for (&slot, (_, made)) in &self.procedures {
            if kinds.contains(&made.to_bits()) {
                members.insert(slot);
            }
        }
        for (&slot, def) in &self.types {
            if holders.contains(&def.kind) {
                members.insert(slot);
            }
        }
        members.extend(holders);
        let strings = Strings::new(mc);
        for slot in members {
            let symbol = Symbol::of(self.names[slot as usize]).expect("variables are named by symbols");
            self.provide_as(&to_string(&strings, symbol.name(mc)), Provided::Variable(slot))?;
        }
        Ok(())
    }

    /// Exports all non-private variables defined by this module under their own names, excluding macros
    /// (see [`is_private_name`]).
    pub fn provide_all_variables(&mut self, mc: &Mutation<'gc>) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        let mut public = Vec::new();
        for (slot, name) in self.names.iter().enumerate() {
            if matches!(self.bindings.get(&name.to_bits()), Some(&Binding::Slot(bound)) if bound as usize == slot) {
                public.push((bound_slot(slot), *name));
            }
        }
        for (slot, name) in public {
            let symbol = Symbol::of(name).expect("variables are named by symbols");
            let external = to_string(&strings, symbol.name(mc));
            if !is_private_name(&external) {
                self.provide_as(&external, Provided::Variable(slot))?;
            }
        }
        Ok(())
    }

    /// Exports all non-private variables and macros defined by this module under their own names
    /// (see [`is_private_name`]).
    pub fn provide_all(&mut self, mc: &Mutation<'gc>) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        let public = self.names.iter().enumerate().filter(|&(slot, name)| match self.macros.get(&name.to_bits()) {
            Some(&(defined, _)) => defined as usize == slot,
            None => {
                let variable = matches!(self.bindings.get(&name.to_bits()), Some(&Binding::Slot(bound)) if bound as usize == slot);
                variable || matches!(self.compile_vars.get(&name.to_bits()), Some(&(defined, _)) if defined as usize == slot)
            }
        });
        for name in public.map(|(_, &name)| name).collect::<Vec<_>>() {
            let symbol = Symbol::of(name).expect("variables are named by symbols");
            let external = to_string(&strings, symbol.name(mc));
            if !is_private_name(&external) {
                self.provide(&external, name)?;
            }
        }
        Ok(())
    }

    /// Resolves symbol `name` in the module's top-level scope, checking explicit definitions/imports first, then implicit imports.
    pub fn binding(&self, name: Value<'gc>) -> Option<Binding<'gc>> {
        let key = name.to_bits();
        self.bindings.get(&key).copied().or_else(|| self.implicit.get(&key).copied().map(Binding::Import))
    }

    /// Allocates and initializes the runtime [`Module`] once all definitions are declared.
    pub fn start(&mut self, mc: &Mutation<'gc>) -> Result<Gc<'gc, Module>, OutOfMemory> {
        if self.kept_properties.keys().any(|slot| self.properties.contains_key(slot)) {
            self.property_holder = Some(self.define_private(self.name_value, 0).map_err(|_| OutOfMemory)?);
        }
        let module = Modules(mc).make(self.name, &self.names)?;
        for &(held, holder) in &self.holders {
            module.items(mc).set(mc, holder as usize, Value::object(mc, held));
        }
        self.module = Some(module);
        Ok(module)
    }

    /// Returns the [`Place`] for accessing variable `slot` within top-level form `form`, optionally within the initializing lambda `defining`.
    /// Emits an unchecked access if the slot is guaranteed to have already been defined.
    pub fn place(&self, slot: u32, form: u32, defining: Option<u32>) -> Place {
        let defined = self.defined_by.get(slot as usize).is_some_and(|&by| by < form) || defining == Some(slot);
        Place::Slot { slot, checked: !defined }
    }

    /// Notes that the form that defines `slot` does so with a `set!`, as `define-values` does.
    pub fn define_by_set(&mut self, slot: u32) {
        self.defined_by_set.insert(slot);
    }

    /// Returns the [`Place`] for assigning variable `slot` within top-level form `form`. The form that defines a variable this way can assign it before it has a value.
    pub fn assigned_place(&self, slot: u32, form: u32, defining: Option<u32>) -> Place {
        if self.defined_by_set.contains(&slot) && self.defined_by.get(slot as usize) == Some(&form) {
            return Place::Slot { slot, checked: false };
        }
        self.place(slot, form, defining)
    }

    /// Registers `value` as the constant value of variable `slot`: a table type, or the table of an enum's variant without fields.
    pub(crate) fn hold_type(&mut self, slot: u32, value: Value<'gc>) {
        self.kinds.insert(slot, value);
    }

    /// Registers variable `slot` of a type declaration, which a program cannot assign. `def` is the type if the variable is its constructor or names an enum.
    pub(crate) fn define_member(&mut self, slot: u32, def: Option<TypeDef>) {
        self.type_slots.insert(slot);
        if let Some(def) = def {
            self.types.insert(slot, def);
        }
    }

    /// Returns the template of the procedure that an earlier form defined in `slot`, if it has one and nothing assigns the slot.
    pub fn inline_of(&self, slot: u32) -> Option<&Inline> {
        self.inlines.get(&slot).map(|inline| &**inline).filter(|_| !self.assigned.contains(&slot))
    }

    /// Registers `slot` as the constructor or the predicate of the table type `kind`, with the template `inline`.
    pub fn type_procedure(&mut self, slot: u32, inline: Inline, kind: Value<'gc>) {
        self.procedures.insert(slot, (inline, kind));
    }

    /// Returns the table type whose constructor is in `slot`, or the enum that `slot` names.
    pub fn type_def(&self, slot: u32) -> Option<(&TypeDef, Value<'gc>)> {
        let def = self.types.get(&slot)?;
        Some((def, *self.kinds.get(&def.kind)?))
    }

    /// Returns the table type in variable `slot`, or the table of an enum's variant without fields.
    pub fn held_type(&self, slot: u32) -> Option<Value<'gc>> {
        self.kinds.get(&slot).copied()
    }

    /// Returns the expansion of a call of `slot` in form `form`. The expansion reads the variable first if the form that defines it may not have run.
    fn type_call(&self, slot: u32, form: u32) -> Option<Call<'gc>> {
        let (inline, kind) = self.procedures.get(&slot)?;
        let defined = self.defined_by.get(slot as usize).is_some_and(|&by| by < form);
        let check = if !defined {
            Some(Place::Slot { slot, checked: true })
        } else {
            None
        };
        Some(Call::new(inline.clone(), *kind, check))
    }

    /// Returns the table type in variable `slot`, or the table of an enum's variant without fields, if a form before `form` defines it.
    pub fn constant(&self, slot: u32, form: u32) -> Option<Value<'gc>> {
        let &kind = self.kinds.get(&slot)?;
        if self.defined_by.get(slot as usize).is_some_and(|&by| by < form) {
            Some(kind)
        } else {
            None
        }
    }

    /// Marks variable `slot` as mutated. Returns an error if the variable is immutable: a binding of a `define-table-type` or `enum` form.
    pub fn assign(&mut self, slot: u32) -> Result<(), ModuleError> {
        if !self.assignable(slot) {
            return Err(ModuleError::Immutable);
        }
        self.assigned.insert(slot);
        Ok(())
    }

    /// Returns whether a program can assign `slot`.
    fn assignable(&self, slot: u32) -> bool {
        !self.type_slots.contains(&slot)
    }

    /// Compiles top-level form `top` at index `form`, returning its initialization thunk and recording inline templates for lambda definitions.
    pub fn compile(&mut self, mc: &Mutation<'gc>, form: u32, top: Form<'gc>) -> Result<Value<'gc>, CompileError> {
        let mut template = None;
        let alias = match &top {
            Form::Define(slot, value) => self.alias(mc, value).map(|alias| (*slot, alias)),
            Form::Expr(_) => None,
        };
        let (core, defining) = match top {
            Form::Expr(core) => (core, None),
            Form::Define(slot, value) => {
                // A box is one of a compile-time variable, which only code that runs during expansion reads.
                if let Some(callees) = value.keeps_nothing(mc)
                    && callees.boxes.is_empty()
                {
                    self.procedures_keep_nothing.insert(slot, callees.slots.into());
                }
                let procedure = matches!(value.bare(), Core::Lambda(_) | Core::OptionalLambda(_) | Core::CaseLambda(_));
                // A value that is a lambda only once calls in it are inlined, such as `(or/c string? number?)`, gets a template too.
                if !self.unnamed.contains(&slot) {
                    template = Some(slot);
                }
                let defining = if procedure {
                    Some(slot)
                } else {
                    None
                };
                (Core::Set(Place::Slot { slot, checked: false }, Box::new(value)), defining)
            }
        };
        let own_nodes = Cell::new(self.own_nodes);
        let unit = Unit { builder: self, form, defining, template, frozen: RefCell::default(), own_nodes };
        let (thunk, defined) = compile_in(mc, self.module, &core, Some(&unit), self.compiler)?;
        let (frozen, own_nodes) = (unit.frozen.into_inner(), unit.own_nodes.get());
        self.own_nodes = own_nodes;
        self.frozen_tables.extend(frozen);
        for defined in defined {
            self.inlines.insert(defined.slot, Box::new(defined.inline));
            if defined.whole {
                self.own_inlines.insert(defined.slot, None);
            }
        }
        if let Some((slot, (inline, closure))) = alias {
            self.inlines.insert(slot, Box::new(inline));
            self.own_inlines.insert(slot, closure);
        }
        Ok(thunk)
    }

    /// Returns the template and the closure for a definition whose value is `value`, if `value` reads a variable or an import that
    /// holds a procedure with a template: `(define p f)` gets `f`'s template. A template of an import must read no variables of its
    /// module, since a template of this module's reads this module's.
    fn alias(&self, mc: &Mutation<'gc>, value: &Core<'gc>) -> Option<(Inline, Option<Value<'gc>>)> {
        let binding = match value.bare() {
            Core::Ref(Place::Slot { slot, .. }) => Binding::Slot(*slot),
            Core::Import(import) => Binding::Import(*import),
            _ => return None,
        };
        match binding {
            Binding::Slot(slot) => {
                let inline = self.inline_of(slot)?.clone();
                Some((inline, *self.own_inlines.get(&slot)?))
            }
            Binding::Import(import) => {
                let inline = import.export.inline.as_ref().filter(|inline| !import.export.mutable && inline.slots().next().is_none())?.clone();
                Some((inline, Some(import.variable(mc, import.export.slot)?)))
            }
        }
    }

    /// Computes the transitive closure of macros and referenced bindings reachable from outside this module.
    fn reached(&self) -> Reached<'gc> {
        let mut reached = Reached { macros: HashSet::default(), names: Vec::new(), slots: Vec::new() };
        let mut todo: Vec<Value<'gc>> = self.referenced.clone();
        for &slot in &self.referenced_slots {
            todo.push(Value::fixnum(i64::from(slot)).expect("slots are fixnums"));
        }
        let mut expands = false;
        for &(_, provided) in &self.exports {
            expands |= matches!(provided, Provided::Macro(..) | Provided::CompileTime(_));
            if let Provided::Macro(slot, _) = provided
                && reached.macros.insert(slot)
            {
                todo.extend(self.macro_refs.get(&slot).into_iter().flatten().copied());
            }
        }
        // A macro's transformer can call a compile-time procedure, so its output can hold the syntax that the procedure quotes.
        if expands {
            todo.extend(self.compile_refs.iter().copied());
        }
        let mut seen = HashSet::default();
        while let Some(key) = todo.pop() {
            if !seen.insert(key.to_bits()) {
                continue;
            }
            // Fixnums encode unnamed slots; symbols encode named bindings.
            let held = match key.as_fixnum().and_then(|slot| u32::try_from(slot).ok()) {
                Some(slot) => {
                    reached.slots.push(slot);
                    if self.private_macros.contains_key(&slot) {
                        Some(slot)
                    } else {
                        None
                    }
                }
                None => {
                    reached.names.push(key);
                    self.macros.get(&key.to_bits()).map(|&(slot, _)| slot)
                }
            };
            if let Some(slot) = held
                && reached.macros.insert(slot)
            {
                todo.extend(self.macro_refs.get(&slot).into_iter().flatten().copied());
            }
        }
        reached
    }

    /// Keeps the templates of the variables that exported templates call, directly or through other kept templates. One that is not
    /// exported goes in `hidden`. Returns the export names of the exported ones, by slot. See [`Interface::at_slot`].
    fn keep_templates(&self, mc: &Mutation<'gc>, exports: &HashMap<Box<str>, Export>, hidden: &mut HashMap<u32, (Box<str>, Export)>) -> HashMap<u32, Box<str>> {
        let mut exported: HashMap<u32, &Box<str>> = HashMap::default();
        for (name, export) in exports {
            if export.inline.is_some() && export.transformer.is_none() && !export.for_syntax {
                exported.entry(export.slot).or_insert(name);
            }
        }
        let mut todo: Vec<u32> = Vec::new();
        for export in exports.values().chain(hidden.values().map(|(_, export)| export)) {
            todo.extend(export.inline.iter().flat_map(Inline::slots));
        }
        let mut named = HashMap::default();
        let mut seen = HashSet::default();
        while let Some(slot) = todo.pop() {
            if !seen.insert(slot) {
                continue;
            }
            if let Some(&name) = exported.get(&slot) {
                named.insert(slot, name.clone());
                continue;
            }
            if hidden.contains_key(&slot) {
                continue;
            }
            let export = self.export(slot);
            let Some(inline) = &export.inline else { continue };
            todo.extend(inline.slots());
            hidden.insert(slot, (self.text(mc, slot).into(), export));
        }
        named
    }

    /// Builds an [`Export`] for `slot` (leaving `core` as `None`).
    fn export(&self, slot: u32) -> Export {
        let mutable = self.assigned.contains(&slot);
        // Do not inline procedures that read mutated module slots; otherwise callers would observe stale values captured at import time.
        let kept = self.compiler.options().cp0.contains(Cp0Passes::EXPORT) || self.type_slots.contains(&slot);
        let inline = if mutable || !kept {
            None
        } else {
            self.procedures.get(&slot).map(|(inline, _)| inline).or(self.inlines.get(&slot).map(|inline| &**inline)).filter(|inline| inline.slots().all(|read| !self.assigned.contains(&read))).cloned()
        };
        Export { slot, mutable, inline, table_type: self.types.get(&slot).cloned().map(Box::new), transformer: None, for_syntax: false, keeps_nothing: !mutable && self.procedures_keep_nothing.contains_key(&slot) }
    }

    /// Stores the properties on the variables of `exports` in `module`, and returns where they are. See [`Import::properties`].
    #[allow(clippy::type_complexity)]
    fn export_properties(&self, mc: &Mutation<'gc>, module: Gc<'gc, Module>, exports: &HashMap<Box<str>, Export>) -> Result<Option<(u32, HashMap<u32, u32>)>, OutOfMemory> {
        let Some(holder) = self.property_holder else { return Ok(None) };
        let (mut properties, mut positions) = (Vec::new(), HashMap::default());
        for export in exports.values() {
            let Some(&held) = self.properties.get(&export.slot).filter(|&&held| held != Value::NULL) else { continue };
            // A variable can have several names.
            if positions.contains_key(&export.slot) {
                continue;
            }
            positions.insert(export.slot, properties.len() as u32);
            properties.push(held);
        }
        if properties.is_empty() {
            return Ok(None);
        }
        module.items(mc).set(mc, holder as usize, Vectors::new(mc).immutable_from_slice(&properties)?.value(mc));
        Ok(Some((holder, positions)))
    }

    /// Builds a macro [`Export`] for transformer `slot` and `language` tag.
    fn transformer(&self, slot: u32, language: u8) -> Export {
        Export { slot, mutable: false, inline: None, table_type: None, transformer: Some(language), for_syntax: false, keeps_nothing: self.macro_keeps_nothing(slot) }
    }

    /// Builds the [`Export`] of the compile-time variable whose box is in `slot`.
    fn compile_time(&self, slot: u32) -> Export {
        let keeps_nothing = self.compile_time_at(slot).is_some_and(|cell| self.compile_time_keeps_nothing(cell));
        Export { slot, mutable: false, inline: None, table_type: None, transformer: None, for_syntax: true, keeps_nothing }
    }

    /// Returns the name of variable `slot` as text.
    fn text(&self, mc: &Mutation<'gc>, slot: u32) -> String {
        let symbol = Symbol::of(self.names[slot as usize]).expect("variables are named by symbols");
        to_string(&Strings::new(mc), symbol.name(mc))
    }

    /// Finalizes the module after all top-level forms are compiled, publishing its [`Interface`].
    ///
    /// Only macros reachable from outside the module (exported macros, macros referenced by their output
    /// via [`ModuleBuilder::macro_refers`], or macros referenced by quoted syntax via [`ModuleBuilder::refer`])
    /// retain their transformers and referenced internal bindings in the finalized module.
    pub fn finish(mut self, mc: &Mutation<'gc>) -> Result<Gc<'gc, Module>, OutOfMemory> {
        let module = match self.module {
            Some(module) => module,
            None => self.start(mc)?,
        };
        self.settle_procedures();
        let reached = self.reached();
        for &(slot, transformer) in &self.presets {
            if reached.macros.contains(&slot) {
                module.items(mc).set(mc, slot as usize, transformer);
            }
        }
        for &(_, provided) in &self.exports {
            if let Provided::CompileTime(slot) = provided
                && let Some(cell) = self.compile_time_at(slot)
            {
                module.items(mc).set(mc, slot as usize, cell);
            }
        }
        let mut exports = HashMap::default();
        let mut forwards = HashMap::default();
        for &(ref name, provided) in &self.exports {
            let out = match provided {
                Provided::Variable(slot) => self.export(slot),
                Provided::Macro(slot, language) => self.transformer(slot, language),
                Provided::CompileTime(slot) => self.compile_time(slot),
                Provided::Forward(import, holder) => {
                    forwards.insert(name.clone(), Forward { holder, name: import.name.into() });
                    continue;
                }
            };
            exports.insert(name.clone(), out);
        }
        let mut locals: HashMap<Box<str>, Export> = HashMap::default();
        for &(ref external, provided) in &self.exports {
            let slot = match provided {
                Provided::Variable(slot) | Provided::Macro(slot, _) | Provided::CompileTime(slot) => slot,
                Provided::Forward(..) => continue,
            };
            let internal = self.text(mc, slot);
            if internal != **external {
                locals.insert(internal.into(), exports[external].clone());
            }
        }
        for &name in &reached.names {
            let (slot, local) = match (self.macros.get(&name.to_bits()), self.bindings.get(&name.to_bits())) {
                (Some(&(slot, language)), _) => (slot, self.transformer(slot, language)),
                (None, Some(&Binding::Slot(slot))) => (slot, self.export(slot)),
                _ => continue,
            };
            let internal = self.text(mc, slot);
            if exports.get(&*internal) != Some(&local) {
                locals.insert(internal.into(), local);
            }
        }
        let mut hidden = HashMap::default();
        for &slot in &reached.slots {
            let export = match self.private_macros.get(&slot) {
                Some(&language) => self.transformer(slot, language),
                None => self.export(slot),
            };
            hidden.insert(slot, (self.text(mc, slot).into(), export));
        }
        let named = self.keep_templates(mc, &exports, &mut hidden);
        let properties = self.export_properties(mc, module, &exports)?;
        Modules(mc).set_interface(module, Interface { exports, locals, forwards, hidden, named, properties })?;
        Ok(module)
    }
}
