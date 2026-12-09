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

use crate::hash::{HashMap, HashSet};

use ragwort_types::Wire;
use ragwort_types::gc::image::{Kind, LoadError};
use ragwort_types::gc::{Gc, Immediate, Mutation, OutOfMemory, Value};
use ragwort_types::wire::{Malformed, Reader, Writer, mix, shape_of};
use ragwort_types::string::{Strings, chars};
use ragwort_types::symbol::{Keyword, Symbol, Symbols};
use ragwort_types::syntax::{SyntaxSource, SyntaxSpan};
use ragwort_vm_core::objects::{Module, ModuleFields};
use ragwort_vm_core::{CoreIntrinsic, Groups, PrinterDef, Request};

use crate::ir::Sites;
use crate::ir::l0::{Fun, Id, L0, Node, Span};
use crate::keyword::{self, CallShape};
use crate::structs::{self, Call, Declared, Member};
use crate::{Backend, Callable, CompileError, Core, GlobalError, Place, Position, Prim, SlotOp, Var, compile_in};

/// Maximum number of AST nodes permitted in the body of an inlined export.
pub(crate) const MAX_INLINE: usize = 48;
/// Maximum number of characters of a string constant that a template holds. See [`Template::Text`].
const MAX_TEXT: usize = 64;
/// Maximum length of a rest-argument list generated during inlining, where each element introduces a nested `cons`.
const MAX_REST: usize = 16;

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
}

/// Re-export forwarded from another module stored in `holder` under its original export `name`.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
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

/// Writes `exports` sorted by name.
fn write_exports(exports: &HashMap<Box<str>, Export>, out: &mut Writer) {
    let mut exports: Vec<(&Box<str>, &Export)> = exports.iter().collect();
    exports.sort_by_key(|&(name, _)| name);
    out.length(exports.len());
    for (name, export) in exports {
        name.write(out);
        export.write(out);
    }
}

fn read_exports(input: &mut Reader<'_>) -> Result<HashMap<Box<str>, Export>, Malformed> {
    let mut exports = HashMap::default();
    for _ in 0..input.length()? {
        let name = Box::<str>::read(input)?;
        exports.insert(name, Export::read(input)?);
    }
    Ok(exports)
}

/// Serializes module exports sorted lexicographically by export name.
impl Wire for Interface {
    const SHAPE: u64 = shape_of("Interface with locals, forwards, hidden and named");

    fn write(&self, out: &mut Writer) {
        write_exports(&self.exports, out);
        write_exports(&self.locals, out);
        let mut forwards: Vec<(&Box<str>, &Forward)> = self.forwards.iter().collect();
        forwards.sort_by_key(|&(name, _)| name);
        out.length(forwards.len());
        for (name, forward) in forwards {
            name.write(out);
            forward.write(out);
        }
        let mut hidden: Vec<(&u32, &(Box<str>, Export))> = self.hidden.iter().collect();
        hidden.sort_by_key(|&(slot, _)| slot);
        out.length(hidden.len());
        for (&slot, (name, export)) in hidden {
            out.u32(slot);
            name.write(out);
            export.write(out);
        }
        let mut named: Vec<(&u32, &Box<str>)> = self.named.iter().collect();
        named.sort_by_key(|&(slot, _)| slot);
        out.length(named.len());
        for (&slot, name) in named {
            out.u32(slot);
            name.write(out);
        }
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        let (exports, locals) = (read_exports(input)?, read_exports(input)?);
        let mut forwards = HashMap::default();
        for _ in 0..input.length()? {
            let name = Box::<str>::read(input)?;
            forwards.insert(name, Forward::read(input)?);
        }
        let mut hidden = HashMap::default();
        for _ in 0..input.length()? {
            let slot = input.u32()?;
            let name = Box::<str>::read(input)?;
            hidden.insert(slot, (name, Export::read(input)?));
        }
        let mut named = HashMap::default();
        for _ in 0..input.length()? {
            let slot = input.u32()?;
            named.insert(slot, Box::<str>::read(input)?);
        }
        Ok(Self { exports, locals, forwards, hidden, named })
    }
}

/// Serializes a module's compiler interface into a heap image, writing the [`Interface`] if compilation succeeded, or an empty record if the module is incomplete. Unrecognized user data is ignored.
fn save_interface(value: &dyn std::any::Any, out: &mut Writer) -> bool {
    let Some(held) = value.downcast_ref::<Box<dyn std::any::Any>>() else { return false };
    if let Some(interface) = held.downcast_ref::<Interface>() {
        out.u8(1);
        interface.write(out);
        true
    } else if held.is::<()>() {
        out.u8(0);
        true
    } else {
        false
    }
}

fn read_interface(input: &mut Reader<'_>) -> Result<Box<dyn std::any::Any>, LoadError> {
    let held: Box<dyn std::any::Any> = match input.u8()? {
        0 => Box::new(()),
        1 => Box::new(Interface::read(input)?),
        _ => return Err(LoadError::Malformed),
    };
    // A module's interface field holds a boxed value of any type, so the frozen value is itself a box.
    Ok(Box::new(held))
}

/// The GC image serialization descriptor for frozen module interfaces; see [`ragwort_types::gc::image`].
pub const INTERFACE: Kind = Kind { save: save_interface, read: read_interface, shape: SHAPE };

/// Type shape hash for [`Interface`], updated whenever the binary wire format of any interface type changes.
const SHAPE: u64 = {
    let shapes = [Interface::SHAPE, Forward::SHAPE, Export::SHAPE, StructDef::SHAPE, Field::SHAPE, Inline::SHAPE, InlineClause::SHAPE, Template::SHAPE, Prim::SHAPE, crate::SlotOp::SHAPE];
    let (mut shape, mut i) = (0, 0);
    while i < shapes.len() {
        shape = mix(shape, shapes[i]);
        i += 1;
    }
    shape
};

/// Describes an exported module variable and its inlining/structure metadata.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Export {
    pub slot: u32,
    /// Indicates whether this variable is mutated within the defining module, requiring dynamic reads via `module-ref`.
    pub mutable: bool,
    /// Optional inlining template used when calls to this export can be inlined directly at call sites.
    pub inline: Option<Inline>,
    /// For keyword procedures, points to the underlying core procedure that statically matched keyword calls can invoke directly.
    pub core: Option<Box<Export>>,
    /// Type definition metadata associated with this export when it represents a struct constructor or type name.
    pub structure: Option<Box<StructDef>>,
    /// Language tag if this export is a macro; `slot` then holds its transformer closure (not a runtime value).
    /// Only modules with a matching language tag can expand the macro.
    pub transformer: Option<u8>,
    /// Whether this export is a compile-time variable, which `define-for-syntax` defines. `slot` then holds the variable's box, and
    /// only code that runs during expansion can use the export.
    pub for_syntax: bool,
}

/// Field descriptor of an exported struct type. Private fields are accessible via `p.x` only within the defining module.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Field {
    pub name: Box<str>,
    pub mutable: bool,
    pub private: bool,
    /// Whether the field is declared with a predicate. A constructor of the type or of a subtype calls it before the field is written.
    pub checked: bool,
    /// The variable of this module that holds the field's predicate, if this module knows one. A constructor of a subtype calls the
    /// predicate through it, so the compiler can inline the predicate. It is known once the struct's form is compiled.
    pub holder: Option<u32>,
}

/// The structural definition and capabilities of an exported struct type.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct StructDef {
    /// The module slot index holding the struct type descriptor object.
    pub kind: u32,
    /// The struct's fields, ordered with supertype fields preceding subtype fields.
    pub fields: Box<[Field]>,
    /// Whether the struct type is sealed against further subtyping.
    pub sealed: bool,
    /// Indicates that the struct identifier is imported exclusively for pattern matching (e.g. when exported without its constructor); the name cannot be evaluated as a runtime value and the type is sealed.
    pub match_only: bool,
}

/// Retrieves the compiled [`Interface`] of `module`, if compilation has completed.
pub fn interface<'gc>(mc: &Mutation<'gc>, module: Gc<'gc, Module>) -> Option<&'gc Interface> {
    ragwort_vm_core::module::interface(mc, module)
}

/// Resolves imported module names to compiled [`Module`] instances.
pub trait Resolver<'gc> {
    /// Resolves module `name` imported by `from`. The target module must have already executed so that its immutable exports are fully initialized; circular dependencies return `None`.
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, from: Value<'gc>) -> Option<Gc<'gc, Module>>;
}

/// A dummy [`Resolver`] that resolves no modules, suitable for standalone modules with no dependencies.
pub struct NoModules;

impl<'gc> Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
        None
    }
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
    /// A field predicate is written with `or` or `and`, as in `[nick (or string? none?)]`. That is one of the predicates, since a
    /// procedure is a true value. `or/c` and `and/c` combine predicates.
    CombinedPredicate,
}

impl std::fmt::Display for WarningKind {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            WarningKind::UnreachableClause => "unreachable match clause: an earlier clause already matches all values",
            WarningKind::CapitalizedVariable => "capitalized pattern variable matches all values (no unit variant of this name is in scope); use (var Name) to silence",
            WarningKind::CombinedPredicate => "or/and of predicates is just one of them: use or/c or and/c",
            WarningKind::UnknownKind => "unknown type-of kind: this datum will never match",
            WarningKind::UncheckedMatch => "enum match is not exhaustiveness-checked because it mixes non-variant clauses; add a `_` clause or match only variants",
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
    /// The imported identifier is a struct name exported without a constructor, usable only within `match` patterns.
    MatchOnly,
}

impl<'gc> Import<'gc> {
    fn same(self, other: Self) -> bool {
        self.module == other.module && self.export.slot == other.export.slot && self.export.structure == other.export.structure
    }

    /// Emits a reference to the imported binding: either an inlined constant quote for immutable slots, or a dynamic `module-ref` intrinsic for mutable slots.
    pub fn reference(self, mc: &Mutation<'gc>) -> Result<Core<'gc>, Unusable> {
        if self.export.structure.as_deref().is_some_and(|def| def.match_only) {
            return Err(Unusable::MatchOnly);
        }
        let slot = self.export.slot;
        if self.export.mutable {
            let index = Value::fixnum(i64::from(slot)).expect("slots are fixnums");
            let read = vec![Core::Quote(Value::object(mc, self.module)), Core::Quote(index)];
            return Ok(Core::Intrinsic(Prim::Core(CoreIntrinsic::ModuleRef), read, None));
        }
        self.variable(mc, slot).map(Core::Quote).ok_or(Unusable::Uninitialized)
    }

    /// Returns an [`Import`] pointing to the underlying core procedure if this import represents a keyword procedure.
    pub fn keyword_core(self) -> Option<Self> {
        Some(Self { module: self.module, export: self.export.core.as_deref()?, name: self.name })
    }

    /// Verifies that this import can be evaluated as a runtime value (called by front ends before emitting [`Core::Import`]).
    pub fn usable(self, mc: &Mutation<'gc>) -> Result<(), Unusable> {
        self.reference(mc).map(|_| ())
    }

    /// Verifies that a call to this import with `args` arguments can be compiled (either inlined or usable as a value).
    pub fn callable(self, mc: &Mutation<'gc>, args: usize) -> Result<(), Unusable> {
        if self.inlined(mc, args).is_some() {
            Ok(())
        } else {
            self.usable(mc)
        }
    }

    /// Returns the inline template for a call with `args` arguments if the template accepts `args`,
    /// does not require unfolding, and both the procedure slot and all referenced module slots are defined
    /// (slots may remain undefined if a REPL module aborted partway through).
    pub(crate) fn inlined(self, mc: &Mutation<'gc>, args: usize) -> Option<&'gc Inline> {
        let inline = self.export.inline.as_ref().filter(|inline| !inline.unfolds())?;
        self.expandable(mc, inline, args)
    }

    /// Returns the inline template for a call with `args` arguments if it requires pre-lowering unfolding (see [`Inline::unfolds`]).
    pub(crate) fn unfolded(self, mc: &Mutation<'gc>, args: usize) -> Option<&'gc Inline> {
        let inline = self.export.inline.as_ref().filter(|inline| inline.unfolds())?;
        self.expandable(mc, inline, args)
    }

    /// Returns `inline` if it accepts `args` and all slots it depends on are initialized.
    fn expandable(self, mc: &Mutation<'gc>, inline: &'gc Inline, args: usize) -> Option<&'gc Inline> {
        let fits = inline.inlines(args) && self.variable(mc, self.export.slot).is_some() && inline.slots().all(|slot| self.variable(mc, slot).is_some());
        if fits {
            Some(inline)
        } else {
            None
        }
    }

    /// Returns the struct definition metadata and runtime type descriptor if this import represents a struct constructor or type name.
    pub fn struct_def(self, mc: &Mutation<'gc>) -> Option<(&'gc StructDef, Value<'gc>)> {
        let def = self.export.structure.as_deref()?;
        Some((def, self.variable(mc, def.kind)?))
    }

    /// Retrieves the value stored in the module's variable `slot`, returning `None` if the slot is out of bounds or still undefined.
    pub(crate) fn variable(self, mc: &Mutation<'gc>, slot: u32) -> Option<Value<'gc>> {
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

    /// Filters imports to retain only those matching `names`, returning an error identifying the first unrecognized name if any are missing.
    pub fn only(self, names: &[String]) -> Result<Self, String> {
        self.has(names)?;
        Ok(Self(self.0.into_iter().filter(|(name, _)| names.contains(name)).collect()))
    }

    /// Filters imports to exclude `names`, returning an error identifying the first unrecognized name if any specified name was not present.
    pub fn except(self, names: &[String]) -> Result<Self, String> {
        self.has(names)?;
        Ok(Self(self.0.into_iter().filter(|(name, _)| !names.contains(name)).collect()))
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

    /// Renames imported bindings according to `renames`, returning an error identifying the first missing original name if any cannot be found.
    pub fn rename(self, renames: &[(String, String)]) -> Result<Self, String> {
        let olds: Vec<String> = renames.iter().map(|(old, _)| old.clone()).collect();
        self.has(&olds)?;
        let renamed = self.0.into_iter().map(|(name, import)| match renames.iter().find(|(old, _)| *old == name) {
            Some((_, new)) => (new.clone(), import),
            None => (name, import),
        });
        Ok(Self(renamed.collect()))
    }

    fn has(&self, names: &[String]) -> Result<(), String> {
        match names.iter().find(|name| !self.0.iter().any(|(imported, _)| imported == *name)) {
            Some(missing) => Err(missing.clone()),
            None => Ok(()),
        }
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

/// Inline expansion template for an exported procedure. Holds one clause per procedure clause;
/// calls expand using the first clause whose arity matches.
///
/// Template bodies only reference parameters, local `let`/`letrec` bindings, immediate/short constants,
/// and immutable module slots (resolved to constant quotes at inline sites).
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Inline {
    /// Clauses in dispatch order.
    clauses: Box<[InlineClause]>,
    /// Defining `(file, start_line)` for diagnostics on inlined calls, if known.
    origin: Option<(Box<str>, u32)>,
    /// The calls that were inlined into the procedure before the template was made. A [`Line`] names one by its index plus one.
    frames: Box<[Frame]>,
    /// Deduplicated module slots read by the template; all must be initialized before inlining.
    slots: Box<[u32]>,
    /// Whether any clause body contains local `letrec` procedures (see [`Inline::unfolds`]).
    procedures: bool,
}

/// One clause of an [`Inline`] template.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
struct InlineClause {
    params: u32,
    /// Trailing optional parameter count (omitted arguments default to `Value::UNSUPPLIED`).
    optional: u32,
    rest: bool,
    /// Number of template-local variables to allocate fresh per inlined call site.
    locals: u32,
    /// Template body, or `None` if this clause is not inlineable (calls remain calls).
    body: Option<Template>,
    /// True if every parameter is read once in evaluation order before any side effects,
    /// allowing direct argument substitution without temporary bindings.
    linear: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Wire)]
enum Template {
    Param(u32),
    /// Reference to a template-local variable by binding index.
    Local(u32),
    /// `let` binding consecutive locals starting at `.0`.
    Let(u32, Vec<Template>, Box<Template>),
    /// `letrec` of local [`Template::Procedure`]s starting at `.0`, used only in call position.
    Letrec(u32, Vec<Template>, Box<Template>),
    /// Local procedure inside [`Template::Letrec`] with `.1` plain parameters starting at local `.0`.
    Procedure(u32, u32, Box<Template>),
    /// A `lambda` expression with `.1` plain parameters starting at local `.0`. Each expansion makes a closure.
    Lambda(u32, u32, Box<Template>),
    Immediate(Immediate),
    /// Short string literal (at most [`MAX_TEXT`] chars), re-allocated on each expansion.
    Text(Box<str>),
    /// Symbol name (at most [`MAX_TEXT`] chars), re-interned on each expansion.
    Symbol(Box<str>),
    /// Keyword name (at most [`MAX_TEXT`] chars), re-interned on each expansion.
    Keyword(Box<str>),
    /// Immutable slot in the defining module, constant-quoted on expansion.
    Slot(u32),
    If(Box<[Template; 3]>),
    /// Switch: `[index, arm_0, ..., default]` (see [`Core::Switch`]).
    Switch(Vec<Template>),
    /// Guard: `(raised_local, traced, [body, handler])`.
    Guard(u32, bool, Box<[Template; 2]>),
    /// Primitive call and its source line.
    Prim(Prim, Vec<Template>, Line),
    Apply(Prim, Vec<Template>, Line),
    /// Procedure call `[callee, arg_0, ...]` and its source line.
    Call(Vec<Template>, Line),
}

/// The source line of an operation in a template.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Wire)]
pub(crate) struct Line {
    /// 0 for the procedure's own code, or the index of an [`Inline::frames`] entry plus one.
    pub(crate) frame: u32,
    /// The line in the frame's file, or 0 if unknown.
    pub(crate) number: u32,
}

/// A call that was inlined into a procedure before its template was made. Each expansion records the call again, so tracebacks
/// keep its entry.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub(crate) struct Frame {
    /// The name of the inlined procedure.
    pub(crate) name: Box<str>,
    /// The file that defines the inlined procedure.
    pub(crate) file: Box<str>,
    /// The line of the call. Its frame comes before this one.
    pub(crate) call: Line,
}

/// The most frames that one template records. A template with more loses the entries of its inlined calls.
const MAX_FRAMES: usize = 16;

impl Template {
    fn of_operand(operand: &Operand) -> Template {
        match *operand {
            Operand::Param(param) => Template::Param(param),
            Operand::Slot(slot) => Template::Slot(slot),
            Operand::Index(index) => Template::Immediate(Value::fixnum(i64::from(index)).and_then(Value::immediate).expect("an index is a fixnum")),
        }
    }
}

/// Interns `name` as a symbol or keyword in the arena's symbol table (see [`Template::Symbol`]).
pub(crate) fn interned<'gc>(mc: &Mutation<'gc>, name: &str, keyword: bool) -> Option<Value<'gc>> {
    let symbols = Symbols::of_arena(mc).ok()?;
    let symbol = symbols.intern_str(&Strings::new(mc), name).ok()?;
    if keyword {
        Some(symbols.keyword(mc, symbol).ok()?.value(mc))
    } else {
        Some(symbol.value(mc))
    }
}

/// Elimination strategy for a zero-argument local thunk in a template (see [`Template::thunk`]).
enum Thunk<'id> {
    Unused,
    /// Called once: inline `body` at the sole call site.
    Once(Id<'id>),
}

/// Auxiliary state used while extracting a [`Template`] from an `L0` function.
struct Lines<'x, 'id, 'gc> {
    mc: &'x Mutation<'gc>,
    sites: &'x Sites<'gc>,
    /// Defining source file; recorded line numbers are relative to this file.
    source: Option<Value<'gc>>,
    /// Set if the body contains an inlined call with a traceback entry that the frames can't record.
    traced: Cell<bool>,
    /// The frames of the template. See [`Inline::frames`].
    frames: RefCell<Vec<Frame>>,
    /// Maps the number of an inlined call in `sites` to its frame number.
    framed: RefCell<HashMap<u32, u32>>,
    /// Defining module builder, used to map non-immediate constants back to immutable slots (see [`ModuleBuilder::constant_slot`]).
    builder: Option<&'x ModuleBuilder<'gc>>,
    /// Single-use zero-argument thunks `(var, body)` to substitute directly at their call sites (see [`Template::thunk`]).
    thunks: RefCell<Vec<(Var, Id<'id>)>>,
}

impl<'gc> Lines<'_, '_, 'gc> {
    /// Returns the line of an operation that can raise at `site`. Marks `self.traced` if the site's inlined call has no frame.
    fn raising(&self, site: u32) -> Line {
        let found = self.sites.get(site).filter(|found| found.inlined != 0);
        let Some(found) = found else {
            return Line { frame: 0, number: self.of(site) };
        };
        match self.frame(found.inlined, found.at) {
            Some(frame) => Line { frame, number: Self::line_at(self.mc, found.at).unwrap_or(0) },
            None => {
                self.traced.set(true);
                Line::default()
            }
        }
    }

    /// Returns the frame number of the inlined call `inlined`, which holds code at `inside`. Adds frames for the call and for the
    /// inlined calls around it. Returns `None` if a call has no known line or the template would have too many frames.
    fn frame(&self, inlined: u32, inside: Position<'gc>) -> Option<u32> {
        // The calls from `inlined` outward, each with a position inside it, up to a call with a frame or the procedure's own code.
        let mut chain = Vec::new();
        let (mut outer, mut at, mut parent) = (inlined, inside, 0);
        while outer != 0 {
            if let Some(&frame) = self.framed.borrow().get(&outer) {
                parent = frame;
                break;
            }
            if self.frames.borrow().len() + chain.len() >= MAX_FRAMES {
                return None;
            }
            let record = *self.sites.inlined.get((outer as usize).checked_sub(1)?)?;
            let call = self.sites.get(record.call)?;
            chain.push((outer, record, at, call));
            (outer, at) = (call.inlined, call.at);
        }
        for (number, record, at, call) in chain.into_iter().rev() {
            let line = if parent == 0 {
                self.known(record.call)?
            } else {
                Self::line_at(self.mc, call.at)?
            };
            let name = Template::name(self.mc, Symbol::of(record.name)?)?;
            let file = Self::file_at(self.mc, at)?;
            let mut frames = self.frames.borrow_mut();
            frames.push(Frame { name, file, call: Line { frame: parent, number: line } });
            parent = frames.len() as u32;
            self.framed.borrow_mut().insert(number, parent);
        }
        Some(parent)
    }

    /// Returns the line of `at`. A position whose source is a string holds a line number in `offset`.
    fn line_at(mc: &Mutation<'gc>, at: Position<'gc>) -> Option<u32> {
        if Strings::new(mc).string(at.source).is_some() {
            return Some(at.offset).filter(|&line| line != 0);
        }
        Some(SyntaxSource::of(at.source)?.location(mc, at.offset)?.line)
    }

    /// Returns the name of the file of `at`.
    fn file_at(mc: &Mutation<'gc>, at: Position<'gc>) -> Option<Box<str>> {
        let strings = Strings::new(mc);
        let name: String = match strings.string(at.source) {
            Some(name) => chars(&strings, name).collect(),
            None => String::from_utf8_lossy(SyntaxSource::of(at.source)?.name(mc)?.bytes(mc)).into_owned(),
        };
        Some(name.into_boxed_str())
    }

    /// Returns the source line for `site` within `self.source`, or 0 if unknown/foreign.
    fn of(&self, site: u32) -> u32 {
        self.known(site).unwrap_or(0)
    }

    fn known(&self, site: u32) -> Option<u32> {
        let site = self.sites.get(site).filter(|site| site.inlined == 0 && Some(site.at.source) == self.source)?;
        Some(SyntaxSource::of(site.at.source)?.location(self.mc, site.at.offset)?.line)
    }
}

/// Evaluation event in a template body: parameter read or potentially effectful operation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Event {
    Param(u32),
    Other,
}

/// Builder trait implemented by IR passes to instantiate an [`Inline`] template.
pub(crate) trait Target<'gc> {
    type Expr;

    fn fresh(&mut self) -> Var;
    /// Sets the source line for the next emitted operation.
    fn line(&mut self, line: Line);
    fn quote(&mut self, value: Value<'gc>) -> Self::Expr;
    fn text(&mut self, text: &str) -> Self::Expr;
    fn symbol(&mut self, name: &str, keyword: bool) -> Self::Expr;
    fn local(&mut self, var: Var) -> Self::Expr;
    /// Reads immutable slot `slot` from the template's defining module.
    fn slot(&mut self, slot: u32) -> Self::Expr;
    fn bind(&mut self, binds: Vec<(Var, Self::Expr)>, body: Self::Expr) -> Self::Expr;
    fn branch(&mut self, test: Self::Expr, then: Self::Expr, other: Self::Expr) -> Self::Expr;
    fn switch(&mut self, index: Self::Expr, arms: Vec<Self::Expr>, other: Self::Expr) -> Self::Expr;
    fn guard(&mut self, var: Var, traced: bool, body: Self::Expr, handler: Self::Expr) -> Self::Expr;
    fn prim(&mut self, prim: Prim, args: Vec<Self::Expr>) -> Self::Expr;
    fn apply(&mut self, prim: Prim, args: Vec<Self::Expr>) -> Self::Expr;
    fn call(&mut self, procedure: Self::Expr, args: Vec<Self::Expr>) -> Self::Expr;
    /// Emits a `letrec` of local procedures `(var, params, body)` around `body`.
    fn procedures(&mut self, procedures: Vec<(Var, Vec<Var>, Self::Expr)>, body: Self::Expr) -> Self::Expr;
    /// Starts the body of a `lambda`, which [`Target::lambda`] ends.
    fn enter_lambda(&mut self);
    /// Emits a `lambda` with plain parameters `params`.
    fn lambda(&mut self, params: Vec<Var>, body: Self::Expr) -> Self::Expr;
    /// Returns whether `expr` is a constant that may be duplicated safely.
    fn is_constant(&self, expr: &Self::Expr) -> bool;
    /// Duplicates constant expression `expr`.
    fn copy(&mut self, expr: &Self::Expr) -> Self::Expr;
}

/// Represents the substitution target for a parameter in an inlined call: either an expression directly inlined or a local variable holding the argument.
enum Arg<E> {
    Expr(Option<E>),
    Var(Var),
}

/// An operand supplied to a struct accessor or constructor intrinsic: a parameter index, a module slot holding the struct type, or a constant field index.
#[derive(Clone, Copy, Debug)]
pub enum Operand {
    Param(u32),
    Slot(u32),
    Index(u32),
}

impl Inline {
    /// Builds an [`Inline`] template from lowered lambda `fun`, returning `(template, preserves_tracebacks)`.
    /// Returns `None` if no clause is inlineable.
    ///
    /// `plain` maps inlined same-module calls back to their original calls so templates do not capture
    /// closures or inlined traceback entries (see [`Unit::own_inline`]). `preserves_tracebacks` is `false`
    /// if the body contained an inlined imported call with a traceback entry.
    pub(crate) fn of_function<'id, 'gc>(
        mc: &Mutation<'gc>,
        tree: &L0<'id, 'gc>,
        sites: &Sites<'gc>,
        fun: Fun<'id>,
        at: Option<Position<'gc>>,
        plain: &HashMap<Id<'id>, Id<'id>>,
        builder: Option<&ModuleBuilder<'gc>>,
    ) -> Option<(Self, bool)> {
        let lines = Lines {
            mc,
            sites,
            source: at.map(|at| at.source),
            traced: Cell::new(false),
            frames: RefCell::new(Vec::new()),
            framed: RefCell::new(HashMap::default()),
            builder,
            thunks: RefCell::new(Vec::new()),
        };
        let mut clauses = Vec::with_capacity(tree[tree[fun].clauses].len());
        for clause in &tree[tree[fun].clauses] {
            let params: Vec<Var> = tree[clause.params].iter().copied().chain(clause.rest).collect();
            let (mut left, mut locals) = (MAX_INLINE, Vec::new());
            let body = Template::of(tree, clause.body, &params, &mut locals, &mut left, &lines, plain);
            let count = u32::try_from(tree[clause.params].len()).ok()?;
            let locals = u32::try_from(locals.len()).ok()?;
            clauses.push(InlineClause::new(count, clause.optional, clause.rest.is_some(), locals, body));
        }
        if clauses.iter().all(|clause| clause.body.is_none()) {
            return None;
        }
        let mut template = Self::of_clauses(clauses).defined_at(mc, at);
        template.frames = lines.frames.into_inner().into();
        Some((template, !lines.traced.get()))
    }

    /// Records the file and line of `at`, which is the position of the procedure's definition.
    fn defined_at<'gc>(mut self, mc: &Mutation<'gc>, at: Option<Position<'gc>>) -> Self {
        self.origin = at.and_then(|at| {
            let source = SyntaxSource::of(at.source)?;
            let name = String::from_utf8_lossy(source.name(mc)?.bytes(mc)).into_owned();
            Some((name.into_boxed_str(), source.location(mc, at.offset)?.line))
        });
        self
    }

    /// Returns the file that defines the procedure and the line where its definition starts, if known.
    pub(crate) fn origin(&self) -> Option<(&str, u32)> {
        self.origin.as_ref().map(|(file, line)| (&**file, *line))
    }

    /// Returns the calls that were inlined into the procedure before the template was made.
    pub(crate) fn frames(&self) -> &[Frame] {
        &self.frames
    }

    /// Returns whether inlined calls omit their own traceback frame (errors are attributed to the caller):
    /// true for single-primitive wrappers over parameters/constants, or procedures whose outermost op is `Raise`.
    pub(crate) fn is_wrapper(&self) -> bool {
        fn simple(part: &Template) -> bool {
            matches!(part, Template::Param(_) | Template::Immediate(_) | Template::Text(_) | Template::Symbol(_) | Template::Keyword(_) | Template::Slot(_))
        }
        let [InlineClause { body: Some(body), .. }] = &self.clauses[..] else { return false };
        // An expansion of a wrapper records no inlined calls, so it would lose the frames.
        if !self.frames.is_empty() {
            return false;
        }
        match body {
            Template::Prim(Prim::Request(Request::Raise), ..) => true,
            Template::Prim(_, args, _) | Template::Apply(_, args, _) => args.iter().all(simple),
            _ => false,
        }
    }

    /// Cheap pre-check for [`Inline::is_wrapper`]: true if `fun` is a single-clause intrinsic wrapper.
    pub(crate) fn may_wrap<'id>(tree: &L0<'id, '_>, fun: Fun<'id>) -> bool {
        tree.single(fun).is_some_and(|clause| matches!(tree[clause.body], Node::Intrinsic(..) | Node::ApplyIntrinsic(..)))
    }

    /// Constructs an [`Inline`] template for a procedure with `params` parameters that delegates directly to `intrinsic` with `operands` (e.g. struct getters/setters/constructors).
    pub fn of_call(intrinsic: CoreIntrinsic, params: u32, operands: &[Operand]) -> Self {
        let body = Template::Prim(Prim::Core(intrinsic), operands.iter().map(Template::of_operand).collect(), Line::default());
        Self::of_clauses(vec![InlineClause::new(params, 0, false, 0, Some(body))])
    }

    /// Returns the template with `clauses`.
    fn of_clauses(clauses: Vec<InlineClause>) -> Self {
        let mut slots = Vec::new();
        let mut procedures = false;
        for body in clauses.iter().filter_map(|clause| clause.body.as_ref()) {
            body.slots(&mut slots);
            procedures |= body.has_procedures();
        }
        slots.sort_unstable();
        slots.dedup();
        Self { clauses: clauses.into(), origin: None, frames: Box::new([]), slots: slots.into(), procedures }
    }

    /// Returns an iterator over all module slot indices referenced by the inline template.
    pub fn slots(&self) -> impl Iterator<Item = u32> {
        self.slots.iter().copied()
    }

    /// Returns the [`Request`] if this template is a 1-argument wrapper directly invoking it (e.g. `call/cc`).
    pub(crate) fn request(&self) -> Option<Request> {
        let [InlineClause { params: 1, rest: false, body: Some(Template::Prim(Prim::Request(request), args, _)), .. }] = &self.clauses[..] else { return None };
        if matches!(args.as_slice(), [Template::Param(0)]) {
            Some(*request)
        } else {
            None
        }
    }

    /// Returns whether this template contains local `letrec` procedures (e.g. loops), which must be
    /// unfolded before lowering so passed lambdas can be inlined into the loop (see [`Import::unfolded`]).
    pub(crate) fn unfolds(&self) -> bool {
        self.procedures
    }

    /// Returns the first clause matching `count` arguments.
    fn clause(&self, count: usize) -> Option<&InlineClause> {
        self.clauses.iter().find(|clause| clause.takes(count))
    }

    pub fn takes(&self, count: usize) -> bool {
        self.clause(count).is_some()
    }

    /// Returns the number of nodes that the expansion of a call with `count` arguments copies.
    pub(crate) fn size(&self, count: usize) -> usize {
        self.clause(count).and_then(|clause| clause.body.as_ref()).map_or(0, Template::nodes)
    }

    /// Returns whether a call with `count` arguments can be inlined (matching clause has a body and
    /// any materialized rest list fits within `MAX_REST`).
    pub fn inlines(&self, count: usize) -> bool {
        self.clause(count).is_some_and(|clause| clause.inlines(count))
    }

    /// Expands the matching clause for `args` via `target`; caller must ensure [`Self::inlines`] holds.
    pub(crate) fn expand<'gc, T: Target<'gc>>(&self, target: &mut T, args: Vec<T::Expr>) -> T::Expr {
        let clause = self.clause(args.len()).expect("a template expands only a call that it inlines");
        clause.expand(target, args)
    }
}

impl InlineClause {
    fn new(params: u32, optional: u32, rest: bool, locals: u32, body: Option<Template>) -> Self {
        let mut events = Vec::new();
        if let Some(body) = &body {
            body.events(&mut events);
        }
        let uses: Vec<u32> = events.iter().filter_map(|event| if let Event::Param(param) = *event {
            Some(param)
        } else {
            None
        }).collect();
        let last_use = events.iter().rposition(|event| matches!(event, Event::Param(_)));
        let first_other = events.iter().position(|event| *event == Event::Other);
        let in_order = uses.iter().copied().eq(0..params + u32::from(rest));
        let linear = in_order && last_use.zip(first_other).is_none_or(|(used, other)| used < other);
        Self { params, optional, rest, locals, body, linear }
    }

    fn takes(&self, count: usize) -> bool {
        count >= (self.params - self.optional) as usize && (self.rest || count <= self.params as usize)
    }

    /// Returns `true` if `count` matches this clause, it has a body, and any materialized rest list fits within `MAX_REST`.
    fn inlines(&self, count: usize) -> bool {
        let rest = count.saturating_sub(self.params as usize);
        self.body.as_ref().is_some_and(|body| self.takes(count) && (!self.rest || rest <= MAX_REST || !body.uses_list(self.params, rest)))
    }

    /// Expands this clause for `args` via `target`, spreading or materializing excess rest arguments.
    fn expand<'gc, T: Target<'gc>>(&self, target: &mut T, mut args: Vec<T::Expr>) -> T::Expr {
        let body = self.body.as_ref().expect("a template expands only a clause with a body");
        while args.len() < self.params as usize {
            args.push(target.quote(Value::UNSUPPLIED));
        }
        let locals: Vec<Var> = (0..self.locals).map(|_| target.fresh()).collect();
        let mut binds = Vec::new();
        let mut held = Vec::with_capacity(args.len());
        for arg in args {
            if self.linear || target.is_constant(&arg) {
                held.push(Arg::Expr(Some(arg)));
            } else {
                let var = target.fresh();
                binds.push((var, arg));
                held.push(Arg::Var(var));
            }
        }
        let rest = held.split_off(self.params as usize);
        let mut cx = Instance { params: held, rest: None, list: None, locals };
        let mut inner = None;
        if self.rest {
            let list_uses = body.list_uses(self.params, rest.len());
            cx.rest = Some(rest);
            if list_uses > 0 {
                // Construct the rest list once from individual arguments. If referenced at only a single site, instantiate it at the use site to avoid constructing unused lists on alternate code branches.
                let mut items = Vec::new();
                for arg in cx.rest.iter_mut().flatten() {
                    items.push(arg.take(target));
                }
                let mut list = target.quote(Value::NULL);
                for item in items.into_iter().rev() {
                    list = target.prim(Prim::Core(CoreIntrinsic::Cons), vec![item, list]);
                }
                // An empty list is a constant, which is copied to each use.
                if self.linear || list_uses == 1 || target.is_constant(&list) {
                    cx.list = Some(Arg::Expr(Some(list)));
                } else {
                    let var = target.fresh();
                    inner = Some((var, list));
                    cx.list = Some(Arg::Var(var));
                }
            }
        }
        let mut body = body.build(target, &mut cx, self.params);
        // Wrap the body in a `Let` binding for the rest list, located inside the scope of the rest argument temporaries.
        if let Some(list) = inner {
            body = target.bind(vec![list], body);
        }
        if binds.is_empty() {
            body
        } else {
            target.bind(binds, body)
        }
    }
}

/// Context maintained while instantiating an inlined template.
struct Instance<E> {
    params: Vec<Arg<E>>,
    rest: Option<Vec<Arg<E>>>,
    list: Option<Arg<E>>,
    locals: Vec<Var>,
}

impl<E> Arg<E> {
    /// Extracts the expression for this argument: duplicates constant arguments, but yields other expressions only once.
    fn take<'gc, T: Target<'gc, Expr = E>>(&mut self, target: &mut T) -> E {
        match self {
            Arg::Var(var) => target.local(*var),
            Arg::Expr(expr) => match expr {
                Some(constant) if target.is_constant(constant) => target.copy(constant),
                _ => expr.take().expect("a linear template uses each argument once"),
            },
        }
    }
}


impl Template {
    /// Lowers `L0` node `id` into a [`Template`] within node budget `left`, returning `None` if unsupported or over budget.
    fn of<'id, 'gc>(tree: &L0<'id, 'gc>, id: Id<'id>, params: &[Var], locals: &mut Vec<Var>, left: &mut usize, lines: &Lines<'_, 'id, 'gc>, plain: &HashMap<Id<'id>, Id<'id>>) -> Option<Self> {
        *left = left.checked_sub(1)?;
        // Revert inlined same-module calls to plain calls; templates cannot capture closures or nested traceback entries.
        if let Some(&call) = plain.get(&id) {
            return Self::of(tree, call, params, locals, left, lines, plain);
        }
        // Only an operation that can raise needs its traceback entry.
        let raises = match tree[id] {
            Node::App(..) | Node::ApplyIntrinsic(..) | Node::Guard(..) => true,
            Node::Intrinsic(prim, _) => !prim.is_discardable(),
            _ => false,
        };
        let line = if raises {
            lines.raising(tree.site(id))
        } else {
            Line { frame: 0, number: lines.of(tree.site(id)) }
        };
        // Non-slot primitives are module-independent and safe to inline.
        fn closed(prim: Prim) -> bool {
            !matches!(prim, Prim::Slot(..))
        }
        Some(match tree[id] {
            Node::Ref(var) => match params.iter().position(|&param| param == var) {
                Some(index) => Self::Param(index as u32),
                None => Self::Local(locals.iter().position(|&local| local == var)? as u32),
            },
            // Module variable reference: retained for inlining only if verified to be immutable.
            Node::Intrinsic(Prim::Slot(SlotOp::Load | SlotOp::LoadChecked, slot), _) => Self::Slot(slot),
            Node::App(function, args) if tree[args].is_empty() && let Some(body) = Self::thunk_body(tree, function, lines) => {
                return Self::of(tree, body, params, locals, left, lines, plain);
            }
            Node::App(function, args) => {
                let mut parts = Vec::with_capacity(tree[args].len() + 1);
                parts.push(Self::of(tree, function, params, locals, left, lines, plain)?);
                for &arg in &tree[args] {
                    parts.push(Self::of(tree, arg, params, locals, left, lines, plain)?);
                }
                Self::Call(parts, line)
            }
            Node::Quote(value) => match value.immediate() {
                Some(immediate) => Self::Immediate(immediate),
                None => match Strings::new(lines.mc).string(value) {
                    Some(text) => {
                        let text: String = chars(&Strings::new(lines.mc), text).take(MAX_TEXT + 1).collect();
                        if text.chars().count() > MAX_TEXT {
                            return None;
                        }
                        Self::Text(text.into())
                    }
                    None if let Some(symbol) = Symbol::of(value) => Self::Symbol(Self::name(lines.mc, symbol)?),
                    None if let Some(keyword) = Keyword::of(value) => Self::Keyword(Self::name(lines.mc, keyword.symbol(lines.mc))?),
                    None => Self::Slot(lines.builder?.constant_slot(value)?),
                },
            },
            Node::If(test, consequent, other) => {
                let (test, consequent) = (Self::of(tree, test, params, locals, left, lines, plain)?, Self::of(tree, consequent, params, locals, left, lines, plain)?);
                Self::If(Box::new([test, consequent, Self::of(tree, other, params, locals, left, lines, plain)?]))
            }
            Node::Switch(index, arms, other) => {
                let mut parts = Vec::with_capacity(tree[arms].len() + 2);
                parts.push(Self::of(tree, index, params, locals, left, lines, plain)?);
                for &arm in &tree[arms] {
                    parts.push(Self::of(tree, arm, params, locals, left, lines, plain)?);
                }
                parts.push(Self::of(tree, other, params, locals, left, lines, plain)?);
                Self::Switch(parts)
            }
            Node::Guard(raised, traced, body, handler) => {
                let body = Self::of(tree, body, params, locals, left, lines, plain)?;
                let local = u32::try_from(locals.len()).ok()?;
                locals.push(raised);
                Self::Guard(local, traced, Box::new([body, Self::of(tree, handler, params, locals, left, lines, plain)?]))
            }
            Node::Intrinsic(prim, args) if closed(prim) => Self::Prim(prim, Self::of_all(tree, args, params, locals, left, lines, plain)?, line),
            Node::ApplyIntrinsic(prim, args) if closed(prim) => Self::Apply(prim, Self::of_all(tree, args, params, locals, left, lines, plain)?, line),
            Node::Let(binds, body) => {
                let mut values = Vec::with_capacity(tree[binds].len());
                let mut bound = Vec::with_capacity(tree[binds].len());
                for &(var, value) in &tree[binds] {
                    match Self::thunk(tree, var, value, body, *left) {
                        Some(Thunk::Unused) => continue,
                        Some(Thunk::Once(thunk)) => {
                            lines.thunks.borrow_mut().push((var, thunk));
                            continue;
                        }
                        None => {}
                    }
                    values.push(Self::of(tree, value, params, locals, left, lines, plain)?);
                    bound.push(var);
                }
                let body = if values.is_empty() {
                    return Self::of(tree, body, params, locals, left, lines, plain);
                } else {
                    body
                };
                let first = u32::try_from(locals.len()).ok()?;
                locals.extend(bound);
                Self::Let(first, values, Box::new(Self::of(tree, body, params, locals, left, lines, plain)?))
            }
            Node::Letrec(binds, body) => {
                let first = u32::try_from(locals.len()).ok()?;
                locals.extend(tree[binds].iter().map(|&(var, _)| var));
                let mut procedures = Vec::with_capacity(tree[binds].len());
                for &(_, init) in &tree[binds] {
                    *left = left.checked_sub(1)?;
                    let Node::Lambda(fun) = tree[init] else { return None };
                    let function = tree.single(fun)?;
                    if function.optional != 0 || function.rest.is_some() {
                        return None;
                    }
                    let first = u32::try_from(locals.len()).ok()?;
                    locals.extend(tree[function.params].iter().copied());
                    let count = u32::try_from(tree[function.params].len()).ok()?;
                    let body = Self::of(tree, function.body, params, locals, left, lines, plain)?;
                    procedures.push(Self::Procedure(first, count, Box::new(body)));
                }
                let body = Self::of(tree, body, params, locals, left, lines, plain)?;
                let bound = first..first + procedures.len() as u32;
                if !procedures.iter().chain([&body]).all(|part| part.only_calls(&bound)) {
                    return None;
                }
                Self::Letrec(first, procedures, Box::new(body))
            }
            Node::Lambda(fun) => {
                let function = tree.single(fun)?;
                if function.optional != 0 || function.rest.is_some() {
                    return None;
                }
                let first = u32::try_from(locals.len()).ok()?;
                locals.extend(tree[function.params].iter().copied());
                let count = u32::try_from(tree[function.params].len()).ok()?;
                Self::Lambda(first, count, Box::new(Self::of(tree, function.body, params, locals, left, lines, plain)?))
            }
            _ => return None,
        })
    }

    /// Checks if `value` is a zero-argument local thunk (such as a `match` failure continuation) that
    /// can be eliminated: either unused (`Thunk::Unused`) or called once without mutation (`Thunk::Once`).
    /// Bails out after scanning `left` nodes to respect the template size budget.
    fn thunk<'id>(tree: &L0<'id, '_>, var: Var, value: Id<'id>, body: Id<'id>, left: usize) -> Option<Thunk<'id>> {
        let Node::Lambda(fun) = tree[value] else { return None };
        let function = tree.single(fun)?;
        if !tree[function.params].is_empty() || function.rest.is_some() {
            return None;
        }
        let (mut uses, mut calls) = (0, 0);
        for (seen, id) in tree.deep(body).enumerate() {
            if seen > left {
                return None;
            }
            match tree[id] {
                Node::Ref(used) if used == var => uses += 1,
                Node::Set(assigned, _) if assigned == var => return None,
                Node::App(callee, args) if tree[args].is_empty() && matches!(tree[callee], Node::Ref(called) if called == var) => calls += 1,
                _ => {}
            }
        }
        match (uses, calls) {
            (0, _) => Some(Thunk::Unused),
            (1, 1) => Some(Thunk::Once(function.body)),
            _ => None,
        }
    }

    /// Returns the body of a single-use thunk recorded by [`Template::thunk`] if `function` references it.
    fn thunk_body<'id>(tree: &L0<'id, '_>, function: Id<'id>, lines: &Lines<'_, 'id, '_>) -> Option<Id<'id>> {
        let Node::Ref(var) = tree[function] else { return None };
        lines.thunks.borrow().iter().find(|&&(thunk, _)| thunk == var).map(|&(_, body)| body)
    }

    /// Returns the name of `symbol`, or `None` if it exceeds [`MAX_TEXT`] characters.
    fn name<'gc>(mc: &Mutation<'gc>, symbol: Symbol<'gc>) -> Option<Box<str>> {
        let name: String = chars(&Strings::new(mc), symbol.name(mc)).take(MAX_TEXT + 1).collect();
        if name.chars().count() > MAX_TEXT {
            return None;
        }
        Some(name.into())
    }

    /// Lowers each node in `ids` via [`Template::of`], returning `None` if any fails.
    fn of_all<'id, 'gc>(tree: &L0<'id, 'gc>, ids: Span<'id, Id<'id>>, params: &[Var], locals: &mut Vec<Var>, left: &mut usize, lines: &Lines<'_, 'id, 'gc>, plain: &HashMap<Id<'id>, Id<'id>>) -> Option<Vec<Self>> {
        let mut parts = Vec::with_capacity(tree[ids].len());
        for &id in &tree[ids] {
            parts.push(Self::of(tree, id, params, locals, left, lines, plain)?);
        }
        Some(parts)
    }

    /// Records the sequence of parameter references and effectful operations performed by the template. Conditional branches are marked as non-linear operations following the test expression.
    fn events(&self, out: &mut Vec<Event>) {
        match self {
            Self::Param(param) => out.push(Event::Param(*param)),
            Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Local(_) | Self::Slot(_) => {}
            Self::Let(_, values, body) => {
                for value in values {
                    value.events(out);
                }
                body.events(out);
            }
            // A procedure runs when it is called, any number of times.
            Self::Letrec(_, procedures, body) => {
                out.push(Event::Other);
                for procedure in procedures {
                    procedure.events(out);
                }
                body.events(out);
            }
            Self::Procedure(_, _, body) => body.events(out),
            // The body runs when the closure is called, if ever. So an argument that it uses is bound to a variable first.
            Self::Lambda(_, _, body) => {
                out.push(Event::Other);
                body.events(out);
            }
            // Prevent substituting an argument into a guard body where the guard could catch a raise from it.
            Self::Guard(_, _, parts) => {
                out.push(Event::Other);
                for part in &**parts {
                    part.events(out);
                }
            }
            Self::If(parts) => {
                parts[0].events(out);
                // Mark subsequent uses as non-linear because branch evaluation is conditional.
                out.push(Event::Other);
                for branch in &parts[1..] {
                    branch.events(out);
                }
            }
            Self::Switch(parts) => {
                parts[0].events(out);
                out.push(Event::Other);
                for arm in &parts[1..] {
                    arm.events(out);
                }
            }
            Self::Prim(_, args, _) | Self::Apply(_, args, _) | Self::Call(args, _) => {
                for arg in args {
                    arg.events(out);
                }
                out.push(Event::Other);
            }
        }
    }

    /// Returns whether the template holds a [`Template::Letrec`].
    fn has_procedures(&self) -> bool {
        match self {
            Self::Letrec(..) => true,
            Self::Param(_) | Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Local(_) | Self::Slot(_) => false,
            Self::Let(_, values, body) => values.iter().chain([&**body]).any(Self::has_procedures),
            Self::Procedure(_, _, body) | Self::Lambda(_, _, body) => body.has_procedures(),
            Self::If(parts) => parts.iter().any(Self::has_procedures),
            Self::Switch(parts) => parts.iter().any(Self::has_procedures),
            Self::Guard(_, _, parts) => parts.iter().any(Self::has_procedures),
            Self::Prim(_, args, _) | Self::Apply(_, args, _) | Self::Call(args, _) => args.iter().any(Self::has_procedures),
        }
    }

    /// Returns `true` if every reference to locals in `bound` appears in callee position.
    fn only_calls(&self, bound: &std::ops::Range<u32>) -> bool {
        match self {
            Self::Local(local) => !bound.contains(local),
            Self::Param(_) | Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Slot(_) => true,
            Self::Let(_, values, body) => values.iter().chain([&**body]).all(|part| part.only_calls(bound)),
            Self::Letrec(_, values, body) => values.iter().chain([&**body]).all(|part| part.only_calls(bound)),
            Self::Procedure(_, _, body) | Self::Lambda(_, _, body) => body.only_calls(bound),
            Self::If(parts) => parts.iter().all(|part| part.only_calls(bound)),
            Self::Switch(parts) => parts.iter().all(|part| part.only_calls(bound)),
            Self::Guard(_, _, parts) => parts.iter().all(|part| part.only_calls(bound)),
            Self::Call(parts, _) => {
                let (procedure, args) = parts.split_first().expect("a call has a procedure");
                (matches!(procedure, Self::Local(local) if bound.contains(local)) || procedure.only_calls(bound)) && args.iter().all(|arg| arg.only_calls(bound))
            }
            Self::Prim(_, args, _) | Self::Apply(_, args, _) => args.iter().all(|arg| arg.only_calls(bound)),
        }
    }

    /// Returns the number of nodes of the template.
    fn nodes(&self) -> usize {
        fn of(parts: &[Template]) -> usize {
            parts.iter().map(Template::nodes).sum::<usize>()
        }
        1 + match self {
            Self::Param(_) | Self::Local(_) | Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Slot(_) => 0,
            Self::Let(_, values, body) | Self::Letrec(_, values, body) => of(values) + body.nodes(),
            Self::Procedure(_, _, body) | Self::Lambda(_, _, body) => body.nodes(),
            Self::If(parts) => of(&parts[..]),
            Self::Guard(_, _, parts) => of(&parts[..]),
            Self::Switch(parts) | Self::Prim(_, parts, _) | Self::Apply(_, parts, _) | Self::Call(parts, _) => of(parts),
        }
    }

    /// Appends all module slot indices referenced by this template to `out`.
    fn slots(&self, out: &mut Vec<u32>) {
        match self {
            Self::Slot(slot) => out.push(*slot),
            Self::Param(_) | Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Local(_) => {}
            Self::Let(_, values, body) => values.iter().chain([&**body]).for_each(|part| part.slots(out)),
            Self::Letrec(_, values, body) => values.iter().chain([&**body]).for_each(|part| part.slots(out)),
            Self::Procedure(_, _, body) | Self::Lambda(_, _, body) => body.slots(out),
            Self::If(parts) => parts.iter().for_each(|part| part.slots(out)),
            Self::Switch(parts) => parts.iter().for_each(|part| part.slots(out)),
            Self::Guard(_, _, parts) => parts.iter().for_each(|part| part.slots(out)),
            Self::Prim(_, args, _) | Self::Apply(_, args, _) | Self::Call(args, _) => args.iter().for_each(|arg| arg.slots(out)),
        }
    }

    /// Determines whether a call with `count` excess arguments uses the rest parameter as a materialized list rather than spreading it into an `apply` primitive.
    fn uses_list(&self, rest: u32, count: usize) -> bool {
        self.list_uses(rest, count) > 0
    }

    /// Counts the number of occurrences where the rest parameter `rest` is used as a materialized list when called with `count` excess arguments.
    fn list_uses(&self, rest: u32, count: usize) -> usize {
        fn of(parts: &[Template], rest: u32, count: usize) -> usize {
            parts.iter().map(|part| part.list_uses(rest, count)).sum::<usize>()
        }
        match self {
            Self::Param(param) => usize::from(*param == rest),
            Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Local(_) | Self::Slot(_) => 0,
            Self::Let(_, values, body) => of(values, rest, count) + body.list_uses(rest, count),
            Self::Letrec(_, values, body) => of(values, rest, count) + body.list_uses(rest, count),
            Self::Procedure(_, _, body) | Self::Lambda(_, _, body) => body.list_uses(rest, count),
            Self::If(parts) => of(&parts[..], rest, count),
            Self::Switch(parts) => of(parts, rest, count),
            Self::Guard(_, _, parts) => of(&parts[..], rest, count),
            Self::Prim(_, args, _) | Self::Call(args, _) => of(args, rest, count),
            Self::Apply(prim, args, _) => match args.split_last() {
                Some((Self::Param(param), fixed)) if *param == rest => usize::from(!prim.takes(fixed.len() + count)) + of(fixed, rest, count),
                _ => of(args, rest, count),
            },
        }
    }

    /// Instantiates this template via `target` with argument context `cx` (`rest` is the rest-parameter index).
    fn build<'gc, T: Target<'gc>>(&self, target: &mut T, cx: &mut Instance<T::Expr>, rest: u32) -> T::Expr {
        match self {
            Self::Param(param) if *param == rest && cx.rest.is_some() => cx.list.as_mut().expect("the rest's list is made when it's used").take(target),
            Self::Param(param) => cx.params[*param as usize].take(target),
            Self::Immediate(value) => target.quote(value.value()),
            Self::Text(text) => target.text(text),
            Self::Symbol(name) => target.symbol(name, false),
            Self::Keyword(name) => target.symbol(name, true),
            Self::Slot(slot) => target.slot(*slot),
            Self::Local(local) => target.local(cx.locals[*local as usize]),
            Self::Let(first, values, body) => {
                let mut binds = Vec::with_capacity(values.len());
                for (value, local) in values.iter().zip(*first..) {
                    binds.push((cx.locals[local as usize], value.build(target, cx, rest)));
                }
                let body = body.build(target, cx, rest);
                target.bind(binds, body)
            }
            Self::Letrec(first, procedures, body) => {
                let mut built = Vec::with_capacity(procedures.len());
                for (procedure, local) in procedures.iter().zip(*first..) {
                    let Self::Procedure(first_param, count, procedure) = procedure else { unreachable!("a letrec of a template binds procedures") };
                    let params = (*first_param..first_param + count).map(|param| cx.locals[param as usize]).collect();
                    built.push((cx.locals[local as usize], params, procedure.build(target, cx, rest)));
                }
                let body = body.build(target, cx, rest);
                target.procedures(built, body)
            }
            Self::Procedure(..) => unreachable!("a procedure of a template is built by its letrec"),
            Self::Lambda(first, count, body) => {
                let params = (*first..first + count).map(|param| cx.locals[param as usize]).collect();
                target.enter_lambda();
                let body = body.build(target, cx, rest);
                target.lambda(params, body)
            }
            Self::Guard(local, traced, parts) => {
                let [body, handler] = &**parts;
                let (body, handler) = (body.build(target, cx, rest), handler.build(target, cx, rest));
                target.guard(cx.locals[*local as usize], *traced, body, handler)
            }
            Self::If(parts) => {
                let [test, consequent, other] = &**parts;
                let (test, consequent, other) = (test.build(target, cx, rest), consequent.build(target, cx, rest), other.build(target, cx, rest));
                target.branch(test, consequent, other)
            }
            Self::Switch(parts) => {
                let mut built: Vec<T::Expr> = parts.iter().map(|part| part.build(target, cx, rest)).collect();
                let other = built.pop().expect("a switch has a default");
                let arms = built.split_off(1);
                let index = built.pop().expect("a switch has an index");
                target.switch(index, arms, other)
            }
            Self::Prim(prim, args, line) => {
                let args = args.iter().map(|arg| arg.build(target, cx, rest)).collect();
                target.line(*line);
                target.prim(*prim, args)
            }
            Self::Call(parts, line) => {
                let mut built: Vec<T::Expr> = parts.iter().map(|part| part.build(target, cx, rest)).collect();
                let args = built.split_off(1);
                let procedure = built.pop().expect("a call has a procedure");
                target.line(*line);
                target.call(procedure, args)
            }
            Self::Apply(prim, args, line) => match args.split_last() {
                Some((Self::Param(param), fixed)) if *param == rest && cx.rest.is_some() => {
                    let count = cx.rest.as_ref().map_or(0, |extras| extras.len());
                    let mut all: Vec<T::Expr> = fixed.iter().map(|arg| arg.build(target, cx, rest)).collect();
                    if prim.takes(all.len() + count) {
                        for arg in cx.rest.iter_mut().flatten() {
                            all.push(arg.take(target));
                        }
                        target.line(*line);
                        target.prim(*prim, all)
                    } else {
                        all.push(cx.list.as_mut().expect("the rest's list is made when it's used").take(target));
                        target.line(*line);
                        target.apply(*prim, all)
                    }
                }
                _ => {
                    let args = args.iter().map(|arg| arg.build(target, cx, rest)).collect();
                    target.line(*line);
                    target.apply(*prim, args)
                }
            },
        }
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
    /// Attempted to mutate an immutable definition, such as a keyword procedure or a struct type descriptor.
    Immutable,
    /// A required module could not be found.
    Resolve,
    /// Requested identifier is not exported by the required module.
    NotProvided,
    /// Supertype in a struct declaration cannot be extended.
    Supertype,
    /// Struct type could not be created (e.g. too many fields).
    Struct,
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
enum Provided<'gc> {
    /// Exports a module variable slot.
    Variable(u32),
    /// Exports the struct type descriptor for pattern matching only, omitting its constructor.
    Matching(u32),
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

    fn name(&self, var: Var) -> Option<Value<'gc>> {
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

/// Top-level form referencing module bindings by name via [`Core::Global`], resolved by the compiler.
///
/// Build a module from items either all at once via [`Description::build`], or incrementally on a
/// [`ModuleBuilder`] (required when mixing forms from multiple front ends):
///
/// ```text
/// for each form:  builder.declare(mc, resolver, index, &item)
/// builder.provide_items(mc)
/// builder.start(mc)
/// builder.settle(the expressions of all items)   // optional; enables frozen-table folding
/// for each form:  builder.compile_item(mc, index, item)
/// builder.finish(mc)
/// ```
pub enum Item<'gc> {
    /// Variable definition `(name_symbol, name_span, value)`.
    Define(Value<'gc>, SyntaxSpan<'gc>, Core<'gc>),
    /// Struct type declaration defining its type descriptor, constructors, predicate, accessors, and mutators.
    Struct(structs::Form<'gc>),
    /// Enum declaration (see [Enums](structs#enums)).
    Enum(structs::Enum<'gc>),
    /// Top-level expression evaluated for its effects.
    Expr(Core<'gc>),
    /// Module imports.
    Require(Vec<Require<'gc>>),
    /// Module exports (may reference names defined by later forms).
    Provide(Vec<Provide<'gc>>),
}

impl<'gc> Item<'gc> {
    /// Returns the item's expression, or `None` for declarations without a `Core` body.
    pub fn core(&self) -> Option<&Core<'gc>> {
        match self {
            Item::Define(_, _, core) | Item::Expr(core) => Some(core),
            Item::Struct(_) | Item::Enum(_) | Item::Require(_) | Item::Provide(_) => None,
        }
    }
}

/// One entry of [`Item::Require`].
pub struct Require<'gc> {
    pub spec: RequireSpec<SyntaxSpan<'gc>>,
    pub span: SyntaxSpan<'gc>,
}

/// One entry of [`Item::Provide`], each carrying its source `span`.
#[derive(Clone)]
pub enum Provide<'gc> {
    /// Exports module binding `name` under public name `external`.
    Variable { name: Value<'gc>, external: String, span: SyntaxSpan<'gc> },
    /// Exports all non-private variables and macros defined by the module.
    AllDefined(SyntaxSpan<'gc>),
    /// Exports all non-private variables defined by the module (excluding macros).
    AllVariables(SyntaxSpan<'gc>),
    /// Re-exports all bindings imported from `module` under their local names.
    AllFrom { module: String, span: SyntaxSpan<'gc> },
    /// Exports all bindings of struct `name` (omitting constructors and exporting match-only if `constructors` is false).
    Struct { name: Value<'gc>, constructors: bool, span: SyntaxSpan<'gc> },
    /// Exports all bindings of enum `name` and its variants.
    Enum { name: Value<'gc>, span: SyntaxSpan<'gc> },
}

/// Self-contained module description lowered from top-level [`Item`]s; see [`Description::build`].
pub struct Description<'gc> {
    /// Module name symbol.
    pub name: Value<'gc>,
    /// Allocator used for local variables and lambda IDs in `items`.
    pub locals: Locals<'gc>,
    pub items: Vec<Item<'gc>>,
}

/// An error from [`Description::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError<'gc> {
    /// A definition, struct declaration, `require` or `provide` is invalid. The span covers the name at fault.
    Declare(ModuleError, SyntaxSpan<'gc>),
    Compile(CompileError),
}

impl From<CompileError> for BuildError<'_> {
    fn from(error: CompileError) -> Self {
        Self::Compile(error)
    }
}

impl<'gc> From<(ModuleError, SyntaxSpan<'gc>)> for BuildError<'gc> {
    fn from((error, span): (ModuleError, SyntaxSpan<'gc>)) -> Self {
        Self::Declare(error, span)
    }
}

impl<'gc> Description<'gc> {
    /// Compiles all items into a [`Loaded`] module and ordered initialization thunks.
    pub fn build(self, mc: &Mutation<'gc>, resolver: &mut dyn Resolver<'gc>, backend: &'static dyn Backend) -> Result<Loaded<'gc>, BuildError<'gc>> {
        let mut builder = ModuleBuilder::new(self.name, backend);
        builder.locals = self.locals;
        fn index(position: usize) -> Result<u32, CompileError> {
            u32::try_from(position).map_err(|_| CompileError::OutOfMemory)
        }
        for (i, item) in self.items.iter().enumerate() {
            builder.declare(mc, resolver, index(i)?, item)?;
        }
        builder.provide_items(mc)?;
        builder.start(mc).map_err(CompileError::from)?;
        builder.settle(self.items.iter().filter_map(Item::core));
        let mut thunks = Vec::with_capacity(self.items.len());
        for (i, item) in self.items.into_iter().enumerate() {
            thunks.extend(builder.compile_item(mc, index(i)?, item)?);
        }
        let module = builder.finish(mc).map_err(CompileError::from)?;
        Ok(Loaded { module, thunks, warnings: Vec::new() })
    }
}

/// Per-form compilation context used during lowering to resolve module bindings, struct procedures, and keyword procedures.
pub struct Unit<'b, 'gc> {
    builder: &'b ModuleBuilder<'gc>,
    form: u32,
    defining: Option<u32>,
    /// The variables whose procedures get templates, if the form stores a lambda in them.
    templates: Vec<u32>,
    /// Slots assigned via [`Core::SetGlobal`] in this form, merged into the builder after compilation.
    assigned: RefCell<Vec<u32>>,
    /// Frozen constant tables defined by this form, merged into the builder after compilation.
    frozen: RefCell<Vec<(u32, FrozenTable<'gc>)>>,
}

impl<'b, 'gc> Unit<'b, 'gc> {
    /// Returns the enclosing [`ModuleBuilder`].
    pub(crate) fn builder(&self) -> &'b ModuleBuilder<'gc> {
        self.builder
    }

    /// Returns the intrinsic groups of the machine that runs the module.
    pub fn groups(&self) -> Groups {
        self.builder.callable().groups
    }


    /// Returns `(core_place, call_shape)` if `slot` is a keyword procedure of this module.
    pub(crate) fn keyword_core(&self, slot: u32) -> Option<(Place, &CallShape<'gc>)> {
        let (core, shape) = self.builder.keyword_def(slot)?;
        Some((self.builder.place(core, self.form, self.defining), shape))
    }

    /// Returns `(core_slot, core_place, call_shape)` for keyword procedure `slot`, or `None` if not declared as one.
    pub(crate) fn keyword_definition(&self, slot: u32) -> Option<(u32, Place, &CallShape<'gc>)> {
        let (core, shape) = self.builder.keyword_def(slot)?;
        Some((core, self.builder.place(core, self.form, self.defining), shape))
    }

    /// Returns the symbol name of local variable `var`, if named.
    pub(crate) fn local_name(&self, var: Var) -> Option<Value<'gc>> {
        self.builder.locals.name(var)
    }

    /// Returns the module-level binding of `name`: a local slot or an import.
    pub(crate) fn binding(&self, name: Value<'gc>) -> Option<Binding<'gc>> {
        self.builder.binding(name)
    }

    /// Returns the compile-time constant for `slot` if initialized before this form (e.g. a struct type or unit variant).
    pub(crate) fn constant(&self, slot: u32) -> Option<Value<'gc>> {
        self.builder.constant(slot, self.form)
    }

    /// Returns the [`Place`] for accessing `slot` in this form (unchecked if already defined).
    pub(crate) fn place(&self, slot: u32) -> Place {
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

    /// Returns `(template, guard_closure)` for inlining a same-module call to `slot` with `args` arguments.
    ///
    /// Returns `None` if `slot` is mutated, not yet defined, lacks a traceback-complete template (see
    /// [`Inline::of_function`]), or cannot be guarded. `guard_closure` is `None` once all module
    /// assignments are settled, and `Some(closure)` otherwise so the inlined call can verify identity.
    pub(crate) fn own_inline(&self, slot: u32, args: usize) -> Option<(&Inline, Option<Value<'gc>>)> {
        let builder = self.builder;
        if builder.assigned.contains(&slot) || builder.defined_by.get(slot as usize).is_none_or(|&form| form >= self.form) {
            return None;
        }
        let closure = builder.own_inlines.get(&slot)?;
        let inline = builder.inlines.get(&slot).filter(|inline| inline.inlines(args) && !inline.unfolds())?;
        // A variable that no program can assign holds the procedure that the template was made from.
        if builder.settled || builder.struct_slots.contains(&slot) {
            return Some((inline, None));
        }
        Some((inline, Some((*closure)?)))
    }

    /// Records that the form assigns variable `slot`. Returns `false` if the variable is immutable.
    pub(crate) fn assign(&self, slot: u32) -> bool {
        let assignable = self.builder.assignable(slot);
        if assignable {
            self.assigned.borrow_mut().push(slot);
        }
        assignable
    }

    /// Returns the variables whose procedures get templates, if the form stores a lambda in them.
    pub(crate) fn templates(&self) -> &[u32] {
        &self.templates
    }

    /// Returns the inline expansion for struct procedure `slot` if it accepts `args` arguments.
    pub(crate) fn struct_call(&self, slot: u32, args: usize) -> Option<Call<'gc>> {
        self.builder.struct_call(slot, self.form).filter(|call| call.takes(args))
    }
}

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
pub struct ModuleBuilder<'gc> {
    name: Value<'gc>,
    /// Enabled intrinsic groups (see [`ModuleBuilder::set_callable`]).
    callable: Callable,
    backend: &'static dyn Backend,
    /// Printer definition for interpolated strings, if configured.
    printer: Option<&'static PrinterDef>,
    /// Lazily allocated [`Printer`](ragwort_vm_core::objects::Printer) shared by this module's interpolated strings.
    printer_object: Option<Value<'gc>>,
    /// Lazily allocated module ownership token (see [`ModuleBuilder::owner`]).
    owner: Option<Value<'gc>>,
    /// Names of module variables and the index of the top-level form that defines each.
    names: Vec<Value<'gc>>,
    defined_by: Vec<u32>,
    /// Top-level bindings declared by definitions and explicit imports, as well as fallback implicit imports shadowed by them.
    bindings: HashMap<u64, Binding<'gc>>,
    implicit: HashMap<u64, Import<'gc>>,
    /// Implicitly required modules.
    implicit_modules: Vec<Gc<'gc, Module>>,
    /// Bindings from each explicit `require`, keyed by the written module name.
    required: Vec<(Box<str>, Vec<Required<'gc>>)>,
    exports: Vec<(Box<str>, Provided<'gc>)>,
    assigned: HashSet<u32>,
    inlines: HashMap<u32, Inline>,
    /// Maps keyword procedure slots to their underlying core implementation slot and keyword call shape.
    cores: HashMap<u32, (u32, CallShape<'gc>)>,
    /// Maps struct type descriptor slots to their type object and member slots, and maps constructor slots to their struct definitions.
    kinds: HashMap<u32, (Value<'gc>, Vec<(u32, Member)>)>,
    structs: HashMap<u32, StructDef>,
    /// The slots of the bindings that struct and enum forms define. A program cannot assign them.
    struct_slots: HashSet<u32>,
    /// The code that names the predicate of an inherited field of another module's type, by the slot of the subtype's constructor
    /// and the field's index. See [`ModuleBuilder::set_inherited_check`].
    field_codes: HashMap<(u32, usize), Core<'gc>>,
    /// Maps struct procedure slots to their inline templates and associated struct type objects.
    procedures: HashMap<u32, (Inline, Value<'gc>)>,
    /// Maps unit variant slots to their singleton instances.
    units: HashMap<u32, Value<'gc>>,
    /// Maps enum type slots to their variant slots in declaration order.
    enums: HashMap<u32, Vec<u32>>,
    /// Declared struct/enum items keyed by form index, removed when compiled.
    declared: HashMap<u32, Declared>,
    /// Pending exports from declared [`Item::Provide`]s, applied by [`ModuleBuilder::provide_items`].
    provides: Vec<Provide<'gc>>,
    /// Suppressed export names and whether each matched an export (see [`ModuleBuilder::except`]).
    excepted: Vec<(Box<str>, bool)>,
    /// Named macros keyed by symbol bits -> `(transformer_slot, language_tag)`.
    macros: HashMap<u64, (u32, u8)>,
    /// Unnamed macros keyed by `transformer_slot` -> `language_tag`.
    private_macros: HashMap<u32, u8>,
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
    /// Same-module inlineable procedure slots mapped to their known closure value, if any (see [`Unit::own_inline`]).
    own_inlines: HashMap<u32, Option<Value<'gc>>>,
    /// The variables whose procedures the next form compiled with [`ModuleBuilder::compile`] gives templates, besides the one that
    /// a definition defines. See [`ModuleBuilder::template_for`].
    pending_templates: Vec<u32>,
}

/// Inline metadata collected when compiling a procedure definition (see [`Unit::own_inline`]).
pub(crate) struct Defined<'gc> {
    /// The variable that the procedure is stored in.
    pub(crate) slot: u32,
    pub(crate) inline: Inline,
    /// True if `inline` preserves all traceback entries of the procedure body (see [`Inline::of_function`]).
    pub(crate) whole: bool,
    /// Pre-built closure stored in the variable, if constructed at compile time.
    pub(crate) closure: Option<Value<'gc>>,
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

impl<'gc> ModuleBuilder<'gc> {
    /// Creates a new `ModuleBuilder` for a module named `name`.
    pub fn new(name: Value<'gc>, backend: &'static dyn Backend) -> Self {
        Self {
            name,
            callable: Callable::default(),
            backend,
            printer: None,
            printer_object: None,
            names: Vec::new(),
            defined_by: Vec::new(),
            bindings: HashMap::default(),
            implicit: HashMap::default(),
            implicit_modules: Vec::new(),
            required: Vec::new(),
            exports: Vec::new(),
            assigned: HashSet::default(),
            inlines: HashMap::default(),
            cores: HashMap::default(),
            kinds: HashMap::default(),
            structs: HashMap::default(),
            struct_slots: HashSet::default(),
            field_codes: HashMap::default(),
            procedures: HashMap::default(),
            units: HashMap::default(),
            enums: HashMap::default(),
            declared: HashMap::default(),
            provides: Vec::new(),
            excepted: Vec::new(),
            macros: HashMap::default(),
            private_macros: HashMap::default(),
            presets: Vec::new(),
            macro_refs: HashMap::default(),
            holders: Vec::new(),
            referenced: Vec::new(),
            referenced_slots: Vec::new(),
            compile_vars: HashMap::default(),
            compile_refs: Vec::new(),
            locals: Locals::default(),
            module: None,
            owner: None,
            settled: false,
            frozen_tables: HashMap::default(),
            own_inlines: HashMap::default(),
            pending_templates: Vec::new(),
        }
    }

    /// Records all [`Core::SetGlobal`] assignments in uncompiled `forms` and marks module assignments as complete.
    ///
    /// Once settled, immutable [`FrozenTable`] variables can be constant-folded and same-module inlined calls
    /// need no runtime identity guard. Drivers with all forms upfront call this before compiling; streaming
    /// drivers defer only forms where [`ModuleBuilder::reads_frozen_table`] is true, then call `settle` before
    /// compiling those deferred forms.
    pub fn settle<'c>(&mut self, forms: impl IntoIterator<Item = &'c Core<'gc>>)
    where
        'gc: 'c,
    {
        let mut names = Vec::new();
        for core in forms {
            core.assigned_names(&mut names);
        }
        for name in names {
            // Skip immutable variables; compiling the assignment itself will report the error.
            if let Some(Binding::Slot(slot)) = self.binding(name)
                && self.assignable(slot)
            {
                self.assigned.insert(slot);
            }
        }
        self.settled = true;
    }

    /// Returns whether `core` references any variable defined as a frozen constant table, signaling
    /// streaming drivers to defer compiling it until [`ModuleBuilder::settle`].
    pub fn reads_frozen_table(&self, core: &Core<'gc>) -> bool {
        if self.frozen_tables.is_empty() {
            return false;
        }
        let mut todo = vec![core];
        while let Some(core) = todo.pop() {
            let slot = match core {
                Core::Ref(Place::Slot { slot, .. }) => Some(*slot),
                Core::Global(name, _) => match self.binding(*name) {
                    Some(Binding::Slot(slot)) => Some(slot),
                    _ => None,
                },
                _ => None,
            };
            if slot.is_some_and(|slot| self.frozen_tables.contains_key(&slot)) {
                return true;
            }
            core.parts(&mut todo);
        }
        false
    }

    pub fn name(&self) -> Value<'gc> {
        self.name
    }

    /// Sets the intrinsic groups visible via `rg/intr` and installed in the target VM.
    pub fn set_callable(&mut self, callable: Callable) {
        self.callable = callable;
    }

    /// Returns the module's [`Callable`] intrinsic configuration.
    pub fn callable(&self) -> Callable {
        self.callable
    }

    /// Sets the printer for interpolated strings (`None` requires all interpolated values to be strings).
    pub fn set_printer(&mut self, printer: Option<&'static PrinterDef>) {
        self.printer = printer;
    }

    /// Returns the module's lazily allocated [`Printer`](ragwort_vm_core::objects::Printer) object, or `#f` if none is configured.
    pub fn printer(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        let Some(printer) = self.printer else { return Ok(Value::FALSE) };
        if let Some(object) = self.printer_object {
            return Ok(object);
        }
        let object = ragwort_vm_core::printer::new(mc, printer)?;
        self.printer_object = Some(object);
        Ok(object)
    }

    /// Returns this module's unique ownership token (lazily allocated), used by struct types and `dot-ref`
    /// to restrict private field access to the defining module.
    pub fn owner(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        if let Some(owner) = self.owner {
            return Ok(owner);
        }
        let owner = ragwort_types::vector::Vectors::new(mc).make(1, Value::FALSE)?.value(mc);
        self.owner = Some(owner);
        Ok(owner)
    }

    /// Returns the allocator of local variables and lambda IDs for this module.
    pub fn locals(&mut self) -> &mut Locals<'gc> {
        &mut self.locals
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
            Some((_, required)) => required.extend(names),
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
        let holder = self.define_private(self.name, 0)?;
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

    /// Exports all identifiers of the struct associated with `constructor`.
    ///
    /// When `constructors` is false (or the struct has any private field), constructors are omitted
    /// and the struct name is exported match-only ([`StructDef::match_only`]). Private field accessors
    /// and mutators are omitted (though they may still be exported explicitly by name).
    pub fn provide_struct(&mut self, mc: &Mutation<'gc>, constructor: u32, constructors: bool) -> Result<(), ModuleError> {
        let def = self.structs.get(&constructor).ok_or(ModuleError::NotDefined)?;
        let private: Vec<bool> = def.fields.iter().map(|field| field.private).collect();
        let constructors = constructors && !private.contains(&true);
        let members = self.kinds.get(&def.kind).ok_or(ModuleError::NotDefined)?.1.clone();
        let strings = Strings::new(mc);
        for (slot, member) in members {
            if let Member::Ref(position) | Member::Set(position) = member
                && private.get(position as usize).copied().unwrap_or(false)
            {
                continue;
            }
            let symbol = Symbol::of(self.names[slot as usize]).expect("variables are named by symbols");
            let external: String = chars(&strings, symbol.name(mc)).collect();
            if constructors || member != Member::Make {
                self.provide_as(&external, Provided::Variable(slot))?;
            } else if slot == constructor {
                self.provide_as(&external, Provided::Matching(slot))?;
            }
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
            let external: String = chars(&strings, symbol.name(mc)).collect();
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
            let external: String = chars(&strings, symbol.name(mc)).collect();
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
        let module = ragwort_vm_core::module::new(mc, self.name, &self.names)?;
        for &(held, holder) in &self.holders {
            module.items(mc).set(mc, holder as usize, Value::object(mc, held));
        }
        self.module = Some(module);
        Ok(module)
    }

    /// Returns the [`Place`] for accessing variable `slot` within top-level form `form`, optionally within the initializing lambda `defining`.
    /// Emits an unchecked access if the slot is guaranteed to have already been defined.
    /// Makes the next form compiled with [`ModuleBuilder::compile`] give the procedure that it stores in `slot` a template, as a
    /// definition gives its procedure one. A struct form calls it for its procedures.
    pub fn template_for(&mut self, slot: u32) {
        self.pending_templates.push(slot);
    }

    pub fn place(&self, slot: u32, form: u32, defining: Option<u32>) -> Place {
        let defined = self.defined_by.get(slot as usize).is_some_and(|&by| by < form) || defining == Some(slot);
        Place::Slot { slot, checked: !defined }
    }

    /// Registers `procedure` as a keyword procedure with shape `shape` implemented by underlying core procedure `core`, allowing language front ends to bypass wrapper dispatch when keywords match.
    pub fn keyword_core(&mut self, procedure: u32, core: u32, shape: CallShape<'gc>) {
        self.cores.insert(procedure, (core, shape));
    }

    /// Retrieves the core procedure slot and call shape for keyword procedure `slot`, if registered.
    pub fn keyword_def(&self, slot: u32) -> Option<(u32, &CallShape<'gc>)> {
        self.cores.get(&slot).map(|(core, shape)| (*core, shape))
    }

    /// Registers struct type metadata: associates type descriptor slot `def.kind` with runtime object `kind` and member slots `members`, and associates constructor slot `constructor` with `def`.
    pub fn define_struct(&mut self, constructor: u32, def: StructDef, kind: Value<'gc>, members: Vec<(u32, Member)>) {
        self.struct_slots.extend(members.iter().map(|&(slot, _)| slot));
        self.kinds.insert(def.kind, (kind, members));
        self.structs.insert(constructor, def);
    }

    /// Records that variable `holder` holds the predicate of field `index` of the struct with the constructor in `constructor`. See
    /// [`Field::holder`].
    pub fn set_field_holder(&mut self, constructor: u32, index: usize, holder: u32) {
        if let Some(field) = self.structs.get_mut(&constructor).and_then(|def| def.fields.get_mut(index)) {
            field.holder = Some(holder);
        }
    }

    /// Returns the variable that holds the predicate of field `index` of the struct type `kind`, if a type of this module declares
    /// the field and its form is compiled.
    pub fn field_holder(&self, mc: &Mutation<'gc>, kind: Value<'gc>, index: usize) -> Option<u32> {
        let declaring = Value::object(mc, ragwort_vm_core::structs::declaring(mc, ragwort_vm_core::structs::type_of(mc, kind).ok()?, index));
        let slot = self.constant_slot(declaring)?;
        let def = self.structs.values().find(|def| def.kind == slot)?;
        def.fields.get(index)?.holder
    }

    /// Records `code`, which names the predicate of field `index` of the struct with the constructor in `constructor`, a field that
    /// the struct inherits from another module's type.
    pub fn set_inherited_check(&mut self, constructor: u32, index: usize, code: Core<'gc>) {
        self.field_codes.insert((constructor, index), code);
    }

    /// Returns the code recorded by [`ModuleBuilder::set_inherited_check`].
    pub fn inherited_check(&self, constructor: u32, index: usize) -> Option<Core<'gc>> {
        self.field_codes.get(&(constructor, index)).cloned()
    }

    /// Makes variable `slot` one that no program can assign, as the variables of a struct form are. A call of a procedure in it is
    /// then inlined without checking that the variable still holds it.
    pub fn fix(&mut self, slot: u32) {
        self.struct_slots.insert(slot);
    }

    /// Returns the template of the procedure that an earlier form defined in `slot`, if it has one and nothing assigns the slot.
    pub fn inline_of(&self, slot: u32) -> Option<&Inline> {
        self.inlines.get(&slot).filter(|_| !self.assigned.contains(&slot))
    }

    /// Registers `slot` as an accessor or constructor for struct type `kind` with inlining template `inline`.
    pub fn struct_procedure(&mut self, slot: u32, inline: Inline, kind: Value<'gc>) {
        self.procedures.insert(slot, (inline, kind));
    }

    /// Registers `unit` as the singleton instance of a unit variant in `slot`.
    pub fn define_unit(&mut self, slot: u32, unit: Value<'gc>) {
        self.units.insert(slot, unit);
    }

    /// Returns the immutable slot holding `value` if it is a struct type descriptor or unit variant of this module.
    pub(crate) fn constant_slot(&self, value: Value<'gc>) -> Option<u32> {
        let kind = self.kinds.iter().find(|&(_, &(kind, _))| kind == value).map(|(&slot, _)| slot);
        kind.or_else(|| self.units.iter().find(|&(_, &unit)| unit == value).map(|(&slot, _)| slot))
    }

    /// Returns the unit variant singleton stored in `slot`, if any.
    pub fn unit(&self, slot: u32) -> Option<Value<'gc>> {
        self.units.get(&slot).copied()
    }

    /// Associates enum type slot `kind` with its variant slots.
    pub fn define_enum(&mut self, kind: u32, variants: Vec<u32>) {
        self.enums.insert(kind, variants);
    }

    /// Exports all bindings of enum `kind` and its variants.
    pub fn provide_enum(&mut self, mc: &Mutation<'gc>, kind: u32) -> Result<(), ModuleError> {
        let variants = self.enums.get(&kind).ok_or(ModuleError::NotDefined)?.clone();
        self.provide_struct(mc, kind, true)?;
        for variant in variants {
            self.provide_struct(mc, variant, true)?;
        }
        Ok(())
    }

    /// Retrieves the struct definition and runtime type object associated with constructor slot `slot`.
    pub fn struct_def(&self, slot: u32) -> Option<(&StructDef, Value<'gc>)> {
        let def = self.structs.get(&slot)?;
        Some((def, self.kinds.get(&def.kind)?.0))
    }

    /// Generates a struct procedure call for `slot` within form `form`, checking for slot initialization if the defining form has not yet executed.
    fn struct_call(&self, slot: u32, form: u32) -> Option<Call<'gc>> {
        let (inline, kind) = self.procedures.get(&slot)?;
        let defined = self.defined_by.get(slot as usize).is_some_and(|&by| by < form);
        let check = if !defined {
            Some(Place::Slot { slot, checked: true })
        } else {
            None
        };
        Some(Call::new(inline.clone(), *kind, check))
    }

    /// Returns the constant value of variable `slot` in form `form` if it has already been initialized (such as a struct type descriptor defined in an earlier form).
    pub fn constant(&self, slot: u32, form: u32) -> Option<Value<'gc>> {
        let value = match self.kinds.get(&slot) {
            Some(&(kind, _)) => kind,
            None => *self.units.get(&slot)?,
        };
        if self.defined_by.get(slot as usize).is_some_and(|&by| by < form) {
            Some(value)
        } else {
            None
        }
    }

    /// Marks variable `slot` as mutated. Returns an error if the variable is immutable: a keyword procedure, or a binding of a struct declaration.
    pub fn assign(&mut self, slot: u32) -> Result<(), ModuleError> {
        if !self.assignable(slot) {
            return Err(ModuleError::Immutable);
        }
        self.assigned.insert(slot);
        Ok(())
    }

    /// Returns `true` if `slot` is mutable (not a keyword procedure or struct binding).
    fn assignable(&self, slot: u32) -> bool {
        !(self.cores.contains_key(&slot) || self.procedures.contains_key(&slot) || self.kinds.contains_key(&slot) || self.units.contains_key(&slot) || self.struct_slots.contains(&slot))
    }

    /// Declares bindings, requires, structs, enums, and pending provides for top-level form `form` (must run before [`ModuleBuilder::start`]).
    /// Keyword-parameter lambda definitions also register their core slot for direct dispatch.
    pub fn declare(&mut self, mc: &Mutation<'gc>, resolver: &mut dyn Resolver<'gc>, form: u32, item: &Item<'gc>) -> Result<(), (ModuleError, SyntaxSpan<'gc>)> {
        match item {
            Item::Expr(_) => {}
            Item::Require(requires) => {
                for require in requires {
                    let parts = require.spec.imports(mc, resolver, self.name).map_err(|error| match error {
                        SpecError::Resolve(span) => (ModuleError::Resolve, span),
                        SpecError::NotProvided(span) => (ModuleError::NotProvided, span),
                    })?;
                    let symbols = Symbols::of_arena(mc).map_err(|error| (error.into(), require.span))?;
                    for (module, imports) in parts {
                        self.require(mc, symbols, &module, imports).map_err(|error| (error, require.span))?;
                    }
                }
            }
            // Exports are applied later, because a later form may define the provided name.
            Item::Provide(provides) => self.provides.extend(provides.iter().cloned()),
            Item::Struct(declaration) => {
                let declared = Declared::of_form(mc, self, form, declaration)?;
                self.declared.insert(form, declared);
            }
            Item::Enum(declaration) => {
                let declared = Declared::of_enum(mc, self, form, declaration)?;
                self.declared.insert(form, declared);
            }
            Item::Define(name, span, value) => {
                let slot = self.define(*name, form).map_err(|error| (error, *span))?;
                if let Core::OptionalLambda(lambda) = value
                    && lambda.params.iter().any(|formal| formal.keyword.is_some())
                {
                    let params: Vec<keyword::Param<'gc>> = lambda.params.iter().map(|formal| keyword::Param { keyword: formal.keyword, optional: formal.default.is_some() }).collect();
                    let core = self.define_private(*name, form).map_err(|error| (error, *span))?;
                    self.keyword_core(slot, core, CallShape::of(mc, &params, lambda.rest.is_some()));
                }
            }
        }
        Ok(())
    }

    /// Applies the exports of all declared [`Item::Provide`]s. Call this after every form is declared. An error is returned with the span of the entry at fault.
    pub fn provide_items(&mut self, mc: &Mutation<'gc>) -> Result<(), (ModuleError, SyntaxSpan<'gc>)> {
        for provide in std::mem::take(&mut self.provides) {
            match provide {
                Provide::Variable { name, external, span } => self.provide(&external, name).map_err(|error| (error, span))?,
                Provide::AllDefined(span) => self.provide_all(mc).map_err(|error| (error, span))?,
                Provide::AllVariables(span) => self.provide_all_variables(mc).map_err(|error| (error, span))?,
                Provide::AllFrom { module, span } => {
                    let symbols = Symbols::of_arena(mc).map_err(|error| (error.into(), span))?;
                    self.provide_all_from(mc, symbols, &module).map_err(|error| (error, span))?;
                }
                Provide::Struct { name, constructors, span } => {
                    let Some(Binding::Slot(constructor)) = self.binding(name) else { return Err((ModuleError::NotDefined, span)) };
                    self.provide_struct(mc, constructor, constructors).map_err(|error| (error, span))?;
                }
                Provide::Enum { name, span } => {
                    let Some(Binding::Slot(kind)) = self.binding(name) else { return Err((ModuleError::NotDefined, span)) };
                    self.provide_enum(mc, kind).map_err(|error| (error, span))?;
                }
            }
        }
        Ok(())
    }

    /// Compiles declared `item` for top-level form `form`, returning `None` for non-executable items (`Require`/`Provide`).
    pub fn compile_item(&mut self, mc: &Mutation<'gc>, form: u32, item: Item<'gc>) -> Result<Option<Value<'gc>>, CompileError> {
        let top = match item {
            Item::Require(_) | Item::Provide(_) => return Ok(None),
            Item::Expr(core) => Form::Expr(core),
            Item::Struct(_) | Item::Enum(_) => {
                let declared = self.declared.remove(&form).expect("a struct item is declared before it is compiled");
                Form::Expr(declared.define(mc, self, Vec::new())?)
            }
            Item::Define(name, span, value) => match self.binding(name) {
                Some(Binding::Slot(slot)) => Form::Define(slot, value),
                _ => return Err(CompileError::Global { kind: GlobalError::Unbound, start: span.start(), end: span.end() }),
            },
        };
        self.compile(mc, form, top).map(Some)
    }

    /// Compiles top-level form `top` at index `form`, returning its initialization thunk and recording inline templates for lambda definitions.
    /// Keyword procedures declared via [`ModuleBuilder::keyword_core`] also initialize their core slot.
    pub fn compile(&mut self, mc: &Mutation<'gc>, form: u32, top: Form<'gc>) -> Result<Value<'gc>, CompileError> {
        // The procedures that the form stores, such as a struct's constructors, get templates.
        let mut templates = std::mem::take(&mut self.pending_templates);
        let alias = match &top {
            Form::Define(slot, value) => self.alias(mc, value).map(|alias| (*slot, alias)),
            Form::Expr(_) => None,
        };
        let (core, defining) = match top {
            Form::Expr(core) => (core, None),
            Form::Define(slot, value) => {
                // For a keyword procedure, the lambda is lowered to the core procedure, and the core has its own slot.
                let procedure = matches!(value, Core::Lambda(_) | Core::OptionalLambda(_) | Core::CaseLambda(_));
                let defined = self.cores.get(&slot).map_or(slot, |&(core, _)| core);
                // A value that is a lambda only once calls in it are inlined, such as `(or/c string? number?)`, gets a template too.
                templates.push(defined);
                let defining = if procedure {
                    Some(defined)
                } else {
                    None
                };
                (Core::Set(Place::Slot { slot, checked: false }, Box::new(value)), defining)
            }
        };
        let unit = Unit { builder: self, form, defining, templates, assigned: RefCell::default(), frozen: RefCell::default() };
        let (thunk, defined) = compile_in(mc, self.module, &core, Some(&unit), self.backend)?;
        let (assigned, frozen) = (unit.assigned.into_inner(), unit.frozen.into_inner());
        self.assigned.extend(assigned);
        self.frozen_tables.extend(frozen);
        for defined in defined {
            self.inlines.insert(defined.slot, defined.inline);
            if defined.whole {
                self.own_inlines.insert(defined.slot, defined.closure);
            }
        }
        if let Some((slot, (inline, closure))) = alias {
            self.inlines.insert(slot, inline);
            self.own_inlines.insert(slot, closure);
        }
        Ok(thunk)
    }

    /// Returns the template and the closure for a definition whose value is `value`, if `value` reads a variable or an import that
    /// holds a procedure with a template: `(define p f)` gets `f`'s template. A template of an import must read no variables of its
    /// module, since a template of this module's reads this module's.
    fn alias(&self, mc: &Mutation<'gc>, value: &Core<'gc>) -> Option<(Inline, Option<Value<'gc>>)> {
        let binding = match value {
            Core::Ref(Place::Slot { slot, .. }) => Binding::Slot(*slot),
            Core::Import(import) => Binding::Import(*import),
            Core::Global(name, _) => self.binding(*name)?,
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
            let export = self.variable(slot);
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
        let inline = if mutable {
            None
        } else {
            self.procedures.get(&slot).map(|(inline, _)| inline).or(self.inlines.get(&slot)).filter(|inline| inline.slots().all(|read| !self.assigned.contains(&read))).cloned()
        };
        Export { slot, mutable, inline, core: None, structure: self.structs.get(&slot).cloned().map(Box::new), transformer: None, for_syntax: false }
    }

    /// Builds an [`Export`] for `slot`, attaching its `core` export if it is an immutable keyword procedure.
    fn variable(&self, slot: u32) -> Export {
        let mut out = self.export(slot);
        if !out.mutable {
            out.core = self.cores.get(&slot).map(|&(core, _)| Box::new(self.export(core)));
        }
        out
    }

    /// Builds a macro [`Export`] for transformer `slot` and `language` tag.
    fn transformer(slot: u32, language: u8) -> Export {
        Export { slot, mutable: false, inline: None, core: None, structure: None, transformer: Some(language), for_syntax: false }
    }

    /// Builds the [`Export`] of the compile-time variable whose box is in `slot`.
    fn compile_time(slot: u32) -> Export {
        Export { slot, mutable: false, inline: None, core: None, structure: None, transformer: None, for_syntax: true }
    }

    /// Returns the name of variable `slot` as text.
    fn text(&self, mc: &Mutation<'gc>, slot: u32) -> String {
        let symbol = Symbol::of(self.names[slot as usize]).expect("variables are named by symbols");
        chars(&Strings::new(mc), symbol.name(mc)).collect()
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
                Provided::Variable(slot) => self.variable(slot),
                Provided::Macro(slot, language) => Self::transformer(slot, language),
                Provided::CompileTime(slot) => Self::compile_time(slot),
                Provided::Forward(import, holder) => {
                    forwards.insert(name.clone(), Forward { holder, name: import.name.into() });
                    continue;
                }
                // Bind the export to the struct type descriptor slot rather than the constructor, restricting use to pattern matching.
                Provided::Matching(constructor) => {
                    let def = self.structs.get(&constructor).expect("a struct's constructor").clone();
                    let mut out = self.export(def.kind);
                    out.structure = Some(Box::new(StructDef { sealed: true, match_only: true, ..def }));
                    out
                }
            };
            exports.insert(name.clone(), out);
        }
        let mut locals: HashMap<Box<str>, Export> = HashMap::default();
        for &(ref external, provided) in &self.exports {
            let slot = match provided {
                Provided::Variable(slot) | Provided::Macro(slot, _) | Provided::CompileTime(slot) => slot,
                Provided::Matching(_) | Provided::Forward(..) => continue,
            };
            let internal = self.text(mc, slot);
            if internal != **external {
                locals.insert(internal.into(), exports[external].clone());
            }
        }
        for &name in &reached.names {
            let (slot, local) = match (self.macros.get(&name.to_bits()), self.bindings.get(&name.to_bits())) {
                (Some(&(slot, language)), _) => (slot, Self::transformer(slot, language)),
                (None, Some(&Binding::Slot(slot))) => (slot, self.variable(slot)),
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
                Some(&language) => Self::transformer(slot, language),
                None => self.variable(slot),
            };
            hidden.insert(slot, (self.text(mc, slot).into(), export));
        }
        let named = self.keep_templates(mc, &exports, &mut hidden);
        ragwort_vm_core::module::set_interface(mc, module, Interface { exports, locals, forwards, hidden, named })?;
        Ok(module)
    }
}
