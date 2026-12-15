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

use std::cell::RefCell;

use crate::hash::{HashMap, HashSet};

use ragwort_common_types::Wire;
use ragwort_common_types::gc::image::{Kind, LoadError};
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::wire::{Malformed, Reader, Writer, mix, shape_of};
use ragwort_common_types::string::{Strings, chars};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::syntax::SyntaxSpan;
use ragwort_common_types::vector::AnyVector;
use ragwort_common_core::objects::{Module, ModuleFields};
use ragwort_common_core::structs::Structs;
use ragwort_common_core::PrinterDef;
use ragwort_common_intrinsics::Intrinsic;

use crate::keyword::{self, CallShape};
use crate::structs::{self, Call, Declared, Member};
use crate::template::{self, Inline};
use crate::{BackendCompile, Callable, CompileError, Core, GlobalError, Place, Prim, Var, compile_in};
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
    /// The export names of the exported variables that kept templates call, by slot (or all exported inlineable
    /// variables when `by_slot` is set, so `cp0` can resolve `module-ref` calls back to their templates).
    named: HashMap<u32, Box<str>>,
    /// Whether importing variables from this module reads them dynamically via `module-ref` (for backends whose
    /// runtime values live outside the compiling arena) while still exposing immutable exports' templates.
    by_slot: bool,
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

    /// Returns whether importing variables from this module reads them dynamically via `module-ref`.
    pub fn by_slot(&self) -> bool {
        self.by_slot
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
        exports.insert(name, read_export(input)?);
    }
    Ok(exports)
}

/// Reads an export. A template that is not well formed is dropped, so an expansion never checks it.
fn read_export(input: &mut Reader<'_>) -> Result<Export, Malformed> {
    let mut export = Export::read(input)?;
    if export.inline.as_ref().is_some_and(|inline| !inline.is_valid()) {
        export.inline = None;
    }
    Ok(export)
}

/// Serializes module exports sorted lexicographically by export name.
impl Wire for Interface {
    const SHAPE: u64 = shape_of("Interface with locals, forwards, hidden, named and by_slot");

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
        self.by_slot.write(out);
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
            hidden.insert(slot, (name, read_export(input)?));
        }
        let mut named = HashMap::default();
        for _ in 0..input.length()? {
            let slot = input.u32()?;
            named.insert(slot, Box::<str>::read(input)?);
        }
        let by_slot = bool::read(input)?;
        Ok(Self { exports, locals, forwards, hidden, named, by_slot })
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

/// The GC image serialization descriptor for frozen module interfaces; see [`ragwort_common_types::gc::image`].
pub const INTERFACE: Kind = Kind { save: save_interface, read: read_interface, shape: SHAPE };

/// Type shape hash for [`Interface`], updated whenever the binary wire format of any interface type changes.
const SHAPE: u64 = {
    let shapes = [Interface::SHAPE, Forward::SHAPE, Export::SHAPE, StructDef::SHAPE, Field::SHAPE, Inline::SHAPE, template::Stored::SHAPE, template::StoredBind::SHAPE, template::StoredFunction::SHAPE, template::StoredClause::SHAPE, template::Line::SHAPE, template::Frame::SHAPE, template::Constant::SHAPE, template::Range::SHAPE, Prim::SHAPE, crate::SlotOp::SHAPE];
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
    Modules(mc).interface(module)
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

    /// Returns the value of the exported variable as it is now. Returns `None` for a macro, a compile-time variable, a struct
    /// name that is exported for `match` only, and a variable that is not defined yet.
    pub fn value(self, mc: &Mutation<'gc>) -> Option<Value<'gc>> {
        let export = self.export;
        if export.transformer.is_some() || export.for_syntax || export.structure.as_deref().is_some_and(|def| def.match_only) {
            return None;
        }
        self.variable(mc, export.slot)
    }

    fn same(self, other: Self) -> bool {
        self.module == other.module && self.export.slot == other.export.slot && self.export.structure == other.export.structure
    }

    /// Emits a reference to the imported binding: either an inlined constant quote for immutable arena-resident slots,
    /// or a dynamic `module-ref` intrinsic for mutable slots and `by_slot` modules.
    pub fn reference(self, mc: &Mutation<'gc>) -> Result<Core<'gc>, Unusable> {
        if self.export.structure.as_deref().is_some_and(|def| def.match_only) {
            return Err(Unusable::MatchOnly);
        }
        let slot = self.export.slot;
        if self.export.mutable || interface(mc, self.module).is_some_and(Interface::by_slot) {
            let index = Value::fixnum(i64::from(slot)).expect("slots are fixnums");
            let read = vec![Core::Quote(Value::object(mc, self.module)), Core::Quote(index)];
            return Ok(Core::Intrinsic(Prim::Intrinsic(Intrinsic::ModuleRef), read, None));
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
        if self.template(mc, args).is_some() {
            Ok(())
        } else {
            self.usable(mc)
        }
    }

    /// Returns the template for a call with `args` arguments, and the procedure that it was made from (when the
    /// defining module's values live in this arena), whose code holds the template's constants. Returns `None` if
    /// the template does not take `args`, or if the template's constants or variables are unavailable (for instance,
    /// a REPL module that stopped partway through, or a `by_slot` template that needs pooled constants).
    pub fn template(self, mc: &Mutation<'gc>, args: usize) -> Option<(&'gc Inline, Option<Value<'gc>>)> {
        let inline = self.export.inline.as_ref().filter(|inline| inline.takes(args))?;
        if interface(mc, self.module).is_some_and(Interface::by_slot) {
            return inline.pool.is_empty().then_some((inline, None));
        }
        let procedure = self.variable(mc, self.export.slot)?;
        if inline.slots().all(|slot| self.variable(mc, slot).is_some()) {
            Some((inline, Some(procedure)))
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
    pub name: Symbol<'gc>,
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
    pub fn build(self, mc: &Mutation<'gc>, resolver: &mut dyn Resolver<'gc>, backend: &dyn BackendCompile) -> Result<Loaded<'gc>, BuildError<'gc>> {
        let mut builder = ModuleBuilder::new(mc, self.name, backend);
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
    builder: &'b ModuleBuilder<'b, 'gc>,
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
    /// Returns the declarations of the host libraries that the module's code calls, in order. See [`Callable`].
    pub fn hosts(&self) -> &'static [&'static [ragwort_common_core::host::HostDef]] {
        self.builder.callable.hosts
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

    /// Returns the name of module variable `slot`, if the module records one.
    pub fn slot_name(&self, mc: &Mutation<'gc>, slot: u32) -> Option<Value<'gc>> {
        let names = AnyVector::of(self.builder.module?.names(mc))?;
        names.get(mc, slot as usize)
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

    /// Returns the template of the module's procedure in variable `slot` for a call with `args` arguments.
    ///
    /// Returns `None` if the variable is assigned or not yet defined, or if its template loses traceback entries. See [`Own`].
    pub fn own_template(&self, slot: u32, args: usize) -> Option<Own<'_, 'gc>> {
        let builder = self.builder;
        if builder.assigned.contains(&slot) || builder.defined_by.get(slot as usize).is_none_or(|&form| form >= self.form) {
            return None;
        }
        let &procedure = builder.own_inlines.get(&slot)?;
        let inline = builder.inlines.get(&slot).filter(|inline| inline.takes(args))?;
        // A variable that no program can assign holds the procedure that the template was made from.
        let guarded = !builder.settled && !builder.struct_slots.contains(&slot);
        if guarded && procedure.is_none() {
            return None;
        }
        Some(Own { inline, procedure, guarded })
    }

    /// Returns the procedure that the template of variable `slot` was made from, if it was made at compile time.
    pub fn own_procedure(&self, slot: u32) -> Option<Value<'gc>> {
        self.builder.own_inlines.get(&slot).copied().flatten()
    }

    /// Returns whether `value` is a procedure that a template of the module was made from. Only a guarded integration compares a
    /// procedure with one (see [`Own::guarded`]).
    pub fn is_own_procedure(&self, value: Value<'gc>) -> bool {
        self.builder.own_inlines.values().any(|&procedure| procedure == Some(value))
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
    pub fn templates(&self) -> &[u32] {
        &self.templates
    }

    /// Returns the inline expansion for struct procedure `slot` if it accepts `args` arguments.
    pub fn struct_call(&self, slot: u32, args: usize) -> Option<Call<'gc>> {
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
pub struct ModuleBuilder<'b, 'gc> {
    name: Symbol<'gc>,
    name_value: Value<'gc>,
    /// What the module's code can call besides the standard primitives (see [`ModuleBuilder::set_callable`]).
    callable: Callable,
    backend: &'b dyn BackendCompile,
    /// Printer definition for interpolated strings, if configured.
    printer: Option<&'static PrinterDef>,
    /// Lazily allocated [`Printer`](ragwort_common_core::objects::Printer) shared by this module's interpolated strings.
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
    /// Boxed, since a module may hold thousands and an `Inline` is large.
    inlines: HashMap<u32, Box<Inline>>,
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
    /// Same-module inlineable procedure slots mapped to their known closure value, if any (see [`Unit::own_template`]).
    own_inlines: HashMap<u32, Option<Value<'gc>>>,
    /// The variables whose procedures the next form compiled with [`ModuleBuilder::compile`] gives templates, besides the one that
    /// a definition defines. See [`ModuleBuilder::template_for`].
    pending_templates: Vec<u32>,
    /// The variables whose procedures get no template. See [`ModuleBuilder::skip_unnamed_templates`].
    unnamed: HashSet<u32>,
}

/// The template of a procedure of the module, for a call (see [`Unit::own_template`]).
pub struct Own<'u, 'gc> {
    pub inline: &'u Inline,
    /// The procedure that the template was made from, if it was made at compile time. Its code holds the template's constants.
    pub procedure: Option<Value<'gc>>,
    /// Whether a program can still assign the variable. An integrated call then runs only if the variable holds `procedure`.
    pub guarded: bool,
}

/// Inline metadata collected when compiling a procedure definition (see [`Unit::own_template`]).
pub(crate) struct Defined<'gc> {
    /// The variable that the procedure is stored in.
    pub(crate) slot: u32,
    pub(crate) inline: Inline,
    /// True if `inline` preserves all traceback entries of the procedure body.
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

impl<'b, 'gc> ModuleBuilder<'b, 'gc> {
    /// Returns the back end that compiles the module's forms.
    pub fn backend(&self) -> &'b dyn BackendCompile {
        self.backend
    }

    /// Creates a new `ModuleBuilder` for a module named `name`.
    pub fn new(mc: &Mutation<'gc>, name: Symbol<'gc>, backend: &'b dyn BackendCompile) -> Self {
        Self {
            name,
            name_value: name.value(mc),
            callable: Callable::NONE,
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
            unnamed: HashSet::default(),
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
        self.name_value
    }

    /// Sets what the module's code can call besides the standard primitives.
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

    /// Returns this module's unique ownership token (lazily allocated), used by struct types and `dot-ref`
    /// to restrict private field access to the defining module.
    pub fn owner(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        if let Some(owner) = self.owner {
            return Ok(owner);
        }
        let owner = ragwort_common_types::vector::Vectors::new(mc).make(1, Value::FALSE)?.value(mc);
        self.owner = Some(owner);
        Ok(owner)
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
            if let Provided::Variable(slot) | Provided::Matching(slot) = *provided {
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

    /// Exports all identifiers of the struct associated with `constructor`.
    ///
    /// When `constructors` is false (or the struct has any private field), constructors are omitted
    /// and the struct name is exported match-only ([`StructDef::match_only`]). Private field accessors
    /// and mutators are omitted (though they may still be exported explicitly by name).
    pub fn provide_struct(&mut self, mc: &Mutation<'gc>, constructor: u32, constructors: bool) -> Result<(), ModuleError> {
        let def = self.structs.get(&constructor).ok_or(ModuleError::NotDefined)?;
        let private: Vec<bool> = def.fields.iter().map(|field| field.private).collect();
        let members = self.kinds.get(&def.kind).ok_or(ModuleError::NotDefined)?.1.clone();
        // An operation that a builtin struct names as its constructor stores the private fields itself.
        let built = members.iter().any(|&(_, member)| matches!(member, Member::Built(_)));
        let constructors = constructors && (built || !private.contains(&true));
        let strings = Strings::new(mc);
        for (slot, member) in members {
            if let Member::Ref(position) | Member::Set(position) = member
                && private.get(position as usize).copied().unwrap_or(false)
            {
                continue;
            }
            let symbol = Symbol::of(self.names[slot as usize]).expect("variables are named by symbols");
            let external: String = chars(&strings, symbol.name(mc)).collect();
            if constructors || !matches!(member, Member::Make | Member::Built(_)) {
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
        let module = Modules(mc).make(self.name, &self.names)?;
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
        let declaring = Value::object(mc, Structs(mc).declaring(Structs(mc).type_of(kind).ok()?, index));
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
        self.inlines.get(&slot).map(|inline| &**inline).filter(|_| !self.assigned.contains(&slot))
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
                    let parts = require.spec.imports(mc, resolver, self.name_value).map_err(|error| match error {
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
                if !self.unnamed.contains(&slot) {
                    templates.push(defined);
                }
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
            self.inlines.insert(defined.slot, Box::new(defined.inline));
            if defined.whole {
                self.own_inlines.insert(defined.slot, defined.closure);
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
                if interface(mc, import.module).is_some_and(Interface::by_slot) {
                    return inline.pool.is_empty().then_some((inline, None));
                }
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
        // A subtype in another module calls the field predicates of its supertype. The constructor's template may not read them,
        // since the calls in it are inlined.
        for def in self.structs.values() {
            todo.extend(def.fields.iter().filter_map(|field| field.holder));
        }
        let mut named = HashMap::default();
        if self.backend.imports_by_slot() {
            for (&slot, &name) in &exported {
                named.insert(slot, name.clone());
            }
        }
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
            self.procedures.get(&slot).map(|(inline, _)| inline).or(self.inlines.get(&slot).map(|inline| &**inline)).filter(|inline| inline.slots().all(|read| !self.assigned.contains(&read))).cloned()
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
        Modules(mc).set_interface(module, Interface { exports, locals, forwards, hidden, named, by_slot: self.backend.imports_by_slot() })?;
        Ok(module)
    }
}
