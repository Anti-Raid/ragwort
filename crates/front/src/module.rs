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
use ragwort_vm::objects::{Module, ModuleFields};
use ragwort_vm::{HostDef, Intrinsic, PrinterDef, Request};

use crate::ir::Sites;
use crate::ir::l0::{Fun, Id, L0, Node, Span};
use crate::keyword::{self, CallShape};
use crate::structs::{self, Call, Declared, Member};
use crate::{Backend, CompileError, Core, GlobalError, Place, Position, Prim, SlotOp, Var, compile_in};

/// Maximum number of AST nodes permitted in the body of an inlined export.
const MAX_INLINE: usize = 48;
/// Maximum number of characters of a string constant that a template holds. See [`Template::Text`].
const MAX_TEXT: usize = 64;
/// Maximum length of a rest-argument list generated during inlining, where each element introduces a nested `cons`.
const MAX_REST: usize = 16;

/// Returns whether a definition named `name` is private: whether its name starts with `%`. `all-defined-out` and `all-var-defined-out` leave
/// out a private definition. The module can still export it by name.
pub fn is_private_name(name: &str) -> bool {
    name.starts_with('%')
}

/// The export table of a compiled module, mapping public export names to their export descriptors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interface {
    exports: HashMap<Box<str>, Export>,
    /// Bindings of the module, keyed by the name that the module itself uses for the binding. The output of an exported macro refers to them. It holds:
    ///
    /// - each binding that the module's syntax refers to and that the module does not export
    /// - each binding that the module exports only under another name
    locals: HashMap<Box<str>, Export>,
    /// The exports that the module passes on from another module, keyed by export name.
    forwards: HashMap<Box<str>, Forward>,
    /// Bindings that the module does not bind by name, keyed by slot: the variables and macros that a macro's output defined. Each entry
    /// is the binding's name and its export. It holds only the bindings that the module's syntax refers to.
    hidden: HashMap<u32, (Box<str>, Export)>,
}

/// An export that a module passes on from another module. `holder` is the slot of the exporting module that holds the other module, and `name` is the
/// name that the other module exports the binding under.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Forward {
    pub holder: u32,
    pub name: Box<str>,
}

impl Interface {
    pub fn get(&self, name: &str) -> Option<&Export> {
        self.exports.get(name)
    }

    /// Returns the binding that the module itself calls `name`, with the name. An identifier that one of the module's macros introduces
    /// refers to such a binding. The binding need not be exported.
    pub fn internal(&self, name: &str) -> Option<(&str, &Export)> {
        self.locals.get_key_value(name).or_else(|| self.exports.get_key_value(name)).map(|(name, export)| (&**name, export))
    }

    /// Returns the binding in `slot` that the module does not bind by name, with its name. An identifier that one of the module's macros introduces
    /// refers to such a binding if another macro's output defined it.
    pub fn hidden(&self, slot: u32) -> Option<(&str, &Export)> {
        self.hidden.get(&slot).map(|(name, export)| (&**name, export))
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
    const SHAPE: u64 = shape_of("Interface with locals, forwards and hidden");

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
        Ok(Self { exports, locals, forwards, hidden })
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
    /// Set if the export is a macro. The slot then holds the macro's transformer, which is not a value that code can refer to. The number is
    /// the tag of the language that the macro's output is in. A module can use the macro if the tag is the tag of the module's own language.
    pub transformer: Option<u8>,
}

/// A field definition within a struct type as exposed to client modules. A private field is read with `p.x` only in the module that
/// declares it.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Field {
    pub name: Box<str>,
    pub mutable: bool,
    pub private: bool,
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
    ragwort_vm::module::interface(mc, module)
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

/// Code that compiles but is likely a mistake. A warning never stops compilation. `span` is the code it is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Warning<'gc> {
    pub kind: WarningKind,
    pub span: SyntaxSpan<'gc>,
}

/// What a [`Warning`] is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WarningKind {
    /// A `match` clause comes after a clause that matches every value, so it never runs.
    UnreachableClause,
    /// A pattern variable's name starts with a capital letter, as a variant's does, but no variant without fields of that name is in
    /// scope. The pattern matches every value. `(var Name)` binds such a variable without the warning.
    CapitalizedVariable,
    /// A `match` names variants of an enum, but it is not checked for missing variants, and it may miss some. Some clause is not a
    /// pattern of the enum's variants, such as a literal or a variant of another enum.
    UncheckedMatch,
}

impl std::fmt::Display for WarningKind {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            WarningKind::UnreachableClause => "this clause never runs: a clause before it matches every value",
            WarningKind::CapitalizedVariable => "this pattern binds a variable that matches every value, but no variant of that name is in scope; write (var Name) to bind a variable on purpose",
            WarningKind::UncheckedMatch => "this match over an enum may miss a variant, and it is not checked: some clause is not a pattern of the enum's variants; add a `_` clause, or use only variant patterns",
        })
    }
}

impl<'gc> Warning<'gc> {
    /// Returns the warning as `name:line:column: warning: message`, where `name` is the name of the source. Without a source or its name, the
    /// place is left out.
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
            return Ok(Core::Intrinsic(Prim::Intrinsic(Intrinsic::ModuleRef), read, None));
        }
        self.variable(mc, slot).map(Core::Quote).ok_or(Unusable::Uninitialized)
    }

    /// Returns an [`Import`] pointing to the underlying core procedure if this import represents a keyword procedure.
    pub fn keyword_core(self) -> Option<Self> {
        Some(Self { module: self.module, export: self.export.core.as_deref()?, name: self.name })
    }

    /// Checks that the import can be used as a value. A front end calls this before it emits [`Core::Import`], so that it can report the error at the right source position.
    pub fn usable(self, mc: &Mutation<'gc>) -> Result<(), Unusable> {
        self.reference(mc).map(|_| ())
    }

    /// Checks that a call of the import with `args` arguments can be compiled. The call is valid if it can be inlined, or if the import is usable as a value.
    pub fn callable(self, mc: &Mutation<'gc>, args: usize) -> Result<(), Unusable> {
        if self.inlined(mc, args).is_some() {
            Ok(())
        } else {
            self.usable(mc)
        }
    }

    /// Returns the inline template for a call of the import with `args` arguments, or `None` if the call cannot be inlined.
    ///
    /// A call is inlined only if all of these hold:
    /// - The export has a template, and the template accepts `args` arguments.
    /// - The procedure's own variable is defined.
    /// - Every module variable that the template reads is defined.
    ///
    /// A variable can be undefined if its module stopped early. This happens in the REPL when an input raises an error partway through.
    pub(crate) fn inlined(self, mc: &Mutation<'gc>, args: usize) -> Option<&'gc Inline> {
        let inline = self.export.inline.as_ref().filter(|inline| !inline.unfolds())?;
        self.expandable(mc, inline, args)
    }

    /// Returns the template of a call of this import with `args` arguments if the call is unfolded before lowering. See [`Inline::unfolds`].
    pub(crate) fn unfolded(self, mc: &Mutation<'gc>, args: usize) -> Option<&'gc Inline> {
        let inline = self.export.inline.as_ref().filter(|inline| inline.unfolds())?;
        self.expandable(mc, inline, args)
    }

    /// Returns `inline` if a call with `args` arguments can be expanded from it now.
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
        // An export that the module passes on is an import of the module that defines the binding.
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

    /// Keeps the imports whose names are in `names` if `listed` is true, and the others if it is false. It does not check that every name is an import.
    fn keep<L>(self, names: &[(String, L)], listed: bool) -> Self {
        Self(self.0.into_iter().filter(|(name, _)| names.iter().any(|(wanted, _)| wanted == name) == listed).collect())
    }

    /// Renames the imports according to `renames`, each an old name, a new name and a location. It does not check that every old name is an import.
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

/// An import specification parsed by a language front end, annotated with source locations `L`.
///
/// A spec is a module's name, a filter around a spec, or a group of specs. It is held as the steps that compute its imports, innermost
/// first. `(prefix-in p: [a (only-in b x)])` is the steps: module `a`, module `b`, only `x`, group of 2, prefix `p:`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RequireSpec<L> {
    pub steps: Vec<RequireStep<L>>,
}

/// One step of a [`RequireSpec`]. The steps work on a stack of import sets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RequireStep<L> {
    /// Pushes the exports of the module with this name.
    Module(String, L),
    /// Replaces the newest sets, as many as the number says, by one set that holds them all.
    Group(usize),
    /// Applies the filter to the newest set.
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
    /// Returns the spec of the module `name` with `filters` around it, innermost first.
    pub fn module(name: String, at: L, filters: Vec<Filter<L>>) -> Self {
        let mut steps = vec![RequireStep::Module(name, at)];
        steps.extend(filters.into_iter().map(RequireStep::Filter));
        Self { steps }
    }

    /// Resolves the modules of the spec with `resolver`, for a requiring module named `from`, and applies the filters. Returns the imports of each
    /// module with the module's name as the spec wrote it. A filter around a group applies to the imports of every module of the group, and
    /// the names that it mentions can come from any of them.
    pub fn imports<'gc>(&self, mc: &Mutation<'gc>, resolver: &mut dyn Resolver<'gc>, from: Value<'gc>) -> Result<Vec<(String, Imports<'gc>)>, SpecError<L>> {
        /// Returns the error for the first of `names` that none of `parts` has.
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

/// Inline expansion template for an exported procedure. Represents a lambda body whose constants are immediate values,
/// and whose variable references are restricted to parameters, local `let` bindings, and immutable module slots whose
/// values can be constant-quoted at inline sites. Inlined bodies invoke intrinsics, requests, or procedure values.
///
/// A template has a clause for each clause of the procedure. A lambda has one. A call is expanded from the first clause that takes its
/// number of arguments, as the procedure would run that clause.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Inline {
    /// The clauses, in the order that a call tries them.
    clauses: Box<[InlineClause]>,
    /// The file that defines the procedure and the line where its definition starts, if known. Error reports show both for calls inlined from this template.
    origin: Option<(Box<str>, u32)>,
    /// The slots of the module variables that the body reads, without duplicates. A call is inlined only while all of them are defined.
    slots: Box<[u32]>,
    /// Whether a body holds local procedures. See [`Inline::unfolds`].
    procedures: bool,
}

/// One clause of an [`Inline`] template.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
struct InlineClause {
    params: u32,
    /// The number of trailing optional parameters that callers may omit, which default to unsupplied values.
    optional: u32,
    rest: bool,
    /// The number of local variables bound in the template body, allocated freshly for each inlined call site.
    locals: u32,
    /// The body, or `None` if the clause cannot be inlined. A call that runs such a clause stays a call.
    body: Option<Template>,
    /// Indicates whether every parameter is referenced exactly once and in evaluation order prior to any other side effects,
    /// allowing argument expressions to be directly substituted without introducing temporary variables.
    linear: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Wire)]
enum Template {
    Param(u32),
    /// References a local variable introduced in the template body, indexed by binding order.
    Local(u32),
    /// A `let` binding form introducing consecutive local variables initialized to the given values around the body.
    Let(u32, Vec<Template>, Box<Template>),
    /// A `letrec` of procedures around the body. Its variables are consecutive locals, from the first field on. Each value is a
    /// [`Template::Procedure`]. The body and the procedures only call the variables.
    Letrec(u32, Vec<Template>, Box<Template>),
    /// A procedure of a [`Template::Letrec`], and only there. It has plain parameters only. They are consecutive locals, from the
    /// first field on, and the second field is their number.
    Procedure(u32, u32, Box<Template>),
    Immediate(Immediate),
    /// A string constant of at most [`MAX_TEXT`] characters. Each expansion makes the string again.
    Text(Box<str>),
    /// A symbol, by its name of at most [`MAX_TEXT`] characters. Each expansion interns the name, which gives the same symbol.
    Symbol(Box<str>),
    /// A keyword, by its name of at most [`MAX_TEXT`] characters, as for [`Template::Symbol`].
    Keyword(Box<str>),
    /// References an immutable slot from the defining module, resolved to a constant quote upon inlining.
    Slot(u32),
    If(Box<[Template; 3]>),
    /// A switch: the index, the arms, and the default last. See [`Core::Switch`].
    Switch(Vec<Template>),
    /// A guard: the body, and the handler. The handler reads the raised value from the local of the first field. The flag says
    /// whether the guard is traced.
    Guard(u32, bool, Box<[Template; 2]>),
    /// Applies a primitive to operands. The last field is the source line of the operation, or 0 if the line is unknown. `Apply` and `Call` have the same field. The line refers to the file named by [`Inline::origin`], and error reports use it.
    Prim(Prim, Vec<Template>, u32),
    Apply(Prim, Vec<Template>, u32),
    /// Invokes the procedure produced by evaluating the first expression with the remaining expressions as arguments.
    Call(Vec<Template>, u32),
}

/// Returns the symbol named `name`, or the keyword if `keyword` is set, from the arena's intern table. Returns `None` if the arena is out
/// of memory. See [`Template::Symbol`].
pub(crate) fn interned<'gc>(mc: &Mutation<'gc>, name: &str, keyword: bool) -> Option<Value<'gc>> {
    let symbols = Symbols::of_arena(mc).ok()?;
    let symbol = symbols.intern_str(&Strings::new(mc), name).ok()?;
    if keyword {
        Some(symbols.keyword(mc, symbol).ok()?.value(mc))
    } else {
        Some(symbol.value(mc))
    }
}

/// A procedure of no arguments that a template does without. See [`Template::thunk`].
enum Thunk<'id> {
    Unused,
    /// The procedure's body, which takes the place of its one call.
    Once(Id<'id>),
}

/// Looks up source lines while a template is being built from a procedure, and what else the building needs to know.
struct Lines<'x, 'id, 'gc> {
    mc: &'x Mutation<'gc>,
    sites: &'x Sites<'gc>,
    /// The source file that defines the procedure. Lines stored in the template refer to this file.
    source: Option<Value<'gc>>,
    /// Whether the body holds code of an inlined call that has a traceback entry. A template keeps no such entry.
    traced: Cell<bool>,
    /// The builder of the module that defines the procedure. A constant that is not immediate is kept as the variable that holds it, if one
    /// of the module's variables always does. See [`ModuleBuilder::constant_slot`].
    builder: Option<&'x ModuleBuilder<'gc>>,
    /// The procedures of no arguments that are called once, each with its body. The call is replaced with the body. See
    /// [`Template::thunk`].
    thunks: RefCell<Vec<(Var, Id<'id>)>>,
}

impl Lines<'_, '_, '_> {
    /// Notes whether the code at `site` belongs to an inlined call that has a traceback entry.
    fn note(&self, site: u32) {
        if self.sites.get(site).is_some_and(|site| site.inlined != 0) {
            self.traced.set(true);
        }
    }

    /// Returns the line of the code at `site`, or 0 if the line is unknown. The line is unknown for code that has no position, and for code from another source: code written by a macro, or code expanded from another procedure's template.
    fn of(&self, site: u32) -> u32 {
        self.known(site).unwrap_or(0)
    }

    /// Returns the line of the code at `site`, or `None` if the line is unknown.
    fn known(&self, site: u32) -> Option<u32> {
        let site = self.sites.get(site).filter(|site| site.inlined == 0 && Some(site.at.source) == self.source)?;
        Some(SyntaxSource::of(site.at.source)?.location(self.mc, site.at.offset)?.line)
    }
}

/// Tracks evaluation events in a template body: either referencing a formal parameter or performing an operation with potential side effects.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Event {
    Param(u32),
    Other,
}

/// Builds the expansion of an inline template. The compiler's first pass implements this trait to build nodes of its tree.
pub(crate) trait Target<'gc> {
    type Expr;

    fn fresh(&mut self) -> Var;
    /// Sets the source line of the next operation. A `line` of 0 means that the line is unknown.
    fn line(&mut self, line: u32);
    fn quote(&mut self, value: Value<'gc>) -> Self::Expr;
    /// Builds a string constant of `text`.
    fn text(&mut self, text: &str) -> Self::Expr;
    /// Builds the symbol named `name`, or the keyword if `keyword` is set. Interning the name gives the symbol or keyword that the
    /// template was made from.
    fn symbol(&mut self, name: &str, keyword: bool) -> Self::Expr;
    fn local(&mut self, var: Var) -> Self::Expr;
    /// Builds a read of module variable `slot`. The variable belongs to the module that defines the template.
    fn slot(&mut self, slot: u32) -> Self::Expr;
    fn bind(&mut self, binds: Vec<(Var, Self::Expr)>, body: Self::Expr) -> Self::Expr;
    fn branch(&mut self, test: Self::Expr, then: Self::Expr, other: Self::Expr) -> Self::Expr;
    /// Builds a switch on `index`. See [`Core::Switch`].
    fn switch(&mut self, index: Self::Expr, arms: Vec<Self::Expr>, other: Self::Expr) -> Self::Expr;
    /// Builds a guard of `body`. The handler reads the raised value from `var`. See [`Core::Guard`].
    fn guard(&mut self, var: Var, traced: bool, body: Self::Expr, handler: Self::Expr) -> Self::Expr;
    fn prim(&mut self, prim: Prim, args: Vec<Self::Expr>) -> Self::Expr;
    fn apply(&mut self, prim: Prim, args: Vec<Self::Expr>) -> Self::Expr;
    fn call(&mut self, procedure: Self::Expr, args: Vec<Self::Expr>) -> Self::Expr;
    /// Builds a `letrec` of procedures around `body`. Each procedure comes with its variable and its parameters.
    fn procedures(&mut self, procedures: Vec<(Var, Vec<Var>, Self::Expr)>, body: Self::Expr) -> Self::Expr;
    /// Returns whether `expr` is a constant. An expansion may copy a constant, but it uses any other argument only once.
    fn is_constant(&self, expr: &Self::Expr) -> bool;
    /// Builds another copy of the constant `expr`.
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
    /// Builds an [`Inline`] template from the lowered lambda `fun`. A clause whose body is too large, or contains a form that a template
    /// cannot hold, gets no body. Returns `None` if no clause has one. `at` is the position of the lambda's definition.
    ///
    /// The template is built after lowering. By then calls of imports are expanded, calls of the module's struct and keyword procedures are resolved, and each default value is a `let` around the body.
    ///
    /// `plain` maps each inlined call of the module's own procedures in the body to the plain call that it stands for. The template keeps
    /// the plain call. See [`Unit::own_inline`].
    ///
    /// The flag returned with the template says whether the template keeps every traceback entry of the body. It does not if the body
    /// holds a call inlined from an import's template that has an entry.
    ///
    /// `builder` is the builder of the module that defines the procedure, if known.
    pub(crate) fn of_function<'id, 'gc>(
        mc: &Mutation<'gc>,
        tree: &L0<'id, 'gc>,
        sites: &Sites<'gc>,
        fun: Fun<'id>,
        at: Option<Position<'gc>>,
        plain: &HashMap<Id<'id>, Id<'id>>,
        builder: Option<&ModuleBuilder<'gc>>,
    ) -> Option<(Self, bool)> {
        let lines = Lines { mc, sites, source: at.map(|at| at.source), traced: Cell::new(false), builder, thunks: RefCell::new(Vec::new()) };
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
        let template = Self::of_clauses(clauses).defined_at(mc, at);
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

    /// Returns whether an inlined call of this template gets no traceback entry of its own. An error in it is reported as part of the caller. Two kinds of template are wrappers:
    ///
    /// - A single built-in operation on parameters and constants. The prelude's thin wrappers around intrinsics have this shape.
    /// - A procedure whose outermost operation raises its argument, such as `error`. The error belongs to the caller.
    pub(crate) fn is_wrapper(&self) -> bool {
        fn simple(part: &Template) -> bool {
            matches!(part, Template::Param(_) | Template::Immediate(_) | Template::Text(_) | Template::Symbol(_) | Template::Keyword(_) | Template::Slot(_))
        }
        let [InlineClause { body: Some(body), .. }] = &self.clauses[..] else { return false };
        match body {
            Template::Prim(Prim::Request(Request::Raise), ..) => true,
            Template::Prim(_, args, _) | Template::Apply(_, args, _) => args.iter().all(simple),
            _ => false,
        }
    }

    /// Returns whether the template of `fun` could be a wrapper. This is cheaper than building it. A wrapper's body is one operation.
    pub(crate) fn may_wrap<'id>(tree: &L0<'id, '_>, fun: Fun<'id>) -> bool {
        tree.single(fun).is_some_and(|clause| matches!(tree[clause.body], Node::Intrinsic(..) | Node::ApplyIntrinsic(..)))
    }

    /// Constructs an [`Inline`] template for a procedure with `params` parameters that delegates directly to `intrinsic` with `operands` (e.g. struct getters/setters/constructors).
    pub fn of_call(intrinsic: Intrinsic, params: u32, operands: &[Operand]) -> Self {
        fn operand(operand: &Operand) -> Template {
            match *operand {
                Operand::Param(param) => Template::Param(param),
                Operand::Slot(slot) => Template::Slot(slot),
                Operand::Index(index) => Template::Immediate(Value::fixnum(i64::from(index)).and_then(Value::immediate).expect("an index is a fixnum")),
            }
        }
        let body = Template::Prim(Prim::Intrinsic(intrinsic), operands.iter().map(operand).collect(), 0);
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
        Self { clauses: clauses.into(), origin: None, slots: slots.into(), procedures }
    }

    /// Returns an iterator over all module slot indices referenced by the inline template.
    pub fn slots(&self) -> impl Iterator<Item = u32> {
        self.slots.iter().copied()
    }

    /// Returns the request that the template applies to its one parameter, if that is all the procedure does. The template of
    /// `call/cc` is such a template.
    pub(crate) fn request(&self) -> Option<Request> {
        let [InlineClause { params: 1, rest: false, body: Some(Template::Prim(Prim::Request(request), args, _)), .. }] = &self.clauses[..] else { return None };
        if matches!(args.as_slice(), [Template::Param(0)]) {
            Some(*request)
        } else {
            None
        }
    }

    /// Returns whether the template holds local procedures, such as a loop. A call of such a template is not inlined while it is
    /// lowered. It is unfolded before, so that a lambda passed to the loop can become part of it. See [`Import::unfolded`].
    pub(crate) fn unfolds(&self) -> bool {
        self.procedures
    }

    /// Returns the clause that a call with `count` arguments runs: the first one that takes them.
    fn clause(&self, count: usize) -> Option<&InlineClause> {
        self.clauses.iter().find(|clause| clause.takes(count))
    }

    pub fn takes(&self, count: usize) -> bool {
        self.clause(count).is_some()
    }

    /// Determines whether a call with `count` arguments can be inlined: the clause that the call runs has a body, and any rest-argument
    /// list that it builds does not exceed `MAX_REST`.
    pub fn inlines(&self, count: usize) -> bool {
        self.clause(count).is_some_and(|clause| clause.inlines(count))
    }

    /// Expands the clause that a call with arguments `args` runs, and builds the result with `target`. The call is one that the template
    /// [`inlines`](Self::inlines).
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

    /// Returns whether a call with `count` arguments that runs this clause can be inlined: the clause has a body, and any rest-argument
    /// list that it builds does not exceed `MAX_REST`.
    fn inlines(&self, count: usize) -> bool {
        let rest = count.saturating_sub(self.params as usize);
        self.body.as_ref().is_some_and(|body| self.takes(count) && (!self.rest || rest <= MAX_REST || !body.uses_list(self.params, rest)))
    }

    /// Expands the clause for a call with arguments `args`, and builds the result with `target`. Extra arguments go to the rest parameter: they are spread into the operation that takes them, or gathered into a list.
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
                    list = target.prim(Prim::Intrinsic(Intrinsic::Cons), vec![item, list]);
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

/// Checks whether the primitive `prim` accepts an argument count of `count`.
fn takes(prim: Prim, count: usize) -> bool {
    match prim {
        Prim::Intrinsic(intrinsic) => intrinsic.arity().is_none_or(|arity| usize::from(arity) == count),
        Prim::Request(request) => request.takes(count),
        Prim::Host(host) => host.takes(count),
        Prim::Slot(op, _) => op.arity() == count,
    }
}

impl Template {
    /// Converts node `id` of `tree` into a `Template`. `params` are the lambda's parameters, and `locals` are the variables bound so far. Returns `None` if the node cannot be part of a template, or if the template would exceed the remaining size budget `left`.
    fn of<'id, 'gc>(tree: &L0<'id, 'gc>, id: Id<'id>, params: &[Var], locals: &mut Vec<Var>, left: &mut usize, lines: &Lines<'_, 'id, 'gc>, plain: &HashMap<Id<'id>, Id<'id>>) -> Option<Self> {
        *left = left.checked_sub(1)?;
        // An inlined call of an own procedure becomes the plain call again. A guarded call holds the procedure's closure, which a template
        // cannot hold. A template also keeps no trace entry for a call inlined into its body.
        if let Some(&call) = plain.get(&id) {
            return Self::of(tree, call, params, locals, left, lines, plain);
        }
        lines.note(tree.site(id));
        // Host functions are transitively propagated into the host table of any requiring module, so they may be safely inlined.
        fn closed(prim: Prim) -> bool {
            !matches!(prim, Prim::Slot(..))
        }
        let line = lines.of(tree.site(id));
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
            _ => return None,
        })
    }

    /// Looks at `value`, a procedure of no arguments bound to `var` around `body`. A template holds no procedure, but it can do without
    /// this one in two cases:
    /// - `body` never uses it. The template leaves it out.
    /// - `body` calls it exactly once and uses it in no other way. The template holds the procedure's body in place of the call.
    ///
    /// A `match` makes such procedures, one for each way it goes on when a clause fails. Returns `None` for any other value, and without
    /// looking at more than `left` nodes, since a template bigger than that is not built.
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

    /// Returns the body of the procedure that `function` names, if `function` refers to a procedure found by [`Template::thunk`].
    fn thunk_body<'id>(tree: &L0<'id, '_>, function: Id<'id>, lines: &Lines<'_, 'id, '_>) -> Option<Id<'id>> {
        let Node::Ref(var) = tree[function] else { return None };
        lines.thunks.borrow().iter().find(|&&(thunk, _)| thunk == var).map(|&(_, body)| body)
    }

    /// Returns the name of `symbol`, or `None` if it is longer than [`MAX_TEXT`] characters.
    fn name<'gc>(mc: &Mutation<'gc>, symbol: Symbol<'gc>) -> Option<Box<str>> {
        let name: String = chars(&Strings::new(mc), symbol.name(mc)).take(MAX_TEXT + 1).collect();
        if name.chars().count() > MAX_TEXT {
            return None;
        }
        Some(name.into())
    }

    /// Converts each node of `ids` into a `Template`, as [`Template::of`] does. Returns `None` if any of them cannot be converted.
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
            // An argument used in the body is not put there in place of its parameter: the guard would catch a raise in it.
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
            Self::Procedure(_, _, body) => body.has_procedures(),
            Self::If(parts) => parts.iter().any(Self::has_procedures),
            Self::Switch(parts) => parts.iter().any(Self::has_procedures),
            Self::Guard(_, _, parts) => parts.iter().any(Self::has_procedures),
            Self::Prim(_, args, _) | Self::Apply(_, args, _) | Self::Call(args, _) => args.iter().any(Self::has_procedures),
        }
    }

    /// Returns whether the template uses the locals in `bound` only as the procedure of a call.
    fn only_calls(&self, bound: &std::ops::Range<u32>) -> bool {
        match self {
            Self::Local(local) => !bound.contains(local),
            Self::Param(_) | Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Slot(_) => true,
            Self::Let(_, values, body) => values.iter().chain([&**body]).all(|part| part.only_calls(bound)),
            Self::Letrec(_, values, body) => values.iter().chain([&**body]).all(|part| part.only_calls(bound)),
            Self::Procedure(_, _, body) => body.only_calls(bound),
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

    /// Appends all module slot indices referenced by this template to `out`.
    fn slots(&self, out: &mut Vec<u32>) {
        match self {
            Self::Slot(slot) => out.push(*slot),
            Self::Param(_) | Self::Immediate(_) | Self::Text(_) | Self::Symbol(_) | Self::Keyword(_) | Self::Local(_) => {}
            Self::Let(_, values, body) => values.iter().chain([&**body]).for_each(|part| part.slots(out)),
            Self::Letrec(_, values, body) => values.iter().chain([&**body]).for_each(|part| part.slots(out)),
            Self::Procedure(_, _, body) => body.slots(out),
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
            Self::Procedure(_, _, body) => body.list_uses(rest, count),
            Self::If(parts) => of(&parts[..], rest, count),
            Self::Switch(parts) => of(parts, rest, count),
            Self::Guard(_, _, parts) => of(&parts[..], rest, count),
            Self::Prim(_, args, _) | Self::Call(args, _) => of(args, rest, count),
            Self::Apply(prim, args, _) => match args.split_last() {
                Some((Self::Param(param), fixed)) if *param == rest => usize::from(!takes(*prim, fixed.len() + count)) + of(fixed, rest, count),
                _ => of(args, rest, count),
            },
        }
    }

    /// Builds the code this template stands for with `target`, substituting the arguments held in `cx`. `rest` is the index of the rest parameter.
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
                    if takes(*prim, all.len() + count) {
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
    /// A required module does not export a name that the requirement asks for.
    NotProvided,
    /// The supertype named by a struct declaration is not a struct type that can be extended.
    Supertype,
    /// The type of a struct declaration cannot be created, for example because it has too many fields.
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
    /// Exports the macro whose transformer is in the slot. The second field is the tag of the macro's language.
    Macro(u32, u8),
    /// Passes on an import. The second field is the slot that holds the module of the import.
    Forward(Import<'gc>, u32),
}

/// Allocates local variables and lambda IDs for a module. The numbers are unique across the whole module.
///
/// A front end calls [`Locals::named`] for each identifier that it binds. When a `let` or `letrec` binds that variable to a lambda, the lambda takes the variable's name, and error reports show it. The front end does not name procedures itself.
#[derive(Default)]
pub struct Locals<'gc> {
    /// The name of each variable, indexed by variable number. The entry is `#f` for a variable without a name.
    names: Vec<Value<'gc>>,
    lambdas: u32,
}

impl<'gc> Locals<'gc> {
    /// Allocates a variable that has no name in the source.
    pub fn fresh(&mut self) -> Var {
        self.named(Value::FALSE)
    }

    /// Allocates a variable for the identifier `name`, which is a symbol.
    pub fn named(&mut self, name: Value<'gc>) -> Var {
        let var = Var(u32::try_from(self.names.len()).expect("fewer than 2^32 variables"));
        self.names.push(name);
        var
    }

    /// Allocates a lambda ID.
    pub fn lambda(&mut self) -> u32 {
        let id = self.lambdas;
        self.lambdas = self.lambdas.checked_add(1).expect("fewer than 2^32 lambdas");
        id
    }

    fn name(&self, var: Var) -> Option<Value<'gc>> {
        self.names.get(var.0 as usize).copied().filter(|&name| name != Value::FALSE)
    }
}

/// A top-level form whose names are already resolved to slots. [`ModuleBuilder::compile`] compiles it.
pub enum Form<'gc> {
    /// Defines the module variable in the given slot. The expression computes its value.
    Define(u32, Core<'gc>),
    /// An expression evaluated for its effects.
    Expr(Core<'gc>),
}

impl<'gc> Form<'gc> {
    /// Returns the expression of the form.
    pub fn core(&self) -> &Core<'gc> {
        match self {
            Form::Define(_, core) | Form::Expr(core) => core,
        }
    }
}

/// A top-level form that refers to module-level bindings by name. The compiler resolves the names.
///
/// A front end lowers each top-level form to one item. Inside an item, every name that is not a local variable is a [`Core::Global`], so the front end needs no table of the module's bindings.
///
/// There are two ways to build a module from items:
/// - Put all the items in a [`Description`] and call [`Description::build`].
/// - Pass the items to a [`ModuleBuilder`] one at a time, as shown below. A module that mixes forms from several front ends is built this way.
///
/// ```text
/// for each form:  builder.declare(mc, resolver, index, &item)
/// builder.provide_items(mc)
/// builder.start(mc)
/// builder.settle(the expressions of all items)   (optional; see the method)
/// for each form:  builder.compile_item(mc, index, item)
/// builder.finish(mc)
/// ```
pub enum Item<'gc> {
    /// Defines a module variable. The fields are the variable's name (a symbol), the span of the name in the source, and the expression that computes the value.
    Define(Value<'gc>, SyntaxSpan<'gc>, Core<'gc>),
    /// Declares a struct type. This defines module variables for the type, its constructors, its predicate, and its accessors and mutators.
    Struct(structs::Form<'gc>),
    /// Declares an enum: its type and its variants. See [Enums](structs#enums).
    Enum(structs::Enum<'gc>),
    /// An expression evaluated for its effects.
    Expr(Core<'gc>),
    /// Imports bindings from other modules.
    Require(Vec<Require<'gc>>),
    /// Exports module variables. A name may be defined by any form of the module, including a later one.
    Provide(Vec<Provide<'gc>>),
}

impl<'gc> Item<'gc> {
    /// Returns the expression of the item, or `None` for an item without one: a struct, a require or a provide.
    pub fn core(&self) -> Option<&Core<'gc>> {
        match self {
            Item::Define(_, _, core) | Item::Expr(core) => Some(core),
            Item::Struct(_) | Item::Enum(_) | Item::Require(_) | Item::Provide(_) => None,
        }
    }
}

/// One entry of an [`Item::Require`]. `spec` names the module and the filters on its exports. `span` covers the whole entry in the source.
pub struct Require<'gc> {
    pub spec: RequireSpec<SyntaxSpan<'gc>>,
    pub span: SyntaxSpan<'gc>,
}

/// One entry of an [`Item::Provide`]. Each `span` covers the entry in the source.
#[derive(Clone)]
pub enum Provide<'gc> {
    /// Exports the module variable named by the symbol `name` under the name `external`.
    Variable { name: Value<'gc>, external: String, span: SyntaxSpan<'gc> },
    /// Exports every variable and every macro that the module defines, under its own name.
    AllDefined(SyntaxSpan<'gc>),
    /// Exports every variable that the module defines, under its own name, and none of its macros.
    AllVariables(SyntaxSpan<'gc>),
    /// Exports every binding that the module requires from the module named `module`, under the name that this module uses for it.
    AllFrom { module: String, span: SyntaxSpan<'gc> },
    /// Exports every binding of the struct declared as `name`. If `constructors` is false, the constructors are not exported, and the struct's name can be used only in `match` patterns.
    Struct { name: Value<'gc>, constructors: bool, span: SyntaxSpan<'gc> },
    /// Exports every binding of the enum declared as `name`, and of all its variants.
    Enum { name: Value<'gc>, span: SyntaxSpan<'gc> },
}

/// A whole module, described by its top-level items. The compiler resolves all names.
///
/// To build a module, a front end creates a [`Locals`], lowers every top-level form to an [`Item`] with it, and calls [`Description::build`]:
///
/// ```text
/// let mut locals = Locals::default();
/// let items = forms.map(|form| lower(&mut locals, form));
/// Description { name, hosts, locals, items }.build(mc, resolver, backend)
/// ```
pub struct Description<'gc> {
    /// The module's name, a symbol.
    pub name: Value<'gc>,
    pub hosts: &'static [HostDef],
    /// The allocator that produced the local variables and lambda IDs used in `items`.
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
    /// Builds the module. `resolver` finds the modules that it requires, and `backend` compiles its forms. Returns the module and the thunks of its forms, in order. Running the thunks in order initializes the module.
    pub fn build(self, mc: &Mutation<'gc>, resolver: &mut dyn Resolver<'gc>, backend: &'static dyn Backend) -> Result<Loaded<'gc>, BuildError<'gc>> {
        let mut builder = ModuleBuilder::new(self.name, self.hosts, backend);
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

/// The context for compiling one top-level form of a module. Lowering uses it to resolve names, calls of the module's struct procedures, and calls of its keyword procedures.
pub struct Unit<'b, 'gc> {
    builder: &'b ModuleBuilder<'gc>,
    form: u32,
    defining: Option<u32>,
    /// Slots that the form assigns with [`Core::SetGlobal`]. The builder marks them as assigned after the form is compiled.
    assigned: RefCell<Vec<u32>>,
    /// The variables that the form defines as frozen tables of constants. The builder records them after the form is compiled.
    frozen: RefCell<Vec<(u32, FrozenTable<'gc>)>>,
}

impl<'b, 'gc> Unit<'b, 'gc> {
    /// Returns the builder of the module that the form belongs to.
    pub(crate) fn builder(&self) -> &'b ModuleBuilder<'gc> {
        self.builder
    }

    /// Returns the place of the core procedure and the call shape, if `slot` holds a keyword procedure of this module. A call that matches the shape can call the core directly.
    pub(crate) fn keyword_core(&self, slot: u32) -> Option<(Place, &CallShape<'gc>)> {
        let (core, shape) = self.builder.keyword_def(slot)?;
        Some((self.builder.place(core, self.form, self.defining), shape))
    }

    /// Returns the data needed to define keyword procedure `slot`: the slot of the core procedure, the place to read the core from, and the call shape. Returns `None` if `slot` was not declared as a keyword procedure.
    pub(crate) fn keyword_definition(&self, slot: u32) -> Option<(u32, Place, &CallShape<'gc>)> {
        let (core, shape) = self.builder.keyword_def(slot)?;
        Some((core, self.builder.place(core, self.form, self.defining), shape))
    }

    /// Returns the name of local variable `var`, if it has one.
    pub(crate) fn local_name(&self, var: Var) -> Option<Value<'gc>> {
        self.builder.locals.name(var)
    }

    /// Returns the module-level binding of `name`: a slot of this module, or an import.
    pub(crate) fn binding(&self, name: Value<'gc>) -> Option<Binding<'gc>> {
        self.builder.binding(name)
    }

    /// Returns the value of variable `slot` if it is a known constant when the form runs. A struct's type object is a constant after its declaration.
    pub(crate) fn constant(&self, slot: u32) -> Option<Value<'gc>> {
        self.builder.constant(slot, self.form)
    }

    /// Returns the place for reading or writing variable `slot` in this form. The access is checked unless the variable is certainly defined when the form runs.
    pub(crate) fn place(&self, slot: u32) -> Place {
        self.builder.place(slot, self.form, self.defining)
    }

    /// Returns what is known of variable `slot` if an earlier form defined it as a frozen table of constants, and the variable is never
    /// assigned. Returns `None` until every assignment of the module is known. See [`FrozenTable`].
    pub fn frozen_table(&self, slot: u32) -> Option<&FrozenTable<'gc>> {
        let builder = self.builder;
        if !builder.settled || builder.assigned.contains(&slot) {
            return None;
        }
        builder.frozen_tables.get(&slot).filter(|table| table.form < self.form)
    }

    /// Records that the form stores a frozen table of constants in variable `slot`. The table has the keys of `shape`, with `values`.
    /// Nothing is recorded unless this form defines the variable.
    pub fn defines_frozen_table(&self, slot: u32, shape: Value<'gc>, values: Vec<Value<'gc>>) {
        if self.builder.defined_by.get(slot as usize) == Some(&self.form) {
            self.frozen.borrow_mut().push((slot, FrozenTable { form: self.form, shape, values }));
        }
    }

    /// Returns the template for a call of the module's own procedure in variable `slot` with `args` arguments, if the call can be inlined.
    /// The template is that of the lambda that an earlier form defines the variable with.
    ///
    /// The procedure in the variable is that lambda's unless the variable is assigned. The closure that the definition stores is returned
    /// with the template, so that an inlined call can check that the variable still holds it. It is `None` if no check is needed: every
    /// assignment of the module is known, and none is of this variable. A call is not inlined if the variable is known to be assigned, or
    /// if no check can be made because the closure is not known.
    ///
    /// A procedure whose template lost a traceback entry is not inlined in its own module. See [`Inline::of_function`].
    pub(crate) fn own_inline(&self, slot: u32, args: usize) -> Option<(&Inline, Option<Value<'gc>>)> {
        let builder = self.builder;
        if builder.assigned.contains(&slot) || builder.defined_by.get(slot as usize).is_none_or(|&form| form >= self.form) {
            return None;
        }
        let closure = builder.own_inlines.get(&slot)?;
        let inline = builder.inlines.get(&slot).filter(|inline| inline.inlines(args) && !inline.unfolds())?;
        if builder.settled {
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

    /// Returns the slot of the procedure that this form defines, if it defines one. For a keyword procedure, this is the slot of its core. The lambda lowered for this slot becomes the procedure's inline template.
    pub(crate) fn defining(&self) -> Option<u32> {
        self.defining
    }

    /// Returns the inline expansion for a call of struct procedure `slot` with `args` arguments. Returns `None` if `slot` is not a struct procedure, or if it does not accept `args` arguments.
    pub(crate) fn struct_call(&self, slot: u32, args: usize) -> Option<Call<'gc>> {
        self.builder.struct_call(slot, self.form).filter(|call| call.takes(args))
    }
}

/// Returns the position `slot` of a variable in a module's list of names as a slot number.
fn bound_slot(slot: usize) -> u32 {
    u32::try_from(slot).expect("a module has fewer than 2^32 variables")
}

/// A name that a require bound in the module: as text, and as a symbol.
#[derive(Clone)]
struct Required<'gc> {
    external: Box<str>,
    name: Value<'gc>,
}

/// What another module can reach of a module. See [`ModuleBuilder::finish`].
struct Reached<'gc> {
    /// The slots of the macros whose transformers the module keeps.
    macros: HashSet<u32>,
    /// The names of bindings that reachable syntax refers to.
    names: Vec<Value<'gc>>,
    /// The slots of bindings without a name that reachable syntax refers to.
    slots: Vec<u32>,
}

/// Incremental module builder for language front ends.
/// Front ends first declare imports, definitions, and exports; call [`ModuleBuilder::start`] to allocate the module;
/// sequentially lower and compile top-level forms via [`ModuleBuilder::compile`]; and finally call [`ModuleBuilder::finish`]
/// to publish the module's [`Interface`].
pub struct ModuleBuilder<'gc> {
    name: Value<'gc>,
    hosts: &'static [HostDef],
    /// Compiles each form once it is lowered.
    backend: &'static dyn Backend,
    /// The printer for the module's interpolated strings. `None` if the module has none.
    printer: Option<&'static PrinterDef>,
    /// The [`Printer`](ragwort_vm::objects::Printer) object of `printer`, once an interpolated string has asked for it. The module's
    /// interpolated strings share it.
    printer_object: Option<Value<'gc>>,
    /// The module's token, once a struct type or a `p.x` has asked for it. See [`ModuleBuilder::owner`].
    owner: Option<Value<'gc>>,
    /// Names of module variables and the index of the top-level form that defines each.
    names: Vec<Value<'gc>>,
    defined_by: Vec<u32>,
    /// Top-level bindings declared by definitions and explicit imports, as well as fallback implicit imports shadowed by them.
    bindings: HashMap<u64, Binding<'gc>>,
    implicit: HashMap<u64, Import<'gc>>,
    /// The modules that the module requires implicitly.
    implicit_modules: Vec<Gc<'gc, Module>>,
    /// The names that each explicit require bound, keyed by the required module's name as written.
    required: Vec<(Box<str>, Vec<Required<'gc>>)>,
    exports: Vec<(Box<str>, Provided<'gc>)>,
    assigned: HashSet<u32>,
    inlines: HashMap<u32, Inline>,
    /// Maps keyword procedure slots to their underlying core implementation slot and keyword call shape.
    cores: HashMap<u32, (u32, CallShape<'gc>)>,
    /// Maps struct type descriptor slots to their type object and member slots, and maps constructor slots to their struct definitions.
    kinds: HashMap<u32, (Value<'gc>, Vec<(u32, Member)>)>,
    structs: HashMap<u32, StructDef>,
    /// Maps struct procedure slots to their inline templates and associated struct type objects.
    procedures: HashMap<u32, (Inline, Value<'gc>)>,
    /// Maps the slot of each variant without fields to its one instance.
    units: HashMap<u32, Value<'gc>>,
    /// Maps the slot of each enum's type to the slots named after its variants, in order.
    enums: HashMap<u32, Vec<u32>>,
    /// Declared struct items, keyed by the index of their top-level form. An entry is removed when its form is compiled.
    declared: HashMap<u32, Declared>,
    /// Pending exports from declared [`Item::Provide`]s. [`ModuleBuilder::provide_items`] applies them.
    provides: Vec<Provide<'gc>>,
    /// The external names that exports leave out, each with whether an export had it. See [`ModuleBuilder::except`].
    excepted: Vec<(Box<str>, bool)>,
    /// The macros that the module defines by name, keyed by the bits of the name's symbol. Each entry is the slot that holds the transformer, and the tag of the macro's language.
    macros: HashMap<u64, (u32, u8)>,
    /// The macros that the module does not bind by name, keyed by the slot that holds the transformer. The value is the tag of the macro's language.
    private_macros: HashMap<u32, u8>,
    /// The transformer of each macro that the module defines, with the slot that holds it once the module is finished. A slot gets its transformer only if
    /// another module can reach the macro. See [`ModuleBuilder::finish`].
    presets: Vec<(u32, Value<'gc>)>,
    /// For each macro, by the slot of its transformer: the bindings of the module that the macro's output can refer to. An entry is a name, or the slot of a binding
    /// that the module does not bind by name, as a fixnum.
    macro_refs: HashMap<u32, Vec<Value<'gc>>>,
    /// The modules whose exports the module passes on, each with the slot that holds it.
    holders: Vec<(Gc<'gc, Module>, u32)>,
    /// The names that the module's syntax refers to. See [`ModuleBuilder::refer`].
    referenced: Vec<Value<'gc>>,
    /// The slots that the module's syntax refers to. See [`ModuleBuilder::refer_slot`].
    referenced_slots: Vec<u32>,
    locals: Locals<'gc>,
    module: Option<Gc<'gc, Module>>,
    /// Whether `assigned` holds every variable that the module assigns. See [`ModuleBuilder::settle`].
    settled: bool,
    /// The variables that are defined as a frozen table of constants, by slot. See [`FrozenTable`].
    frozen_tables: HashMap<u32, FrozenTable<'gc>>,
    /// The procedures that the module's own forms can inline, by slot, with the closure that each definition stores if it is known. See
    /// [`Unit::own_inline`].
    own_inlines: HashMap<u32, Option<Value<'gc>>>,
}

/// What compiling a definition of a procedure tells about it. See [`Unit::own_inline`].
pub(crate) struct Defined<'gc> {
    /// The procedure's inline template.
    pub(crate) inline: Inline,
    /// Whether the template keeps every traceback entry of the procedure's body. See [`Inline::of_function`].
    pub(crate) whole: bool,
    /// The closure that the definition stores in the variable, if the compiler made it in advance.
    pub(crate) closure: Option<Value<'gc>>,
}

/// A module variable whose definition is a frozen table of constant keys and values, such as `(define colors (table-freeze! {'red 1 'blue 2}))`.
///
/// The table never changes. If the variable is never assigned either, a later form that reads the table with a constant key gets the value
/// at compile time. Whether it is assigned is known only once every form is lowered. See [`ModuleBuilder::settle`].
pub struct FrozenTable<'gc> {
    /// The form that defines the variable. The table exists once that form has run, so only later forms can use what is known about it.
    form: u32,
    /// The shape that holds the table's keys.
    pub shape: Value<'gc>,
    /// The value of each key, in the order of the shape.
    pub values: Vec<Value<'gc>>,
}

impl<'gc> ModuleBuilder<'gc> {
    /// Creates a new `ModuleBuilder` for a module named `name` with host function bindings `hosts`.
    pub fn new(name: Value<'gc>, hosts: &'static [HostDef], backend: &'static dyn Backend) -> Self {
        Self {
            name,
            hosts,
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
            locals: Locals::default(),
            module: None,
            owner: None,
            settled: false,
            frozen_tables: HashMap::default(),
            own_inlines: HashMap::default(),
        }
    }

    /// Records the variables that `forms` assign, and that every assignment of the module is now known. `forms` are the expressions of the
    /// forms that are not compiled yet.
    ///
    /// A front end records most assignments as it lowers a form. A [`Core::SetGlobal`] is resolved when its form is compiled, so it is
    /// found here for a form that waits. Call this once every form is lowered, before the waiting forms are compiled.
    ///
    /// A variable that is never assigned keeps the value of its definition. The forms compiled after this call fold reads of a variable
    /// defined as a frozen table of constants, such as `(define colors (table-freeze! {'red 1 'blue 2}))`. Without this call, no read is
    /// folded. See [`ModuleBuilder::reads_frozen_table`].
    ///
    /// A driver that has every form at hand calls this before it compiles any. A driver that lowers forms one at a time compiles a form at
    /// once unless [`ModuleBuilder::reads_frozen_table`] says it should wait. Only the waiting forms then stay in memory.
    pub fn settle<'c>(&mut self, forms: impl IntoIterator<Item = &'c Core<'gc>>)
    where
        'gc: 'c,
    {
        let mut names = Vec::new();
        for core in forms {
            core.assigned_names(&mut names);
        }
        for name in names {
            // A variable that cannot be assigned stays out of the set. Compiling the assignment reports the error.
            if let Some(Binding::Slot(slot)) = self.binding(name)
                && self.assignable(slot)
            {
                self.assigned.insert(slot);
            }
        }
        self.settled = true;
    }

    /// Returns whether `core` reads a variable that a compiled form defined as a frozen table of constants. A driver lets such a form wait
    /// until every form is lowered, so that its reads can be folded. See [`ModuleBuilder::settle`].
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

    pub fn hosts(&self) -> &'static [HostDef] {
        self.hosts
    }

    /// Sets the printer that the module's interpolated strings write values with. `None` means none: then every part must be a string.
    pub fn set_printer(&mut self, printer: Option<&'static PrinterDef>) {
        self.printer = printer;
    }

    /// Returns the value that the module's interpolated strings pass as their printer: a
    /// [`Printer`](ragwort_vm::objects::Printer) object, or `#f` if the module has no printer.
    pub fn printer(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        let Some(printer) = self.printer else { return Ok(Value::FALSE) };
        if let Some(object) = self.printer_object {
            return Ok(object);
        }
        let object = ragwort_vm::printer::new(mc, printer)?;
        self.printer_object = Some(object);
        Ok(object)
    }

    /// Returns the module's token: an object that no other module has. The module's struct types record it, and each `p.x` of the
    /// module's code passes it to `dot-ref`. A private field of a struct type is found only with the token of the type's module.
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

    /// Declares that the module defines the macro `name` in top-level form `form`. `transformer` is the macro's transformer, and `language` is the tag of
    /// the language that the macro's output is in. Returns the slot that holds the transformer.
    ///
    /// The module can then provide the macro. A later definition of a macro with the same name replaces this one.
    pub fn define_macro(&mut self, name: Value<'gc>, form: u32, language: u8, transformer: Value<'gc>) -> Result<u32, ModuleError> {
        let slot = self.define_private(name, form)?;
        self.macros.insert(name.to_bits(), (slot, language));
        self.presets.push((slot, transformer));
        Ok(slot)
    }

    /// Declares a macro that the module does not bind by name, such as one that a macro's output defines. `name` is its display name. Returns the slot that holds the transformer.
    pub fn define_private_macro(&mut self, name: Value<'gc>, form: u32, language: u8, transformer: Value<'gc>) -> Result<u32, ModuleError> {
        let slot = self.define_private(name, form)?;
        self.private_macros.insert(slot, language);
        self.presets.push((slot, transformer));
        Ok(slot)
    }

    /// Returns whether the module defines a macro named `name`.
    pub fn defines_macro(&self, name: Value<'gc>) -> bool {
        self.macros.contains_key(&name.to_bits())
    }

    /// Returns the slot that holds the transformer of the macro that the module defines under `name`.
    /// A module's files in different languages find each other's macros this way.
    pub fn macro_named(&self, name: Value<'gc>) -> Option<u32> {
        self.macros.get(&name.to_bits()).map(|&(slot, _)| slot)
    }

    /// Returns the macro whose transformer `slot` holds: the tag of its language, and the transformer. Returns `None` if the slot holds no macro of the module.
    pub fn macro_at(&self, slot: u32) -> Option<(u8, Value<'gc>)> {
        let named = self.macros.values().find(|&&(held, _)| held == slot).map(|&(_, language)| language);
        let language = named.or_else(|| self.private_macros.get(&slot).copied())?;
        let &(_, transformer) = self.presets.iter().find(|&&(preset, _)| preset == slot)?;
        Some((language, transformer))
    }

    /// Records that syntax in the module's code refers to the binding in `slot`, which the module does not bind by name. Another module can get that syntax, so
    /// the module keeps the binding.
    pub fn refer_slot(&mut self, slot: u32) {
        self.referenced_slots.push(slot);
    }

    /// Records what the output of the macro in `slot` can refer to. Each entry of `to` is the name of a binding of the module, or the slot of a binding that the module does
    /// not bind by name, as a fixnum. If another module can reach the macro, the module keeps these bindings too.
    pub fn macro_refers(&mut self, slot: u32, to: Vec<Value<'gc>>) {
        self.macro_refs.insert(slot, to);
    }

    /// Records that syntax in the module's code refers to the module-level binding named `name`. Another module can get that syntax, so
    /// the module keeps the binding, even if it does not export it.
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

    /// Exports every binding that the module requires from the module named `from`, under the name that this module uses for it. So a filter such as a prefix on
    /// the require also applies to the exports. `from` is the name as a require wrote it, or the name of a module that is required implicitly.
    ///
    /// Call it after every require is declared, and before the module starts. A name that the module already exports as the same binding is skipped.
    pub fn provide_all_from(&mut self, mc: &Mutation<'gc>, symbols: Symbols<'gc>, from: &str) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        let explicit = self.required.iter().find(|(module, _)| **module == *from).map(|(_, names)| names.clone());
        // A require can bind no name, when a filter keeps none of the module's exports. The module is still required.
        let implicit = explicit.is_none();
        let mut names: Vec<Required<'gc>> = explicit.unwrap_or_default();
        if implicit {
            // An implicit require binds a name only where the module has no binding of its own for it.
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

    /// Exports the binding named `name` under public export name `external`. The binding is a variable or a macro that the module defines, or
    /// an import, which the module then passes on. Call it before the module starts.
    pub fn provide(&mut self, external: &str, name: Value<'gc>) -> Result<(), ModuleError> {
        if let Some(&(slot, language)) = self.macros.get(&name.to_bits()) {
            return self.provide_as(external, Provided::Macro(slot, language));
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

    /// Returns the slot that holds `module`, whose exports this module passes on. The slot is created on first use.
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

    /// Leaves out the exports named `names` until [`ModuleBuilder::end_except`] is called. This is what `except-out` does. A name is an
    /// external name, the name that another module would see.
    pub fn except(&mut self, names: Vec<String>) {
        self.excepted = names.into_iter().map(|name| (name.into_boxed_str(), false)).collect();
    }

    /// Stops leaving out the names of [`ModuleBuilder::except`]. Returns the index in those names of the first one that no export had.
    pub fn end_except(&mut self) -> Option<usize> {
        std::mem::take(&mut self.excepted).iter().position(|&(_, used)| !used)
    }

    /// Exports all identifiers defined by the struct form associated with `constructor`.
    ///
    /// If `constructors` is false, constructors are omitted from exports and the struct name is exported solely for pattern matching
    /// (see [`StructDef::match_only`]). Client modules can then destructure instances via `match`, but can only instantiate them
    /// through custom constructor procedures exported by this module.
    ///
    /// The accessor and mutator of a private field are not exported. The module can still export them by name. A struct with a
    /// private field is exported without its constructors, as if `constructors` were false. Otherwise another module could fill the
    /// field in, directly or through a subtype's constructor.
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

    /// Exports every variable that the module defines by name, under its own name. Unlike [`ModuleBuilder::provide_all`], it exports no macro. So the
    /// module keeps the transformers of its macros only if something else makes another module able to reach them. A name that starts with
    /// `%` is private and left out. See [`is_private_name`].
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

    /// Exports every variable and every macro that the module defines by name, under its own name. A name that starts with `%` is private and
    /// left out. See [`is_private_name`].
    pub fn provide_all(&mut self, mc: &Mutation<'gc>) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        let public = self.names.iter().enumerate().filter(|&(slot, name)| match self.macros.get(&name.to_bits()) {
            Some(&(defined, _)) => defined as usize == slot,
            None => matches!(self.bindings.get(&name.to_bits()), Some(&Binding::Slot(bound)) if bound as usize == slot),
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

    /// Allocates and initializes the runtime [`Module`] once all definitions are declared. Combines the module's own host functions
    /// with all host functions transitively required by imported modules, ensuring host calls in inlined functions resolve correctly.
    pub fn start(&mut self, mc: &Mutation<'gc>) -> Result<Gc<'gc, Module>, OutOfMemory> {
        let mut hosts: Vec<&'static HostDef> = self.hosts.iter().collect();
        let imported = self.bindings.values().filter_map(|binding| if let Binding::Import(import) = binding {
            Some(import)
        } else {
            None
        }).chain(self.implicit.values());
        let mut seen = Vec::new();
        for import in imported {
            if seen.contains(&import.module) {
                continue;
            }
            seen.push(import.module);
            for &def in import.module.hosts(mc).map_or(&[][..], |defs| &defs[..]) {
                if !hosts.contains(&def) {
                    hosts.push(def);
                }
            }
        }
        let module = ragwort_vm::module::new(mc, self.name, &self.names, hosts)?;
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
        self.kinds.insert(def.kind, (kind, members));
        self.structs.insert(constructor, def);
    }

    /// Registers `slot` as an accessor or constructor for struct type `kind` with inlining template `inline`.
    pub fn struct_procedure(&mut self, slot: u32, inline: Inline, kind: Value<'gc>) {
        self.procedures.insert(slot, (inline, kind));
    }

    /// Records that variable `slot` holds `unit`, the one instance of a variant without fields.
    pub fn define_unit(&mut self, slot: u32, unit: Value<'gc>) {
        self.units.insert(slot, unit);
    }

    /// Returns the variable that always holds `value`, if `value` is one of the module's struct types or one of its variants without fields.
    /// Such a variable is never assigned.
    pub(crate) fn constant_slot(&self, value: Value<'gc>) -> Option<u32> {
        let kind = self.kinds.iter().find(|&(_, &(kind, _))| kind == value).map(|(&slot, _)| slot);
        kind.or_else(|| self.units.iter().find(|&(_, &unit)| unit == value).map(|(&slot, _)| slot))
    }

    /// Returns the instance that variable `slot` holds, if it is a variant without fields of this module.
    pub fn unit(&self, slot: u32) -> Option<Value<'gc>> {
        self.units.get(&slot).copied()
    }

    /// Records that the enum whose type is in slot `kind` has the variants named by the slots `variants`.
    pub fn define_enum(&mut self, kind: u32, variants: Vec<u32>) {
        self.enums.insert(kind, variants);
    }

    /// Exports every binding of the enum whose type is in slot `kind`, and of its variants.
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

    /// Returns whether variable `slot` can be assigned. Keyword procedures and the bindings of a struct declaration are immutable.
    fn assignable(&self, slot: u32) -> bool {
        !(self.cores.contains_key(&slot) || self.procedures.contains_key(&slot) || self.kinds.contains_key(&slot) || self.units.contains_key(&slot))
    }

    /// Declares the bindings of `item`, which is top-level form number `form`. Every item must be declared before the module starts.
    ///
    /// - A definition declares its variable. If the value is a lambda with keyword parameters, the variable is declared as a keyword procedure, so that calls anywhere in the module can call its core directly.
    /// - A struct item declares the type and all its bindings.
    /// - A require imports the bindings that `resolver` finds.
    /// - A provide is recorded, and [`ModuleBuilder::provide_items`] applies it later.
    ///
    /// An error is returned with the span of the name at fault.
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

    /// Compiles `item`, which is top-level form number `form` and was declared with [`ModuleBuilder::declare`]. Returns the thunk that runs the form, or `None` for an item with no code (a require or a provide).
    pub fn compile_item(&mut self, mc: &Mutation<'gc>, form: u32, item: Item<'gc>) -> Result<Option<Value<'gc>>, CompileError> {
        let top = match item {
            Item::Require(_) | Item::Provide(_) => return Ok(None),
            Item::Expr(core) => Form::Expr(core),
            Item::Struct(_) | Item::Enum(_) => {
                let declared = self.declared.remove(&form).expect("a struct item is declared before it is compiled");
                Form::Expr(declared.define(self))
            }
            Item::Define(name, span, value) => match self.binding(name) {
                Some(Binding::Slot(slot)) => Form::Define(slot, value),
                _ => return Err(CompileError::Global { kind: GlobalError::Unbound, start: span.start(), end: span.end() }),
            },
        };
        self.compile(mc, form, top).map(Some)
    }

    /// Compiles `top`, which is top-level form number `form`, and returns the thunk that runs it.
    ///
    /// For a definition whose value is a lambda, this also records the procedure's inline template, which modules that require this one use. If the variable was declared with [`ModuleBuilder::keyword_core`], the compiled code sets the core's variable too.
    pub fn compile(&mut self, mc: &Mutation<'gc>, form: u32, top: Form<'gc>) -> Result<Value<'gc>, CompileError> {
        let (core, defining) = match top {
            Form::Expr(core) => (core, None),
            Form::Define(slot, value) => {
                // For a keyword procedure, the lambda is lowered to the core procedure, and the core has its own slot.
                let procedure = matches!(value, Core::Lambda(_) | Core::OptionalLambda(_) | Core::CaseLambda(_));
                let defined = self.cores.get(&slot).map_or(slot, |&(core, _)| core);
                let defining = if procedure {
                    Some(defined)
                } else {
                    None
                };
                (Core::Set(Place::Slot { slot, checked: false }, Box::new(value)), defining)
            }
        };
        let unit = Unit { builder: self, form, defining, assigned: RefCell::default(), frozen: RefCell::default() };
        let (thunk, inline) = compile_in(mc, self.module, &core, Some(&unit), self.backend)?;
        let (assigned, frozen) = (unit.assigned.into_inner(), unit.frozen.into_inner());
        self.assigned.extend(assigned);
        self.frozen_tables.extend(frozen);
        if let (Some(slot), Some(defined)) = (defining, inline) {
            self.inlines.insert(slot, defined.inline);
            if defined.whole {
                self.own_inlines.insert(slot, defined.closure);
            }
        }
        Ok(thunk)
    }

    /// Returns what another module can reach of the module's macros and of the bindings that they refer to.
    fn reached(&self) -> Reached<'gc> {
        let mut reached = Reached { macros: HashSet::default(), names: Vec::new(), slots: Vec::new() };
        let mut todo: Vec<Value<'gc>> = self.referenced.clone();
        for &slot in &self.referenced_slots {
            todo.push(Value::fixnum(i64::from(slot)).expect("slots are fixnums"));
        }
        for &(_, provided) in &self.exports {
            if let Provided::Macro(slot, _) = provided
                && reached.macros.insert(slot)
            {
                todo.extend(self.macro_refs.get(&slot).into_iter().flatten().copied());
            }
        }
        let mut seen = HashSet::default();
        while let Some(key) = todo.pop() {
            if !seen.insert(key.to_bits()) {
                continue;
            }
            // A fixnum is the slot of a binding without a name. Anything else is a name.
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

    /// Returns the export of variable `slot`. The `core` field is left as `None`, even for a keyword procedure.
    fn export(&self, slot: u32) -> Export {
        let mutable = self.assigned.contains(&slot);
        // Do not inline procedures that read mutated module slots; otherwise callers would observe stale values captured at import time.
        let inline = if mutable {
            None
        } else {
            self.procedures.get(&slot).map(|(inline, _)| inline).or(self.inlines.get(&slot)).filter(|inline| inline.slots().all(|read| !self.assigned.contains(&read))).cloned()
        };
        Export { slot, mutable, inline, core: None, structure: self.structs.get(&slot).cloned().map(Box::new), transformer: None }
    }

    /// Returns the export of variable `slot`, with the export of its core if it is a keyword procedure.
    fn variable(&self, slot: u32) -> Export {
        let mut out = self.export(slot);
        if !out.mutable {
            out.core = self.cores.get(&slot).map(|&(core, _)| Box::new(self.export(core)));
        }
        out
    }

    /// Returns the export of the macro whose transformer is in `slot`.
    fn transformer(slot: u32, language: u8) -> Export {
        Export { slot, mutable: false, inline: None, core: None, structure: None, transformer: Some(language) }
    }

    /// Returns the name of variable `slot` as text.
    fn text(&self, mc: &Mutation<'gc>, slot: u32) -> String {
        let symbol = Symbol::of(self.names[slot as usize]).expect("variables are named by symbols");
        chars(&Strings::new(mc), symbol.name(mc)).collect()
    }

    /// Finalizes the module after all top-level forms are compiled, publishing its [`Interface`] and returning the module instance.
    ///
    /// The module keeps the transformer of a macro only if another module can reach the macro. That is the case for:
    ///
    /// - a macro that the module provides
    /// - a macro that the output of such a macro can refer to, directly or through further macros. See [`ModuleBuilder::macro_refers`].
    /// - a macro that syntax in the module's code refers to. See [`ModuleBuilder::refer`].
    ///
    /// The transformer of any other macro is dropped with the builder. The bindings that the kept macros and that syntax refer to are kept in the interface in the same way.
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
        let mut exports = HashMap::default();
        let mut forwards = HashMap::default();
        for &(ref name, provided) in &self.exports {
            let out = match provided {
                Provided::Variable(slot) => self.variable(slot),
                Provided::Macro(slot, language) => Self::transformer(slot, language),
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
                Provided::Variable(slot) | Provided::Macro(slot, _) => slot,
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
        ragwort_vm::module::set_interface(mc, module, Interface { exports, locals, forwards, hidden })?;
        Ok(module)
    }
}
