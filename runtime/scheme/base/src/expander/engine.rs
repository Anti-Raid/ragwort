//! The state of one expansion, and the binding and resolution of identifiers.

use std::collections::HashMap;
use std::fmt;

use ragwort_compiler::front::module::{self, Filter, Import, Imports, ModuleBuilder, ModuleError, RequireSpec, RequireStep, Unusable, Warning, WarningKind};
use ragwort_compiler::front::{Position, Prim, Var};
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::string::{Strings, chars};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::syntax::{Abbreviation, SyntaxContext, SyntaxMeta, SyntaxScope, SyntaxSpan};
use ragwort_common_types::vector::{AnyVector, Vector, Vectors};
use ragwort_compiler::front::{MachineOp, Request};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_core::objects::{Module, ModuleFields};

use crate::expander::forms::CoreForm;
use crate::expander::scope::{self, BASE, CORE, INTERNAL, Map, Op, Scope, Seeded, Set, TOP};
use crate::expander::table::{Ambiguous, Table};
use crate::expander::tree::{self, Stx, Tree, View};
use crate::expander::{ExpandError, ExpandErrorKind};

/// Shared execution fuel budget for all macro transformers during a load, preventing infinite loops.
pub const MACRO_FUEL: u64 = 1 << 26;

/// The most characters of a name that `rg/host` looks up. No longer name is found.
const HOST_NAME_LIMIT: usize = 4096;

/// The most characters of an unknown host function's name that its error shows.
const SHOWN_NAME: usize = 100;

/// Cache key for `Engine::binding_values`, identifying a binding carried by identifier syntax objects.
///
/// - `Own(kind, id)` — binding local to this load:
///   - `0`: local variable (`Var` index)
///   - `1`: macro (index into `Engine::macros`)
///   - `2`: `syntax-case` pattern variable (`Var` index of its match local)
/// - `Named(module_bits, key_bits)` — module-level binding (raw `Value` bits):
///   - named module variable/macro or unbound identifier: `(module_name, symbol)`
///   - macro-introduced top-level variable/macro (unnamed): `(module_name, slot_fixnum)`
///   - import: `(exporting_module, exporter_internal_name)`
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stamp {
    Own(u8, u32),
    Named(u64, u64),
}

/// Resolution target of an identifier; `K` is the front end's keyword type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binding<'gc, K> {
    Keyword(K),
    /// Core form (see [`crate::expander::forms`]).
    Core(CoreForm),
    Local(Var),
    /// Module variable slot in the module being expanded.
    Slot(u32),
    /// Immutable import from a required module.
    Import(Import<'gc>),
    /// Unbound identifier.
    Free,
    /// Macro defined in this load (index into `Engine::macros`).
    Macro(u32),
    /// `syntax-case` pattern variable (valid only in `syntax` templates), holding its match local `var`
    /// and ellipsis nesting `depth`.
    Pattern { var: Var, depth: u32 },
    /// Variable that `define-for-syntax` defines (index into `Engine::compile_vars`). Only code that runs during expansion can use it.
    CompileTime(u32),
}

/// Internal lookup result before resolving cross-file macros into `Engine::macros`.
pub(crate) enum Found<'gc, K> {
    Bound(Binding<'gc, K>),
    /// Macro defined in another file of this module (slot holding its transformer).
    ModuleMacro(u32),
    /// Compile-time variable that another file of this module defines (slot holding its box).
    ModuleCompileTime(u32),
}

/// Where code is relative to an `rg/unsafe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unsafety {
    Outside,
    /// In the fast version, which may name unsafe intrinsics.
    Inside,
    /// In the safe version, which a host without unsafe code compiles.
    Fallback,
}

/// Per-load macro expansion state; `K` is the front end's keyword type.
pub struct Engine<'a, 'gc, K> {
    pub mc: &'a Mutation<'gc>,
    pub strings: Strings<'a, 'gc>,
    pub symbols: Symbols<'gc>,
    pub tree: Tree<'a, 'gc>,
    keywords: Map<u64, K>,
    /// Language keywords for `...` and `_` in patterns and templates, if any.
    ellipsis: Option<K>,
    underscore: Option<K>,
    /// Core forms keyed by symbol bits.
    core_names: Map<u64, CoreForm>,
    /// Core intrinsics and requests keyed by symbol bits, populated lazily on first primitive lookup.
    prims: Map<u64, Prim>,
    /// Loop labels paired with their binding scope sets (separate namespace from variables).
    labels: Table<(Var, Set)>,
    /// Scopes introduced by lambda bodies, preventing `break`/`continue` from crossing lambdas (see [`Engine::label`]).
    lambda_scopes: Map<Scope, ()>,
    /// Scopes that local binding forms introduce: bodies, lambdas, `syntax-case` clauses. See [`Engine::pruned`].
    binding_scopes: Map<Scope, ()>,
    /// Where the code that runs during expansion now being expanded starts, if any: the binding scopes made since are its own.
    local_from: Option<scope::Mark>,
    pub warnings: Vec<Warning<'gc>>,
    /// Builder for the module being expanded; fallback for identifiers absent from `bindings` and lacking `BASE`.
    pub module: ModuleBuilder<'a, 'gc>,
    /// Base module exports keyed by symbol bits, resolved by identifiers carrying `BASE`.
    base_cells: Map<u64, Import<'gc>>,
    /// Lexical and top-level bindings created during this load.
    bindings: Table<Binding<'gc, K>>,
    pub top: Set,
    pub base: Set,
    pub internal: Set,
    core: Set,
    /// Language tag for macro compatibility (see [`ragwort_compiler::front::module::Export::transformer`]).
    language: u8,
    /// Transformer closures for local, cross-file, and imported macros used during this load.
    pub macros: Vec<Value<'gc>>,
    /// Parallel to `macros`: `(module_or_name, macro_name_or_slot)` for module-bound macros, or `None` for local macros.
    pub(crate) macro_names: Vec<Option<(Value<'gc>, Value<'gc>)>>,
    /// Parallel to `macros`: module bindings referenced by quoted syntax inside each top-level macro transformer.
    pub(crate) macro_refs: Vec<Vec<Value<'gc>>>,
    /// Parallel to `macros`: whether the transformer keeps nothing of what it gets. See [`Engine::keeps_nothing`].
    pub(crate) macro_keeps_nothing: Vec<bool>,
    /// Cache mapping `(module_bits, slot)` to `macros` index for imported macros.
    imported: Map<(u64, u32), u32>,
    /// Cache mapping `slot` to `macros` index for macros defined in other files of this module.
    shared: Map<u32, u32>,
    /// True while converting quoted syntax (e.g. templates) into syntax objects (see [`Engine::quote`]).
    pub(crate) quoting: bool,
    /// True while [`Engine::quote_pruned`] converts syntax.
    pub(crate) pruning: bool,
    /// Module bindings (symbol names or slot fixnums) referenced by quoted syntax since the last transformer started.
    pub(crate) quoted: Vec<Value<'gc>>,
    /// True while expanding a top-level macro transformer expression.
    pub(crate) in_transformer: bool,
    /// True while expanding code that runs during expansion: a transformer expression or a `define-for-syntax` definition.
    pub compile_time: bool,
    /// Whether the code being expanded may name unsafe intrinsics.
    pub(crate) unsafety: Unsafety,
    /// Whether each `rg/unsafe` becomes its safe version. See [`Source::no_unsafe`](crate::Source::no_unsafe).
    pub(crate) no_unsafe: bool,
    /// Whether the core forms get properties, see [`Core::Property`](ragwort_compiler::front::Core::Property). A load has none.
    pub(crate) noting: bool,
    /// The properties on each local variable as data, innermost first, if the core forms get properties.
    pub(crate) local_properties: HashMap<Var, Vec<Value<'gc>>>,
    /// The box of each compile-time variable. Code reads and assigns the variable through its box, which is a constant of the code.
    pub compile_vars: Vec<Value<'gc>>,
    /// Parallel to `compile_vars`: whether another module defines the variable. Such a variable can't be assigned, as any import.
    pub(crate) compile_imported: Vec<bool>,
    /// The boxes that the procedure of a compile-time variable reads other procedures from, by the bits of the variable's own box. Only for those that keep nothing themselves. See [`Engine::keeps_nothing`].
    pub(crate) compile_keeps_nothing: Map<u64, Vec<Value<'gc>>>,
    /// The metadata of the identifiers in packed properties. See [`Engine::settle_properties`].
    pub(crate) plain_id: Option<SyntaxMeta<'gc>>,
    /// Cache mapping `slot` to `compile_vars` index for compile-time variables of other files of this module.
    shared_vars: Map<u32, u32>,
    /// Cache mapping `(module_bits, slot)` to `compile_vars` index for imported compile-time variables.
    imported_vars: Map<(u64, u32), u32>,
    /// The fuel that the macro transformers of this load have left.
    pub fuel: u64,
    /// Maps syntax object bits back to their source `Stx` node in `tree`.
    pub unwrapped: Map<u64, Stx>,
    /// Cache of `SyntaxMeta` keyed by `(scope_set, kind_tag)`.
    pub metas: Map<(Set, usize), SyntaxMeta<'gc>>,
    /// Cache of runtime binding values carried by identifier syntax objects (see [`Stamp`]).
    pub binding_values: Map<Stamp, Value<'gc>>,
    /// Cache of `SyntaxContext` per scope set.
    pub contexts: Map<Set, SyntaxContext<'gc>>,
    /// Maps load scopes to `SyntaxScope` objects (`BASE` maps to the base module object).
    pub scope_objects: Map<Scope, SyntaxScope<'gc>>,
    /// Inverse of `scope_objects`, keyed by `SyntaxScope` bits.
    pub scope_numbers: Map<u64, Scope>,
}

fn key<'gc>(symbol: Symbol<'gc>, mc: &Mutation<'gc>) -> u64 {
    symbol.value(mc).to_bits()
}

/// Returns the defining module's internal name for `import`.
pub(crate) fn internal_name<'gc>(mc: &Mutation<'gc>, import: Import<'gc>) -> Value<'gc> {
    AnyVector::of(import.module.names(mc)).and_then(|names| names.get(mc, import.export.slot as usize)).unwrap_or(Value::FALSE)
}

/// Snapshot of [`Engine`] state before expanding a top-level form (see [`Engine::mark`]).
pub struct Mark {
    tree: tree::Mark,
    bindings: u32,
    labels: u32,
    macros: usize,
}

/// Pending binding-value patches produced by [`Engine::seal`] once all forms are expanded.
pub struct Sealed<'gc> {
    patches: Vec<(Vector<'gc>, Patch<'gc>)>,
}

enum Patch<'gc> {
    /// Bound by the module being built.
    Own,
    /// Imported: `(exporting_module, exporter_internal_name)`.
    Import(Value<'gc>, Value<'gc>),
}

impl<'gc> Sealed<'gc> {
    /// Replaces placeholder module-name entries in cached binding values with the finalized `module`
    /// (or the exporting module for imports) so downstream modules using this module's macros can resolve them.
    pub fn patch(self, mc: &Mutation<'gc>, module: Gc<'gc, Module>) {
        for (binding, patch) in self.patches {
            let (bound_in, name) = match patch {
                Patch::Own => (Value::object(mc, module), None),
                Patch::Import(exporter, name) => (exporter, Some(name)),
            };
            binding.items(mc).set(mc, 0, bound_in);
            if let Some(name) = name {
                binding.items(mc).set(mc, 1, name);
            }
        }
    }
}

impl<'a, 'gc, K: Copy + PartialEq + fmt::Debug> Engine<'a, 'gc, K> {
    /// Creates an expansion engine for `module`.
    ///
    /// - `keywords`: Language keywords, with optional `ellipsis` (`...`) and `underscore` (`_`) markers.
    /// - `base`: Pre-initialized base module whose exports back the `BASE` scope (`None` leaves only keywords).
    /// - `language`: Language tag; a module can only invoke macros with the same tag.
    #[allow(clippy::too_many_arguments)]
    pub fn new(mc: &'a Mutation<'gc>, symbols: Symbols<'gc>, module: ModuleBuilder<'a, 'gc>, keywords: &[(&str, K)], ellipsis: Option<K>, underscore: Option<K>, base: Option<Gc<'gc, Module>>, language: u8) -> Result<Self, ExpandError> {
        let strings = Strings::new(mc);
        let hasher = Seeded::of(mc)?;
        let mut core_names = Map::with_hasher(hasher);
        for &form in CoreForm::ALL {
            core_names.insert(key(symbols.intern_str(&strings, form.name())?, mc), form);
        }
        let mut keyword_names = Map::with_hasher(hasher);
        for &(name, keyword) in keywords {
            keyword_names.insert(key(symbols.intern_str(&strings, name)?, mc), keyword);
        }
        let abbreviations = Abbreviation::ALL.iter().map(|abbreviation| symbols.intern_str(&strings, abbreviation.name())).collect::<Result<_, _>>()?;
        let mut tree = Tree::new(mc, abbreviations, hasher)?;
        let top = tree.scopes.set(vec![TOP])?;
        let base_set = tree.scopes.set(vec![BASE])?;
        let internal = tree.scopes.set(vec![BASE, INTERNAL])?;
        let core = tree.scopes.set(vec![CORE])?;
        let mut base_cells = Map::with_hasher(hasher);
        let (mut scope_objects, mut scope_numbers) = (Map::with_hasher(hasher), Map::with_hasher(hasher));
        if let Some(base) = base {
            for (name, import) in Imports::all(mc, base).unwrap_or_default().0 {
                base_cells.insert(key(symbols.intern_str(&strings, &name)?, mc), import);
            }
            scope_objects.insert(BASE, SyntaxScope::of(Value::object(mc, base)));
            scope_numbers.insert(Value::object(mc, base).to_bits(), BASE);
        }
        Ok(Self {
            mc,
            strings,
            symbols,
            tree,
            keywords: keyword_names,
            ellipsis,
            underscore,
            core_names,
            prims: Map::with_hasher(hasher),
            labels: Table::new(hasher),
            lambda_scopes: Map::with_hasher(hasher),
            binding_scopes: Map::with_hasher(hasher),
            local_from: None,
            pruning: false,
            warnings: Vec::new(),
            module,
            base_cells,
            bindings: Table::new(hasher),
            top,
            base: base_set,
            internal,
            core,
            language,
            macros: Vec::new(),
            macro_names: Vec::new(),
            macro_refs: Vec::new(),
            macro_keeps_nothing: Vec::new(),
            imported: Map::with_hasher(hasher),
            shared: Map::with_hasher(hasher),
            quoting: false,
            quoted: Vec::new(),
            in_transformer: false,
            compile_time: false,
            unsafety: Unsafety::Outside,
            no_unsafe: false,
            noting: false,
            local_properties: HashMap::new(),
            compile_vars: Vec::new(),
            compile_imported: Vec::new(),
            compile_keeps_nothing: Map::with_hasher(hasher),
            plain_id: None,
            shared_vars: Map::with_hasher(hasher),
            imported_vars: Map::with_hasher(hasher),
            fuel: MACRO_FUEL,
            unwrapped: Map::with_hasher(hasher),
            metas: Map::with_hasher(hasher),
            binding_values: Map::with_hasher(hasher),
            contexts: Map::with_hasher(hasher),
            scope_objects,
            scope_numbers,
        })
    }

    /// Binds `name` to `keyword` for the identifiers that [`Engine::internal`] creates. A program cannot write such an identifier.
    pub fn bind_internal(&mut self, name: &str, keyword: K) -> Result<(), ExpandError> {
        let name_key = key(self.symbols.intern_str(&self.strings, name)?, self.mc);
        Ok(self.bindings.bind(&mut self.tree.scopes, name_key, self.internal, Binding::Keyword(keyword))?)
    }

    /// Returns whether `stx` is an identifier that refers to the keyword for `...`.
    pub fn is_ellipsis(&mut self, stx: Stx) -> Result<bool, ExpandError> {
        if !self.is_id(stx) {
            return Ok(false);
        }
        Ok(match self.resolve(stx)? {
            Binding::Keyword(found) => Some(found) == self.ellipsis,
            Binding::Core(form) => form == CoreForm::Ellipsis,
            _ => false,
        })
    }

    /// Returns whether `stx` is an identifier that refers to the keyword for `_`.
    pub fn is_underscore(&mut self, stx: Stx) -> Result<bool, ExpandError> {
        if !self.is_id(stx) {
            return Ok(false);
        }
        Ok(match self.resolve(stx)? {
            Binding::Keyword(found) => Some(found) == self.underscore,
            Binding::Core(form) => form == CoreForm::Underscore,
            _ => false,
        })
    }

    /// Records a warning of `kind` about `stx`.
    pub fn warn(&mut self, kind: WarningKind, stx: Stx) {
        let span = self.tree.span(stx);
        self.warnings.push(Warning { kind, span });
    }

    pub fn error(&self, kind: impl Into<ExpandErrorKind>, stx: Stx) -> ExpandError {
        self.error_at(kind, self.tree.span(stx))
    }

    pub fn error_at(&self, kind: impl Into<ExpandErrorKind>, span: SyntaxSpan<'gc>) -> ExpandError {
        ExpandError { kind: kind.into(), start: span.start(), end: span.end() }
    }

    /// Snapshots expansion state before expanding a top-level form; pass to [`Engine::roll_back`] after lowering.
    pub fn mark(&self) -> Mark {
        Mark { tree: self.tree.mark(), bindings: self.bindings.mark(), labels: self.labels.mark(), macros: self.macros.len() }
    }

    /// Reclaims per-form nodes, scope sets, local bindings, labels, local macros, and caches allocated since `mark`.
    ///
    /// All module-level definitions must be declared before `mark`. Fresh scope IDs are never reused,
    /// so scope-keyed tables remain valid.
    pub fn roll_back(&mut self, mark: &Mark) {
        let scopes = &mark.tree.scopes;
        let made = self.macros.len() as u32;
        self.bindings.roll_back(&mut self.tree.scopes, mark.bindings);
        self.labels.roll_back(&mut self.tree.scopes, mark.labels);
        self.macros.truncate(mark.macros);
        self.macro_names.truncate(mark.macros);
        self.macro_refs.truncate(mark.macros);
        self.macro_keeps_nothing.truncate(mark.macros);
        let macros = mark.macros as u32;
        self.imported.retain(|_, &mut index| index < macros);
        self.shared.retain(|_, &mut index| index < macros);
        for index in macros..made {
            self.binding_values.remove(&Stamp::Own(1, index));
        }
        self.lambda_scopes.retain(|&scope, _| scopes.keeps_scope(scope));
        self.binding_scopes.retain(|&scope, _| scopes.keeps_scope(scope));
        self.unwrapped.retain(|_, &mut stx| mark.tree.keeps(stx));
        self.metas.retain(|&(set, _), _| scopes.keeps_set(set));
        self.contexts.retain(|&set, _| scopes.keeps_set(set));
        self.tree.roll_back(&mark.tree);
        // A form that failed can leave the flags set.
        self.compile_time = false;
        self.local_from = None;
    }

    /// Forgets which node each syntax object came from or became, and the shared parts of syntax objects. Each is made again when it is needed, so this only saves memory and time:
    /// a module can use a macro in every form, and [`Engine::roll_back`] looks at all that is left here.
    pub fn forget_syntax(&mut self) {
        let bytes = self.unwrapped.len() * size_of::<(u64, Stx)>() + self.metas.len() * size_of::<((Set, usize), SyntaxMeta)>();
        self.tree.scopes.refund(bytes);
        let hasher = *self.unwrapped.hasher();
        // New maps, since a cleared map keeps its size, and going over it takes time in proportion to that.
        self.unwrapped = Map::with_hasher(hasher);
        self.metas = Map::with_hasher(hasher);
        self.contexts = Map::with_hasher(hasher);
    }

    /// Adds the `TOP` scope to `form`, a form that the reader built in the tree.
    pub fn top(&mut self, form: Stx) -> Result<Stx, ExpandError> {
        Ok(self.tree.with(form, TOP, Op::Add)?)
    }

    /// Parses the require spec `spec`: a module's name, a filter around a spec, or a group of specs. A filter is `(only-in spec name ...)`,
    /// `(except-in spec name ...)`, `(prefix-in prefix spec)` or `(rename-in spec (old new) ...)`. Any other list is a group, such as `[a b c]`.
    pub fn require_spec(&mut self, spec: Stx) -> Result<RequireSpec<Stx>, ExpandError> {
        enum Task {
            Parse(Stx),
            Emit(RequireStep<Stx>),
        }
        let mut todo = vec![Task::Parse(spec)];
        let mut steps = Vec::new();
        while let Some(task) = todo.pop() {
            let spec = match task {
                Task::Parse(spec) => spec,
                Task::Emit(step) => {
                    steps.push(step);
                    continue;
                }
            };
            if let Some(module) = self.text(spec) {
                steps.push(RequireStep::Module(module, spec));
                continue;
            }
            let items = self.proper(spec)?;
            let Some((&head, args)) = items.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, spec)) };
            let word = if self.is_id(head) {
                self.text(head)
            } else {
                None
            };
            let (filter, inner) = match (word.as_deref(), args) {
                (Some("only-in"), &[inner, ref ids @ ..]) => (Filter::Only(self.identifiers(ids)?), inner),
                (Some("except-in"), &[inner, ref ids @ ..]) => (Filter::Except(self.identifiers(ids)?), inner),
                (Some("prefix-in"), &[prefix, inner]) if self.is_id(prefix) => (Filter::Prefix(self.text(prefix).expect("an identifier")), inner),
                (Some("rename-in"), &[inner, ref renames @ ..]) => {
                    let mut pairs = Vec::with_capacity(renames.len());
                    for &rename in renames {
                        match *self.proper(rename)?.as_slice() {
                            [old, new] if self.is_id(old) && self.is_id(new) => pairs.push((self.text(old).expect("an identifier"), self.text(new).expect("an identifier"), rename)),
                            _ => return Err(self.error(ExpandErrorKind::BadSyntax, rename)),
                        }
                    }
                    (Filter::Rename(pairs), inner)
                }
                (Some("only-in" | "except-in" | "prefix-in" | "rename-in"), _) => return Err(self.error(ExpandErrorKind::BadSyntax, spec)),
                // A list that is no filter is a group. Its members are parsed in order, then joined.
                _ => {
                    self.tree.scopes.charge(items.len() * size_of::<Task>())?;
                    todo.push(Task::Emit(RequireStep::Group(items.len())));
                    todo.extend(items.into_iter().rev().map(Task::Parse));
                    continue;
                }
            };
            todo.push(Task::Emit(RequireStep::Filter(filter)));
            todo.push(Task::Parse(inner));
        }
        Ok(RequireSpec { steps })
    }

    /// Returns the name of each of the identifiers `ids`, with the identifier. Fails with `BadSyntax` at the first of `ids` that is not an identifier.
    fn identifiers(&mut self, ids: &[Stx]) -> Result<Vec<(String, Stx)>, ExpandError> {
        let mut named = Vec::with_capacity(ids.len());
        for &id in ids {
            if !self.is_id(id) {
                return Err(self.error(ExpandErrorKind::BadSyntax, id));
            }
            named.push((self.text(id).expect("an identifier"), id));
        }
        Ok(named)
    }

    /// Returns the text of `stx` if it is an identifier or a string literal.
    pub fn text(&mut self, stx: Stx) -> Option<String> {
        let string = match self.tree.symbol(stx) {
            Some(symbol) => symbol.name(self.mc),
            None => match self.tree.view(stx).ok()? {
                View::Datum(value) => self.strings.string(value)?,
                _ => return None,
            },
        };
        Some(chars(&self.strings, string).collect())
    }

    /// Converts `error`, the reason why the import `stx` cannot be used, to an expansion error at `stx`.
    pub fn import_error(&self, error: Unusable, stx: Stx) -> ExpandError {
        let kind = match error {
            Unusable::Uninitialized => ExpandErrorKind::Unbound,
        };
        self.error(kind, stx)
    }

    pub fn module_error(&self, error: ModuleError, stx: Stx) -> ExpandError {
        let kind = match error {
            ModuleError::Duplicate => ExpandErrorKind::Duplicate,
            ModuleError::Conflict => ExpandErrorKind::Conflict,
            ModuleError::NotDefined => ExpandErrorKind::NotDefined,
            ModuleError::Immutable => ExpandErrorKind::Immutable,
            ModuleError::Type => ExpandErrorKind::BadSyntax,
            ModuleError::OutOfMemory => OutOfMemory.into(),
        };
        self.error(kind, stx)
    }

    /// Returns `error`, substituting `stx`'s span if `error` has an empty span (e.g. out-of-memory).
    pub fn placed(&self, error: ExpandError, stx: Stx) -> ExpandError {
        if error.start == error.end {
            self.error(error.kind, stx)
        } else {
            error
        }
    }

    /// Resolves identifier `id` to its [`Binding`], loading imported or cross-file macros into `self.macros`.
    pub fn resolve(&mut self, id: Stx) -> Result<Binding<'gc, K>, ExpandError> {
        let symbol = self.tree.symbol(id).expect("only identifiers resolve");
        let set = self.tree.scopes_of(id)?;
        let origin = self.origin(id, set);
        match self.find(symbol, set, origin).map_err(|Ambiguous| self.error(ExpandErrorKind::Ambiguous, id))? {
            Found::Bound(Binding::Import(import)) if import.export.transformer.is_some() => Ok(Binding::Macro(self.imported_macro(import, id)?)),
            Found::Bound(Binding::Import(import)) if import.export.for_syntax => Ok(Binding::CompileTime(self.imported_compile_time(import, id)?)),
            Found::ModuleMacro(slot) => Ok(Binding::Macro(self.module_macro(symbol, slot, id)?)),
            Found::ModuleCompileTime(slot) => Ok(Binding::CompileTime(self.module_compile_time(slot, id)?)),
            Found::Bound(binding) => Ok(binding),
        }
    }

    /// Registers a macro defined in another file of this module (`slot`) in `self.macros` and returns its index.
    fn module_macro(&mut self, symbol: Symbol<'gc>, slot: u32, at: Stx) -> Result<u32, ExpandError> {
        if let Some(&macro_index) = self.shared.get(&slot) {
            return Ok(macro_index);
        }
        let Some((language, transformer)) = self.module.macro_at(slot) else { return Err(self.error(ExpandErrorKind::Unbound, at)) };
        if language != self.language {
            return Err(self.error(ExpandErrorKind::Language, at));
        }
        // Key by symbol if bound by name, or by slot fixnum for anonymous/hygienic macros.
        let name = symbol.value(self.mc);
        let bound_as = if self.module.macro_named(name) == Some(slot) {
            name
        } else {
            Value::fixnum(i64::from(slot)).expect("slots are fixnums")
        };
        let macro_index = u32::try_from(self.macros.len()).map_err(|_| self.error(ExpandErrorKind::Transformer, at))?;
        self.tree.scopes.charge(size_of::<(u32, u32)>())?;
        self.macros.push(transformer);
        self.macro_refs.push(Vec::new());
        self.macro_names.push(Some((self.module.name(), bound_as)));
        self.macro_keeps_nothing.push(self.module.macro_keeps_nothing(slot));
        self.shared.insert(slot, macro_index);
        Ok(macro_index)
    }

    /// Returns the index in `compile_vars` of the compile-time variable that another file of this module keeps in `slot`.
    fn module_compile_time(&mut self, slot: u32, at: Stx) -> Result<u32, ExpandError> {
        if let Some(&index) = self.shared_vars.get(&slot) {
            return Ok(index);
        }
        let Some(cell) = self.module.compile_time_at(slot) else { return Err(self.error(ExpandErrorKind::Unbound, at)) };
        let index = self.kept_compile_time(cell, false, at)?;
        if self.module.compile_time_keeps_nothing(cell) {
            self.compile_keeps_nothing.insert(cell.to_bits(), Vec::new());
        }
        self.shared_vars.insert(slot, index);
        Ok(index)
    }

    /// Returns the index in `compile_vars` of the compile-time variable that `import` names.
    fn imported_compile_time(&mut self, import: Import<'gc>, at: Stx) -> Result<u32, ExpandError> {
        let mc = self.mc;
        let imported_key = (Value::object(mc, import.module).to_bits(), import.export.slot);
        if let Some(&index) = self.imported_vars.get(&imported_key) {
            return Ok(index);
        }
        let items = import.module.items(mc);
        if import.export.slot as usize >= items.len() {
            return Err(self.error(ExpandErrorKind::Unbound, at));
        }
        let cell = items.get(import.export.slot as usize);
        let index = self.kept_compile_time(cell, true, at)?;
        if import.export.keeps_nothing {
            self.compile_keeps_nothing.insert(cell.to_bits(), Vec::new());
        }
        self.imported_vars.insert(imported_key, index);
        Ok(index)
    }

    /// Adds `cell`, the box of a compile-time variable, to `compile_vars`, and returns its index. `imported` says whether another
    /// module defines the variable.
    pub(crate) fn kept_compile_time(&mut self, cell: Value<'gc>, imported: bool, at: Stx) -> Result<u32, ExpandError> {
        let index = u32::try_from(self.compile_vars.len()).map_err(|_| self.error(OutOfMemory, at))?;
        self.tree.scopes.charge(size_of::<Value<'gc>>() + size_of::<(u64, u32, u32)>())?;
        self.compile_vars.push(cell);
        self.compile_imported.push(imported);
        Ok(index)
    }

    /// Returns whether `id` carries `TOP` (originated from this module's source or its own macros).
    pub fn is_own(&mut self, id: Stx) -> Result<bool, ExpandError> {
        let set = self.tree.scopes_of(id)?;
        Ok(self.tree.scopes.contains(set, TOP))
    }

    /// Returns the foreign-macro origin of `id` if it lacks `TOP` (introduced by another module's macro).
    pub fn origin(&self, id: Stx, set: Set) -> Option<Value<'gc>> {
        if self.tree.scopes.contains(set, TOP) {
            None
        } else {
            self.tree.origin(id)
        }
    }

    /// Registers an imported macro transformer in `self.macros` and returns its index.
    fn imported_macro(&mut self, import: Import<'gc>, at: Stx) -> Result<u32, ExpandError> {
        let mc = self.mc;
        let imported_key = (Value::object(mc, import.module).to_bits(), import.export.slot);
        if let Some(&macro_index) = self.imported.get(&imported_key) {
            return Ok(macro_index);
        }
        if import.export.transformer.is_some_and(|language| language != self.language) {
            return Err(self.error(ExpandErrorKind::Language, at));
        }
        let items = import.module.items(mc);
        let transformer = if (import.export.slot as usize) < items.len() {
            items.get(import.export.slot as usize)
        } else {
            Value::UNDEFINED
        };
        if transformer == Value::UNDEFINED {
            return Err(self.error(ExpandErrorKind::Unbound, at));
        }
        let macro_index = u32::try_from(self.macros.len()).map_err(|_| self.error(ExpandErrorKind::Transformer, at))?;
        self.tree.scopes.charge(size_of::<((u64, u32), u32)>())?;
        self.macros.push(transformer);
        self.macro_refs.push(Vec::new());
        self.macro_names.push(Some((Value::object(mc, import.module), internal_name(mc, import))));
        self.macro_keeps_nothing.push(import.export.keeps_nothing);
        self.imported.insert(imported_key, macro_index);
        Ok(macro_index)
    }

    /// Binds `id` to macro `macro_index` at top-level `form`. Source-level identifiers are registered by
    /// name (exportable); macro-introduced ones are registered privately by slot.
    pub fn bind_macro(&mut self, id: Stx, macro_index: u32, form: u32) -> Result<(), ExpandError> {
        self.bind(id, Binding::Macro(macro_index))?;
        let name = self.tree.symbol(id).expect("only identifiers are bound").value(self.mc);
        let transformer = self.macros[macro_index as usize];
        let slot = if self.tree.scopes_of(id)? == self.top {
            let slot = self.module.define_macro(name, form, self.language, transformer).map_err(|error| self.module_error(error, id))?;
            self.macro_names[macro_index as usize] = Some((self.module.name(), name));
            slot
        } else {
            let slot = self.module.define_private_macro(name, form, self.language, transformer).map_err(|error| self.module_error(error, id))?;
            self.macro_names[macro_index as usize] = Some((self.module.name(), Value::fixnum(i64::from(slot)).expect("slots are fixnums")));
            slot
        };
        // Forward quoted-syntax references so `ModuleBuilder::finish` retains them if this macro is reachable.
        let refers_to = std::mem::take(&mut self.macro_refs[macro_index as usize]);
        self.module.macro_refers(slot, refers_to);
        if self.macro_keeps_nothing[macro_index as usize] {
            self.module.set_macro_keeps_nothing(slot);
        }
        Ok(())
    }

    /// Resolves `symbol` using the `origin` binding value attached by a foreign or cross-file macro.
    fn resolve_origin(&self, symbol: Symbol<'gc>, origin: Value<'gc>) -> Found<'gc, K> {
        let mc = self.mc;
        let name_key = key(symbol, mc);
        // Symbols encode keywords; fixnums encode `CoreForm` indices.
        if Symbol::of(origin).is_some() {
            return Found::Bound(self.keywords.get(&name_key).map_or(Binding::Free, |&keyword| Binding::Keyword(keyword)));
        }
        if let Some(index) = origin.as_fixnum() {
            let form = usize::try_from(index).ok().and_then(|index| CoreForm::ALL.get(index));
            return Found::Bound(form.map_or(Binding::Free, |&form| Binding::Core(form)));
        }
        let named = AnyVector::of(origin).filter(|vector| vector.len(mc) == 3);
        let Some((bound_in, key)) = named.and_then(|vector| Some((vector.get(mc, 0)?, vector.get(mc, 1)?))) else { return Found::Bound(Binding::Free) };
        let slot = key.as_fixnum().and_then(|slot| u32::try_from(slot).ok());
        // Cross-file macro from this module (not yet finalized): resolve via `self.module`.
        if bound_in == self.module.name() {
            let found = match (slot, Symbol::of(key)) {
                (Some(slot), _) => Some(slot),
                (None, Some(_)) => self.module.macro_named(key),
                (None, None) => None,
            };
            return match (found.filter(|&slot| self.module.macro_at(slot).is_some()), slot, self.module.binding(key)) {
                (Some(slot), _, _) => Found::ModuleMacro(slot),
                (None, Some(slot), _) => Found::Bound(Binding::Slot(slot)),
                (None, None, Some(module::Binding::Slot(slot))) => Found::Bound(Binding::Slot(slot)),
                (None, None, Some(module::Binding::Import(import))) => Found::Bound(Binding::Import(import)),
                (None, None, None) => Found::Bound(Binding::Free),
            };
        }
        let Some(module) = bound_in.downcast::<Module>(mc) else { return Found::Bound(Binding::Free) };
        let Some(interface) = module::interface(mc, module) else { return Found::Bound(Binding::Free) };
        // Look up by internal name for named bindings, or by slot for macro-introduced hidden bindings.
        let found = match (Symbol::of(key), slot) {
            (Some(name), _) => interface.internal(&chars(&self.strings, name.name(mc)).collect::<String>()),
            (None, Some(slot)) => interface.hidden(slot),
            (None, None) => None,
        };
        Found::Bound(match found {
            Some((name, export)) => Binding::Import(Import { module, export, name }),
            None => Binding::Free,
        })
    }

    /// Resolves `(symbol, set, origin)` against local bindings, foreign origins, core/base scopes, and module bindings.
    pub(crate) fn find(&self, symbol: Symbol<'gc>, set: Set, origin: Option<Value<'gc>>) -> Result<Found<'gc, K>, Ambiguous> {
        let name_key = key(symbol, self.mc);
        if let Some(binding) = self.bindings.resolve(&self.tree.scopes, name_key, set)? {
            return Ok(Found::Bound(binding));
        }
        if let Some(origin) = origin {
            return Ok(self.resolve_origin(symbol, origin));
        }
        // An identifier with the `CORE` scope refers to a core form, even if the module binds the same name.
        if self.tree.scopes.contains(set, CORE) {
            return Ok(Found::Bound(self.core_names.get(&name_key).map_or(Binding::Free, |&form| Binding::Core(form))));
        }
        // An identifier with the `BASE` scope refers to the prelude's binding, even if the module binds the same name.
        let base = self.tree.scopes.contains(set, BASE);
        // Only an identifier with the `TOP` scope refers to the module's bindings by name. Any other identifier comes from another module's expansion.
        let own = self.tree.scopes.contains(set, TOP);
        if own && !base && let Some(slot) = self.module.macro_named(symbol.value(self.mc)) {
            return Ok(Found::ModuleMacro(slot));
        }
        if own && !base && let Some(slot) = self.module.compile_time_named(symbol.value(self.mc)) {
            return Ok(Found::ModuleCompileTime(slot));
        }
        if own && !base && let Some(binding) = self.module.binding(symbol.value(self.mc)) {
            return Ok(Found::Bound(match binding {
                module::Binding::Slot(slot) => Binding::Slot(slot),
                module::Binding::Import(import) => Binding::Import(import),
            }));
        }
        if let Some(&keyword) = self.keywords.get(&name_key) {
            return Ok(Found::Bound(Binding::Keyword(keyword)));
        }
        if base && let Some(&import) = self.base_cells.get(&name_key) {
            return Ok(Found::Bound(Binding::Import(import)));
        }
        Ok(Found::Bound(Binding::Free))
    }

    /// Returns whether `id` refers to an import of the module by its name. It does not if a binding in the code shadows the name, or
    /// if `id` comes from the expansion of another module's macro.
    pub fn names_import(&mut self, id: Stx) -> Result<bool, ExpandError> {
        let symbol = self.tree.symbol(id).expect("only identifiers resolve");
        let set = self.tree.scopes_of(id)?;
        let shadowed = self.bindings.resolve(&self.tree.scopes, key(symbol, self.mc), set).map_err(|Ambiguous| self.error(ExpandErrorKind::Ambiguous, id))?;
        if shadowed.is_some() || !self.tree.scopes.contains(set, TOP) || self.tree.scopes.contains(set, BASE) || self.tree.scopes.contains(set, CORE) {
            return Ok(false);
        }
        let name = symbol.value(self.mc);
        Ok(self.module.macro_named(name).is_none() && matches!(self.module.binding(name), Some(module::Binding::Import(_))))
    }

    pub fn bind(&mut self, id: Stx, binding: Binding<'gc, K>) -> Result<(), ExpandError> {
        let symbol = self.tree.symbol(id).expect("only identifiers are bound");
        let set = self.tree.scopes_of(id)?;
        Ok(self.bindings.bind(&mut self.tree.scopes, key(symbol, self.mc), set, binding)?)
    }

    /// Allocates a local variable for the identifier `id` and binds `id` to it. The variable gets the properties on `id`. If the variable is later bound to a lambda, error reports show the lambda under this name.
    pub fn local(&mut self, id: Stx) -> Result<Var, ExpandError> {
        let var = match self.tree.symbol(id) {
            Some(name) => self.module.locals().named(name.value(self.mc)),
            None => self.fresh(),
        };
        self.bind(id, Binding::Local(var))?;
        let properties = self.properties_on(id)?;
        self.add_local_properties(var, &properties)?;
        Ok(var)
    }

    pub fn fresh(&mut self) -> Var {
        self.module.locals().fresh()
    }

    /// Returns a `Duplicate` error at the second of any two `ids` that have the same name and scopes.
    pub fn distinct(&mut self, ids: &[Stx]) -> Result<(), ExpandError> {
        let mut seen = std::collections::HashSet::new();
        for &id in ids {
            let symbol = self.tree.symbol(id).expect("only identifiers are bound");
            if !seen.insert((key(symbol, self.mc), self.tree.scopes_of(id)?)) {
                return Err(self.error(ExpandErrorKind::Duplicate, id));
            }
        }
        Ok(())
    }

    /// Returns the source position of the form `stx`. Error reports use it for a call or operation expanded from the form.
    pub fn position(&self, stx: Stx) -> Option<Position<'gc>> {
        Position::of(self.mc, self.tree.span(stx))
    }

    /// Returns whether the core forms being made get properties. Code that runs during expansion is compiled, so it gets none.
    pub(crate) fn core_has_properties(&self) -> bool {
        self.noting && !self.compile_time
    }

    pub fn lambda_id(&mut self) -> u32 {
        self.module.locals().lambda()
    }

    /// Returns `stxs` with `scope` added to each.
    pub fn scoped(&mut self, stxs: &[Stx], scope: Scope) -> Result<Vec<Stx>, ExpandError> {
        Ok(stxs.iter().map(|&stx| self.tree.with(stx, scope, Op::Add)).collect::<Result<_, _>>()?)
    }

    pub fn strip(&mut self, stx: Stx) -> Result<Value<'gc>, ExpandError> {
        self.tree.strip(stx).map_err(|error| self.error(error, stx))
    }

    pub fn is_id(&self, stx: Stx) -> bool {
        self.tree.symbol(stx).is_some()
    }

    /// Returns the items of `stx`, or a `BadSyntax` error if `stx` is not a proper list.
    pub fn proper(&mut self, stx: Stx) -> Result<Vec<Stx>, ExpandError> {
        match self.tree.view(stx)? {
            View::List(items, None) => Ok(items),
            _ => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        }
    }

    pub fn symbol(&self, name: &str) -> Result<Symbol<'gc>, ExpandError> {
        Ok(self.symbols.intern_str(&self.strings, name)?)
    }

    /// Creates an identifier named `name` with only the `BASE` scope and the span of `at`. It refers to the base binding of `name`, which code read from source cannot shadow.
    pub fn introduce(&mut self, name: &str, at: Stx) -> Result<Stx, ExpandError> {
        let symbol = self.symbol(name)?;
        let span = self.tree.span(at);
        Ok(self.tree.id(symbol, self.base, span)?)
    }

    /// Records bindings referenced by quoted syntax on `self.module` and collects pending binding-value patches.
    /// Call after all forms are expanded and before [`ModuleBuilder::finish`], then apply [`Sealed::patch`].
    pub fn seal(&mut self) -> Sealed<'gc> {
        let mc = self.mc;
        let own = self.module.name().to_bits();
        // Remaining entries in `quoted` came from runtime quoted syntax, which can escape to other modules.
        for key in std::mem::take(&mut self.quoted) {
            match key.as_fixnum().and_then(|slot| u32::try_from(slot).ok()) {
                Some(slot) => self.module.refer_slot(slot),
                None => self.module.refer(key),
            }
        }
        let mut patches = Vec::new();
        for (stamp, &value) in &self.binding_values {
            let Stamp::Named(bound_in, _) = *stamp else { continue };
            let Some(binding) = Vectors::new(mc).mutable(value).filter(|_| bound_in == own) else { continue };
            let name = binding.items(mc).get(1);
            if name.as_fixnum().is_some() {
                patches.push((binding, Patch::Own));
                continue;
            }
            let patch = match self.module.binding(name) {
                _ if self.module.defines_macro(name) => Patch::Own,
                Some(module::Binding::Slot(_)) => Patch::Own,
                Some(module::Binding::Import(import)) => Patch::Import(Value::object(mc, import.module), internal_name(mc, import)),
                None => continue,
            };
            patches.push((binding, patch));
        }
        Sealed { patches }
    }

    /// Seals binding references, finalizes the module, and patches cached binding values.
    pub fn finish(mut self) -> Result<Gc<'gc, Module>, OutOfMemory> {
        self.settle_properties()?;
        let sealed = self.seal();
        let module = self.module.finish(self.mc)?;
        sealed.patch(self.mc, module);
        Ok(module)
    }

    /// Creates a `CORE`-scoped identifier for `form` with the span of `at`.
    pub fn core_form_id(&mut self, form: CoreForm, at: Stx) -> Result<Stx, ExpandError> {
        self.core_id(form.name(), at)
    }

    /// Creates a `CORE`-scoped identifier named `name` with the span of `at` (unshadowable by module or language bindings).
    /// Prefer [`Engine::core_form_id`] for known core forms.
    pub fn core_id(&mut self, name: &str, at: Stx) -> Result<Stx, ExpandError> {
        let symbol = self.symbol(name)?;
        let span = self.tree.span(at);
        Ok(self.tree.id(symbol, self.core, span)?)
    }

    /// Binds loop label identifier `id` to `label`.
    pub fn bind_label(&mut self, id: Stx, label: Var) -> Result<(), ExpandError> {
        let symbol = self.tree.symbol(id).expect("only identifiers name loops");
        let set = self.tree.scopes_of(id)?;
        Ok(self.labels.bind(&mut self.tree.scopes, key(symbol, self.mc), set, (label, set))?)
    }

    /// Resolves loop label `id`, returning `None` if unbound or [`ExpandErrorKind::LabelInLambda`]
    /// if a lambda scope lies between the loop and `id` (see [`Engine::lambda_scope`]).
    pub fn label(&mut self, id: Stx) -> Result<Option<Var>, ExpandError> {
        let symbol = self.tree.symbol(id).expect("only identifiers name loops");
        let set = self.tree.scopes_of(id)?;
        let found = self.labels.resolve(&self.tree.scopes, key(symbol, self.mc), set).map_err(|Ambiguous| self.error(ExpandErrorKind::Ambiguous, id))?;
        let Some((label, bound)) = found else { return Ok(None) };
        let scopes = &self.tree.scopes;
        if scopes.scopes(set).iter().any(|&scope| self.lambda_scopes.contains_key(&scope) && !scopes.contains(bound, scope)) {
            return Err(self.error(ExpandErrorKind::LabelInLambda, id));
        }
        Ok(Some(label))
    }

    /// Resolves the label that identifier `name` of a `break` or `continue` names.
    pub fn jump_label(&mut self, name: Stx) -> Result<Var, ExpandError> {
        if !self.is_id(name) {
            return Err(self.error(ExpandErrorKind::BadSyntax, name));
        }
        let Some(label) = self.label(name)? else { return Err(self.error(ExpandErrorKind::Label, name)) };
        Ok(label)
    }

    /// Allocates a fresh lambda scope that blocks `break`/`continue` to enclosing loops (see [`Engine::label`]).
    pub fn lambda_scope(&mut self) -> Result<Scope, OutOfMemory> {
        let scope = self.binding_scope()?;
        self.lambda_scopes.insert(scope, ());
        Ok(scope)
    }

    /// Allocates a fresh scope for a local binding form: one that [`Engine::pruned`] removes from syntax quoted inside it.
    pub fn binding_scope(&mut self) -> Result<Scope, OutOfMemory> {
        let scope = self.tree.scopes.fresh()?;
        self.binding_scopes.insert(scope, ());
        Ok(scope)
    }

    /// Starts expanding code that runs during expansion, and returns the start of the code around it, for
    /// [`Engine::end_local`].
    pub fn start_local(&mut self) -> Option<scope::Mark> {
        let mark = self.tree.scopes.mark();
        self.local_from.replace(mark)
    }

    /// Ends what [`Engine::start_local`] started.
    pub fn end_local(&mut self, outer: Option<scope::Mark>) {
        self.local_from = outer;
    }

    /// Returns `stx` without the scopes of the local binding forms around it, as Racket's `quote-syntax` prunes them. In code that
    /// runs during expansion, those are the scopes of its own binding forms: the identifiers that one transformer writes, in a
    /// template, an escape of a `quasisyntax` or a `let` around them, are the same identifiers in its output, while the scopes of
    /// the code around the transformer stay, so a local macro's template refers to a variable of that code and a `letrec-syntax`
    /// macro to itself. Code that runs at run time belongs to the module, which has no local scopes, so it loses all of them:
    /// `(let ((car 1)) #'car)` is the module's `car`. Only the scopes of the node itself are looked at: [`Engine::quote_pruned`]
    /// prunes each node.
    pub fn pruned(&mut self, stx: Stx) -> Result<Stx, OutOfMemory> {
        let set = self.tree.scopes_of(stx)?;
        let outside = |scope: Scope| self.local_from.is_some_and(|from| from.keeps_scope(scope));
        let own: Vec<Scope> = self.tree.scopes.scopes(set).iter().copied().filter(|&scope| !outside(scope) && self.binding_scopes.contains_key(&scope)).collect();
        let mut stx = stx;
        for scope in own {
            stx = self.tree.with(stx, scope, Op::Remove)?;
        }
        Ok(stx)
    }

    /// Resolves `id` to an intrinsic, machine operation, request or `values`, if it names one.
    pub fn primitive(&mut self, id: Stx) -> Result<Option<Prim>, ExpandError> {
        if self.prims.is_empty() {
            for intrinsic in Intrinsic::ALL {
                self.prims.insert(key(self.symbols.intern_str(&self.strings, intrinsic.name())?, self.mc), Prim::Intrinsic(intrinsic));
            }
            self.prims.insert(key(self.symbols.intern_str(&self.strings, "values")?, self.mc), Prim::Values);
            for &op in MachineOp::ALL {
                self.prims.insert(key(self.symbols.intern_str(&self.strings, op.name())?, self.mc), Prim::Machine(op));
            }
            for &request in Request::ALL {
                self.prims.insert(key(self.symbols.intern_str(&self.strings, request.name())?, self.mc), Prim::Request(request));
            }
        }
        let symbol = self.tree.symbol(id).expect("only identifiers name intrinsics");
        Ok(self.prims.get(&key(symbol, self.mc)).copied())
    }

    /// Resolves `id` to a host function of the module's [`Callable`](ragwort_compiler::front::Callable). Fails with
    /// [`ExpandErrorKind::UnknownHost`] if none has that name.
    pub fn host_function(&self, id: Stx) -> Result<Prim, ExpandErrorKind> {
        let symbol = self.tree.symbol(id).expect("only identifiers name host functions");
        // The copy is outside the arena, so its length must have a limit.
        let mut name: String = chars(&self.strings, symbol.name(self.mc)).take(HOST_NAME_LIMIT + 1).collect();
        if let Some(prim) = self.module.callable().find(&name) {
            return Ok(prim);
        }
        if let Some((end, _)) = name.char_indices().nth(SHOWN_NAME) {
            name.truncate(end);
            name.push_str("...");
        }
        Err(ExpandErrorKind::UnknownHost { name: name.into() })
    }

    /// Creates an expander-internal identifier (`INTERNAL` scope) with `at`'s span, unreachable from user source.
    pub fn internal(&mut self, name: &str, at: Stx) -> Result<Stx, ExpandError> {
        let symbol = self.symbol(name)?;
        let span = self.tree.span(at);
        Ok(self.tree.id(symbol, self.internal, span)?)
    }
}
