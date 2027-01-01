//! The elaborator that reads what it knows about libraries from definition files, see `docs/DEFINITION-FILES.md`.
//!
//! It works on the terms and types of the kernel. So a new type needs no code here, only a file. Nothing here is trusted: the kernel checks each term that
//! comes out. What is trusted are some forms of the files, which [`Definitions::trusted`] lists.
//!
//! This is next to the older `elaborate`, which stays until this one can do the same. So far it only checks the definition files themselves.

mod clauses;
mod cases;
mod conditions;
mod effects;
mod enums;
mod holes;
mod items;
mod learned;
mod library;
mod plain;
mod program;
mod records;
mod same_program;
mod terms;
mod types;
mod values;

use std::collections::HashMap;
use std::sync::Arc;

use ragwort_typekernel::{Base, Context, Count, Ctor, Data, Entry, Kernel, Limits, Mode, NumOp, NumRow, Place, Prim, Refusal, Term, TermId};

use self::effects::KernelType;
use crate::sexpr::{SExpr, SExprKind};
use crate::term::{Problem, Span, VarId};
use holes::Hole;
use items::{Header, Item, ItemKind, Variant};
use library::Params;
pub use program::Confirmed;
use program::Global;
use terms::Code;

/// Why a definition is refused. A [`Refusal`] gets its place in the source from the code around it.
#[derive(Debug)]
pub(crate) enum Failure {
    Problem(Problem),
    Refusal(Refusal),
}

impl From<Problem> for Failure {
    fn from(problem: Problem) -> Self {
        Self::Problem(problem)
    }
}

impl From<Refusal> for Failure {
    fn from(refusal: Refusal) -> Self {
        Self::Refusal(refusal)
    }
}

type Elab<T> = Result<T, Failure>;

/// A term with its type and mode.
#[derive(Clone, Copy, Debug)]
struct Typed {
    term: TermId,
    ty: TermId,
    mode: Mode,
}

#[derive(Clone, Debug)]
struct Local {
    name: String,
    /// The variable of a module.
    var: Option<VarId>,
    /// The number of variables outside of this one.
    level: u32,
}

/// The variables in scope. Definitions are the outermost ones, and only [`Definitions::names`] has their names.
#[derive(Clone, Debug)]
struct Scope {
    locals: Vec<Local>,
    /// What the tests around the code say. Later facts are narrower.
    facts: Vec<Fact>,
    /// The variants that tests ruled out.
    excluded: Vec<Excluded>,
    /// What the stored tests say, see `learned.rs`.
    stored: Vec<learned::StoredFact>,
    context: Context,
    depth: u32,
}

/// The variable `level` as a value of a narrower type.
#[derive(Clone, Copy, Debug)]
struct Fact {
    level: u32,
    value: Typed,
    /// The number of variables in scope of the value.
    depth: u32,
}

/// The variable `level` is not of this variant of an enum.
#[derive(Clone, Copy, Debug)]
struct Excluded {
    level: u32,
    variant: u32,
    /// The tested value, and the proof that the test failed. Both are below `depth` variables.
    value: TermId,
    proof: TermId,
    depth: u32,
}

/// What the definitions of an enum say about one of its variants.
#[derive(Clone, Copy, Debug)]
struct VariantTest {
    variant: u32,
    /// The level of the test for a value of the enum, if the module uses it.
    test: Option<u32>,
    /// The level of the definition that gives the value as this variant, if each other one is ruled out. It needs the tests for all others.
    last: Option<u32>,
}

/// The levels of the definitions of a `coerce:` form.
#[derive(Clone, Copy, Debug)]
struct Coercion {
    total: u32,
    /// The same as a program, for parts whose conversion is one. Only a form that converts parts has this.
    program: Option<u32>,
}

#[derive(Clone, Copy, Debug)]
enum TypeName {
    Base(TermId),
    Data(u32),
    Kernel(KernelType),
    /// A `define-type`, which is a variable with a known value.
    Defined { level: u32, params: usize },
}

#[derive(Clone, Debug)]
enum Name {
    Variable(u32),
    /// A primitive of the kernel, or a test.
    Constant(TermId),
    Constructor { data: u32, ctor: u32 },
    Overload(Arc<Overload>),
    Inline(Arc<Inline>),
    Refused(String),
}

#[derive(Debug)]
struct Inline {
    params: Vec<String>,
    body: SExpr,
}

#[derive(Clone, Debug)]
struct Overload {
    alternatives: Vec<String>,
    fold: bool,
    /// Whether more arguments are compared in pairs, as in `(< a b c)`.
    chain: bool,
    /// Where the alternatives start that are only for a first argument that is an `Any`. Other values that could become an `Any` do not get them.
    any: Option<usize>,
    otherwise: Option<String>,
    /// The procedure with its rest parameter, for a place that needs all numbers of arguments.
    whole: Option<String>,
}

/// The names of a data type, which the kernel does not know.
#[derive(Clone, Debug, PartialEq, Eq)]
enum NativeForm {
    Null,
    Pair,
    /// The only part itself.
    Part,
    /// This symbol.
    Symbol(String),
}

impl VariantNames {
    /// Returns the symbol that the variant is, if its enum has `#:symbols`.
    fn symbol(&self) -> Option<&str> {
        match &self.native {
            Some(NativeForm::Symbol(name)) => Some(name),
            _ => None,
        }
    }
}

/// Where a data type comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DataForm {
    /// A definition file.
    Defined,
    /// A `struct:`, or a variant of an `enum:`.
    Struct,
    Enum,
    /// An `enum:` with `#:symbols`.
    Symbols,
    /// The kernel's constructor only says how the type behaves. It has a field for each parameter, and no program makes or reads one.
    Opaque,
    Record,
    /// A procedure with a part for each number of arguments.
    Clauses,
    /// The several values of a result.
    Values,
}

impl DataForm {
    /// Returns whether the kernel's fields are those of a table when the program runs.
    fn is_table(self) -> bool {
        matches!(self, Self::Struct | Self::Record)
    }
}

#[derive(Clone, Debug)]
struct DataNames {
    name: String,
    form: DataForm,
    /// The enum of a variant.
    owner: Option<u32>,
    params: usize,
    variants: Vec<VariantNames>,
    /// Whether untyped code can use the values.
    safe: bool,
}

#[derive(Clone, Debug)]
struct VariantNames {
    name: String,
    /// The value of the runtime that a `runtime-form:` says.
    native: Option<NativeForm>,
    fields: Vec<String>,
    mutable: Vec<bool>,
}

/// In the branch where `test` gave `result`, its argument is a value of the definition `level`.
#[derive(Clone, Debug)]
pub struct Narrow {
    pub test: String,
    pub result: bool,
    pub level: u32,
}

/// What the definition files say, in a kernel that has accepted it.
#[derive(Clone)]
pub struct Definitions {
    kernel: Kernel,
    scope: Scope,
    /// The lemmas about `if`, once they are defined.
    cases: Option<cases::CaseLemmas>,
    names: HashMap<String, Name>,
    types: HashMap<String, TypeName>,
    data: Vec<DataNames>,
    texts: HashMap<String, String>,
    /// What can break the types of a program, and how. See [`Definitions::danger`].
    dangers: HashMap<String, String>,
    /// The type of each kind of literals.
    literals: HashMap<String, TermId>,
    /// The number of kernel types that have only a number.
    others: u32,
    common: Vec<TermId>,
    /// The same with type variables, which are the innermost variables of the type, and their number.
    common_shapes: Vec<(usize, TermId)>,
    coercions: Vec<Coercion>,
    narrows: Vec<Narrow>,
    variant_tests: Vec<VariantTest>,
    hints: Vec<(u32, u32, String)>,
    specials: HashMap<String, String>,
    /// What a definition such as `not` gives for a true argument and for a false one, if it only tests its argument.
    answers: HashMap<String, (bool, bool)>,
    trusted: Vec<String>,
    /// The library that the next definitions are about, and that of each name.
    library: String,
    libraries: HashMap<String, String>,
    /// The procedures that join two parts of a long constant, with the names of the data types.
    joins: Vec<(String, String)>,
    holes: Vec<Hole>,
    /// The variables of the module that is checked.
    globals: Vec<Option<Global>>,
    /// The numbers of symbols and keywords in the kernel, by the kind and the name.
    symbols: HashMap<(u32, String), u32>,
    nesting: u32,
    /// How often a call can still be tried in another way. This keeps the work small for a wrong program.
    retries: u32,
    /// How many more parts of values one item can convert. Deep types that do not fit would otherwise take exponential time.
    conversions: u32,
    /// The structs of the module by their names. A name of an imported one means nothing here.
    structs: HashMap<String, u32>,
    /// The number of the first struct. The others follow in the order of the module.
    first_struct: u32,
    /// The number of definitions before the variables of the module.
    libraries_depth: u32,
    /// The procedures with a rest parameter, by their names, with their types. See [`Definitions::define_calls`].
    variadic: HashMap<String, SExpr>,
    /// The data types of procedures with several numbers of arguments.
    shapes: HashMap<(clauses::Shape, bool), u32>,
    /// The data types of the records, by the sorted names of their fields.
    records: HashMap<Vec<String>, u32>,
    /// The data types of several values, by their number.
    several: HashMap<usize, u32>,
    /// The operations that take this number of values from untyped code.
    receivers: HashMap<values::Taken, u32>,
    /// What the variables of the module say about their procedures.
    procedures: crate::term::Procedures,
}

impl Definitions {
    /// The files of ragwort itself, in the order in which they use each other.
    pub const FILES: &'static [(&'static str, &'static str)] = &[
        ("core", include_str!("../../../definitions/core.rg")),
        ("number", include_str!("../../../definitions/number.rg")),
        ("list", include_str!("../../../definitions/list.rg")),
        ("vector", include_str!("../../../definitions/vector.rg")),
        ("table", include_str!("../../../definitions/table.rg")),
        ("effect", include_str!("../../../definitions/effect.rg")),
        ("general", include_str!("../../../definitions/general.rg")),
        ("string", include_str!("../../../definitions/string.rg")),
        ("bytevector", include_str!("../../../definitions/bytevector.rg")),
        ("control", include_str!("../../../definitions/control.rg")),
    ];

    /// The errors of the language, each with the values that its text can use.
    pub const ERRORS: &'static [(&'static str, &'static [&'static str])] = &[
        ("mismatch", &["expected", "got"]),
        ("record-mutable", &["name", "type"]),
        ("arity", &["name", "expected", "count"]),
        ("lambda-arity", &["expected", "count"]),
        ("unbound", &["name"]),
        ("unknown-type", &["name"]),
        ("nullable-suffix", &["name", "type"]),
        ("type-arguments", &["name", "expected", "count"]),
        ("not-procedure", &["name", "got"]),
        ("untyped-parameter", &["name"]),
        ("unknown-hole", &[]),
        ("no-field", &["type", "name"]),
        ("not-matched", &["got"]),
        ("several-values", &["type"]),
        ("value-count", &["expected", "count"]),
        ("missing-arm", &["name"]),
        ("unknown-variant", &["name", "type"]),
        ("pattern-arity", &["name", "expected", "count"]),
        ("unproven", &["statement"]),
        ("not-absurd", &["name"]),
        ("not-total", &["name"]),
        ("unsupported", &["what"]),
        ("kernel", &["reason"]),
        ("too-large", &[]),
        ("immutable", &["name", "type"]),
        ("untyped-use", &["name"]),
        ("untyped-set", &["name"]),
        ("unknown-export", &["name"]),
        ("undefined", &["name"]),
        ("duplicate-field", &["name"]),
        ("duplicate-type", &["name"]),
        ("duplicate-variant", &["name", "type"]),
    ];

    /// Definitions nested this deeply still fit the native stack in a debug build.
    const MAX_NESTING: u32 = 400;
    const MAX_RETRIES: u32 = 2000;
    const MAX_CONVERSIONS: u32 = 20_000;
    const LIMITS: Limits = Limits { steps: 50_000_000, depth: 1000 };

    pub fn new() -> Self {
        Self {
            kernel: Kernel::new(Self::LIMITS),
            scope: Scope { locals: Vec::new(), facts: Vec::new(), excluded: Vec::new(), stored: Vec::new(), context: Context::EMPTY, depth: 0 },
            cases: None,
            names: HashMap::new(),
            types: HashMap::new(),
            data: Vec::new(),
            texts: HashMap::new(),
            dangers: HashMap::new(),
            literals: HashMap::new(),
            others: 0,
            common: Vec::new(),
            common_shapes: Vec::new(),
            coercions: Vec::new(),
            narrows: Vec::new(),
            variant_tests: Vec::new(),
            hints: Vec::new(),
            specials: HashMap::new(),
            answers: HashMap::new(),
            trusted: Vec::new(),
            library: String::new(),
            libraries: HashMap::new(),
            joins: Vec::new(),
            holes: Vec::new(),
            globals: Vec::new(),
            symbols: HashMap::new(),
            nesting: 0,
            retries: Self::MAX_RETRIES,
            conversions: Self::MAX_CONVERSIONS,
            structs: HashMap::new(),
            variadic: HashMap::new(),
            shapes: HashMap::new(),
            records: HashMap::new(),
            several: HashMap::new(),
            receivers: HashMap::new(),
            procedures: crate::term::Procedures::default(),
            first_struct: 0,
            libraries_depth: 0,
        }
    }

    /// Adds the definitions of a file. The kernel checks each one, except for the trusted forms.
    pub fn load(&mut self, source: &str) -> Result<(), Problem> {
        if self.cases.is_none() {
            self.start_item();
            self.define_cases().map_err(|failure| self.as_problem(failure, Span::default()))?;
        }
        for item in Item::read_all(source)? {
            self.holes.clear();
            self.start_item();
            let result = self.item(&item);
            if let Err(failure) = self.located(result, item.span) {
                return Err(self.as_problem(failure, item.span));
            }
        }
        Ok(())
    }

    fn start_item(&mut self) {
        self.nesting = 0;
        self.retries = Self::MAX_RETRIES;
        self.conversions = Self::MAX_CONVERSIONS;
    }

    /// Returns how the library procedure or operation `name` can break the types of a program, if a `danger:` says so. The text goes on after the name.
    pub fn danger(&self, name: &str) -> Option<&str> {
        self.dangers.get(name).map(String::as_str)
    }

    /// Returns the forms that nothing checks, in order.
    pub fn trusted(&self) -> &[String] {
        &self.trusted
    }

    /// Returns whether a file says something about the library procedure `name`.
    pub fn has_procedure(&self, name: &str) -> bool {
        self.specials.contains_key(name) || self.names.get(name).is_some_and(|found| !matches!(found, Name::Constructor { .. }))
    }

    /// Returns the library that a name belongs to.
    pub fn library_of(&self, name: &str) -> Option<&str> {
        self.libraries.get(name).map(String::as_str)
    }

    /// Returns the first procedure after a `#:join` that no file defines. It can be defined after the `runtime-form:`.
    pub fn missing_join(&self) -> Option<&str> {
        let (_, name) = self.joins.iter().find(|(_, name)| !self.names.contains_key(name))?;
        Some(name)
    }

    pub fn narrows(&self) -> &[Narrow] {
        &self.narrows
    }

    /// Returns the text of an error, as the files have it.
    pub fn text(&self, key: &str) -> Option<&str> {
        self.texts.get(key).map(String::as_str)
    }

    /// Returns the type of a definition or of each alternative of an overload, as it is written in programs.
    pub fn types_of(&mut self, name: &str) -> Vec<String> {
        let alternatives = match self.names.get(name) {
            Some(Name::Overload(overload)) => overload.alternatives.clone(),
            Some(_) => vec![name.to_string()],
            None => Vec::new(),
        };
        let scope = self.scope.clone();
        let mut types = Vec::with_capacity(alternatives.len());
        for alternative in alternatives {
            if let Ok(value) = self.named(&scope, &alternative, Span::default()) {
                types.push(self.show(&scope, value.ty));
            }
        }
        types
    }

    // Problems

    fn problem(&self, key: &str, values: &[(&str, String)], span: Span) -> Problem {
        let mut message = match self.texts.get(key) {
            Some(text) => Self::filled(text, values),
            // Only a file before the texts can come here.
            None => format!("{key}: {values:?}"),
        };
        // The tests of enums have names here that no program has.
        if message.contains("Variant:") || message.contains("Enum:") {
            for data in self.first_struct..self.data.len() as u32 {
                if let Some(name) = self.enum_test(data) {
                    message = message.replace(&name, &format!("{}?", self.data[data as usize].name));
                }
            }
        }
        Problem { message, span }
    }

    fn filled(text: &str, values: &[(&str, String)]) -> String {
        let mut message = text.to_string();
        for (name, value) in values {
            message = message.replace(&format!("{{{name}}}"), value);
        }
        message
    }

    fn unsupported(&self, what: &str, span: Span) -> Failure {
        self.problem("unsupported", &[("what", what.to_string())], span).into()
    }

    fn as_problem(&self, failure: Failure, span: Span) -> Problem {
        match failure {
            Failure::Problem(problem) => problem,
            Failure::Refusal(Refusal::Limit) => self.problem("too-large", &[], span),
            Failure::Refusal(refusal) => self.problem("kernel", &[("reason", refusal.message(&self.kernel.store))], span),
        }
    }

    /// Gives a refusal of the kernel its place in the source.
    fn located<T>(&self, result: Elab<T>, span: Span) -> Elab<T> {
        match result {
            Err(failure @ Failure::Refusal(_)) => Err(self.as_problem(failure, span).into()),
            result => result,
        }
    }

    /// Returns the help for a mismatch between two data types.
    fn hint(&self, found: TermId, wanted: TermId) -> Option<&str> {
        let found = self.data_of(found)?;
        let wanted = self.data_of(wanted)?;
        let (_, _, text) = self.hints.iter().find(|(from, to, _)| *from == found && *to == wanted)?;
        Some(text)
    }

    fn data_of(&self, ty: TermId) -> Option<u32> {
        let Term::App(_, function, _) = self.kernel.store.get(ty) else { return None };
        match self.kernel.store.get(function) {
            Term::Data(data) => Some(data),
            _ => None,
        }
    }

    // Names

    fn add(&mut self, term: Term) -> Elab<TermId> {
        Ok(self.kernel.store.add(term)?)
    }

    fn extend(&mut self, scope: &Scope, name: &str, entry: Entry) -> Elab<Scope> {
        self.extend_as(scope, name, None, entry)
    }

    fn extend_as(&mut self, scope: &Scope, name: &str, var: Option<VarId>, entry: Entry) -> Elab<Scope> {
        let mut inside = scope.clone();
        inside.context = self.kernel.extend(scope.context, entry)?;
        inside.locals.push(Local { name: name.to_string(), var, level: scope.depth });
        inside.depth += 1;
        Ok(inside)
    }

    /// Returns the variable with `level` variables outside of it.
    fn variable(&mut self, scope: &Scope, level: u32) -> Elab<Typed> {
        let index = scope.depth - 1 - level;
        let term = self.kernel.store.var(index)?;
        let ty = self.kernel.store.entry_type(scope.context, index)?.ok_or(Refusal::Rule("unbound variable"))?;
        let mode = if self.kernel.store.entry(scope.context, index).is_some_and(|entry| entry.late) {
            Mode::Prog
        } else {
            Mode::Total
        };
        Ok(Typed { term, ty, mode })
    }

    fn local(&mut self, scope: &Scope, name: &str) -> Elab<Option<Typed>> {
        // A name in a definition file never means a variable of a module.
        match scope.locals.iter().rev().find(|local| local.name == name && local.var.is_none()) {
            Some(local) => Ok(Some(self.variable(scope, local.level)?)),
            None => Ok(None),
        }
    }

    fn global_name(&self, index: usize) -> Option<String> {
        let level = (self.scope.depth as usize).checked_sub(1 + index)? as u32;
        let (name, _) = self.names.iter().find(|(_, named)| matches!(named, Name::Variable(other) if *other == level))?;
        Some(name.clone())
    }

    fn type_of_constant(&mut self, scope: &Scope, term: TermId) -> Elab<TermId> {
        Ok(self.kernel.infer(Place::Erased, scope.context, term)?.ty)
    }

    fn bind(&mut self, name: &str, meaning: Name, span: Span) -> Elab<()> {
        if self.names.contains_key(name) {
            return Err(Problem { message: format!("`{name}` is defined twice"), span }.into());
        }
        self.names.insert(name.to_string(), meaning);
        self.libraries.insert(name.to_string(), self.library.clone());
        Ok(())
    }

    /// Adds a variable for a definition, and returns its level.
    fn bind_variable(&mut self, name: &str, context: Context, span: Span) -> Elab<u32> {
        let level = self.scope.depth;
        self.bind(name, Name::Variable(level), span)?;
        self.scope.context = context;
        self.scope.depth += 1;
        Ok(level)
    }

    fn bind_type(&mut self, name: &str, meaning: TypeName, span: Span) -> Elab<()> {
        if self.types.contains_key(name) {
            return Err(Problem { message: format!("the type `{name}` is defined twice"), span }.into());
        }
        self.types.insert(name.to_string(), meaning);
        Ok(())
    }

    // Items

    fn item(&mut self, item: &Item) -> Elab<()> {
        let span = item.span;
        let scope = self.scope.clone();
        match &item.kind {
            ItemKind::Library(name) => self.library.clone_from(name),
            ItemKind::Message { key, text } => {
                self.texts.insert(key.clone(), text.clone());
            }
            ItemKind::PrimitiveType { name, kernel_name, literal } => self.primitive_type(name, kernel_name, literal.as_deref(), span)?,
            ItemKind::Untyped(names) => self.untyped(names, span)?,
            ItemKind::KernelType { name, kernel_name } => {
                let kind = KernelType::named(kernel_name).ok_or_else(|| Problem { message: format!("the kernel has no type `{kernel_name}`"), span })?;
                self.bind_type(name, TypeName::Kernel(kind), span)?;
            }
            ItemKind::Enum { name, type_vars, variants } => self.declare_enum(name, type_vars, variants, span)?,
            ItemKind::Opaque { name, params, view } => self.declare_opaque(name, params, *view, span)?,
            ItemKind::Subtype(header) => {
                let ty = self.header_type(header, Mode::Total, &[])?;
                let context = self.kernel.assume(scope.context, Count::Many, ty)?;
                let total = self.bind_variable(&header.name, context, span)?;
                self.coercions.push(Coercion { total, program: None });
            }
            ItemKind::DefineType { name, params, ty } => self.define_type(name, params, ty, span)?,
            ItemKind::Total(header) => {
                self.define_total(header, &[], span)?;
                if let Some(answers) = header.answers() {
                    self.answers.insert(header.name.clone(), answers);
                }
            }
            ItemKind::Coerce(header) => {
                let total = self.define_total(header, &[], span)?;
                let program = if header.params.len() > 1 {
                    let arrow = SExpr { kind: SExprKind::Symbol("->".to_string()), span };
                    let mut header = header.clone();
                    header.name += " as a program";
                    for (_, ty) in &mut header.params {
                        *ty = Self::replaced(ty, "=>", &arrow);
                    }
                    Some(self.define_program(&header, span)?)
                } else {
                    None
                };
                self.coercions.push(Coercion { total, program });
            }
            ItemKind::Narrow { test, result, header } => {
                let Some((name, [_])) = test.call() else {
                    return Err(test.problem("expected `(test x)`").into());
                };
                let level = self.define_total(header, &[(test.clone(), *result)], span)?;
                self.narrows.push(Narrow { test: name.to_string(), result: *result, level });
            }
            ItemKind::Define(header) => {
                self.define_program(header, span)?;
            }
            ItemKind::Primitive { name, ty } if Params::has_sections(ty) => self.signature(name, ty, span)?,
            ItemKind::Primitive { name, ty } => {
                let ty = self.ty(&scope, ty)?;
                let context = self.kernel.assume(scope.context, Count::Many, ty)?;
                self.bind_variable(name, context, span)?;
            }
            ItemKind::PrimitiveEach { name, variable, types, ty, fold, otherwise } => {
                let mut alternatives = Vec::with_capacity(types.len());
                for each in types {
                    let alternative = format!("{name}/{}", each.name("a type name")?.to_lowercase());
                    let ty = self.ty(&scope, &Self::replaced(ty, variable, each))?;
                    // A closed type is the same below the alternatives before it.
                    let context = self.kernel.assume(self.scope.context, Count::Many, ty)?;
                    self.bind_variable(&alternative, context, span)?;
                    alternatives.push(alternative);
                }
                self.bind(name, Name::Overload(Arc::new(Overload { alternatives, fold: *fold, chain: false, any: None, otherwise: otherwise.clone(), whole: None })), span)?;
            }
            ItemKind::Test { name, ty } => {
                let ty = self.ty(&scope, ty)?;
                let has_native_form = self.literals.get("null") == Some(&ty);
                match self.kernel.store.get(ty) {
                    Term::Base(base) if !has_native_form => {
                        let test = self.add(Term::Prim(Prim::Is(base)))?;
                        self.bind(name, Name::Constant(test), span)?;
                    }
                    _ => self.opaque_test(name, ty, span)?,
                }
            }
            ItemKind::TestOf(header) => self.test_of(header, span)?,
            ItemKind::Kernel { name, operation } => {
                let operation = Self::operation(operation).ok_or_else(|| Problem { message: "the kernel has no such operation".to_string(), span })?;
                let operation = self.add(Term::Prim(operation))?;
                self.bind(name, Name::Constant(operation), span)?;
            }
            ItemKind::Overload { name, alternatives, any, fold, chain, otherwise } => {
                for alternative in alternatives {
                    if !matches!(self.names.get(alternative), Some(Name::Variable(_) | Name::Constant(_))) {
                        return Err(self.problem("unbound", &[("name", alternative.clone())], span).into());
                    }
                }
                let overload = Overload { alternatives: alternatives.clone(), fold: *fold, chain: *chain, any: *any, otherwise: otherwise.clone(), whole: None };
                self.bind(name, Name::Overload(Arc::new(overload)), span)?;
            }
            ItemKind::RuntimeForm { data, forms, join } => {
                self.runtime_form(data, forms, span)?;
                if let Some(join) = join {
                    self.joins.push((data.clone(), join.clone()));
                }
            }
            ItemKind::Inline { name, params, body } => {
                self.bind(name, Name::Inline(Arc::new(Inline { params: params.clone(), body: body.clone() })), span)?;
            }
            ItemKind::CommonType { vars, ty } => {
                let sort = self.sort()?;
                let mut inside = scope;
                for var in vars {
                    inside = self.extend(&inside, var, Entry::plain(Count::Erased, sort))?;
                }
                let ty = self.ty(&inside, ty)?;
                if vars.is_empty() {
                    self.common.push(ty);
                } else {
                    self.common_shapes.push((vars.len(), ty));
                }
            }
            ItemKind::Special { name, form } => {
                self.specials.insert(name.clone(), form.clone());
            }
            ItemKind::Hint { from, to, text } => {
                let (Some(from), Some(to)) = (self.head_data(from), self.head_data(to)) else {
                    return Err(Problem { message: "a `hint:` is about two `enum:` or `struct:` types".to_string(), span }.into());
                };
                self.hints.push((from, to, text.clone()));
            }
            ItemKind::Danger { name, text } => {
                self.dangers.insert(name.clone(), text.clone());
            }
            ItemKind::Refuse { name, text } => self.bind(name, Name::Refused(text.clone()), span)?,
        }
        if item.kind.is_trusted() {
            self.trusted.push(Self::title(&item.kind));
        }
        Ok(())
    }

    /// Adds a test for an `Any` whose answer types cannot compute, since the runtime sees values of several kernel types as the same.
    fn opaque_test(&mut self, name: &str, ty: TermId, span: Span) -> Elab<()> {
        let any = self.add(Term::Base(Base::Any))?;
        // An `Any` does not say what the parts of the value are, so using it as the type is a program if there are any.
        let mode = match self.kernel.store.get(ty) {
            Term::Base(_) => Mode::Total,
            _ => Mode::Prog,
        };
        let ty = self.kernel.store.shift(ty, 2)?;
        self.assumed_test(name, &[], any, mode, ty, span)
    }

    /// Adds a test for a value of the type in the header. If it is true, the value has the other type.
    fn test_of(&mut self, header: &Header, span: Span) -> Elab<()> {
        let sort = self.sort()?;
        let mut inside = self.scope.clone();
        for var in &header.type_vars {
            inside = self.extend(&inside, var, Entry::plain(Count::Erased, sort))?;
        }
        let domain = self.ty(&inside, &header.params[0].1)?;
        let result = self.ty(&inside, &header.result)?;
        let result = self.kernel.store.shift(result, 2)?;
        self.assumed_test(&header.name, &vec![(Count::Erased, sort); header.type_vars.len()], domain, Mode::Total, result, span)
    }

    /// Adds the test `name` and what a true answer says. `domain` is below the type variables, and `result` also below the value and the proof.
    fn assumed_test(&mut self, name: &str, type_vars: &[(Count, TermId)], domain: TermId, mode: Mode, result: TermId, span: Span) -> Elab<()> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let mut params = type_vars.to_vec();
        params.push((Count::Many, domain));
        let test = self.kernel.store.function_type(&params, Mode::Total, bool_type)?;
        let context = self.kernel.assume(self.scope.context, Count::Many, test)?;
        let level = self.bind_variable(name, context, span)?;
        let below = type_vars.len() as u32;
        let mut arguments = Vec::with_capacity(params.len());
        for (index, (count, _)) in (0..).zip(&params) {
            arguments.push((*count, self.kernel.store.var(below - index)?));
        }
        let arguments = self.argument_list(&arguments)?;
        let function = self.kernel.store.var(self.scope.depth - level + below)?;
        let answer = self.add(Term::App(Mode::Total, function, arguments))?;
        let statement = self.kernel.store.gives(answer, true)?;
        params.push((Count::Erased, statement));
        // The types were made before the variable of the test.
        for (index, (_, param)) in (0..).zip(&mut params).take(type_vars.len() + 1) {
            *param = self.kernel.store.shift_from(*param, index, 1)?;
        }
        let result = self.kernel.store.shift_from(result, below + 2, 1)?;
        let narrow = self.kernel.store.function_type(&params, mode, result)?;
        let context = self.kernel.assume(self.scope.context, Count::Many, narrow)?;
        let level = self.bind_variable(&format!("{name} gives"), context, span)?;
        self.narrows.push(Narrow { test: name.to_string(), result: true, level });
        Ok(())
    }

    /// Returns the form and the name of a trusted definition, for reports.
    fn title(kind: &ItemKind) -> String {
        match kind {
            ItemKind::Primitive { name, .. } => format!("primitive: {name}"),
            ItemKind::PrimitiveEach { name, .. } => format!("primitive-each: {name}"),
            ItemKind::Test { name, .. } => format!("test: {name}"),
            ItemKind::TestOf(header) => format!("test: {}", header.name),
            ItemKind::Kernel { name, .. } => format!("kernel: {name}"),
            ItemKind::PrimitiveType { name, .. } => format!("primitive-type: {name}"),
            ItemKind::KernelType { name, .. } => format!("kernel-type: {name}"),
            ItemKind::Untyped(names) => format!("untyped: {}", names.join(" ")),
            ItemKind::RuntimeForm { data, .. } => format!("runtime-form: {data}"),
            _ => String::new(),
        }
    }

    fn head_data(&self, form: &SExpr) -> Option<u32> {
        let name = match form.call() {
            Some((name, _)) => name,
            None => form.symbol()?,
        };
        match self.types.get(name) {
            Some(TypeName::Data(data)) => Some(*data),
            _ => None,
        }
    }

    /// Replaces the name `variable` in a type by another form.
    fn replaced(form: &SExpr, variable: &str, by: &SExpr) -> SExpr {
        match &form.kind {
            SExprKind::Symbol(name) if name == variable => by.clone(),
            SExprKind::List(shape, items, tail) => {
                let items = items.iter().map(|item| Self::replaced(item, variable, by)).collect();
                SExpr { kind: SExprKind::List(*shape, items, tail.clone()), span: form.span }
            }
            _ => form.clone(),
        }
    }

    fn operation(words: &[String]) -> Option<Prim> {
        if let [operation] = words {
            return match operation.as_str() {
                "is-nil" => Some(Prim::IsNil),
                "copy-resumption" => Some(Prim::Copy),
                "call/cc" => Some(Prim::CallCc),
                "cancel-resumption" => Some(Prim::Cancel),
                _ => None,
            };
        }
        let [operation, row] = words else { return None };
        let operation = match operation.as_str() {
            "add" => NumOp::Add,
            "sub" => NumOp::Sub,
            "mul" => NumOp::Mul,
            "div" => NumOp::Div,
            "less" => NumOp::Less,
            "equal" => NumOp::Equal,
            _ => return None,
        };
        let row = match row.as_str() {
            "exact" => NumRow::Exact,
            "float" => NumRow::Float,
            "number" => NumRow::Number,
            _ => return None,
        };
        Some(Prim::Arith(operation, row))
    }

    fn primitive_type(&mut self, name: &str, kernel_name: &str, literal: Option<&str>, span: Span) -> Elab<()> {
        let base = match kernel_name {
            "any" => Base::Any,
            "never" => Base::Never,
            "big-int" => Base::BigInt,
            "float" => Base::Float,
            "number" => Base::Number,
            "string" => Base::String,
            "bool" => Base::Bool,
            "void" => Base::Void,
            "nil" => Base::Nil,
            "none" => Base::None,
            "other" => {
                self.others += 1;
                Base::Other(self.others - 1)
            }
            _ => return Err(Problem { message: format!("the kernel has no type `{kernel_name}`"), span }.into()),
        };
        let ty = self.add(Term::Base(base))?;
        if let Some(literal) = literal {
            self.literals.insert(literal.to_string(), ty);
        }
        self.bind_type(name, TypeName::Base(ty), span)
    }

    fn define_type(&mut self, name: &str, params: &[(String, SExpr)], ty: &SExpr, span: Span) -> Elab<()> {
        let mut inside = self.scope.clone();
        let mut domains = Vec::with_capacity(params.len());
        for (param, domain) in params {
            let domain = self.ty(&inside, domain)?;
            domains.push(domain);
            inside = self.extend(&inside, param, Entry::plain(Count::Many, domain))?;
        }
        let mut value = self.ty(&inside, ty)?;
        if !domains.is_empty() {
            value = self.add(Term::Body(Mode::Total, value))?;
            for domain in domains.into_iter().rev() {
                value = self.add(Term::Lam(Count::Many, domain, value))?;
            }
        }
        let level = self.scope.depth;
        self.scope.context = self.kernel.define(self.scope.context, Count::Erased, value)?;
        self.scope.depth += 1;
        self.bind_type(name, TypeName::Defined { level, params: params.len() }, span)
    }

    fn declare_enum(&mut self, name: &str, type_vars: &[String], variants: &[Variant], span: Span) -> Elab<()> {
        let number = self.kernel.next_data();
        // The fields can have the type itself.
        self.bind_type(name, TypeName::Data(number), span)?;
        let mut names = Vec::with_capacity(variants.len());
        for variant in variants {
            names.push(VariantNames { name: variant.name.clone(), native: None, fields: variant.fields.iter().map(|(name, _)| name.clone()).collect(), mutable: vec![false; variant.fields.len()] });
        }
        self.data.push(DataNames { name: name.to_string(), form: DataForm::Defined, owner: None, params: type_vars.len(), variants: names, safe: false });
        let sort = self.sort()?;
        let mut kind = self.add(Term::Ret(Mode::Total, sort))?;
        for _ in type_vars {
            kind = self.add(Term::Pi(Count::Erased, sort, kind))?;
        }
        let mut ctors = Vec::with_capacity(variants.len());
        for variant in variants {
            // A type in a declaration cannot mention definitions, so this scope has none.
            let mut inside = Scope { locals: Vec::new(), facts: Vec::new(), excluded: Vec::new(), stored: Vec::new(), context: Context::EMPTY, depth: 0 };
            for var in type_vars {
                inside = self.extend(&inside, var, Entry::plain(Count::Erased, sort))?;
            }
            let mut domains = Vec::with_capacity(variant.fields.len());
            for (field, ty) in &variant.fields {
                let ty = self.ty(&inside, ty)?;
                domains.push(ty);
                inside = self.extend(&inside, field, Entry::plain(Count::Many, ty))?;
            }
            let mut params = Vec::with_capacity(type_vars.len());
            for level in 0..type_vars.len() as u32 {
                params.push((Count::Erased, self.kernel.store.var(inside.depth - 1 - level)?));
            }
            let params = self.argument_list(&params)?;
            let data = self.add(Term::Data(number))?;
            let result = self.add(Term::App(Mode::Total, data, params))?;
            let mut ty = self.add(Term::Ret(Mode::Total, result))?;
            for domain in domains.into_iter().rev() {
                ty = self.add(Term::Pi(Count::Many, domain, ty))?;
            }
            for _ in type_vars {
                ty = self.add(Term::Pi(Count::Erased, sort, ty))?;
            }
            ctors.push(Ctor { ty, cells: vec![false; type_vars.len() + variant.fields.len()] });
        }
        self.declare_data(kind, ctors, &vec![false; type_vars.len()], true)?;
        for (index, variant) in variants.iter().enumerate() {
            self.bind(&variant.name, Name::Constructor { data: number, ctor: index as u32 }, span)?;
        }
        Ok(())
    }

    /// Declares a type like `Vector` as a data type with one field for each parameter. With a field that can change, a `(Vector Int)` is no `(Vector Number)`, and only a
    /// `(Vector Any)` can go to untyped code.
    fn declare_opaque(&mut self, name: &str, params: &[(String, bool)], view: bool, span: Span) -> Elab<()> {
        let number = self.kernel.next_data();
        self.bind_type(name, TypeName::Data(number), span)?;
        let mutable: Vec<bool> = params.iter().map(|(_, mutable)| *mutable).collect();
        let variant = VariantNames { name: name.to_string(), native: None, fields: params.iter().map(|(name, _)| name.clone()).collect(), mutable: mutable.clone() };
        self.data.push(DataNames { name: name.to_string(), form: DataForm::Opaque, owner: None, params: params.len(), variants: vec![variant], safe: false });
        let sort = self.sort()?;
        let count = params.len() as u32;
        let mut kind = self.add(Term::Ret(Mode::Total, sort))?;
        // Below all parameters and fields, each parameter is `2 * count - 1 - level` variables away.
        let mut arguments = Vec::with_capacity(params.len());
        for level in 0..count {
            arguments.push((Count::Erased, self.kernel.store.var(2 * count - 1 - level)?));
        }
        let arguments = self.argument_list(&arguments)?;
        let data = self.add(Term::Data(number))?;
        let made = self.add(Term::App(Mode::Total, data, arguments))?;
        let mode = if mutable.contains(&true) {
            Mode::Prog
        } else {
            Mode::Total
        };
        let mut ty = self.add(Term::Ret(mode, made))?;
        // The parameter of each field is as far away from it as there are parameters.
        let part = self.kernel.store.var(count.saturating_sub(1))?;
        for _ in params {
            ty = self.add(Term::Pi(Count::Many, part, ty))?;
        }
        for _ in params {
            ty = self.add(Term::Pi(Count::Erased, sort, ty))?;
            kind = self.add(Term::Pi(Count::Erased, sort, kind))?;
        }
        let mut cells = vec![false; params.len()];
        cells.extend(&mutable);
        self.declare_data(kind, vec![Ctor { ty, cells }], &mutable, !view)
    }

    /// Declares a data type with the most useful flags that the kernel accepts. `exact` has the parameters that a field which can change uses, and without `open` the values
    /// stay out of untyped code.
    fn declare_data(&mut self, kind: TermId, ctors: Vec<Ctor>, exact: &[bool], open: bool) -> Elab<()> {
        let params = exact.len();
        let mut refusal = None;
        for (positive, covariant, safe) in [(true, true, true), (true, true, false), (true, false, true), (true, false, false), (false, false, true), (false, false, false)] {
            if safe && !open {
                continue;
            }
            // Each other parameter can get wider on its own.
            let covariant = exact.iter().map(|exact| covariant && !exact).collect();
            let data = Data { ty: kind, ctors: ctors.clone(), positive: vec![positive; params], safe, exact: exact.to_vec(), covariant };
            match self.kernel.declare(vec![data]) {
                Ok(number) => {
                    self.data[number as usize].safe = safe;
                    return Ok(());
                }
                Err(error) => refusal = Some(error),
            }
        }
        match refusal {
            Some(refusal) => Err(refusal.into()),
            None => Ok(()),
        }
    }

    fn runtime_form(&mut self, data: &str, forms: &[(String, SExpr)], span: Span) -> Elab<()> {
        let Some(TypeName::Data(number)) = self.types.get(data) else {
            return Err(self.problem("unknown-type", &[("name", data.to_string())], span).into());
        };
        let number = *number;
        for variant in &self.data[number as usize].variants {
            if !forms.iter().any(|(name, _)| *name == variant.name) {
                return Err(self.problem("missing-arm", &[("name", variant.name.clone())], span).into());
            }
        }
        for (name, form) in forms {
            let Some(ctor) = self.data[number as usize].variants.iter().position(|variant| variant.name == *name) else {
                return Err(self.problem("unknown-variant", &[("name", name.clone()), ("type", data.to_string())], span).into());
            };
            if form.symbol() == Some("pair") {
                self.data[number as usize].variants[ctor].native = Some(NativeForm::Pair);
            }
            // `'()` in a program is this constructor.
            if matches!(form.call(), Some(("quote", [inner])) if inner.items().is_some_and(<[SExpr]>::is_empty)) {
                self.data[number as usize].variants[ctor].native = Some(NativeForm::Null);
                self.bind("'()", Name::Constructor { data: number, ctor: ctor as u32 }, span)?;
            }
        }
        Ok(())
    }

    /// Returns the type of a definition. `test` is what a `narrow:` knows.
    fn header_type(&mut self, header: &Header, mode: Mode, tests: &[(SExpr, bool)]) -> Elab<TermId> {
        let sort = self.sort()?;
        let mut inside = self.scope.clone();
        let mut domains = Vec::new();
        for var in &header.type_vars {
            domains.push((Count::Erased, sort));
            inside = self.extend(&inside, var, Entry::plain(Count::Erased, sort))?;
        }
        for (name, ty) in &header.params {
            let ty = self.ty(&inside, ty)?;
            domains.push((Count::Many, ty));
            inside = self.extend(&inside, name, Entry::plain(Count::Many, ty))?;
        }
        for (test, result) in tests {
            let bool_type = self.add(Term::Base(Base::Bool))?;
            let value = self.check(&inside, Code::Form(test), bool_type)?;
            let value = self.finished(value.term, inside.depth, test.span)?;
            let statement = self.kernel.store.gives(value, *result)?;
            domains.push((Count::Erased, statement));
            inside = self.extend(&inside, "", Entry::plain(Count::Erased, statement))?;
        }
        let result = self.ty(&inside, &header.result)?;
        let mut ty = self.add(Term::Ret(mode, result))?;
        for (count, domain) in domains.into_iter().rev() {
            ty = self.add(Term::Pi(count, domain, ty))?;
        }
        self.kernel.sort_of(self.scope.context, ty)?;
        Ok(ty)
    }

    fn header_names(header: &Header) -> Vec<String> {
        header.type_vars.iter().chain(header.params.iter().map(|(name, _)| name)).chain(&header.proofs).cloned().collect()
    }

    /// Adds a definition whose value types can know, and returns its level. It gets a proof for each of `tests`, which says how the test turned out.
    fn define_total(&mut self, header: &Header, tests: &[(SExpr, bool)], span: Span) -> Elab<u32> {
        let scope = self.scope.clone();
        let ty = self.header_type(header, Mode::Total, tests)?;
        let function = self.function(&scope, &Self::header_names(header), Code::Form(&header.body), ty, true)?;
        let term = self.finished(function, scope.depth, span)?;
        let value = self.add(Term::The(ty, term))?;
        // A definition that gives a type or a proof does not exist at run time.
        let mut end = ty;
        while let Term::Pi(_, _, rest) = self.kernel.store.get(end) {
            end = rest;
        }
        let count = match self.kernel.store.get(end) {
            Term::Ret(_, result) if matches!(self.kernel.store.get(result), Term::Sort(_)) => Count::Erased,
            _ => Count::Many,
        };
        let context = self.kernel.define(scope.context, count, value)?;
        self.bind_variable(&header.name, context, span)
    }

    /// Adds a definition that may run forever, and that types know nothing about.
    fn define_program(&mut self, header: &Header, span: Span) -> Elab<u32> {
        let scope = self.scope.clone();
        let ty = self.header_type(header, Mode::Prog, &[])?;
        // The definition is a `letrec` of itself.
        let inside = self.extend(&scope, &header.name, Entry::late(ty))?;
        let inner_type = self.kernel.store.shift(ty, 1)?;
        let function = self.function(&inside, &Self::header_names(header), Code::Form(&header.body), inner_type, true)?;
        let function = self.finished(function, inside.depth, span)?;
        let itself = self.kernel.store.var(0)?;
        let value = self.add(Term::LetRec(ty, function, itself))?;
        self.kernel.check(Place::Runtime, scope.context, value, ty)?;
        let context = self.kernel.assume(scope.context, Count::Many, ty)?;
        self.bind_variable(&header.name, context, span)
    }
}

impl Default for Definitions {
    fn default() -> Self {
        Self::new()
    }
}
