//! Turns a module into a program for the kernel, in which every type and cast is written out.
//!
//! The elaborator finds the types and writes a typed program ([`code`]). [`to_kernel`] makes the kernel terms from that, and the kernel checks the types.
//! [`same_program`] then checks that the typed program still does what the source says, which the kernel cannot know. So a mistake in the elaborator can make a right
//! program fail, but a wrong one passes only if two parts are wrong in the same way.
//!
//! It covers a part of the language so far: procedures with a fixed number of arguments, local variables, `if`, `set!`, named `let`, numbers, lists, `struct:`, and library
//! procedures on all of these. Anything else is reported as not supported yet, and [`check`](crate::check) is the checker for the whole language until then.

pub mod code;
mod conditions;
mod numbers;
mod same_program;
mod terms;
mod to_kernel;
mod types;

use std::collections::{HashMap, HashSet};

use ragwort_typekernel::{Base, Context, Kernel, Limits, Lit, Place, Refusal, TermId as Type};

use crate::builtins::{BuiltinId, Builtins};
use crate::check::{Checker, Instances};
use crate::term::{FieldDecl, GlobalId, Item, Lambda, Module, Problem, Span, Term, TermId, TypeDecl, TypeExpr, Use, VarId};
use crate::ty::Types;
use crate::{Config, Problems};

use code::{Code, CodeId, Expr};
use conditions::Fact;
use same_program::{Comparison, Difference};
use terms::Want;
use types::{HostSignature, Shape, Structs};
pub use types::{Field, Struct};

/// Returns whether a call of a library procedure of this type relies on a signature with a list or a type variable, for some number of arguments. The tests need a reason for each.
pub fn elaborated_as_trusted(types: &Types, scheme: &crate::ty::Scheme) -> bool {
    let mut kernel = Kernel::new(Limits::default());
    (0..8).any(|count| {
        let is_basic = HostSignature::of(types, scheme, count).is_some() && scheme.is_mono();
        !is_basic && types::GenericSignature::of(types, scheme, count).is_some_and(|signature| matches!(signature.kernel_type(&mut kernel.store, types), Ok(Some(_))))
    })
}

/// Why a part of a program was not elaborated.
#[derive(Clone, Debug)]
enum Failure {
    Problem(Problem),
    /// The program is too large for the kernel's limits.
    Refused(Refusal),
}

type Step<T> = Result<T, Failure>;

impl From<Refusal> for Failure {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl Failure {
    fn problem(span: Span, message: impl Into<String>) -> Self {
        Self::Problem(Problem { message: message.into(), span })
    }

    fn missing(span: Span, what: &str) -> Self {
        Self::problem(span, format!("not supported yet: {what}"))
    }
}

/// What a variable of the module is.
#[derive(Clone, Copy, Debug)]
pub enum Global {
    /// Its type is not known yet.
    Unknown,
    Variable(Type),
    /// The constructor of a struct.
    Maker(u32),
    /// The test for a struct.
    Test(u32),
}

/// A definition or a top-level expression that was elaborated. A definition has the type `Void`. So does an expression whose value untyped code cannot use: the value is
/// dropped, since the host gets it. Any other expression is an `Any`.
#[derive(Clone, Copy, Debug)]
pub struct Done {
    /// Its position among the items of the source.
    pub item: usize,
    pub code: CodeId,
    pub span: Span,
}

/// A module whose types are all known. The kernel accepted it.
#[derive(Debug)]
pub struct Elaborated {
    pub code: Code,
    pub items: Vec<Done>,
    pub structs: Vec<Struct>,
    /// What each variable of the module is.
    pub globals: Vec<Global>,
    /// Whether untyped code can read each variable of the module without breaking a type.
    pub open: Vec<bool>,
    pub kernel: Kernel,
    /// The names of the symbols and keywords, by their numbers in the kernel.
    symbols: Vec<String>,
}

impl Elaborated {
    /// Returns the type of a variable as an expression, which can go to another module. Structs are in it by their positions. Returns nothing for a type that is nested too
    /// deeply.
    pub fn written(&self, ty: Type) -> Option<TypeExpr> {
        Structs::written(&self.kernel.store, ty, Elaborator::MAX_DEPTH)
    }

    /// Returns how many steps the kernel took.
    pub fn steps(&self) -> u64 {
        Limits::default().steps - self.kernel.store.steps_left()
    }

    /// Returns the number of the struct that the value of `code` is, if its type says so.
    pub fn struct_of(&self, code: CodeId) -> Option<u32> {
        match Structs::shape(&self.kernel.store, self.code.ty(code)) {
            Shape::Struct(number) => Some(number),
            _ => None,
        }
    }

    /// Returns the name of the symbol or keyword with this number in the kernel.
    pub fn symbol(&self, number: u32) -> Option<&String> {
        self.symbols.get(number as usize)
    }
}

pub struct Elaborator<'m> {
    module: &'m Module,
    builtins: &'m Builtins,
    /// The types of the library procedures.
    types: &'m Types,
    /// What the type variables of library procedures stand for in each call, if the module calls one that has some. The checker found them, and the kernel checks each use.
    instances: Option<Instances>,
    kernel: Kernel,
    structs: Structs,
    code: Code,
    globals: Vec<Global>,
    items: Vec<Done>,
    problems: Vec<Problem>,
    /// The names of the symbols and keywords, by their numbers in the kernel, and those numbers by the kind and the name.
    symbols: Vec<String>,
    symbol_numbers: HashMap<(u32, String), u32>,
    /// How deeply the current term is nested.
    depth: u32,
    /// What the tests around the current term say. Later facts are narrower.
    facts: Vec<Fact>,
    /// The tests whose results are in variables.
    tests: HashMap<VarId, CodeId>,
    /// The types of the results of loops, once they were found.
    loops: HashMap<TermId, Type>,
    /// The loops whose result is dropped, so that they return `#<void>`, and those of them that turned out to need their result.
    dropped_loops: HashSet<VarId>,
    used_loops: HashSet<VarId>,
    /// The kernel's numbers for the library procedures on basic types that the module uses, with the types of each use.
    hosts: HashMap<(BuiltinId, HostSignature), u32>,
}

impl<'m> Elaborator<'m> {
    /// Terms nested more deeply are refused, since the elaborator recurses for them. The kernel has a limit of its own.
    const MAX_DEPTH: u32 = 400;

    /// Returns whether `name` is the name of a basic type, which no struct can have.
    pub fn is_basic(name: &str) -> bool {
        Structs::basic(name).is_some()
    }

    pub fn new(module: &'m Module, builtins: &'m Builtins, types: &'m Types) -> Self {
        let mut code = Code::default();
        for var in &module.vars {
            code.new_var(None, var.assigned);
        }
        Self {
            module,
            builtins,
            types,
            instances: Self::instances(module, builtins, types),
            kernel: Kernel::new(Limits::default()),
            structs: Structs::default(),
            code,
            globals: vec![Global::Unknown; module.globals.len()],
            items: Vec::new(),
            problems: Vec::new(),
            symbols: Vec::new(),
            symbol_numbers: HashMap::new(),
            depth: 0,
            facts: Vec::new(),
            tests: HashMap::new(),
            loops: HashMap::new(),
            dropped_loops: HashSet::new(),
            used_loops: HashSet::new(),
            hosts: HashMap::new(),
        }
    }

    fn instances(module: &'m Module, builtins: &'m Builtins, types: &'m Types) -> Option<Instances> {
        for term in module.terms() {
            if let Term::Builtin(id) = term {
                let builtin = builtins.get(*id);
                if builtin.operation.is_none() && builtin.test.is_none() && !builtin.scheme.is_mono() {
                    return Some(Checker::new(module, builtins, types.clone(), Config::default()).instances());
                }
            }
        }
        None
    }

    /// Elaborates the module, and lets the kernel check the result.
    pub fn elaborate(mut self) -> Result<Elaborated, Problems> {
        let declared = Structs::declare_lists(&mut self.kernel).map_err(Failure::from);
        self.note(declared, Span::default());
        self.declare_structs();
        for item in &self.module.items {
            let (result, span) = (self.declare_item(item), Self::span_of(item));
            self.note(result, span);
        }
        if self.problems.is_empty() {
            for (index, item) in self.module.items.iter().enumerate() {
                let (result, span) = (self.item(index, item), Self::span_of(item));
                self.note(result, span);
            }
        }
        if self.problems.is_empty() {
            self.check_boundary();
        }
        if self.problems.is_empty() {
            self.check_items();
        }
        if !self.problems.is_empty() {
            return Err(Problems(self.problems));
        }
        let mut open = Vec::with_capacity(self.globals.len());
        for index in 0..self.globals.len() as u32 {
            open.push(self.is_open(&Use { global: GlobalId(index), span: Span::default(), writes: false }));
        }
        let done = Elaborated { code: self.code, items: self.items, structs: self.structs.list, globals: self.globals, open, kernel: self.kernel, symbols: self.symbols };
        match Comparison::new(self.module, self.builtins, &done).check() {
            Ok(()) => Ok(done),
            Err(Difference(span)) => {
                Err(Problems(vec![Problem { message: "internal error, please report it: the typed program is not the one in the source".to_string(), span }]))
            }
        }
    }

    fn note(&mut self, result: Step<()>, span: Span) {
        match result {
            Ok(()) => {}
            Err(Failure::Problem(problem)) => self.problems.push(problem),
            Err(Failure::Refused(refusal)) => {
                let message = self.refused(refusal);
                self.problems.push(Problem { message, span });
            }
        }
    }

    fn span_of(item: &Item) -> Span {
        match item {
            Item::Define { span, .. }
            | Item::Untyped { span, .. }
            | Item::Expr { span, .. }
            | Item::Host { span, .. }
            | Item::Import { span, .. }
            | Item::Missing { span, .. }
            | Item::Export { span, .. } => *span,
        }
    }

    // Structs

    fn declare_structs(&mut self) {
        let module = self.module;
        // Fields can have types that are defined later, so all names come first.
        for decl in &module.types {
            match decl {
                TypeDecl::Struct { name, imported: true, .. } => self.structs.add(name),
                TypeDecl::Struct { name, span, .. } => {
                    if !self.structs.name(name) {
                        self.problems.push(Problem { message: format!("the type `{name}` is defined twice"), span: *span });
                    }
                }
                TypeDecl::Enum { span, .. } => self.problems.push(Problem { message: "not supported yet: `enum:`".to_string(), span: *span }),
            }
        }
        if !self.problems.is_empty() {
            return;
        }
        for (decl, number) in module.types.iter().zip(0..) {
            let TypeDecl::Struct { fields, maker, predicate, span, .. } = decl else { continue };
            let result = self.read_fields(number, fields);
            self.note(result, *span);
            self.globals[maker.0 as usize] = Global::Maker(number);
            self.globals[predicate.0 as usize] = Global::Test(number);
        }
        if !self.problems.is_empty() {
            return;
        }
        self.structs.find_safe(&self.kernel.store);
        if let Err(refusal) = self.declare_in_kernel() {
            let span = match module.types.first() {
                Some(TypeDecl::Struct { span, .. } | TypeDecl::Enum { span, .. }) => *span,
                None => Span::default(),
            };
            self.problems.push(Problem { message: self.refused(refusal), span });
        }
    }

    fn read_fields(&mut self, number: u32, decls: &[FieldDecl]) -> Step<()> {
        let mut fields: Vec<Field> = Vec::with_capacity(decls.len());
        for decl in decls {
            if fields.iter().any(|field| field.name == decl.name) {
                return Err(Failure::problem(decl.span, format!("duplicate field `{}`", decl.name)));
            }
            let ty = self.structs.read(&mut self.kernel.store, &decl.ty)?;
            fields.push(Field { name: decl.name.clone(), ty, mutable: decl.mutable });
        }
        self.structs.list[number as usize].fields = fields;
        Ok(())
    }

    // Definitions

    /// Finds the type of a definition, if it is written there.
    fn declare_item(&mut self, item: &Item) -> Step<()> {
        match item {
            Item::Define { global, ty, value, .. } => {
                let ty = match ty {
                    Some(ty) => Some(self.structs.read(&mut self.kernel.store, ty)?),
                    None => self.written_type(*value)?,
                };
                if let Some(ty) = ty {
                    self.globals[global.0 as usize] = Global::Variable(ty);
                }
                Ok(())
            }
            Item::Import { global, ty, .. } => {
                self.globals[global.0 as usize] = Global::Variable(self.structs.read(&mut self.kernel.store, ty)?);
                Ok(())
            }
            Item::Untyped { global, .. } | Item::Host { global, .. } => {
                self.globals[global.0 as usize] = Global::Variable(self.base(Base::Any)?);
                Ok(())
            }
            Item::Expr { .. } | Item::Export { .. } => Ok(()),
            Item::Missing { name, span } => Err(Failure::problem(*span, format!("`{name}` is declared but not defined"))),
        }
    }

    /// Returns the type that is written on a procedure, if it says everything.
    fn written_type(&mut self, value: TermId) -> Step<Option<Type>> {
        let module = self.module;
        match module.term(value) {
            Term::Lambda(lambda) => self.written_signature(lambda, module.span(value)),
            Term::The(ty, _) | Term::Assert(ty, _) => Ok(Some(self.structs.read(&mut self.kernel.store, ty)?)),
            _ => Ok(None),
        }
    }

    fn written_signature(&mut self, lambda: &Lambda, span: Span) -> Step<Option<Type>> {
        Self::check_form(lambda, span)?;
        let mut params = Vec::with_capacity(lambda.params.len());
        for param in &lambda.params {
            match &param.ty {
                Some(ty) => params.push(self.structs.read(&mut self.kernel.store, ty)?),
                None => return Ok(None),
            }
        }
        let Some(ret) = &lambda.ret else { return Ok(None) };
        let result = self.structs.read(&mut self.kernel.store, ret)?;
        Ok(Some(Structs::function(&mut self.kernel.store, &params, result)?))
    }

    /// Refuses the forms of procedures that this cannot handle yet.
    fn check_form(lambda: &Lambda, span: Span) -> Step<()> {
        if !lambda.type_vars.is_empty() {
            return Err(Failure::missing(span, "a generic procedure"));
        }
        if lambda.rest.is_some() || lambda.params.iter().any(|param| param.default.is_some()) {
            return Err(Failure::missing(span, "optional and rest parameters"));
        }
        Ok(())
    }

    fn item(&mut self, index: usize, item: &Item) -> Step<()> {
        self.facts.clear();
        self.dropped_loops.clear();
        match item {
            Item::Define { global, value, span, .. } => {
                let value = match self.globals[global.0 as usize] {
                    Global::Variable(ty) => self.visit(*value, Want::Check(ty))?,
                    _ => {
                        let value = self.visit(*value, Want::Infer)?;
                        self.globals[global.0 as usize] = Global::Variable(self.code.ty(value));
                        value
                    }
                };
                let void = self.base(Base::Void)?;
                let code = self.code.add(Expr::SetGlobal(*global, value), void, *span);
                self.items.push(Done { item: index, code, span: *span });
                Ok(())
            }
            Item::Expr { uses, term, span } => {
                // Untyped code is not checked. It reaches typed code only through values that it can use without breaking a type.
                if uses.iter().all(|used| self.is_open(used)) {
                    return Ok(());
                }
                let term = term.as_ref().map_err(|problem| Failure::Problem(problem.clone()))?;
                let any = self.base(Base::Any)?;
                let code = match self.visit(*term, Want::Check(any)) {
                    Err(Failure::Problem(_)) => {
                        // What was known inside the term is still there after a failure.
                        self.facts.clear();
                        self.dropped_loops.clear();
                        self.visit(*term, Want::Drop)?
                    }
                    result => result?,
                };
                self.items.push(Done { item: index, code, span: *span });
                Ok(())
            }
            Item::Untyped { .. } | Item::Host { .. } | Item::Import { .. } | Item::Missing { .. } | Item::Export { .. } => Ok(()),
        }
    }

    // The boundary to untyped code, which the kernel never sees

    /// Returns whether untyped code can make this use of a variable without breaking a type.
    fn is_open(&self, used: &Use) -> bool {
        match self.globals[used.global.0 as usize] {
            Global::Variable(ty) if used.writes => self.shape(ty) == Shape::Base(Base::Any),
            Global::Variable(ty) => self.structs.is_any_safe(&self.kernel.store, ty),
            Global::Maker(kind) => {
                let made = &self.structs.list[kind as usize];
                !used.writes && made.safe && made.fields.iter().all(|field| self.shape(field.ty) == Shape::Base(Base::Any))
            }
            Global::Test(_) => !used.writes,
            Global::Unknown => false,
        }
    }

    /// Refuses untyped definitions that use something that they can break, and exports of nothing.
    fn check_boundary(&mut self) {
        for item in &self.module.items {
            match item {
                Item::Untyped { uses, .. } => {
                    for used in uses {
                        if !self.is_open(used) {
                            self.refuse_use(used);
                        }
                    }
                }
                Item::Export { global: Err(name), span } => {
                    self.problems.push(Problem { message: format!("cannot export undefined binding `{name}`"), span: *span });
                }
                // Typed modules can import anything. An untyped module that imports it has to be checked as untyped code is here.
                Item::Export { global: Ok(_), .. } | Item::Define { .. } | Item::Expr { .. } | Item::Host { .. } | Item::Import { .. } | Item::Missing { .. } => {}
            }
        }
    }

    fn refuse_use(&mut self, used: &Use) {
        let name = &self.module.globals[used.global.0 as usize].name;
        let message = if used.writes {
            format!("untyped code cannot `set!` typed binding `{name}`")
        } else {
            format!("untyped code cannot use `{name}` (type is not AnySafe)")
        };
        self.problems.push(Problem { message, span: used.span });
    }

    // The kernel

    /// Lets the kernel check each item. The variables of the module exist from the start, as in a running program.
    fn check_items(&mut self) {
        let (context, scope) = match self.kernel_globals() {
            Ok(found) => found,
            Err(refusal) => {
                let message = self.refused(refusal);
                return self.problems.push(Problem { message, span: Span::default() });
            }
        };
        for item in self.items.clone() {
            if let Err(refusal) = self.check_item(context, &scope, item.code) {
                let message = self.refused(refusal);
                self.problems.push(Problem { message, span: item.span });
            }
        }
    }

    fn check_item(&mut self, context: Context, scope: &to_kernel::Scope, code: CodeId) -> Result<(), Refusal> {
        let term = self.kernel_item(scope, code)?;
        self.kernel.infer(Place::Runtime, context, term)?;
        Ok(())
    }

    fn refused(&self, refusal: Refusal) -> String {
        match refusal {
            Refusal::Limit => "this definition is too large to check".to_string(),
            _ => format!("internal error, please report it: the kernel refused this: {}", refusal.message(&self.kernel.store)),
        }
    }

    // Helpers

    fn base(&mut self, base: Base) -> Result<Type, Refusal> {
        self.kernel.store.base(base)
    }

    fn shape(&self, ty: Type) -> Shape {
        Structs::shape(&self.kernel.store, ty)
    }

    fn show(&self, ty: Type) -> String {
        self.structs.show(&self.kernel.store, ty)
    }

    fn literal(&mut self, literal: Lit, span: Span) -> Result<CodeId, Refusal> {
        let ty = self.base(literal.base())?;
        let code = self.code.add(Expr::Literal(literal), ty, span);
        if literal.base() != Base::Int {
            return Ok(code);
        }
        // A small integer is an integer like any other.
        let int = self.base(Base::BigInt)?;
        Ok(self.code.add(Expr::Widen(code), int, span))
    }
}
