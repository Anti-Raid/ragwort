//! Modules: their structs, variables and definitions, and the terms of the language in them.

use std::collections::HashSet;

use ragwort_typekernel::{Base, Count, Ctor, Data, Entry, Lit, Mode, Place, Refusal, Term, TermId};

use super::conditions::Next;
use super::effects::KernelType;
use super::learned::Lemma;
use super::same_program::Done;
use super::terms::{ArmSource, Argument, Branch, Code};
use super::{DataForm, DataNames, Definitions, Elab, Failure, Name, NativeForm, Scope, TypeName, Typed, VariantNames};
use crate::term::{self, Binding, FieldDecl, Item, Lambda, Literal, Module, Pattern, Problem, Range, SignatureExpr, Span, TypeDecl, TypeExpr, TypeExprKind, Use, VarId};
use crate::Problems;

/// What a variable of the module is.
#[derive(Clone, Copy, Debug)]
pub(super) enum Global {
    /// A variable of the kernel, by its level.
    Variable(u32),
    /// The constructor of a struct.
    Maker(u32),
    /// The test for a struct.
    Test(u32),
}

/// What is known about a module that the kernel accepted.
#[derive(Debug)]
pub struct Confirmed {
    /// The type of each variable of the module, as it is written in programs. Constructors and tests have none here.
    pub types: Vec<Option<String>>,
    /// The same types for other modules to import. A struct is its position in [`Module::types`].
    pub written: Vec<Option<TypeExpr>>,
    /// Whether untyped code can read each variable without breaking a type.
    pub open: Vec<bool>,
    /// The number of definitions and expressions that were checked.
    pub items: usize,
}

/// What a `let` or a `letrec` puts around its body.
pub(super) struct Layer {
    /// The number of variables around it.
    depth: u32,
    /// The scope of its body.
    pub(super) inside: Scope,
    /// The types of the variables of a `letrec`, which exist before they have a value.
    declared: Vec<TermId>,
    /// The values of a `let`, or the assignments of a `letrec`, for [`Definitions::wrapped`].
    pub(super) values: Vec<(Typed, bool)>,
    /// What the tests among the values say. The proofs are variables after the values.
    pub(super) lemmas: Vec<Lemma>,
}

impl Definitions {
    /// A quoted list with more items is made of parts, since the kernel has a limit on nesting.
    const PART: usize = 100;

    /// Loads the files of ragwort.
    pub fn standard() -> Result<Self, Problem> {
        let mut definitions = Self::new();
        for (_, source) in Self::FILES {
            definitions.load(source)?;
        }
        Ok(definitions)
    }

    /// Checks a module. These definitions then know its types too, so each module needs its own.
    pub fn check_module(mut self, module: &Module) -> Result<Confirmed, Problems> {
        let done = self.accept(module)?;
        self.check_same(module, &done).map_err(|problem| Problems(vec![problem]))?;
        let mut confirmed = Confirmed { types: Vec::new(), written: Vec::new(), open: Vec::new(), items: done.len() };
        for index in 0..module.globals.len() as u32 {
            let ty = self.global_type(index);
            confirmed.types.push(ty.map(|ty| self.show(&self.scope, ty)));
            confirmed.written.push(ty.and_then(|ty| self.written_back(ty, &mut Vec::new())));
            let used = Use { global: term::GlobalId(index), span: Span::default(), writes: false };
            confirmed.open.push(self.is_open_to_untyped(&used).unwrap_or(false));
        }
        Ok(confirmed)
    }

    /// Returns the kernel's terms for a module, which the kernel accepted. Nothing has compared them with the source yet.
    pub(super) fn accept(&mut self, module: &Module) -> Result<Vec<Done>, Problems> {
        self.globals = vec![None; module.globals.len()];
        self.holes.clear();
        let mut problems = Vec::new();
        if let Err(failure) = self.declare_structs(module) {
            problems.push(self.as_problem(failure, Self::first_type(module)));
            return Err(Problems(problems));
        }
        if let Err(failure) = self.define_calls(module).and_then(|()| self.define_wholes(module)).and_then(|()| self.define_receivers(module)) {
            problems.push(self.as_problem(failure, Span::default()));
            return Err(Problems(problems));
        }
        // The definitions for enums count as those of a library.
        let libraries = self.scope.clone();
        self.libraries_depth = libraries.depth;
        for item in &module.items {
            let span = Self::span_of(item);
            if let Err(failure) = self.declare_item(module, item) {
                problems.push(self.as_problem(failure, span));
            }
        }
        if !problems.is_empty() {
            return Err(Problems(problems));
        }
        let mut done = Vec::new();
        for (index, item) in module.items.iter().enumerate() {
            let span = Self::span_of(item);
            self.start_item();
            match self.program_item(module, item) {
                Ok(Some(term)) => done.push(Done { item: index, term }),
                Ok(None) => {}
                Err(failure) => problems.push(self.as_problem(failure, span)),
            }
        }
        // A part that is not supported hides no mistake of untyped code.
        if problems.iter().all(Problem::is_unsupported) {
            self.check_boundary(module, &mut problems);
        }
        if problems.is_empty() {
            self.check_items(&libraries, module, &done, &mut problems);
        }
        if problems.is_empty() {
            Ok(done)
        } else {
            Err(Problems(problems))
        }
    }

    fn first_type(module: &Module) -> Span {
        match module.types.first() {
            Some(TypeDecl::Struct { span, .. } | TypeDecl::Enum { span, .. }) => *span,
            None => Span::default(),
        }
    }

    pub(super) fn span_of(item: &Item) -> Span {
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

    // Types

    /// Returns the type that is written in a module.
    pub(super) fn written(&mut self, scope: &Scope, ty: &TypeExpr) -> Elab<TermId> {
        match &ty.kind {
            TypeExprKind::Named(name) => self.written_name(scope, name, &[], ty.span),
            TypeExprKind::Apply(name, arguments) => self.written_name(scope, name, arguments, ty.span),
            TypeExprKind::Struct(number) => {
                self.plain_type(self.first_struct + *number)
            }
            TypeExprKind::Nullable(inner) => {
                let inner = self.written(scope, inner)?;
                self.nullable(scope, inner)
            }
            TypeExprKind::Record(names, items) => {
                let mut types = Vec::with_capacity(items.len());
                for item in items {
                    types.push(self.written(scope, item)?);
                }
                self.record_type(names, &types, ty.span)
            }
            TypeExprKind::Fn(signature) => self.written_clauses(scope, std::slice::from_ref(signature)),
            TypeExprKind::CaseFn(signatures) => self.written_clauses(scope, signatures),
            TypeExprKind::Forall(vars, inner) => {
                let sort = self.sort()?;
                let mut inside = scope.clone();
                for var in vars {
                    inside = self.extend(&inside, var, Entry::plain(Count::Erased, sort))?;
                }
                let ty = self.written(&inside, inner)?;
                self.generalized(ty, vars.len(), sort)
            }
            TypeExprKind::Values(items) => match items.as_slice() {
                [only] => self.written(scope, only),
                _ => {
                    let values = self.written_result(scope, ty)?;
                    Err(self.problem("several-values", &[("type", self.show(scope, values))], ty.span).into())
                }
            },
        }
    }

    fn written_name(&mut self, scope: &Scope, name: &str, arguments: &[TypeExpr], span: Span) -> Elab<TermId> {
        if let Some(variable) = self.local(scope, name)? {
            return Ok(variable.term);
        }
        let found = match self.structs.get(name) {
            Some(data) => Some(TypeName::Data(*data)),
            None => self.types.get(name).copied(),
        };
        let (function, params) = match found {
            Some(TypeName::Base(ty)) => (ty, 0),
            Some(TypeName::Data(data)) => (self.add(Term::Data(data))?, self.data[data as usize].params),
            Some(TypeName::Kernel(_)) => (self.kernel.store.done(), KernelType::PARAMS),
            _ if Self::LATER.contains(&name) => return Err(self.unsupported(&format!("the type `{name}`"), span)),
            _ => return Err(self.problem("unknown-type", &[("name", name.to_string())], span).into()),
        };
        if arguments.len() != params {
            let values = [("name", name.to_string()), ("expected", params.to_string()), ("count", arguments.len().to_string())];
            return Err(self.problem("type-arguments", &values, span).into());
        }
        if let Some(TypeName::Base(_)) = found {
            return Ok(function);
        }
        if let (Some(TypeName::Kernel(kind)), [first, second]) = (found, arguments) {
            let (first, second) = (self.written(scope, first)?, self.written(scope, second)?);
            return self.kernel_type(kind, first, second);
        }
        let mut list = Vec::with_capacity(params);
        for argument in arguments {
            list.push((Count::Erased, self.written(scope, argument)?));
        }
        let list = self.argument_list(&list)?;
        self.add(Term::App(Mode::Total, function, list))
    }

    /// The types of the language that no definition file has yet.
    const LATER: &'static [&'static str] = &["Vector", "FrozenVector", "Table", "FrozenTable", "Box", "Coro"];

    /// Returns the type of a procedure with only required parameters.
    pub(super) fn written_signature(&mut self, scope: &Scope, signature: &SignatureExpr) -> Elab<TermId> {
        let mut inside = scope.clone();
        let mut domains = Vec::with_capacity(signature.params.len());
        for param in &signature.params {
            let ty = self.written(&inside, param)?;
            domains.push(ty);
            inside = self.extend(&inside, "", Entry::plain(Count::Many, ty))?;
        }
        let result = self.written_result(&inside, &signature.ret)?;
        let mut ty = self.add(Term::Ret(Mode::Prog, result))?;
        for domain in domains.into_iter().rev() {
            ty = self.add(Term::Pi(Count::Many, domain, ty))?;
        }
        Ok(ty)
    }

    // Structs

    fn declare_structs(&mut self, module: &Module) -> Elab<()> {
        for decl in &module.types {
            match decl {
                TypeDecl::Struct { fields, .. } => self.declare_records_of(fields)?,
                TypeDecl::Enum { variants, .. } => {
                    for variant in variants {
                        self.declare_records_of(&variant.fields)?;
                    }
                }
            }
        }
        let first = self.kernel.next_data();
        self.first_struct = first;
        // Fields can have types that are defined later, so all names come first.
        for decl in &module.types {
            self.name_type(decl)?;
        }
        if self.data.len() as u32 == first {
            return Ok(());
        }
        let mut declared = Vec::new();
        for decl in &module.types {
            match decl {
                TypeDecl::Struct { fields, .. } => declared.push(vec![self.field_types(fields)?]),
                TypeDecl::Enum { symbols, variants, .. } => {
                    // Each constructor has its variant as the only part.
                    let number = first + declared.len() as u32;
                    let mut ctors = Vec::with_capacity(variants.len());
                    for index in (1..).take(variants.len()) {
                        ctors.push(if *symbols {
                            Vec::new()
                        } else {
                            vec![self.plain_type(number + index)?]
                        });
                    }
                    declared.push(ctors);
                    if !symbols {
                        for variant in variants {
                            declared.push(vec![self.field_types(&variant.fields)?]);
                        }
                    }
                }
            }
        }
        self.find_safe(first, &declared);
        let sort = self.sort()?;
        let kind = self.add(Term::Ret(Mode::Total, sort))?;
        let mut group = Vec::with_capacity(declared.len());
        for (number, constructors) in (first..).zip(declared) {
            let made = self.plain_type(number)?;
            let mut ctors = Vec::with_capacity(constructors.len());
            for (index, fields) in constructors.into_iter().enumerate() {
                let cells = self.data[number as usize].variants[index].mutable.clone();
                // Two structs with a mutable field are different ones, so making one is no total term.
                let mode = if cells.contains(&true) {
                    Mode::Prog
                } else {
                    Mode::Total
                };
                let fields: Vec<(Count, TermId)> = fields.into_iter().map(|ty| (Count::Many, ty)).collect();
                ctors.push(Ctor { ty: self.kernel.store.function_type(&fields, mode, made)?, cells });
            }
            let safe = self.data[number as usize].safe;
            group.push(Data { ty: kind, ctors, positive: Vec::new(), safe, exact: Vec::new(), covariant: Vec::new() });
        }
        self.kernel.declare(group)?;
        // The definitions for a test grow with the number of variants, and most modules use few tests.
        let mut tested = HashSet::new();
        for term in module.terms() {
            if let term::Term::Global(global) = term
                && let Some(Some(Global::Test(data))) = self.globals.get(global.0 as usize)
            {
                tested.insert(*data);
            }
        }
        let mut number = first;
        for decl in &module.types {
            number += 1;
            if let TypeDecl::Enum { symbols, variants, span, .. } = decl {
                self.define_enum(number - 1, variants.len() as u32, &tested, *span)?;
                if !symbols {
                    number += variants.len() as u32;
                }
            }
        }
        Ok(())
    }

    /// Adds the names of a type and of its variables.
    fn name_type(&mut self, decl: &TypeDecl) -> Elab<()> {
        match decl {
            TypeDecl::Struct { name, fields, maker, predicate, imported, span } => self.name_struct(name, fields, Some(*maker), Some(*predicate), None, *imported, *span),
            TypeDecl::Enum { name, symbols, variants, predicate, imported, span } => {
                let number = self.data.len() as u32;
                self.name_data(name, *imported, *span)?;
                self.globals[predicate.0 as usize] = Some(Global::Test(number));
                let form = if *symbols {
                    DataForm::Symbols
                } else {
                    DataForm::Enum
                };
                let mut names = Vec::with_capacity(variants.len());
                for (index, variant) in variants.iter().enumerate() {
                    if variants[..index].iter().any(|other| other.name == variant.name) {
                        return Err(self.problem("duplicate-variant", &[("name", variant.name.clone()), ("type", name.clone())], variant.span).into());
                    }
                    let fields = vec![String::new(); usize::from(!symbols)];
                    let native = if *symbols {
                        NativeForm::Symbol(variant.name.clone())
                    } else {
                        NativeForm::Part
                    };
                    let mutable = vec![false; fields.len()];
                    names.push(VariantNames { name: Self::wrapper(index), native: Some(native), fields, mutable });
                }
                self.data.push(DataNames { name: name.clone(), form, owner: None, params: 0, variants: names, safe: true });
                if !symbols {
                    for variant in variants {
                        let full = format!("{name}:{}", variant.name);
                        self.name_struct(&full, &variant.fields, variant.maker, variant.predicate, Some(number), *imported, variant.span)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// Notes that the next data type has this name in the module.
    fn name_data(&mut self, name: &str, imported: bool, span: Span) -> Elab<()> {
        if !imported && self.structs.insert(name.to_string(), self.data.len() as u32).is_some() {
            return Err(self.problem("duplicate-type", &[("name", name.to_string())], span).into());
        }
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "these are the parts of a declaration")]
    fn name_struct(&mut self, name: &str, fields: &[FieldDecl], maker: Option<term::GlobalId>, predicate: Option<term::GlobalId>, owner: Option<u32>, imported: bool, span: Span) -> Elab<()> {
        let number = self.data.len() as u32;
        self.name_data(name, imported, span)?;
        let (mut names, mut mutable) = (Vec::new(), Vec::new());
        for field in fields {
            if names.contains(&field.name) {
                return Err(self.problem("duplicate-field", &[("name", field.name.clone())], field.span).into());
            }
            names.push(field.name.clone());
            mutable.push(field.mutable);
        }
        self.data.push(DataNames { name: name.to_string(), form: DataForm::Struct, owner, params: 0, variants: vec![VariantNames { name: name.to_string(), native: None, fields: names, mutable }], safe: true });
        if let Some(maker) = maker {
            self.globals[maker.0 as usize] = Some(Global::Maker(number));
        }
        if let Some(predicate) = predicate {
            self.globals[predicate.0 as usize] = Some(Global::Test(number));
        }
        Ok(())
    }

    fn declare_records_of(&mut self, fields: &[FieldDecl]) -> Elab<()> {
        for field in fields {
            self.declare_records(&field.ty)?;
        }
        Ok(())
    }

    fn field_types(&mut self, fields: &[FieldDecl]) -> Elab<Vec<TermId>> {
        // A type in a declaration cannot mention definitions.
        let scope = Scope { locals: Vec::new(), facts: Vec::new(), excluded: Vec::new(), stored: Vec::new(), context: ragwort_typekernel::Context::EMPTY, depth: 0 };
        let mut types = Vec::with_capacity(fields.len());
        for field in fields {
            types.push(self.written(&scope, &field.ty)?);
        }
        Ok(types)
    }

    /// Finds out which structs untyped code can use. One that contains itself is safe if nothing else speaks against it, so this starts with all of them.
    fn find_safe(&mut self, first: u32, declared: &[Vec<Vec<TermId>>]) {
        let mut changed = true;
        while changed {
            changed = false;
            for (number, constructors) in (first as usize..).zip(declared) {
                if !self.data[number].safe {
                    continue;
                }
                let mut safe = true;
                for (fields, names) in constructors.iter().zip(&self.data[number].variants) {
                    for (ty, mutable) in fields.iter().zip(&names.mutable) {
                        safe &= if *mutable {
                            self.is_any(*ty)
                        } else {
                            self.is_safe(*ty)
                        };
                    }
                }
                if !safe {
                    self.data[number].safe = false;
                    changed = true;
                }
            }
        }
    }

    pub(super) fn is_any(&self, ty: TermId) -> bool {
        matches!(self.kernel.store.get(ty), Term::Base(Base::Any))
    }

    /// Returns whether untyped code can use the values of a type. The kernel checks this again in the declaration.
    pub(super) fn is_safe(&self, ty: TermId) -> bool {
        match self.kernel.store.get(ty) {
            Term::Base(_) => true,
            Term::Nullable(inner) | Term::Ret(Mode::Prog, inner) => self.is_safe(inner),
            Term::Pi(Count::Many, domain, rest) => self.is_any(domain) && self.is_safe(rest),
            Term::Effect(request, answers) => self.is_any_effect(request, answers),
            Term::Resumption(answer, result) => self.is_any(answer) && self.is_safe(result),
            Term::App(_, function, arguments) => {
                let Term::Data(data) = self.kernel.store.get(function) else { return false };
                let names = &self.data[data as usize];
                let mut rest = arguments;
                let mut exact = names.variants.first().filter(|_| names.form == DataForm::Opaque).map_or_else(Default::default, |variant| variant.mutable.iter());
                while let Term::Arg(_, argument, next) = self.kernel.store.get(rest) {
                    // A part that untyped code can write has to be an `Any`.
                    if !self.is_safe(argument) || (exact.next() == Some(&true) && !self.is_any(argument)) {
                        return false;
                    }
                    rest = next;
                }
                self.data[data as usize].safe
            }
            _ => false,
        }
    }

    // Definitions

    fn declare_global(&mut self, global: term::GlobalId, ty: TermId) -> Elab<()> {
        self.globals[global.0 as usize] = Some(Global::Variable(self.scope.depth));
        self.scope.context = self.kernel.extend(self.scope.context, Entry::late(ty))?;
        self.scope.depth += 1;
        Ok(())
    }

    /// Adds the variable of a definition. A type that is not written is a hole until the definition is checked.
    fn declare_item(&mut self, module: &Module, item: &Item) -> Elab<()> {
        let scope = self.scope.clone();
        match item {
            Item::Define { global, ty, value, .. } => {
                let ty = match ty {
                    Some(ty) => Some(self.written(&scope, ty)?),
                    None => self.type_of_value(module, *value)?,
                };
                let ty = match ty {
                    Some(ty) => ty,
                    None => self.hole(&scope)?,
                };
                self.declare_global(*global, ty)
            }
            Item::Import { global, ty, .. } => {
                let ty = self.written(&scope, ty)?;
                self.declare_global(*global, ty)
            }
            Item::Untyped { global, .. } | Item::Host { global, .. } => {
                let any = self.add(Term::Base(Base::Any))?;
                self.declare_global(*global, any)
            }
            Item::Expr { .. } | Item::Export { .. } => Ok(()),
            Item::Missing { name, span } => Err(self.problem("undefined", &[("name", name.clone())], *span).into()),
        }
    }

    /// Returns the type that is written on a procedure, if it says everything.
    fn type_of_value(&mut self, module: &Module, value: term::TermId) -> Elab<Option<TermId>> {
        let scope = self.scope.clone();
        match module.term(value) {
            term::Term::Lambda(lambda) => self.type_of_clauses(&scope, std::slice::from_ref(lambda)),
            term::Term::CaseLambda(lambdas) => self.type_of_clauses(&scope, lambdas),
            term::Term::The(ty, _) => Ok(Some(self.written(&scope, ty)?)),
            _ => Ok(None),
        }
    }

    /// Returns the type of a procedure that gets all arguments, and the rest arguments as a list, if it is written.
    pub(super) fn type_of_lambda(&mut self, scope: &Scope, lambda: &Lambda) -> Elab<Option<TermId>> {
        let (Some(ret), true) = (&lambda.ret, lambda.params.iter().all(|param| param.ty.is_some())) else { return Ok(None) };
        let sort = self.sort()?;
        let mut inside = scope.clone();
        let mut domains = Vec::new();
        for var in &lambda.type_vars {
            domains.push((Count::Erased, sort));
            inside = self.extend(&inside, var, Entry::plain(Count::Erased, sort))?;
        }
        for param in &lambda.params {
            let Some(ty) = &param.ty else { return Ok(None) };
            let ty = self.written(&inside, ty)?;
            domains.push((Count::Many, ty));
            inside = self.extend(&inside, "", Entry::plain(Count::Many, ty))?;
        }
        if let Some(rest) = &lambda.rest {
            let ty = self.rest_type(&inside, rest)?;
            domains.push((Count::Many, ty));
            inside = self.extend(&inside, "", Entry::plain(Count::Many, ty))?;
        }
        let result = self.written_result(&inside, ret)?;
        let mut ty = self.add(Term::Ret(Mode::Prog, result))?;
        for (count, domain) in domains.into_iter().rev() {
            ty = self.add(Term::Pi(count, domain, ty))?;
        }
        Ok(Some(ty))
    }

    /// Returns the term that runs an item, or nothing if it is untyped code.
    fn program_item(&mut self, module: &Module, item: &Item) -> Elab<Option<TermId>> {
        let scope = self.scope.clone();
        match item {
            Item::Define { value, .. } if matches!(module.term(*value), term::Term::Unset) => Ok(None),
            Item::Define { global, value, span, .. } => {
                let Some(Global::Variable(level)) = self.globals[global.0 as usize] else { return Ok(None) };
                let variable = self.variable(&scope, level)?;
                let value = self.check(&scope, Code::Term(module, *value), variable.ty)?;
                let term = self.add(Term::Assign(variable.term, value.term))?;
                Ok(Some(self.finished(term, scope.depth, *span)?))
            }
            Item::Expr { uses, term, span } => {
                // Untyped code is not checked. It reaches typed code only through values that it can use without breaking a type.
                let mut open = true;
                for used in uses {
                    open &= self.is_open_to_untyped(used)?;
                }
                if open {
                    return Ok(None);
                }
                let code = Code::Term(module, *term.as_ref().map_err(|problem| Failure::Problem(problem.clone()))?);
                let any = self.add(Term::Base(Base::Any))?;
                let before = self.holes.clone();
                let value = match self.check(&scope, code, any) {
                    Err(Failure::Problem(_)) => {
                        // The value is dropped, since the host gets it.
                        self.holes = before;
                        self.nesting = 0;
                        self.infer(&scope, code, None)?
                    }
                    result => result?,
                };
                Ok(Some(self.finished(value.term, scope.depth, *span)?))
            }
            _ => Ok(None),
        }
    }

    /// Lets the kernel check each item below the variables of the module, whose types are all known now.
    fn check_items(&mut self, libraries: &Scope, module: &Module, items: &[Done], problems: &mut Vec<Problem>) {
        let mut context = libraries.context;
        for level in libraries.depth..self.scope.depth {
            let index = self.scope.depth - 1 - level;
            let declared = match self.kernel.store.entry(self.scope.context, index) {
                Some(entry) => self.finished(entry.ty, level, Span::default()),
                None => continue,
            };
            let result = match declared {
                Ok(ty) => self.kernel.declare_variable(context, ty).map_err(Failure::from),
                Err(failure) => Err(failure),
            };
            match result {
                Ok(inside) => context = inside,
                Err(failure) => return problems.push(self.as_problem(failure, Span::default())),
            }
        }
        self.scope.context = context;
        for done in items {
            if let Err(refusal) = self.kernel.infer(Place::Runtime, context, done.term) {
                problems.push(self.as_problem(refusal.into(), Self::span_of(&module.items[done.item])));
            }
        }
    }

    // The boundary to untyped code, which the kernel never sees

    fn global_type(&mut self, global: u32) -> Option<TermId> {
        let Some(Global::Variable(level)) = self.globals[global as usize] else { return None };
        let scope = self.scope.clone();
        let variable = self.variable(&scope, level).ok()?;
        self.resolve(variable.ty, scope.depth).ok()
    }

    /// Returns whether untyped code can make this use of a variable without breaking a type.
    pub(super) fn is_open_to_untyped(&mut self, used: &Use) -> Elab<bool> {
        match self.globals[used.global.0 as usize] {
            Some(Global::Variable(_)) => {
                let Some(ty) = self.global_type(used.global.0) else { return Ok(false) };
                if used.writes || self.is_open(ty) {
                    return Ok(self.is_any(ty));
                }
                if self.is_clauses(ty) {
                    return Ok(self.guarded_parts(ty).is_empty());
                }
                let any = self.add(Term::Base(Base::Any))?;
                Ok(self.kernel.fits(self.scope.context, ty, any)?.is_some())
            }
            Some(Global::Maker(data)) => {
                let constructor = self.add(Term::Ctor(data, 0))?;
                let scope = self.scope.clone();
                let mut rest = self.type_of_constant(&scope, constructor)?;
                let mut open = !used.writes && self.data[data as usize].safe;
                while let Term::Pi(_, domain, next) = self.kernel.store.get(rest) {
                    open &= self.is_any(domain);
                    rest = next;
                }
                Ok(open)
            }
            Some(Global::Test(_)) => Ok(!used.writes),
            None => Ok(false),
        }
    }

    /// Refuses untyped definitions that use something that they can break, and exports of nothing.
    fn check_boundary(&mut self, module: &Module, problems: &mut Vec<Problem>) {
        for item in &module.items {
            match item {
                Item::Untyped { uses, .. } => {
                    for used in uses {
                        // Without a type, the definition has a problem of its own.
                        let is_known = problems.is_empty() || !matches!(self.globals[used.global.0 as usize], None | Some(Global::Variable(_))) || self.global_type(used.global.0).is_some();
                        if is_known && !self.is_open_to_untyped(used).unwrap_or(false) {
                            let name = module.globals[used.global.0 as usize].name.clone();
                            let key = if used.writes {
                                "untyped-set"
                            } else {
                                "untyped-use"
                            };
                            problems.push(self.problem(key, &[("name", name)], used.span));
                        }
                    }
                }
                Item::Export { global: Err(name), span } => problems.push(self.problem("unknown-export", &[("name", name.clone())], *span)),
                _ => {}
            }
        }
    }

    // Terms

    pub(super) fn term(&mut self, scope: &Scope, module: &Module, id: term::TermId, hint: Option<TermId>) -> Elab<Typed> {
        let span = module.span(id);
        match module.term(id) {
            term::Term::If { test, then, other } => {
                self.conditional(scope, Code::Term(module, *test), Next::Code(Code::Term(module, *then)), Next::Code(Code::Term(module, *other)), hint)
            }
            term::Term::Sequence(terms) => {
                let codes: Vec<Code<'_>> = terms.iter().map(|term| Code::Term(module, *term)).collect();
                self.in_sequence(scope, &codes, hint)
            }
            term::Term::Let(bindings, body) => match self.exact_test(scope, module, bindings, *body, hint)? {
                Some(value) => Ok(value),
                None => self.definitions(scope, module, id, hint),
            },
            term::Term::Letrec(..) => self.definitions(scope, module, id, hint),
            term::Term::Loop { name, bindings, body } => self.named_let(scope, module, *name, bindings, *body, hint),
            term::Term::Literal(Literal::Symbol(name)) if let Some(value) = self.symbol_of(scope, name, hint, span)? => Ok(value),
            term::Term::Literal(literal) => self.literal(scope, literal, span),
            term::Term::Quoted(items, tail) => self.quoted(scope, module, items, *tail, hint, span),
            term::Term::Local(var) => {
                let value = self.local_var(scope, module, *var, hint, span)?;
                self.instantiated(scope, value, hint)
            }
            term::Term::Global(global) => {
                if let Some(name) = self.global_test(global.0) {
                    return self.builtin_value(scope, &name, hint, span);
                }
                let value = self.global(scope, module, *global, span)?;
                self.instantiated(scope, value, hint)
            }
            term::Term::Builtin(name) => self.builtin_value(scope, name, hint, span),
            term::Term::SetLocal(var, value) => {
                let Some(level) = Self::level_of(scope, *var) else { return Err(self.unknown_variable(module, *var, span)) };
                let variable = self.variable(scope, level)?;
                self.assign(scope, variable, Code::Term(module, *value))
            }
            term::Term::SetGlobal(global, value) => match self.globals[global.0 as usize] {
                Some(Global::Variable(level)) => {
                    let variable = self.variable(scope, level)?;
                    self.assign(scope, variable, Code::Term(module, *value))
                }
                _ => Err(self.unsupported("`set!` on this variable", span)),
            },
            term::Term::Lambda(lambda) => self.procedure(scope, module, lambda, hint, span),
            term::Term::Call(callee, arguments) => self.call(scope, module, *callee, arguments, hint, span),
            term::Term::The(ty, value) => {
                let ty = self.written(scope, ty)?;
                self.check(scope, Code::Term(module, *value), ty)
            }
            term::Term::Match { value, arms } => {
                let mut sources = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut tested = None;
                    let (name, fields) = match &arm.pattern {
                        Pattern::Wildcard => (None, Vec::new()),
                        Pattern::Variant(name, vars) => {
                            let mut fields = Vec::with_capacity(vars.len());
                            for var in vars {
                                fields.push((var.map_or(String::new(), |var| module.vars[var.0 as usize].name.clone()), *var));
                            }
                            (Some(name.clone()), fields)
                        }
                        Pattern::Symbol(name) => (Some(format!("'{name}")), Vec::new()),
                        Pattern::Test(global) => {
                            let Some(Global::Test(data)) = self.globals[global.0 as usize] else { return Err(self.unsupported("this pattern", arm.span)) };
                            tested = Some(data);
                            (Some(self.data[data as usize].name.clone()), Vec::new())
                        }
                    };
                    sources.push(ArmSource { name, tested, fields, body: Code::Term(module, arm.body), span: arm.span });
                }
                self.matching(scope, Code::Term(module, *value), &sources, hint, span)
            }
            term::Term::Unset => Err(self.unsupported("a variable without a value", span)),
            term::Term::Receive { vars, values, body } => self.receive(scope, module, vars, *values, *body, hint),
            term::Term::CaseLambda(lambdas) => match lambdas.as_slice() {
                [lambda] => self.procedure(scope, module, lambda, hint, span),
                _ => self.clauses(scope, module, lambdas, hint, span),
            },
            term::Term::Guard { var, handler, body } => self.guard(scope, module, *var, Code::Term(module, *body), Code::Term(module, *handler), hint),
            term::Term::Assert(..) => Err(self.unsupported("`assert-type`", span)),
            term::Term::Inst(..) => Err(self.unsupported("`inst`", span)),
            term::Term::Handle { body, arms } => self.handle(scope, module, Code::Term(module, *body), arms, hint),
        }
    }

    // Constants

    pub(super) fn literal(&mut self, scope: &Scope, literal: &Literal, span: Span) -> Elab<Typed> {
        let (kind, value) = match literal {
            Literal::Int(value) => ("integer", Lit::int(*value)),
            Literal::BigInt(digits) => ("integer", Some(Lit::Big(self.kernel.store.text_id(digits)?))),
            Literal::Float(value) => ("float", Some(Lit::Float(value.to_bits()))),
            Literal::Number(text) => ("number", Some(Lit::Number(self.kernel.store.text_id(text)?))),
            Literal::Bool(value) => ("boolean", Some(Lit::Bool(*value))),
            Literal::String(text) => ("string", Some(Lit::String(self.kernel.store.text_id(text)?))),
            Literal::Nil => ("nil", Some(Lit::Nil)),
            Literal::None => ("none", Some(Lit::None)),
            Literal::Void => ("void", Some(Lit::Void)),
            Literal::Char(character) => ("char", self.other_literal("char", &character.to_string())),
            Literal::Symbol(name) => ("symbol", self.other_literal("symbol", name)),
            Literal::Keyword(name) => ("keyword", self.other_literal("keyword", name)),
            Literal::Null => ("null", Some(Lit::Other(self.null_base(), 0))),
            Literal::Vector | Literal::Data => ("", None),
        };
        let Some(value) = value else { return Err(self.unsupported("this constant", span)) };
        let own = self.add(Term::Base(value.base()))?;
        let ty = self.literals.get(kind).copied().unwrap_or(own);
        let term = self.add(Term::Lit(value))?;
        self.convert(scope, Typed { term, ty: own, mode: Mode::Total }, ty, span)
    }

    /// Returns the literal for a symbol, a keyword or a character. The same name has the same number.
    pub(super) fn other_literal(&mut self, kind: &str, name: &str) -> Option<Lit> {
        let Term::Base(Base::Other(number)) = self.kernel.store.get(*self.literals.get(kind)?) else { return None };
        let next = self.symbols.len() as u32;
        Some(Lit::Other(number, *self.symbols.entry((number, name.to_string())).or_insert(next)))
    }

    /// Returns the number of the type of `'()`.
    pub(super) fn null_base(&self) -> u32 {
        match self.literals.get("null").map(|ty| self.kernel.store.get(*ty)) {
            Some(Term::Base(Base::Other(number))) => number,
            _ => 0,
        }
    }

    /// Returns `'()` with the type `Null`. It becomes a list where one is needed.
    pub(super) fn null(&mut self) -> Elab<Typed> {
        let number = self.null_base();
        let term = self.add(Term::Lit(Lit::Other(number, 0)))?;
        let ty = self.add(Term::Base(Base::Other(number)))?;
        Ok(Typed { term, ty, mode: Mode::Total })
    }

    /// A quoted list is a list of its items. With a tail, or where a pair is expected, it is made of pairs.
    fn quoted(&mut self, scope: &Scope, module: &Module, items: &[term::TermId], tail: Option<term::TermId>, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let hint = self.below(hint, scope, 0)?;
        let wants_pair = match hint {
            Some(hint) => {
                let exposed = self.exposed(scope, hint)?;
                self.data_of(exposed).is_some() && self.data_of(exposed) == self.constructor_data("MakePair")
            }
            None => false,
        };
        if let (true, [first, rest @ ..]) = (wants_pair || tail.is_some(), items) {
            let (mut first_hint, mut rest_hint) = (None, None);
            if let (true, Some(hint)) = (wants_pair, hint) {
                let exposed = self.exposed(scope, hint)?;
                if let Term::App(_, _, params) = self.kernel.store.get(exposed)
                    && let Term::Arg(_, first, more) = self.kernel.store.get(params)
                {
                    first_hint = Some(first);
                    if let Term::Arg(_, second, _) = self.kernel.store.get(more) {
                        rest_hint = Some(second);
                    }
                }
            }
            let first = self.infer(scope, Code::Term(module, *first), first_hint)?;
            let rest = match (rest, tail) {
                ([], Some(tail)) => self.infer(scope, Code::Term(module, tail), rest_hint)?,
                ([], None) => self.null()?,
                _ => self.quoted(scope, module, rest, tail, rest_hint, span)?,
            };
            let function = self.named(scope, "MakePair", span)?;
            return self.apply(scope, "cons", function, &[Argument::Ready(first, span, None), Argument::Ready(rest, span, None)], hint, span);
        }
        let mut values = Vec::with_capacity(items.len());
        for item in items {
            values.push(self.infer(scope, Code::Term(module, *item), None)?);
        }
        let item = self.item_type(scope, &values, hint)?;
        let (empty, cons) = (self.named(scope, "'()", span)?, self.named(scope, "Cons", span)?);
        let mut parts = Vec::new();
        for part in values.chunks(Self::PART) {
            let list = self.argument_list(&[(Count::Erased, item)])?;
            let mut made = self.add(Term::App(Mode::Total, empty.term, list))?;
            for value in part.iter().rev() {
                let value = self.convert(scope, *value, item, span)?;
                let list = self.argument_list(&[(Count::Erased, item), (Count::Many, value.term), (Count::Many, made)])?;
                made = self.add(Term::App(Mode::Total, cons.term, list))?;
            }
            parts.push(made);
        }
        let ty = {
            let list = self.argument_list(&[(Count::Erased, item)])?;
            let data = self.add(Term::Data(self.constructor_data("Cons").unwrap_or_default()))?;
            self.add(Term::App(Mode::Total, data, list))?
        };
        let mut mode = Mode::Total;
        while parts.len() > 1 {
            // The parts are joined in pairs, so the nesting stays small.
            mode = Mode::Prog;
            let join = self.joins.first().map(|(_, name)| name.clone()).unwrap_or_default();
            let Some(Name::Overload(overload)) = self.names.get(&join).cloned() else { return Err(self.unsupported("this long constant", span)) };
            let mut joined = Vec::with_capacity(parts.len() / 2 + 1);
            for pair in parts.chunks(2) {
                joined.push(match pair {
                    [first, second] => {
                        let arguments = [first, second].map(|term| Argument::Ready(Typed { term: *term, ty, mode: Mode::Total }, span, None));
                        self.overloaded(scope, &join, &overload, &arguments, None, span)?.term
                    }
                    _ => pair[0],
                });
            }
            parts = joined;
        }
        Ok(Typed { term: parts[0], ty, mode })
    }

    pub(super) fn constructor_data(&self, name: &str) -> Option<u32> {
        match self.names.get(name) {
            Some(Name::Constructor { data, .. }) => Some(*data),
            _ => None,
        }
    }

    /// Returns one type for all items of a quoted list: the expected one, that of the first item, or a common one.
    fn item_type(&mut self, scope: &Scope, values: &[Typed], hint: Option<TermId>) -> Elab<TermId> {
        let mut candidates = Vec::new();
        if let Some(hint) = hint {
            let exposed = self.exposed(scope, hint)?;
            let exposed = match self.kernel.store.get(exposed) {
                Term::Nullable(inner) => self.exposed(scope, inner)?,
                _ => exposed,
            };
            if self.data_of(exposed) == self.constructor_data("Cons")
                && let Term::App(_, _, params) = self.kernel.store.get(exposed)
                && let Term::Arg(_, item, _) = self.kernel.store.get(params)
            {
                candidates.push(item);
            }
        }
        candidates.extend(values.first().map(|value| value.ty));
        candidates.extend(self.common.iter().copied());
        let any = self.add(Term::Base(Base::Any))?;
        for candidate in candidates {
            let before = self.holes.clone();
            let mut fits = true;
            for value in values {
                fits = fits && self.try_convert(scope, *value, candidate)?.is_some();
            }
            if fits {
                return self.resolve(candidate, scope.depth);
            }
            self.holes = before;
        }
        Ok(any)
    }

    // Variables

    fn level_of(scope: &Scope, var: VarId) -> Option<u32> {
        scope.locals.iter().rev().find(|local| local.var == Some(var)).map(|local| local.level)
    }

    fn unknown_variable(&self, module: &Module, var: VarId, span: Span) -> Failure {
        self.problem("untyped-parameter", &[("name", module.vars[var.0 as usize].name.clone())], span).into()
    }

    fn local_var(&mut self, scope: &Scope, module: &Module, var: VarId, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let Some(level) = Self::level_of(scope, var) else { return Err(self.unknown_variable(module, var, span)) };
        let value = self.read(scope, level)?;
        let (Some(hint), true) = (hint, self.known_fact(scope, level).is_some()) else { return Ok(value) };
        // The narrower type can be one that does not fit, such as a struct that is no `Any`. The variable still has its own type.
        let before = self.holes.clone();
        let fits = self.try_convert(scope, value, hint)?.is_some();
        self.holes.clone_from(&before);
        if fits {
            return Ok(value);
        }
        let whole = self.variable(scope, level)?;
        let fits = self.try_convert(scope, whole, hint)?.is_some();
        self.holes = before;
        if fits {
            Ok(whole)
        } else {
            Ok(value)
        }
    }

    fn global(&mut self, scope: &Scope, module: &Module, global: term::GlobalId, span: Span) -> Elab<Typed> {
        let term = match self.globals[global.0 as usize] {
            Some(Global::Variable(level)) => return self.variable(scope, level),
            Some(Global::Maker(data)) => return self.maker(scope, data),
            Some(Global::Test(data)) => self.add(Term::IsData(data))?,
            None => return Err(self.problem("unbound", &[("name", module.globals[global.0 as usize].name.clone())], span).into()),
        };
        Ok(Typed { term, ty: self.type_of_constant(scope, term)?, mode: Mode::Total })
    }

    /// Returns a library procedure as a value. An overloaded one gets the type that is expected.
    fn builtin_value(&mut self, scope: &Scope, name: &str, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        if let (Some(hint), true) = (hint, self.takes_its_type(name))
            && let Some(value) = self.as_procedure(scope, name, hint, span)?
        {
            return Ok(value);
        }
        let Some(Name::Overload(overload)) = self.names.get(name).cloned() else {
            let value = self.named(scope, name, span)?;
            return self.instantiated(scope, value, hint);
        };
        if let Some(hint) = hint {
            for alternative in overload.alternatives.iter().chain(&overload.whole) {
                let before = self.holes.clone();
                let value = self.named(scope, alternative, span)?;
                let value = self.instantiated(scope, value, Some(hint))?;
                if self.try_convert(scope, value, hint)?.is_some() {
                    return Ok(value);
                }
                self.holes = before;
            }
        }
        if let [only] = overload.alternatives.as_slice() {
            return self.named(scope, only, span);
        }
        if let Some(hint) = self.below(hint, scope, 0)? {
            return Err(self.problem("mismatch", &[("expected", self.show(scope, hint)), ("got", name.to_string())], span).into());
        }
        Err(self.unsupported(&format!("the overloaded procedure `{name}` as a value"), span))
    }

    fn assign(&mut self, scope: &Scope, variable: Typed, value: Code<'_>) -> Elab<Typed> {
        let value = self.check(scope, value, variable.ty)?;
        let void = self.add(Term::Base(Base::Void))?;
        Ok(Typed { term: self.add(Term::Assign(variable.term, value.term))?, ty: void, mode: Mode::Prog })
    }

    /// Returns the value of a binding, as one of the type that is written on it.
    fn bound_value(&mut self, scope: &Scope, module: &Module, binding: &Binding) -> Elab<Typed> {
        let code = Code::Term(module, binding.value);
        let value = match &binding.ty {
            Some(ty) => {
                let ty = self.written(scope, ty)?;
                self.check(scope, code, ty)?
            }
            // Each value that a `set!` gives it has to fit too.
            None if module.vars[binding.var.0 as usize].assigned => {
                let any = self.add(Term::Base(Base::Any))?;
                self.check(scope, code, any)?
            }
            None => self.infer(scope, code, None)?,
        };
        self.require_one(scope, value, code.span())?;
        Ok(Typed { term: self.resolve(value.term, scope.depth)?, ty: self.resolve(value.ty, scope.depth)?, mode: value.mode })
    }

    /// Elaborates the `let` or `letrec` `term`. A body with many definitions is a long chain of them, so this goes along the chain in a loop.
    fn definitions(&mut self, scope: &Scope, module: &Module, term: term::TermId, hint: Option<TermId>) -> Elab<Typed> {
        let mut inside = scope.clone();
        let mut layers = Vec::new();
        let mut rest = term;
        loop {
            let (layer, body) = match module.term(rest) {
                // It can be an `and` or an `or`, which `term` knows.
                term::Term::Let(bindings, body) if !layers.is_empty() && Self::is_kept_test(module, bindings, *body) => break,
                term::Term::Let(bindings, body) => (self.let_bindings(&inside, module, bindings)?, *body),
                term::Term::Letrec(bindings, body) => (self.letrec(&inside, module, bindings)?, *body),
                _ => break,
            };
            inside = layer.inside.clone();
            layers.push(layer);
            rest = body;
        }
        let hint = self.below(hint, scope, inside.depth - scope.depth)?;
        let mut value = self.infer(&inside, Code::Term(module, rest), hint)?;
        for layer in layers.into_iter().rev() {
            value = self.with_lemmas(layer.inside.depth, &layer.lemmas, value)?;
            value = self.wrapped(&layer.inside, layer.values, value)?;
            if layer.declared.is_empty() {
                continue;
            }
            let depth = layer.depth + layer.declared.len() as u32;
            let (mut term, mut ty) = (self.resolve(value.term, depth)?, self.resolve(value.ty, depth)?);
            for (index, own) in layer.declared.into_iter().enumerate().rev() {
                let own = self.resolve(own, layer.depth + index as u32)?;
                term = self.add(Term::Declare(own, term))?;
                ty = self.kernel.store.lower(ty)?.ok_or(Refusal::Rule("the type of this body mentions a variable that is out of scope"))?;
            }
            value = Typed { term, ty, mode: Mode::Prog };
        }
        Ok(value)
    }

    pub(super) fn let_bindings(&mut self, scope: &Scope, module: &Module, bindings: &[Binding]) -> Elab<Layer> {
        let mut values = Vec::with_capacity(bindings.len());
        for binding in bindings {
            values.push(self.bound_value(scope, module, binding)?);
        }
        let mut inside = scope.clone();
        let mut bound = Vec::with_capacity(bindings.len());
        for (index, (binding, value)) in (0..).zip(bindings.iter().zip(values)) {
            let value = Typed { term: self.kernel.store.shift(value.term, index)?, ty: self.kernel.store.shift(value.ty, index)?, mode: value.mode };
            let variable = &module.vars[binding.var.0 as usize];
            let entry = if variable.assigned {
                Entry::late(value.ty)
            } else {
                Self::entry(value)
            };
            inside = self.extend_as(&inside, &variable.name, Some(binding.var), entry)?;
            bound.push((value, variable.assigned));
        }
        let mut lemmas = Vec::new();
        let around = inside.clone();
        for (level, (value, assigned)) in (scope.depth..).zip(&bound) {
            let ty = self.exposed(&around, value.ty)?;
            if value.mode == Mode::Total && !assigned && matches!(self.kernel.store.get(ty), Term::Base(Base::Bool)) {
                self.describe_test(&mut inside, level, &mut lemmas)?;
            }
        }
        Ok(Layer { depth: scope.depth, inside, declared: Vec::new(), values: bound, lemmas })
    }

    /// The variables exist from the start and get their values in order, as by `letrec*`.
    fn letrec(&mut self, scope: &Scope, module: &Module, bindings: &[Binding]) -> Elab<Layer> {
        let mut inside = scope.clone();
        let mut types = Vec::with_capacity(bindings.len());
        for binding in bindings {
            let written = match (&binding.ty, module.term(binding.value)) {
                (Some(ty), _) | (None, term::Term::The(ty, _)) => Some(self.written(&inside, ty)?),
                (None, term::Term::Lambda(lambda)) => self.type_of_clauses(&inside, std::slice::from_ref(lambda))?,
                (None, term::Term::CaseLambda(lambdas)) => self.type_of_clauses(&inside, lambdas)?,
                _ => None,
            };
            let ty = match written {
                Some(ty) => ty,
                // Its one `set!` says what it is. The type is open in the scope around the `letrec`, so that an earlier variable without a type can have it as a part of its own.
                None if matches!(module.term(binding.value), term::Term::Unset) => self.hole(scope)?,
                None if module.vars[binding.var.0 as usize].assigned => self.add(Term::Base(Base::Any))?,
                None => self.hole(scope)?,
            };
            types.push(ty);
            inside = self.extend_as(&inside, &module.vars[binding.var.0 as usize].name, Some(binding.var), Entry::late(ty))?;
        }
        let void = self.add(Term::Base(Base::Void))?;
        let mut steps = Vec::with_capacity(bindings.len());
        for binding in bindings {
            let Some(level) = Self::level_of(&inside, binding.var) else { continue };
            if matches!(module.term(binding.value), term::Term::Unset) {
                continue;
            }
            let variable = self.variable(&inside, level)?;
            steps.push((self.assign(&inside, variable, Code::Term(module, binding.value))?, false));
            inside = self.extend(&inside, "", Entry::plain(Count::Many, void))?;
        }
        Ok(Layer { depth: scope.depth, inside, declared: types, values: steps, lemmas: Vec::new() })
    }

    /// If `body` raises a value, which can be anything, the result is that of `handler`.
    fn guard(&mut self, scope: &Scope, module: &Module, var: VarId, body: Code<'_>, handler: Code<'_>, hint: Option<TermId>) -> Elab<Typed> {
        let value = self.infer(scope, body, hint)?;
        let any = self.add(Term::Base(Base::Any))?;
        let inside = self.extend_as(scope, &module.vars[var.0 as usize].name, Some(var), Entry::plain(Count::Many, any))?;
        let below = self.below(hint, scope, 1)?;
        let handled = self.body(&inside, module, &[var], handler, below)?;
        let hint = self.below(hint, scope, 0)?;
        let mut branches = [Branch { scope: scope.clone(), value, span: body.span() }, Branch { scope: inside, value: handled, span: handler.span() }];
        let result = self.joined(scope, &mut branches, 0, hint)?;
        let term = self.add(Term::Guard(branches[0].value.term, branches[1].value.term))?;
        Ok(Typed { term: self.add(Term::The(result, term))?, ty: result, mode: Mode::Prog })
    }

    /// A loop is a procedure that calls itself. The first values are outside the scope of its name.
    fn named_let(&mut self, scope: &Scope, module: &Module, name: VarId, bindings: &[Binding], body: term::TermId, hint: Option<TermId>) -> Elab<Typed> {
        let mut values = Vec::with_capacity(bindings.len());
        for binding in bindings {
            let value = self.bound_value(scope, module, binding)?;
            values.push(if binding.ty.is_none() {
                self.as_enum(scope, value)?
            } else {
                value
            });
        }
        let result = match self.below(hint, scope, 0)? {
            Some(hint) => hint,
            None => self.result_hole(scope)?,
        };
        let mut params = Vec::with_capacity(bindings.len());
        for (index, value) in (0..).zip(&values) {
            params.push((Count::Many, self.kernel.store.shift(value.ty, index)?));
        }
        let below = self.shifted_result(result, scope, params.len() as u32)?;
        let ty = self.kernel.store.function_type(&params, Mode::Prog, below)?;
        let inside = self.extend_as(scope, &module.vars[name.0 as usize].name, Some(name), Entry::late(ty))?;
        let vars: Vec<VarId> = bindings.iter().map(|binding| binding.var).collect();
        let wanted = self.kernel.store.shift(ty, 1)?;
        let procedure = self.with_params(&inside, module, &vars, Code::Term(module, body), wanted)?;
        let mut arguments = Vec::with_capacity(values.len());
        let mut mode = Mode::Prog;
        for value in values {
            arguments.push((Count::Many, self.kernel.store.shift(value.term, 1)?));
            mode = mode.join(value.mode);
        }
        let list = self.argument_list(&arguments)?;
        let itself = self.kernel.store.var(0)?;
        let call = self.add(Term::App(Mode::Prog, itself, list))?;
        let procedure = self.resolve(procedure, inside.depth)?;
        let ty = self.resolve(ty, scope.depth)?;
        let result = self.resolve(result, scope.depth)?;
        Ok(Typed { term: self.add(Term::LetRec(ty, procedure, call))?, ty: result, mode })
    }

    /// Moves a type below more variables. An open hole stays as it is, since it says itself where it stands.
    pub(super) fn shifted_result(&mut self, ty: TermId, scope: &Scope, by: u32) -> Elab<TermId> {
        let ty = self.resolve(ty, scope.depth)?;
        Ok(self.kernel.store.shift(ty, by)?)
    }

    // Procedures

    /// Returns a procedure of the type `wanted`, whose parameters are the variables `vars`.
    fn with_params(&mut self, scope: &Scope, module: &Module, vars: &[VarId], body: Code<'_>, wanted: TermId) -> Elab<TermId> {
        let mut inside = scope.clone();
        let mut rest = self.exposed(scope, wanted)?;
        let mut domains = Vec::with_capacity(vars.len());
        for var in vars {
            let Term::Pi(count, domain, next) = self.kernel.store.get(rest) else { return Err(self.lambda_arity(&inside, rest, 0, body.span())) };
            inside = self.extend_as(&inside, &module.vars[var.0 as usize].name, Some(*var), Entry::plain(count, domain))?;
            domains.push((count, domain));
            rest = next;
        }
        let Term::Ret(mode, result) = self.kernel.store.get(rest) else { return Err(self.lambda_arity(&inside, rest, 0, body.span())) };
        let value = self.body(&inside, module, vars, body, Some(result))?;
        let value = self.convert(&inside, value, result, body.span())?;
        self.wrapped_in_params(domains, mode, value)
    }

    pub(super) fn wrapped_in_params(&mut self, domains: Vec<(Count, TermId)>, mode: Mode, value: Typed) -> Elab<TermId> {
        let mut term = self.add(Term::Body(mode, value.term))?;
        for (count, domain) in domains.into_iter().rev() {
            term = self.add(Term::Lam(count, domain, term))?;
        }
        Ok(term)
    }

    /// Returns the body of a procedure. A parameter that a `set!` names becomes a variable with its value.
    pub(super) fn body(&mut self, scope: &Scope, module: &Module, params: &[VarId], body: Code<'_>, hint: Option<TermId>) -> Elab<Typed> {
        let mut inside = scope.clone();
        let mut values = Vec::new();
        for var in params {
            let variable = &module.vars[var.0 as usize];
            if let (true, Some(level)) = (variable.assigned, Self::level_of(&inside, *var)) {
                let value = self.variable(&inside, level)?;
                inside = self.extend_as(&inside, &variable.name, Some(*var), Entry::late(value.ty))?;
                values.push((value, true));
            }
        }
        if values.is_empty() {
            return self.infer(scope, body, hint);
        }
        let hint = self.below(hint, scope, values.len() as u32)?;
        let value = self.infer(&inside, body, hint)?;
        self.wrapped(&inside, values, value)
    }

    fn procedure(&mut self, scope: &Scope, module: &Module, lambda: &Lambda, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        if Range::of_lambda(lambda).is_plain() {
            self.whole_procedure(scope, module, lambda, hint, span)
        } else {
            self.clauses(scope, module, std::slice::from_ref(lambda), hint, span)
        }
    }

    /// Returns the type of the list for a rest parameter, whose written type is that of the items.
    fn rest_type(&mut self, scope: &Scope, rest: &term::Param) -> Elab<TermId> {
        let item = match &rest.ty {
            Some(ty) => self.written(scope, ty)?,
            None => self.add(Term::Base(Base::Any))?,
        };
        self.list_of(item)
    }

    /// Elaborates a procedure that gets all arguments, and the rest arguments as a list.
    pub(super) fn whole_procedure(&mut self, scope: &Scope, module: &Module, lambda: &Lambda, hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let count = lambda.params.len() + usize::from(lambda.rest.is_some());
        let mut wanted = None;
        // Untyped code gets a procedure that takes and gives anything, where nothing else is written.
        let mut default = None;
        if let Some(hint) = hint {
            let mut exposed = self.exposed(scope, hint)?;
            if let Term::Nullable(inner) = self.kernel.store.get(exposed) {
                exposed = self.exposed(scope, inner)?;
            }
            if matches!(self.kernel.store.get(exposed), Term::Pi(..) | Term::Ret(..)) {
                wanted = Some(exposed);
            } else if self.is_any(exposed) {
                default = Some(exposed);
            }
        }
        let mut inside = scope.clone();
        let mut domains = Vec::new();
        let sort = self.sort()?;
        for var in &lambda.type_vars {
            inside = self.extend(&inside, var, Entry::plain(Count::Erased, sort))?;
            domains.push((Count::Erased, sort));
            if let Some(ty) = wanted {
                wanted = match self.kernel.store.get(ty) {
                    Term::Pi(Count::Erased, _, rest) => Some(rest),
                    _ => None,
                };
            }
        }
        // A procedure for a generic type is made generic, if it is not already.
        while let Some(Term::Pi(Count::Erased, domain, rest)) = wanted.map(|ty| self.kernel.store.get(ty)) {
            if !lambda.type_vars.is_empty() {
                break;
            }
            inside = self.extend(&inside, "", Entry::plain(Count::Erased, domain))?;
            domains.push((Count::Erased, domain));
            wanted = Some(rest);
        }
        if let Some(ty) = wanted {
            let mut expected = 0;
            let mut rest = ty;
            while let Term::Pi(_, _, next) = self.kernel.store.get(rest) {
                expected += 1;
                rest = next;
            }
            if expected != count {
                let values = [("count", count.to_string()), ("expected", expected.to_string())];
                return Err(self.problem("lambda-arity", &values, span).into());
            }
        }
        for (index, param) in lambda.params.iter().chain(&lambda.rest).enumerate() {
            let (mut domain, mut rest) = (None, None);
            if let Some(Term::Pi(_, ty, next)) = wanted.map(|ty| self.kernel.store.get(ty)) {
                (domain, rest) = (Some(ty), Some(next));
            }
            let name = &module.vars[param.var.0 as usize].name;
            let ty = match (&param.ty, domain) {
                (Some(_), _) | (None, None) if index == lambda.params.len() => self.rest_type(&inside, param)?,
                (Some(ty), _) => self.written(&inside, ty)?,
                (None, Some(ty)) => self.resolve(ty, inside.depth)?,
                (None, None) => match default {
                    Some(any) => any,
                    None => return Err(self.problem("untyped-parameter", &[("name", name.clone())], param.span).into()),
                },
            };
            if self.is_open(ty) {
                return Err(self.problem("untyped-parameter", &[("name", name.clone())], param.span).into());
            }
            inside = self.extend_as(&inside, name, Some(param.var), Entry::plain(Count::Many, ty))?;
            domains.push((Count::Many, ty));
            wanted = rest;
        }
        let (mut ending, mut result) = (None, default);
        if let Some(Term::Ret(mode, ty)) = wanted.map(|ty| self.kernel.store.get(ty)) {
            (ending, result) = (Some(mode), Some(ty));
        }
        if let Some(ret) = &lambda.ret {
            result = Some(self.written_result(&inside, ret)?);
        }
        let vars: Vec<VarId> = lambda.params.iter().chain(&lambda.rest).map(|param| param.var).collect();
        let body = Code::Term(module, lambda.body);
        let mut value = self.body(&inside, module, &vars, body, result)?;
        if let Some(result) = result {
            value = self.convert(&inside, value, result, body.span())?;
        }
        let mode = ending.unwrap_or(value.mode);
        if !value.mode.fits(mode) {
            return Err(self.problem("not-total", &[("name", "this procedure".to_string())], span).into());
        }
        let mut ty = self.add(Term::Ret(mode, value.ty))?;
        for (count, domain) in domains.iter().rev() {
            ty = self.add(Term::Pi(*count, *domain, ty))?;
        }
        Ok(Typed { term: self.wrapped_in_params(domains, mode, value)?, ty, mode: Mode::Total })
    }

    // Calls

    /// Returns whether the type of an argument depends on where it is used, so the other arguments go first.
    fn waits(&self, module: &Module, argument: term::TermId) -> bool {
        match module.term(argument) {
            term::Term::Lambda(lambda) => lambda.params.iter().any(|param| param.ty.is_none()),
            term::Term::CaseLambda(lambdas) => lambdas.iter().any(|lambda| lambda.params.iter().any(|param| param.ty.is_none())),
            term::Term::Builtin(name) => self.takes_its_type(name) || matches!(self.names.get(name), Some(Name::Overload(_))),
            term::Term::Global(global) => self.global_test(global.0).is_some(),
            _ => false,
        }
    }

    pub(super) fn arguments<'m>(&mut self, scope: &Scope, module: &'m Module, arguments: &[term::TermId]) -> Elab<Vec<Argument<'m>>> {
        let mut list = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let code = Code::Term(module, *argument);
            list.push(if self.waits(module, *argument) {
                Argument::Later(code)
            } else {
                let value = self.infer(scope, code, None)?;
                self.require_one(scope, value, code.span())?;
                Argument::Ready(value, code.span(), Some(code))
            });
        }
        Ok(list)
    }

    fn call(&mut self, scope: &Scope, module: &Module, callee: term::TermId, arguments: &[term::TermId], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let builtin = match module.term(callee) {
            term::Term::Builtin(name) => Some(name.clone()),
            term::Term::Global(global) => self.global_test(global.0),
            _ => None,
        };
        if let Some(name) = &builtin
            && let Some(form) = self.special(name).map(str::to_string)
            && let Some(value) = self.special_call(scope, module, &form, arguments, hint, span)?
        {
            return Ok(value);
        }
        let list = self.arguments(scope, module, arguments)?;
        if let Some(name) = builtin {
            if let Some(Name::Overload(overload)) = self.names.get(&name).cloned() {
                return self.overloaded(scope, &name, &overload, &list, hint, span);
            }
            if let Some(Name::Inline(inline)) = self.names.get(&name).cloned() {
                return self.inlined(scope, &name, &inline, &list, hint, span);
            }
            let function = self.named(scope, &name, span)?;
            return self.apply(scope, &name, function, &list, hint, span);
        }
        let name = match module.term(callee) {
            term::Term::Global(global) => module.globals[global.0 as usize].name.as_str(),
            term::Term::Local(var) => module.vars[var.0 as usize].name.as_str(),
            _ => "this procedure",
        };
        let function = self.infer(scope, Code::Term(module, callee), None)?;
        self.apply(scope, name, function, &list, hint, span)
    }

    /// Returns a call of a procedure that the language handles itself, or nothing if these arguments need no special treatment.
    fn special_call(&mut self, scope: &Scope, module: &Module, form: &str, arguments: &[term::TermId], hint: Option<TermId>, span: Span) -> Elab<Option<Typed>> {
        let (table, key, new) = match (form, arguments) {
            ("field", [table, key]) => (*table, *key, None),
            ("set-field", [table, key, new]) => (*table, *key, Some(*new)),
            ("values", _) => return Ok(Some(self.several(scope, module, arguments, hint, span)?)),
            ("receive", [producer, consumer]) => return Ok(Some(self.receive_with(scope, module, *producer, *consumer, hint, span)?)),
            ("unsupported", _) => return Err(self.unsupported("this procedure", span)),
            _ => return Ok(None),
        };
        let value = self.infer(scope, Code::Term(module, table), None)?;
        let ty = self.exposed(scope, value.ty)?;
        let Some(data) = self.data_of(ty).filter(|data| self.data[*data as usize].form.is_table()) else {
            // An enum has no fields of its own, only its variants have.
            if let (Some(_), term::Term::Literal(Literal::Symbol(name))) = (self.data_of(ty).filter(|data| self.data[*data as usize].form == DataForm::Enum), module.term(key)) {
                return Err(self.problem("no-field", &[("type", self.show(scope, ty)), ("name", name.clone())], span).into());
            }
            // The library has the types for other tables.
            return Ok(None);
        };
        let term::Term::Literal(Literal::Symbol(name)) = module.term(key) else {
            return Err(self.unsupported("a field whose name is computed", span));
        };
        let field = self.field(scope, value, name, span)?;
        let Some(new) = new else { return Ok(Some(field)) };
        let names = &self.data[data as usize];
        let index = names.variants[0].fields.iter().position(|field| field == name).unwrap_or_default();
        if !names.variants[0].mutable[index] {
            return Err(self.problem("immutable", &[("name", name.clone()), ("type", names.name.clone())], span).into());
        }
        let new = self.check(scope, Code::Term(module, new), field.ty)?;
        let Term::Field(index, value) = self.kernel.store.get(field.term) else { return Ok(None) };
        let void = self.add(Term::Base(Base::Void))?;
        Ok(Some(Typed { term: self.add(Term::SetField(index, value, new.term))?, ty: void, mode: Mode::Prog }))
    }
}
