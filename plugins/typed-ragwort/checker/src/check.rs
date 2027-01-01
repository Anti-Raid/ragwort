//! The checker: it finds the type of each term, or checks the term against the type that its place asks for.

use std::collections::{HashMap, HashSet};

use crate::Problems;
use crate::builtins::{Builtin, Builtins};
use crate::names::{TypeFailure, TypeNames};
use crate::narrow::{Fact, Facts, Test};
use crate::term::{
    Binding, FieldDecl, GlobalId, HandleArm, Item, Lambda, Literal, MatchArm, Module, Param, Pattern, Problem, Span, Term, TermId, TypeDecl, TypeExpr, Use,
    VarId,
};
use crate::ty::{
    DEFAULT_MAX_TYPES, DEFAULT_MAX_WORK, EnumId, EnumInfo, EnumKind, Field, Limit, Prim, Scheme, Signature, StructId, StructInfo, TyKind, TyVarId, TypeId,
    Types, VariantId, VariantInfo,
};

#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Whether each export must be usable by untyped modules.
    pub require_any_safe_exports: bool,
    /// The number of types that a module can make.
    pub max_types: usize,
    /// The work of checking a module, in steps.
    pub max_work: u64,
}

impl Default for Config {
    fn default() -> Self {
        Self { require_any_safe_exports: false, max_types: DEFAULT_MAX_TYPES, max_work: DEFAULT_MAX_WORK }
    }
}

/// A module without type errors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Checked {
    /// The definitions with their types, as source code writes them.
    pub definitions: Vec<(String, String)>,
}

impl Checked {
    pub fn type_of(&self, name: &str) -> Option<&str> {
        self.definitions.iter().find(|(defined, _)| defined == name).map(|(_, ty)| ty.as_str())
    }
}

pub(crate) type Step<T> = Result<T, Limit>;

/// What the place of a term needs from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Want {
    /// A value of this type.
    Check(TypeId),
    /// Its type.
    Infer,
    /// Nothing: the value is dropped, so the branches of a conditional need no common type.
    Drop,
}

impl Want {
    pub(crate) fn expected(self) -> Option<TypeId> {
        match self {
            Want::Check(ty) => Some(ty),
            Want::Infer | Want::Drop => None,
        }
    }
}

#[derive(Clone, Debug)]
enum GlobalType {
    Known(Scheme),
    /// The definition gives no type, and is not checked yet.
    Unknown,
}

#[derive(Clone, Debug)]
struct Global {
    ty: GlobalType,
    test: Option<Test>,
}

/// A named `let` that is being checked.
struct Loop {
    name: VarId,
    vars: Vec<VarId>,
    params: Vec<TypeId>,
    /// The type of its result, once it is known or something relies on it.
    result: Option<TypeId>,
    /// The type of the results found so far.
    seen: TypeId,
}

/// An argument of a call: a term, or only a type where a procedure is checked as a value.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Arg {
    Term(TermId),
    Known(TypeId, Span),
}

pub(crate) struct Checker<'m> {
    pub(crate) module: &'m Module,
    pub(crate) builtins: &'m Builtins,
    pub(crate) types: Types,
    names: TypeNames,
    config: Config,
    globals: Vec<Global>,
    /// The type of each variable where the checker is.
    locals: Vec<TypeId>,
    /// The types that narrowing replaced, for going back.
    narrowed: Vec<(VarId, TypeId)>,
    /// What a variable tells if it is tested, for a variable that holds the value of a test.
    facts: HashMap<VarId, Facts>,
    /// The variables of a `letrec` whose types are unknown, and whether something took them for `Any`.
    unknown: HashMap<VarId, bool>,
    loops: Vec<Loop>,
    /// A call of a loop from this index on is a tail call.
    tail_loops: usize,
    type_vars: Vec<(TyVarId, String)>,
    /// The types that the variables of the last generic call stand for, and those of each call of a library procedure, by the term for the procedure.
    pub(crate) arguments: Vec<TypeId>,
    pub(crate) instances: HashMap<TermId, Vec<TypeId>>,
    pub(crate) var_names: HashMap<TyVarId, String>,
    depth: usize,
    /// Where the checker is, for the problem that a limit causes.
    at: Span,
    problems: Vec<Problem>,
}

/// See [`Checker::instances`].
pub(crate) struct Instances {
    pub types: Types,
    pub calls: HashMap<TermId, Vec<TypeId>>,
}

impl<'m> Checker<'m> {
    /// Terms outside tail position nest to this depth at most, since the checker recurses for them.
    pub const MAX_DEPTH: usize = 200;
    const MAX_PROBLEMS: usize = 100;

    pub fn new(module: &'m Module, builtins: &'m Builtins, mut types: Types, config: Config) -> Self {
        types.limit(config.max_types, config.max_work);
        Self {
            module,
            builtins,
            types,
            names: TypeNames::new(),
            config,
            globals: vec![Global { ty: GlobalType::Unknown, test: None }; module.globals.len()],
            locals: vec![Types::NEVER; module.vars.len()],
            narrowed: Vec::new(),
            facts: HashMap::new(),
            unknown: HashMap::new(),
            loops: Vec::new(),
            tail_loops: 0,
            type_vars: Vec::new(),
            arguments: Vec::new(),
            instances: HashMap::new(),
            var_names: HashMap::new(),
            depth: 0,
            at: Span::default(),
            problems: Vec::new(),
        }
    }

    /// Returns what the type variables of the library procedures stand for in each call. In a wrong module, some calls can be missing or wrong, so whoever uses this has to check it.
    pub(crate) fn instances(mut self) -> Instances {
        let _limit = self.check_module();
        Instances { types: self.types, calls: self.instances }
    }

    pub fn check(mut self) -> Result<Checked, Problems> {
        if let Err(limit) = self.check_module() {
            self.problems.push(Problem { message: limit.message().to_string(), span: self.at });
        }
        if !self.problems.is_empty() {
            self.problems.sort_by_key(|problem| (problem.span.start, problem.span.end));
            return Err(Problems(self.problems));
        }
        let mut definitions = Vec::with_capacity(self.globals.len());
        for (variable, global) in self.module.globals.iter().zip(&self.globals) {
            if let GlobalType::Known(scheme) = &global.ty {
                definitions.push((variable.name.clone(), self.types.show(scheme.body, &self.var_names)));
            }
        }
        Ok(Checked { definitions })
    }

    pub(crate) fn problem(&mut self, span: Span, message: impl Into<String>) {
        let problem = Problem { message: message.into(), span };
        // The type of a parameter is read more than once.
        if self.problems.len() < Self::MAX_PROBLEMS && !self.problems.contains(&problem) {
            self.problems.push(problem);
        }
    }

    pub(crate) fn show(&self, ty: TypeId) -> String {
        self.types.show(ty, &self.var_names)
    }

    pub(crate) fn mismatch(&mut self, span: Span, expected: TypeId, actual: TypeId) -> Step<()> {
        let mut message = format!("type mismatch: expected `{}`, got `{}`", self.show(expected), self.show(actual));
        if expected == Types::ANY && !matches!(self.types.kind(actual), TyKind::Values(_)) {
            message.push_str(" (type is not AnySafe)");
        }
        self.problem(span, message);
        Ok(())
    }

    /// Checks that a value of type `actual` can go where `expected` is needed.
    pub(crate) fn expect(&mut self, span: Span, expected: TypeId, actual: TypeId) -> Step<()> {
        if !self.types.is_subtype(actual, expected)? {
            self.mismatch(span, expected, actual)?;
        }
        Ok(())
    }

    /// Returns the type that `expr` means, or `None` after a problem.
    pub(crate) fn resolve(&mut self, expr: &TypeExpr) -> Step<Option<TypeId>> {
        match self.names.resolve(&mut self.types, expr, &self.type_vars) {
            Ok(ty) => Ok(Some(ty)),
            Err(TypeFailure::Limit(limit)) => Err(limit),
            Err(TypeFailure::Problem(problem)) => {
                self.problem(problem.span, problem.message);
                Ok(None)
            }
        }
    }

    fn check_module(&mut self) -> Step<()> {
        let module = self.module;
        self.declare_types()?;
        for item in &module.items {
            self.declare_item(item)?;
        }
        // A wrong type of a definition would cause further problems wherever it is used.
        if !self.problems.is_empty() {
            return Ok(());
        }
        for item in &module.items {
            if let Item::Define { global, value, span, .. } = item {
                self.at = *span;
                self.check_definition(*global, *value, *span)?;
            }
        }
        for item in &module.items {
            match item {
                Item::Untyped { uses, span, .. } => {
                    self.at = *span;
                    self.check_uses(uses)?;
                }
                Item::Expr { uses, term, span } => {
                    self.at = *span;
                    self.check_expression(uses, term)?;
                }
                Item::Export { global, span } => {
                    self.at = *span;
                    self.check_export(global, *span)?;
                }
                Item::Define { .. } | Item::Host { .. } | Item::Import { .. } | Item::Missing { .. } => {}
            }
        }
        Ok(())
    }

    // Definitions of types and variables.

    fn declare_types(&mut self) -> Step<()> {
        let module = self.module;
        // Fields can have types that are defined later, so all names come first.
        for decl in &module.types {
            match decl {
                TypeDecl::Struct { name, imported, span, .. } => {
                    self.at = *span;
                    let ty = self.types.intern(TyKind::Struct(StructId(self.types.structs.len() as u32)))?;
                    self.types.structs.push(StructInfo { name: name.clone(), fields: Vec::new() });
                    self.names.declare(ty);
                    if !imported {
                        self.name_type(name, ty, *span);
                    }
                }
                TypeDecl::Enum { name, symbols, variants, imported, span, .. } => {
                    self.at = *span;
                    let id = EnumId(self.types.enums.len() as u32);
                    let kind = if *symbols {
                        EnumKind::Symbols
                    } else {
                        EnumKind::Tables
                    };
                    let mut infos: Vec<VariantInfo> = Vec::with_capacity(variants.len());
                    let mut known = HashSet::new();
                    for variant in variants {
                        if !known.insert(&variant.name) {
                            self.problem(variant.span, format!("duplicate variant `{}` in enum `{name}`", variant.name));
                        }
                        infos.push(VariantInfo { name: variant.name.clone(), fields: Vec::new() });
                    }
                    self.types.enums.push(EnumInfo { name: name.clone(), kind, variants: infos });
                    let ty = self.types.intern(TyKind::Enum(id))?;
                    self.names.declare(ty);
                    if !imported {
                        self.name_type(name, ty, *span);
                    }
                    if !symbols {
                        for (index, variant) in variants.iter().enumerate() {
                            let ty = self.types.intern(TyKind::EnumVariant(id, VariantId(index as u32)))?;
                            self.names.declare(ty);
                            if !imported {
                                self.name_type(&format!("{name}:{}", variant.name), ty, variant.span);
                            }
                        }
                    }
                }
            }
        }
        let (mut structs, mut enums) = (0, 0);
        for decl in &module.types {
            match decl {
                TypeDecl::Struct { name, fields, maker, predicate, span, .. } => {
                    self.at = *span;
                    let ty = self.types.intern(TyKind::Struct(StructId(structs as u32)))?;
                    let fields = self.fields(name, fields)?;
                    self.define_maker(*maker, &fields, ty, true)?;
                    self.define_test(*predicate, ty)?;
                    self.types.structs[structs].fields = fields;
                    structs += 1;
                }
                TypeDecl::Enum { name, variants, predicate, span, .. } => {
                    self.at = *span;
                    let id = EnumId(enums as u32);
                    let ty = self.types.intern(TyKind::Enum(id))?;
                    self.define_test(*predicate, ty)?;
                    for (index, variant) in variants.iter().enumerate() {
                        let ty = self.types.intern(TyKind::EnumVariant(id, VariantId(index as u32)))?;
                        let fields = self.fields(&format!("{name}:{}", variant.name), &variant.fields)?;
                        if let Some(maker) = variant.maker {
                            self.define_maker(maker, &fields, ty, !fields.is_empty())?;
                        }
                        if let Some(predicate) = variant.predicate {
                            self.define_test(predicate, ty)?;
                        }
                        self.types.enums[enums].variants[index].fields = fields;
                    }
                    enums += 1;
                }
            }
        }
        Ok(())
    }

    fn name_type(&mut self, name: &str, ty: TypeId, span: Span) {
        if !self.names.add(name, ty) {
            self.problem(span, format!("duplicate type name `{name}`"));
        }
    }

    fn fields(&mut self, owner: &str, decls: &[FieldDecl]) -> Step<Vec<Field>> {
        let mut fields = Vec::with_capacity(decls.len());
        let mut known = HashSet::new();
        for decl in decls {
            if !known.insert(&decl.name) {
                self.problem(decl.span, format!("duplicate field `{}` in `{owner}`", decl.name));
            }
            let ty = self.resolve(&decl.ty)?.unwrap_or(Types::ANY);
            fields.push(Field { name: decl.name.clone(), ty, mutable: decl.mutable });
        }
        Ok(fields)
    }

    /// Defines the constructor of `ty`, or its only table if it has no constructor.
    fn define_maker(&mut self, global: GlobalId, fields: &[Field], ty: TypeId, is_procedure: bool) -> Step<()> {
        let body = if is_procedure {
            let params = fields.iter().map(|field| field.ty).collect();
            self.types.function(params, ty)?
        } else {
            ty
        };
        self.globals[global.0 as usize].ty = GlobalType::Known(Scheme::mono(body));
        Ok(())
    }

    fn define_test(&mut self, global: GlobalId, ty: TypeId) -> Step<()> {
        // It takes a value of any type, also one that is not safe as `Any`.
        let var = self.new_type_var("a");
        let param = self.types.intern(TyKind::Var(var))?;
        let body = self.types.function(vec![param], Types::prim(Prim::Bool))?;
        self.globals[global.0 as usize] =
            Global { ty: GlobalType::Known(Scheme { vars: vec![(var, "a".to_string())], body }), test: Some(Test::Nominal(ty)) };
        Ok(())
    }

    pub(crate) fn new_type_var(&mut self, name: &str) -> TyVarId {
        let var = self.types.fresh_var();
        self.var_names.insert(var, name.to_string());
        var
    }

    fn declare_item(&mut self, item: &Item) -> Step<()> {
        match item {
            Item::Define { global, ty, value, span } => {
                self.at = *span;
                let scheme = match ty {
                    Some(ty) => match self.names.scheme(&mut self.types, ty, &[]) {
                        Ok(scheme) => {
                            self.var_names.extend(scheme.vars.iter().cloned());
                            Some(scheme)
                        }
                        Err(TypeFailure::Limit(limit)) => return Err(limit),
                        Err(TypeFailure::Problem(problem)) => {
                            self.problem(problem.span, problem.message);
                            None
                        }
                    },
                    None => self.written_scheme(*value)?,
                };
                if let Some(scheme) = scheme {
                    self.globals[global.0 as usize].ty = GlobalType::Known(scheme);
                }
            }
            Item::Untyped { global, arity, .. } => {
                // Other code can give the variable any value if something sets it.
                let ty = match arity {
                    Some(arity) if !self.module.globals[global.0 as usize].assigned => {
                        let rest = if arity.rest {
                            Some(Types::ANY)
                        } else {
                            None
                        };
                        let params = vec![Types::ANY; arity.required + arity.optional];
                        self.types.intern(TyKind::Fn(Signature { params, optional: arity.optional, rest, ret: Types::ANY }))?
                    }
                    _ => Types::ANY,
                };
                self.globals[global.0 as usize].ty = GlobalType::Known(Scheme::mono(ty));
            }
            Item::Import { global, ty, span } => {
                self.at = *span;
                let ty = self.resolve(ty)?.unwrap_or(Types::ANY);
                self.globals[global.0 as usize].ty = GlobalType::Known(Scheme::mono(ty));
            }
            Item::Host { global, arity, .. } => {
                let signature = match arity {
                    Some(count) => Signature::plain(vec![Types::ANY; *count], Types::ANY),
                    None => Signature { params: Vec::new(), optional: 0, rest: Some(Types::ANY), ret: Types::ANY },
                };
                let ty = self.types.intern(TyKind::Fn(signature))?;
                self.globals[global.0 as usize].ty = GlobalType::Known(Scheme::mono(ty));
            }
            Item::Missing { name, span } => self.problem(*span, format!("`{name}` is declared but not defined in this module")),
            Item::Expr { .. } | Item::Export { .. } => {}
        }
        Ok(())
    }

    /// Returns the type of a definition if its lambda has a result type.
    fn written_scheme(&mut self, value: TermId) -> Step<Option<Scheme>> {
        let module = self.module;
        let Term::Lambda(lambda) = module.term(value) else { return Ok(None) };
        let Some(ret) = &lambda.ret else { return Ok(None) };
        let vars = self.open_type_vars(&lambda.type_vars);
        let mut signature = self.written_params(lambda)?;
        signature.ret = self.resolve(ret)?.unwrap_or(Types::ANY);
        self.type_vars.truncate(self.type_vars.len() - vars.len());
        let body = self.types.intern(TyKind::Fn(signature))?;
        Ok(Some(Scheme { vars, body }))
    }

    /// Brings new type variables into scope.
    fn open_type_vars(&mut self, names: &[String]) -> Vec<(TyVarId, String)> {
        let mut vars = Vec::with_capacity(names.len());
        for name in names {
            vars.push((self.new_type_var(name), name.clone()));
        }
        self.type_vars.extend_from_slice(&vars);
        vars
    }

    /// Returns the signature of `lambda` with `Any` for each type that is not written.
    fn written_params(&mut self, lambda: &Lambda) -> Step<Signature> {
        let mut params = Vec::with_capacity(lambda.params.len());
        for param in &lambda.params {
            params.push(self.written(param)?);
        }
        let rest = match &lambda.rest {
            Some(rest) => Some(self.written(rest)?),
            None => None,
        };
        Ok(Signature { params, optional: lambda.params.len() - lambda.required(), rest, ret: Types::ANY })
    }

    fn written(&mut self, param: &Param) -> Step<TypeId> {
        match &param.ty {
            Some(ty) => Ok(self.resolve(ty)?.unwrap_or(Types::NEVER)),
            None => Ok(Types::ANY),
        }
    }

    fn check_definition(&mut self, global: GlobalId, value: TermId, span: Span) -> Step<()> {
        let module = self.module;
        let is_procedure = matches!(module.term(value), Term::Lambda(_) | Term::CaseLambda(_));
        if let GlobalType::Known(scheme) = self.globals[global.0 as usize].ty.clone() {
            if !scheme.is_mono() && !is_procedure {
                // One vector or box would be used at several types.
                self.problem(span, "only a `lambda` can have a `forall` type");
                return Ok(());
            }
            self.type_vars.clone_from(&scheme.vars);
            self.visit(value, Want::Check(scheme.body))?;
            self.type_vars.clear();
            return Ok(());
        }
        let vars = match module.term(value) {
            Term::Lambda(lambda) => self.open_type_vars(&lambda.type_vars),
            _ => Vec::new(),
        };
        let body = if module.globals[global.0 as usize].assigned {
            self.visit(value, Want::Check(Types::ANY))?;
            Types::ANY
        } else {
            let ty = self.visit(value, Want::Infer)?;
            self.one_value(ty, span)
        };
        self.type_vars.clear();
        self.globals[global.0 as usize].ty = GlobalType::Known(Scheme { vars, body });
        Ok(())
    }

    // The boundary to untyped code.

    /// Returns whether untyped code can make this use of a variable.
    fn is_open(&mut self, used: &Use) -> Step<bool> {
        let GlobalType::Known(scheme) = self.globals[used.global.0 as usize].ty.clone() else { return Ok(false) };
        if self.globals[used.global.0 as usize].test.is_some() {
            return Ok(!used.writes);
        }
        if used.writes {
            return Ok(scheme.is_mono() && scheme.body == Types::ANY);
        }
        Ok(scheme.is_mono() && self.types.is_any_safe(scheme.body)?)
    }

    fn check_uses(&mut self, uses: &[Use]) -> Step<()> {
        for used in uses {
            if self.is_open(used)? {
                continue;
            }
            let name = &self.module.globals[used.global.0 as usize].name;
            let ty = match &self.globals[used.global.0 as usize].ty {
                GlobalType::Known(scheme) => self.show(scheme.body),
                GlobalType::Unknown => "Any".to_string(),
            };
            let message = if used.writes {
                format!("untyped code cannot `set!` typed binding `{name}` of type `{ty}`")
            } else {
                format!("untyped code cannot use `{name}` of type `{ty}` (type is not AnySafe)")
            };
            self.problem(used.span, message);
        }
        Ok(())
    }

    /// Checks a top-level expression. It is typed code only if it uses a definition that untyped code cannot use.
    fn check_expression(&mut self, uses: &[Use], term: &Result<TermId, Problem>) -> Step<()> {
        let mut is_untyped = true;
        for used in uses {
            is_untyped &= self.is_open(used)?;
        }
        if is_untyped {
            return Ok(());
        }
        match term {
            Ok(term) => {
                self.visit(*term, Want::Drop)?;
            }
            Err(problem) => {
                self.check_uses(uses)?;
                self.problem(problem.span, problem.message.clone());
            }
        }
        Ok(())
    }

    fn check_export(&mut self, global: &Result<GlobalId, String>, span: Span) -> Step<()> {
        match global {
            Err(name) => self.problem(span, format!("cannot export undefined binding `{name}`")),
            Ok(global) if self.config.require_any_safe_exports => {
                if !self.is_open(&Use { global: *global, span, writes: false })? {
                    let name = &self.module.globals[global.0 as usize].name;
                    self.problem(span, format!("cannot export `{name}` to untyped modules (type is not AnySafe)"));
                }
            }
            Ok(_) => {}
        }
        Ok(())
    }

    // Terms.

    /// Checks a term outside tail position.
    pub(crate) fn visit(&mut self, term: TermId, want: Want) -> Step<TypeId> {
        let tail_loops = std::mem::replace(&mut self.tail_loops, self.loops.len());
        let ty = self.visit_tail(term, want)?;
        self.tail_loops = tail_loops;
        Ok(ty)
    }

    /// Checks a term whose value is the value of the innermost loops too. Returns its type: with `Want::Check` a type inside the wanted
    /// one, with `Want::Drop` any.
    fn visit_tail(&mut self, term: TermId, want: Want) -> Step<TypeId> {
        self.enter(term)?;
        let mark = self.narrowed.len();
        let ty = self.walk(term, want)?;
        self.go_back(mark);
        self.depth -= 1;
        Ok(ty)
    }

    fn enter(&mut self, term: TermId) -> Step<()> {
        self.at = self.module.span(term);
        if self.depth == Self::MAX_DEPTH {
            return Err(Limit::Nesting);
        }
        self.depth += 1;
        Ok(())
    }

    /// Restores the types that variables had when `mark` was taken.
    fn go_back(&mut self, mark: usize) {
        while self.narrowed.len() > mark {
            if let Some((var, ty)) = self.narrowed.pop() {
                self.locals[var.0 as usize] = ty;
            }
        }
    }

    fn apply(&mut self, facts: &[Fact]) -> Step<()> {
        for fact in facts {
            let old = self.locals[fact.var.0 as usize];
            let new = self.types.narrow(old, fact.test, fact.holds)?;
            if new != old {
                self.narrowed.push((fact.var, old));
                self.locals[fact.var.0 as usize] = new;
            }
        }
        Ok(())
    }

    /// Follows the tail positions of a term in a loop, so long chains of clauses and bindings do not nest.
    fn walk(&mut self, term: TermId, want: Want) -> Step<TypeId> {
        let module = self.module;
        let mut term = term;
        // The type of the branches so far.
        let mut joined = Types::NEVER;
        loop {
            self.types.spend(1)?;
            let span = module.span(term);
            match module.term(term) {
                Term::If { test, then, other } => {
                    let (_, facts) = self.test(*test, Want::Drop)?;
                    let mark = self.narrowed.len();
                    self.apply(&facts.yes)?;
                    let ty = self.visit_tail(*then, want)?;
                    self.go_back(mark);
                    joined = self.join(joined, ty, want, module.span(*then))?;
                    self.apply(&facts.no)?;
                    term = *other;
                }
                Term::Sequence(terms) => {
                    let Some((last, dropped)) = terms.split_last() else { return Ok(joined) };
                    for term in dropped {
                        self.visit(*term, Want::Drop)?;
                    }
                    term = *last;
                }
                Term::Let(bindings, body) => {
                    self.bind_all(bindings)?;
                    term = *body;
                }
                Term::Letrec(bindings, body) => {
                    self.bind_recursive(bindings)?;
                    term = *body;
                }
                Term::Receive { vars, values, body } => {
                    self.receive(vars, *values)?;
                    term = *body;
                }
                Term::Match { value, arms } => {
                    let ty = self.match_value(*value, arms, want, span)?;
                    return self.join(joined, ty, want, span);
                }
                Term::Guard { var, handler, body } => {
                    // The body and the handler end inside the guard, so calls of a loop in them are no tail calls.
                    let ty = self.visit(*body, want)?;
                    joined = self.join(joined, ty, want, module.span(*body))?;
                    self.locals[var.0 as usize] = Types::ANY;
                    term = *handler;
                }
                _ => {
                    let ty = self.leaf(term, want)?;
                    return self.join(joined, ty, want, span);
                }
            }
        }
    }

    /// Returns the type of a value that has one of two types.
    fn join(&mut self, first: TypeId, second: TypeId, want: Want, span: Span) -> Step<TypeId> {
        match want {
            Want::Check(ty) => Ok(ty),
            Want::Drop => Ok(Types::ANY),
            Want::Infer => {
                let joined = match self.types.join(first, second)? {
                    Some(joined) => joined,
                    None => {
                        let message = format!("cannot join `{}` and `{}`: say which type is meant with `(the T ...)`", self.show(first), self.show(second));
                        self.problem(span, message);
                        Types::NEVER
                    }
                };
                if self.loops.len() > self.tail_loops
                    && let Some(innermost) = self.loops.last()
                {
                    let seen = self.types.join(innermost.seen, joined)?.unwrap_or(joined);
                    if let Some(innermost) = self.loops.last_mut() {
                        innermost.seen = seen;
                    }
                }
                Ok(joined)
            }
        }
    }

    /// Reports several values where one is needed.
    pub(crate) fn one_value(&mut self, ty: TypeId, span: Span) -> TypeId {
        if let TyKind::Values(items) = self.types.kind(ty) {
            let message = format!("expected one value, got {}", items.len());
            self.problem(span, message);
            return Types::NEVER;
        }
        ty
    }

    /// Returns the type of the one value of `term`.
    pub(crate) fn infer(&mut self, term: TermId) -> Step<TypeId> {
        let ty = self.visit(term, Want::Infer)?;
        Ok(self.one_value(ty, self.module.span(term)))
    }

    /// Checks a term whose value is tested, and returns what the test tells.
    fn test(&mut self, term: TermId, want: Want) -> Step<(TypeId, Facts)> {
        let module = self.module;
        match module.term(term) {
            Term::If { .. } | Term::Let(..) | Term::Sequence(_) => {
                let tail_loops = std::mem::replace(&mut self.tail_loops, self.loops.len());
                self.enter(term)?;
                let mark = self.narrowed.len();
                let tested = self.test_inside(term, want)?;
                self.go_back(mark);
                self.depth -= 1;
                self.tail_loops = tail_loops;
                Ok(tested)
            }
            Term::Local(var) => {
                let ty = self.visit(term, want)?;
                Ok((ty, self.facts.get(var).cloned().unwrap_or_default()))
            }
            Term::Call(callee, args) => {
                let test = match module.term(*callee) {
                    Term::Builtin(id) if self.builtins.get(*id).name == "not" && args.len() == 1 => {
                        let (_, facts) = self.test(args[0], Want::Drop)?;
                        return Ok((Types::prim(Prim::Bool), facts.negated()));
                    }
                    Term::Builtin(id) => self.builtins.get(*id).test,
                    Term::Global(id) if !module.globals[id.0 as usize].assigned => self.globals[id.0 as usize].test,
                    _ => None,
                };
                let ty = self.visit(term, want)?;
                let facts = match (test, args.as_slice()) {
                    (Some(test), [arg]) => match module.term(*arg) {
                        Term::Local(var) if !module.vars[var.0 as usize].assigned => Facts::of(Fact { var: *var, test, holds: true }),
                        _ => Facts::default(),
                    },
                    _ => Facts::default(),
                };
                Ok((ty, facts))
            }
            _ => Ok((self.visit(term, want)?, Facts::default())),
        }
    }

    fn test_inside(&mut self, term: TermId, want: Want) -> Step<(TypeId, Facts)> {
        let module = self.module;
        self.types.spend(1)?;
        match module.term(term) {
            Term::If { test, then, other } => {
                let (_, first) = self.test(*test, Want::Drop)?;
                let mark = self.narrowed.len();
                self.apply(&first.yes)?;
                let (then_ty, then_facts) = self.test(*then, want)?;
                self.go_back(mark);
                self.apply(&first.no)?;
                let (other_ty, other_facts) = self.test(*other, want)?;
                let ty = self.join(then_ty, other_ty, want, module.span(term))?;
                let (then_value, other_value) = (self.constant(*then), self.constant(*other));
                // `(if t t other)` is what `or` becomes: its first `t` is true.
                let same = matches!((module.term(*test), module.term(*then)), (Term::Local(tested), Term::Local(result)) if tested == result);
                let mut facts = Facts::default();
                if other_value == Some(false) {
                    Facts::add(&mut facts.yes, &first.yes);
                    Facts::add(&mut facts.yes, &then_facts.yes);
                } else if then_value == Some(false) {
                    Facts::add(&mut facts.yes, &first.no);
                    Facts::add(&mut facts.yes, &other_facts.yes);
                }
                if same || then_value == Some(true) {
                    Facts::add(&mut facts.no, &first.no);
                    Facts::add(&mut facts.no, &other_facts.no);
                } else if other_value == Some(true) {
                    Facts::add(&mut facts.no, &first.yes);
                    Facts::add(&mut facts.no, &then_facts.no);
                }
                Ok((ty, facts))
            }
            Term::Let(bindings, body) => {
                self.bind_all(bindings)?;
                self.test(*body, want)
            }
            Term::Sequence(terms) => {
                let Some((last, dropped)) = terms.split_last() else { return Ok((Types::NEVER, Facts::default())) };
                for term in dropped {
                    self.visit(*term, Want::Drop)?;
                }
                self.test(*last, want)
            }
            _ => Ok((self.visit(term, want)?, Facts::default())),
        }
    }

    /// Returns whether a literal counts as true.
    fn constant(&self, term: TermId) -> Option<bool> {
        match self.module.term(term) {
            Term::Literal(literal) => Some(!literal.is_false()),
            Term::WasFalse(_) => Some(false),
            _ => None,
        }
    }

    fn bind_all(&mut self, bindings: &[Binding]) -> Step<()> {
        for binding in bindings {
            let span = self.module.span(binding.value);
            let written = match &binding.ty {
                Some(ty) => self.resolve(ty)?,
                None => None,
            };
            let assigned = self.module.vars[binding.var.0 as usize].assigned;
            let ty = if let Some(written) = written {
                self.visit(binding.value, Want::Check(written))?;
                written
            } else if assigned {
                self.visit(binding.value, Want::Check(Types::ANY))?;
                Types::ANY
            } else {
                let (ty, facts) = self.test(binding.value, Want::Infer)?;
                if facts != Facts::default() {
                    self.facts.insert(binding.var, facts);
                }
                self.one_value(ty, span)
            };
            self.locals[binding.var.0 as usize] = ty;
        }
        Ok(())
    }

    /// Checks the bindings of a `letrec`. A type that is not written is found from the value. Until then the variable is `Any` to the
    /// values before it and to its own, and it stays `Any` if one of them uses it.
    fn bind_recursive(&mut self, bindings: &[Binding]) -> Step<()> {
        let module = self.module;
        for binding in bindings {
            let mut written = match &binding.ty {
                Some(ty) => self.resolve(ty)?,
                None => None,
            };
            if written.is_none()
                && let Term::Lambda(lambda) = module.term(binding.value)
            {
                let mut signature = self.written_params(lambda)?;
                match &lambda.ret {
                    Some(ret) => signature.ret = self.resolve(ret)?.unwrap_or(Types::NEVER),
                    None => {
                        self.unknown.insert(binding.var, false);
                    }
                }
                written = Some(self.types.intern(TyKind::Fn(signature))?);
            } else if written.is_none() {
                self.unknown.insert(binding.var, false);
            }
            if self.module.vars[binding.var.0 as usize].assigned && binding.ty.is_none() {
                self.unknown.remove(&binding.var);
                written = None;
            }
            self.locals[binding.var.0 as usize] = written.unwrap_or(Types::ANY);
        }
        for binding in bindings {
            let span = module.span(binding.value);
            let assumed = self.locals[binding.var.0 as usize];
            if !self.unknown.contains_key(&binding.var) {
                self.visit(binding.value, Want::Check(assumed))?;
                continue;
            }
            let ty = self.infer(binding.value)?;
            if self.unknown.remove(&binding.var) == Some(true) {
                self.expect(span, assumed, ty)?;
            } else {
                self.locals[binding.var.0 as usize] = ty;
            }
        }
        Ok(())
    }

    fn receive(&mut self, vars: &[VarId], values: TermId) -> Step<()> {
        let span = self.module.span(values);
        let ty = self.visit(values, Want::Infer)?;
        let types = match self.types.kind(ty).clone() {
            TyKind::Values(types) => types,
            TyKind::Any => vec![Types::ANY; vars.len()],
            TyKind::Never => vec![Types::NEVER; vars.len()],
            _ => vec![ty],
        };
        if types.len() != vars.len() {
            self.problem(span, format!("expected {} values, got {}", vars.len(), types.len()));
        }
        for (index, var) in vars.iter().enumerate() {
            self.locals[var.0 as usize] = types.get(index).copied().unwrap_or(Types::NEVER);
        }
        Ok(())
    }

    /// Checks a term that is no conditional and binds nothing.
    fn leaf(&mut self, term: TermId, want: Want) -> Step<TypeId> {
        let module = self.module;
        let span = module.span(term);
        if let Want::Check(expected) = want
            && self.check_against(term, expected, span)?
        {
            return Ok(expected);
        }
        let ty = match module.term(term) {
            Term::Literal(literal) => self.literal(literal)?,
            Term::Quoted(items, tail) => self.quoted(items, *tail)?,
            Term::WasFalse(test) => {
                // Its problems were reported where it is tested.
                let known = self.problems.len();
                let ty = self.infer(*test)?;
                self.problems.truncate(known);
                ty
            }
            Term::Local(var) => self.local(*var, span)?,
            Term::Global(global) => {
                let name = &module.globals[global.0 as usize].name;
                match self.global(*global, span) {
                    Some(scheme) => self.value_of(name, &scheme, span),
                    None => Types::NEVER,
                }
            }
            Term::Builtin(id) => {
                let builtin = self.builtins.get(*id);
                if self.refuses(builtin, span) {
                    return Ok(Types::NEVER);
                }
                self.value_of(&builtin.name, &builtin.scheme, span)
            }
            Term::SetLocal(var, value) => {
                let ty = self.locals[var.0 as usize];
                self.visit(*value, Want::Check(ty))?;
                Types::prim(Prim::Void)
            }
            Term::SetGlobal(global, value) => {
                match self.global(*global, span) {
                    Some(scheme) if scheme.is_mono() => {
                        self.visit(*value, Want::Check(scheme.body))?;
                    }
                    Some(_) => self.problem(span, format!("cannot `set!` generic binding `{}`", module.globals[global.0 as usize].name)),
                    None => {}
                }
                Types::prim(Prim::Void)
            }
            Term::Lambda(lambda) => {
                let signature = self.infer_lambda(lambda)?;
                self.types.intern(TyKind::Fn(signature))?
            }
            Term::CaseLambda(lambdas) => {
                let mut clauses = Vec::with_capacity(lambdas.len());
                for lambda in lambdas {
                    clauses.push(self.infer_lambda(lambda)?);
                }
                self.types.intern(TyKind::CaseFn(clauses))?
            }
            Term::Call(callee, args) => {
                let args: Vec<Arg> = args.iter().map(|arg| Arg::Term(*arg)).collect();
                self.call(*callee, &args, want, span)?
            }
            Term::Loop { name, bindings, body } => self.named_let(*name, bindings, *body, want, span)?,
            Term::The(ty, value) => match self.resolve(ty)? {
                Some(ty) => {
                    self.visit(*value, Want::Check(ty))?;
                    ty
                }
                None => Types::NEVER,
            },
            Term::Assert(ty, value) => self.assert(ty, *value, span)?,
            Term::Inst(callee, args) => self.instantiate(*callee, args, span)?,
            Term::MakeEffect(Some(types)) => match (self.resolve(&types.0)?, self.resolve(&types.1)?) {
                (Some(req), Some(res)) => self.types.intern(TyKind::Effect { req, res })?,
                _ => Types::NEVER,
            },
            Term::MakeEffect(None) => {
                self.problem(span, "cannot infer the type of this effect: write `(make-effect Req Res)`");
                Types::NEVER
            }
            Term::Perform { effect, arg } => match self.effect(*effect)? {
                Some((req, res)) => {
                    self.visit(*arg, Want::Check(req))?;
                    res
                }
                None => {
                    self.visit(*arg, Want::Drop)?;
                    Types::NEVER
                }
            },
            Term::Handle { body, arms } => self.handle(*body, arms, want)?,
            Term::If { .. } | Term::Sequence(_) | Term::Let(..) | Term::Letrec(..) | Term::Receive { .. } | Term::Match { .. } | Term::Guard { .. } => {
                self.visit(term, want)?
            }
        };
        if let Want::Check(expected) = want {
            self.expect(span, expected, ty)?;
        }
        Ok(ty)
    }

    /// Checks the terms whose type depends on what is expected. Returns `false` if the term's own type decides.
    fn check_against(&mut self, term: TermId, expected: TypeId, span: Span) -> Step<bool> {
        let module = self.module;
        let inner = self.types.without_nil(expected);
        match (module.term(term), self.types.kind(inner).clone()) {
            (Term::Literal(Literal::Symbol(name)), kind) => {
                if self.symbol_fits(name, &kind) {
                    return Ok(true);
                }
                if let TyKind::Enum(id) | TyKind::EnumVariant(id, _) = kind
                    && self.types.enums[id.0 as usize].kind == EnumKind::Symbols
                {
                    let message = format!("symbol `'{name}` is not a variant of enum `{}`", self.types.enums[id.0 as usize].name);
                    self.problem(span, message);
                    return Ok(true);
                }
                Ok(false)
            }
            (Term::Quoted(items, None), TyKind::List(item)) => {
                for term in items {
                    self.visit(*term, Want::Check(item))?;
                }
                Ok(true)
            }
            (Term::Quoted(items, None), TyKind::Pair(head, tail)) if items.len() == 1 => {
                self.visit(items[0], Want::Check(head))?;
                self.expect(span, tail, Types::prim(Prim::Null))?;
                Ok(true)
            }
            (Term::MakeEffect(None), TyKind::Effect { .. }) => Ok(true),
            (Term::Lambda(lambda), TyKind::Fn(signature)) => {
                self.check_lambda(lambda, &signature, span)?;
                Ok(true)
            }
            (Term::CaseLambda(lambdas), TyKind::Fn(signature)) => {
                for lambda in lambdas {
                    if Self::fits(lambda, &signature) {
                        self.check_lambda(lambda, &signature, span)?;
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            (Term::CaseLambda(lambdas), TyKind::CaseFn(clauses)) if lambdas.len() == clauses.len() => {
                if !lambdas.iter().zip(&clauses).all(|(lambda, clause)| Self::fits(lambda, clause)) {
                    return Ok(false);
                }
                for (lambda, clause) in lambdas.iter().zip(&clauses) {
                    self.check_lambda(lambda, clause, span)?;
                }
                Ok(true)
            }
            (Term::Builtin(_) | Term::Global(_), TyKind::Fn(signature)) if self.is_flexible(term) && signature.rest.is_none() && signature.optional == 0 => {
                self.check_procedure(term, &signature, span)?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Returns whether the symbol is a value of a type, without a report.
    pub(crate) fn symbol_fits(&self, name: &str, kind: &TyKind) -> bool {
        match kind {
            TyKind::Prim(Prim::Symbol) => true,
            TyKind::Enum(id) => {
                let info = &self.types.enums[id.0 as usize];
                info.kind == EnumKind::Symbols && info.variant(name).is_some()
            }
            TyKind::EnumVariant(id, variant) => {
                let info = &self.types.enums[id.0 as usize];
                info.kind == EnumKind::Symbols && info.variant(name) == Some(*variant)
            }
            _ => false,
        }
    }

    pub(crate) fn literal(&mut self, literal: &Literal) -> Step<TypeId> {
        let prim = match literal {
            Literal::Int(_) | Literal::BigInt(_) => Prim::Int,
            Literal::Float(_) => Prim::Float,
            Literal::Number(_) => Prim::Number,
            Literal::Bool(_) => Prim::Bool,
            Literal::Char(_) => Prim::Char,
            Literal::String(_) => Prim::String,
            Literal::Symbol(_) => Prim::Symbol,
            Literal::Keyword(_) => Prim::Keyword,
            Literal::Nil => Prim::Nil,
            Literal::None => Prim::None,
            Literal::Null => Prim::Null,
            Literal::Void => Prim::Void,
            Literal::Vector => return self.types.intern(TyKind::FrozenVector(Types::ANY)),
            Literal::Data => return Ok(Types::ANY),
        };
        Ok(Types::prim(prim))
    }

    fn quoted(&mut self, items: &[TermId], tail: Option<TermId>) -> Step<TypeId> {
        let mut item = Types::NEVER;
        for term in items {
            let ty = self.visit(*term, Want::Infer)?;
            // Quoted data is safe as `Any`.
            item = self.types.join(item, ty)?.unwrap_or(Types::ANY);
        }
        match tail {
            None => self.types.list(item),
            Some(tail) => {
                let mut tail = self.visit(tail, Want::Infer)?;
                if items.len() > 1 {
                    tail = Types::ANY;
                }
                self.types.intern(TyKind::Pair(item, tail))
            }
        }
    }

    fn local(&mut self, var: VarId, span: Span) -> Step<TypeId> {
        if let Some(position) = self.loops.iter().rposition(|entry| entry.name == var) {
            let entry = &self.loops[position];
            let (params, result) = (entry.params.clone(), entry.result);
            let Some(result) = result else {
                self.unknown_result(var, span);
                return Ok(Types::NEVER);
            };
            return self.types.function(params, result);
        }
        if let Some(used) = self.unknown.get_mut(&var) {
            *used = true;
        }
        Ok(self.locals[var.0 as usize])
    }

    fn unknown_result(&mut self, name: VarId, span: Span) {
        let name = &self.module.vars[name.0 as usize].name;
        self.problem(span, format!("the result type of loop `{name}` is not known here: write `(the T (let {name} ...))`"));
    }

    pub(crate) fn global(&mut self, global: GlobalId, span: Span) -> Option<Scheme> {
        match &self.globals[global.0 as usize].ty {
            GlobalType::Known(scheme) => Some(scheme.clone()),
            GlobalType::Unknown => {
                let name = &self.module.globals[global.0 as usize].name;
                self.problem(span, format!("`{name}` needs a type: it is used before its definition is checked"));
                None
            }
        }
    }

    pub(crate) fn is_generic(&self, global: GlobalId) -> bool {
        match &self.globals[global.0 as usize].ty {
            GlobalType::Known(scheme) => !scheme.is_mono(),
            GlobalType::Unknown => false,
        }
    }

    /// Returns the type of a definition that is used as a value where no type is expected.
    fn value_of(&mut self, name: &str, scheme: &Scheme, span: Span) -> TypeId {
        if scheme.is_mono() {
            return scheme.body;
        }
        self.problem(span, format!("`{name}` is generic: use `(inst {name} T ...)` here"));
        Types::NEVER
    }

    /// Reports a procedure that typed code must not use. Returns whether `builtin` is one.
    pub(crate) fn refuses(&mut self, builtin: &Builtin, span: Span) -> bool {
        if builtin.untyped_only {
            self.problem(span, format!("`{}` is only for untyped code: call the constructor of the type", builtin.name));
        }
        builtin.untyped_only
    }

    fn instantiate(&mut self, callee: TermId, args: &[TypeExpr], span: Span) -> Step<TypeId> {
        let module = self.module;
        let (name, scheme) = match module.term(callee) {
            Term::Builtin(id) => {
                let builtin = self.builtins.get(*id);
                (builtin.name.clone(), builtin.scheme.clone())
            }
            Term::Global(global) => match self.global(*global, span) {
                Some(scheme) => (module.globals[global.0 as usize].name.clone(), scheme),
                None => return Ok(Types::NEVER),
            },
            _ => {
                self.problem(span, "`inst` takes the name of a generic procedure");
                return Ok(Types::NEVER);
            }
        };
        if scheme.vars.len() != args.len() {
            self.problem(span, format!("`{name}` has {} type variables, got {} types", scheme.vars.len(), args.len()));
            return Ok(Types::NEVER);
        }
        let mut solution = HashMap::new();
        for ((var, _), arg) in scheme.vars.iter().zip(args) {
            let Some(ty) = self.resolve(arg)? else { return Ok(Types::NEVER) };
            solution.insert(*var, self.one_value(ty, arg.span));
        }
        self.types.replace(scheme.body, &solution)
    }

    fn assert(&mut self, ty: &TypeExpr, value: TermId, span: Span) -> Step<TypeId> {
        let actual = self.infer(value)?;
        let Some(ty) = self.resolve(ty)? else { return Ok(Types::NEVER) };
        if !self.types.is_checkable(ty) {
            self.problem(span, format!("`{}` is not runtime-checkable", self.show(ty)));
        } else if !self.types.is_subtype(actual, ty)? && !self.types.is_any_safe(actual)? {
            // The check at run time cannot see the types inside the value.
            self.problem(span, format!("`assert-type` cannot check a value of type `{}` (type is not AnySafe)", self.show(actual)));
        }
        Ok(ty)
    }

    // Procedures and loops.

    /// Returns whether `lambda` takes each number of arguments that `signature` allows.
    fn fits(lambda: &Lambda, signature: &Signature) -> bool {
        let enough = lambda.rest.is_some() || (signature.rest.is_none() && signature.params.len() <= lambda.params.len());
        lambda.required() <= signature.required() && enough
    }

    pub(crate) fn check_lambda(&mut self, lambda: &Lambda, signature: &Signature, span: Span) -> Step<()> {
        if !Self::fits(lambda, signature) {
            let message = format!("lambda arity mismatch: expected {} parameters, got {}", signature.arity(), lambda.params.len());
            self.problem(span, message);
            return Ok(());
        }
        let ret = match self.bind_params(lambda, signature)? {
            Some(written) => {
                self.expect(span, signature.ret, written)?;
                written
            }
            None => signature.ret,
        };
        self.visit(lambda.body, Want::Check(ret))?;
        Ok(())
    }

    /// Gives the parameters the types that are written, or else those of `signature`. Returns the written result type.
    fn bind_params(&mut self, lambda: &Lambda, signature: &Signature) -> Step<Option<TypeId>> {
        for (index, param) in lambda.params.iter().enumerate() {
            let given = signature.param(index);
            let ty = self.param_type(param, given)?;
            self.locals[param.var.0 as usize] = ty;
            if let Some(default) = param.default {
                self.visit(default, Want::Check(ty))?;
            }
        }
        if let Some(rest) = &lambda.rest {
            let mut item = signature.rest;
            for param in signature.params.iter().skip(lambda.params.len()) {
                item = match item {
                    None => Some(*param),
                    Some(item) => Some(self.types.join(item, *param)?.unwrap_or(item)),
                };
            }
            let item = self.param_type(rest, item)?;
            for param in signature.params.iter().skip(lambda.params.len()) {
                self.expect(rest.span, item, *param)?;
            }
            self.locals[rest.var.0 as usize] = self.types.list(item)?;
        }
        match &lambda.ret {
            Some(ret) => Ok(Some(self.resolve(ret)?.unwrap_or(Types::NEVER))),
            None => Ok(None),
        }
    }

    /// Returns the type of a parameter that gets arguments of type `given`.
    fn param_type(&mut self, param: &Param, given: Option<TypeId>) -> Step<TypeId> {
        let Some(written) = &param.ty else { return Ok(given.unwrap_or(Types::ANY)) };
        let Some(written) = self.resolve(written)? else { return Ok(given.unwrap_or(Types::ANY)) };
        if let Some(given) = given {
            self.expect(param.span, written, given)?;
        }
        Ok(written)
    }

    fn infer_lambda(&mut self, lambda: &Lambda) -> Step<Signature> {
        let mut signature = self.written_params(lambda)?;
        signature.ret = self.infer_result(lambda, &signature)?;
        Ok(signature)
    }

    /// Returns the result type of `lambda` for arguments of the types of `signature`.
    pub(crate) fn infer_result(&mut self, lambda: &Lambda, signature: &Signature) -> Step<TypeId> {
        match self.bind_params(lambda, signature)? {
            Some(written) => {
                self.visit(lambda.body, Want::Check(written))?;
                Ok(written)
            }
            None => self.visit(lambda.body, Want::Infer),
        }
    }

    /// Checks a named `let`. Its result type is what the place wants. Otherwise it is found from the branches that end the loop: a tail
    /// call adds nothing to it, and another call relies on what was found before.
    fn named_let(&mut self, name: VarId, bindings: &[Binding], body: TermId, want: Want, span: Span) -> Step<TypeId> {
        let mut params = Vec::with_capacity(bindings.len());
        for binding in bindings {
            let written = match &binding.ty {
                Some(ty) => self.resolve(ty)?,
                None => None,
            };
            let ty = if let Some(written) = written {
                self.visit(binding.value, Want::Check(written))?;
                written
            } else if self.module.vars[binding.var.0 as usize].assigned {
                self.visit(binding.value, Want::Check(Types::ANY))?;
                Types::ANY
            } else {
                let ty = self.infer(binding.value)?;
                match *self.types.kind(ty) {
                    // The next round can have another variant.
                    TyKind::EnumVariant(id, _) => self.types.intern(TyKind::Enum(id))?,
                    _ => ty,
                }
            };
            params.push(ty);
        }
        for (binding, ty) in bindings.iter().zip(&params) {
            self.locals[binding.var.0 as usize] = *ty;
        }
        let vars = bindings.iter().map(|binding| binding.var).collect();
        self.loops.push(Loop { name, vars, params, result: want.expected(), seen: Types::NEVER });
        // Outer loops stay in tail position, since the value of this loop is theirs.
        let ty = self.visit_tail(body, want);
        let entry = self.loops.pop();
        let ty = ty?;
        if want == Want::Infer
            && let Some(Loop { result: Some(result), .. }) = entry
        {
            if !self.types.is_subtype(ty, result)? {
                let name = &self.module.vars[name.0 as usize].name;
                let message = format!("loop `{name}` returns `{}` after it returned `{}`: write `(the T (let {name} ...))`", self.show(ty), self.show(result));
                self.problem(span, message);
            }
            return Ok(result);
        }
        Ok(ty)
    }

    /// Checks a call of a named `let`, or returns `None` if `var` is none.
    pub(crate) fn call_loop(&mut self, var: VarId, args: &[Arg], want: Want, span: Span) -> Step<Option<TypeId>> {
        let Some(position) = self.loops.iter().rposition(|entry| entry.name == var) else { return Ok(None) };
        let params = self.loops[position].params.clone();
        let is_tail = position >= self.tail_loops;
        if params.len() != args.len() {
            let name = &self.module.vars[var.0 as usize].name;
            self.problem(span, format!("`{name}` takes {} arguments, got {}", params.len(), args.len()));
            return Ok(Some(Types::NEVER));
        }
        let vars = self.loops[position].vars.clone();
        for ((arg, param), var) in args.iter().zip(params).zip(vars) {
            if param == Types::prim(Prim::Null) || param == Types::prim(Prim::Nil) {
                // Its first value does not tell what the variable will hold.
                let actual = self.arg_type(*arg)?;
                if !self.types.is_subtype(actual, param)? {
                    let name = &self.module.vars[var.0 as usize].name;
                    let message = format!("loop variable `{name}` starts as `{}`, then gets `{}`: write `[{name} T]`", self.show(param), self.show(actual));
                    self.problem(self.arg_span(*arg), message);
                }
            } else {
                self.check_arg(*arg, param)?;
            }
        }
        let entry = &mut self.loops[position];
        if entry.result.is_none() && !is_tail && want != Want::Drop {
            if entry.seen == Types::NEVER {
                self.unknown_result(var, span);
                return Ok(Some(Types::NEVER));
            }
            entry.result = Some(entry.seen);
        }
        match entry.result {
            Some(result) if !is_tail || want != Want::Infer => Ok(Some(result)),
            _ => Ok(Some(Types::NEVER)),
        }
    }

    // Enums and effects.

    fn match_value(&mut self, value: TermId, arms: &[MatchArm], want: Want, span: Span) -> Step<TypeId> {
        let module = self.module;
        let ty = self.infer(value)?;
        let matched = match module.term(value) {
            Term::Local(var) if !module.vars[var.0 as usize].assigned => Some(*var),
            _ => None,
        };
        let mut missing = match self.types.kind(ty).clone() {
            TyKind::Enum(id) => (0..self.types.enums[id.0 as usize].variants.len() as u32).map(|index| TyKind::EnumVariant(id, VariantId(index))).collect(),
            kind @ (TyKind::EnumVariant(..) | TyKind::Struct(_)) => vec![kind],
            TyKind::Any => vec![TyKind::Any],
            TyKind::Never => Vec::new(),
            _ => {
                self.problem(module.span(value), format!("`match` takes an enum, got `{}`", self.show(ty)));
                Vec::new()
            }
        };
        let mut joined = Types::NEVER;
        for arm in arms {
            let mark = self.narrowed.len();
            let target = match &arm.pattern {
                Pattern::Wildcard => {
                    missing.clear();
                    None
                }
                Pattern::Symbol(name) => self.symbol_variant(ty, name, arm.span)?,
                Pattern::Variant(name, vars) => self.table_variant(ty, name, vars, arm.span)?,
                Pattern::Test(_) => {
                    self.problem(arm.span, "not supported yet: a jump table".to_string());
                    continue;
                }
            };
            if let Some(target) = target {
                let kind = self.types.kind(target).clone();
                missing.retain(|left| *left != kind);
                if let Some(var) = matched {
                    self.apply(&[Fact { var, test: Test::Nominal(target), holds: true }])?;
                }
            }
            let ty = self.visit_tail(arm.body, want)?;
            self.go_back(mark);
            joined = self.join(joined, ty, want, arm.span)?;
        }
        if !missing.is_empty() {
            let mut names = Vec::with_capacity(missing.len());
            for kind in missing {
                let ty = self.types.intern(kind)?;
                if ty == Types::ANY {
                    names.push("`_`".to_string());
                } else {
                    names.push(format!("`{}`", self.show(ty)));
                }
            }
            self.problem(span, format!("non-exhaustive `match`: missing {}", names.join(", ")));
        }
        Ok(joined)
    }

    fn symbol_variant(&mut self, ty: TypeId, name: &str, span: Span) -> Step<Option<TypeId>> {
        if let TyKind::Enum(id) | TyKind::EnumVariant(id, _) = *self.types.kind(ty)
            && self.types.enums[id.0 as usize].kind == EnumKind::Symbols
            && let Some(variant) = self.types.enums[id.0 as usize].variant(name)
        {
            return Ok(Some(self.types.intern(TyKind::EnumVariant(id, variant))?));
        }
        if ty != Types::NEVER {
            self.problem(span, format!("symbol `'{name}` is not a variant of `{}`", self.show(ty)));
        }
        Ok(None)
    }

    /// Binds the fields of a pattern and returns the type that it matches.
    fn table_variant(&mut self, ty: TypeId, name: &str, vars: &[Option<VarId>], span: Span) -> Step<Option<TypeId>> {
        let Some(target) = self.names.get(name) else { return Ok(None) };
        let Some((owner, fields)) = self.types.fields(target) else {
            self.problem(span, format!("`{name}` is not a variant"));
            return Ok(None);
        };
        let fields: Vec<TypeId> = fields.iter().map(|field| field.ty).collect();
        if self.types.narrow(ty, Test::Nominal(target), true)? == Types::NEVER && ty != Types::NEVER {
            self.problem(span, format!("`{owner}` is not a variant of `{}`", self.show(ty)));
        }
        if fields.len() != vars.len() {
            self.problem(span, format!("`{owner}` has {} fields, the pattern has {}", fields.len(), vars.len()));
        }
        for (index, var) in vars.iter().enumerate() {
            if let Some(var) = var {
                self.locals[var.0 as usize] = fields.get(index).copied().unwrap_or(Types::NEVER);
            }
        }
        Ok(Some(target))
    }

    fn effect(&mut self, term: TermId) -> Step<Option<(TypeId, TypeId)>> {
        let ty = self.infer(term)?;
        match *self.types.kind(ty) {
            TyKind::Effect { req, res } => Ok(Some((req, res))),
            TyKind::Never => Ok(None),
            _ => {
                self.problem(self.module.span(term), format!("expected an effect, got `{}`", self.show(ty)));
                Ok(None)
            }
        }
    }

    /// Checks a `handle`. A resumed body ends in the value of the whole `handle`, since its handlers are in place again. So `k` returns
    /// the type of the `handle`, and each arm must agree with it. Where no type is wanted, that is the type of the body.
    fn handle(&mut self, body: TermId, arms: &[HandleArm], want: Want) -> Step<TypeId> {
        let result = match want.expected() {
            Some(expected) => {
                self.visit(body, want)?;
                expected
            }
            None => self.visit(body, Want::Infer)?,
        };
        for arm in arms {
            let (req, res) = self.effect(arm.effect)?.unwrap_or((Types::NEVER, Types::NEVER));
            self.locals[arm.value.0 as usize] = req;
            self.locals[arm.resume.0 as usize] = self.types.function(vec![res], result)?;
            self.visit(arm.body, Want::Check(result))?;
        }
        Ok(result)
    }
}
