//! Checks that the program that the kernel accepted is still the one in the source.
//!
//! The kernel checks types only. If the elaborator exchanged two `Int` arguments, the types would still be right and the results wrong. So both programs are written
//! without types ([`super::plain`]) and compared. This trusts the kernel's types, the declarations of the module, and what the definition files say about names,
//! but nothing that the elaborator found out.
//!
//! What an accepted program has in addition is left out here:
//! - Casts, and the conversions of `coerce:` and `narrow:`. The files promise that those give the value itself.
//! - A record that is built from the fields of a struct. It has to be total, and to have each field under its own name from one variable. Then it is the struct.
//! - The type arguments, proofs and types of procedures.
//! - Procedures without arguments that hold a branch for several places.

use std::collections::{HashMap, HashSet};

use ragwort_typekernel::{Base, Context, Count, Entry, Lit, Mode, NumOp, Place, Prim, Refusal, Term, TermId};

use super::clauses::Shape;
use super::plain::{Binder, HandledArm, Made, Node, NodeId, Plain};
use super::values::Taken;
use super::{DataForm, Definitions, Global, Inline, Name, NativeForm};
use crate::sexpr::{SExpr, SExprKind};
use crate::term::{self, Binding, Dispatch, GlobalId, Item, Lambda, Literal, Module, Pattern, Problem, Range, TypeDecl, VarId};

/// The kernel's term for an item of the module.
#[derive(Clone, Copy, Debug)]
pub(super) struct Done {
    pub item: usize,
    pub term: TermId,
}

/// What a variable of an accepted program is.
#[derive(Clone, Copy, Debug)]
enum Meaning {
    Value(Binder),
    /// A type or a proof.
    Erased,
}

/// The reason of a refusal that is a difference between the programs.
const DIFFERENT: Refusal = Refusal::Rule("the checked program is not the one in the source");

pub(super) struct Comparison<'a> {
    definitions: &'a mut Definitions,
    module: &'a Module,
    plain: Plain,
    /// The number of definitions of the files. The variables of the module come after them.
    libraries: u32,
    /// The variables of the module by their levels.
    globals: HashMap<u32, u32>,
    /// The definitions that are tests for an enum or a variant.
    tests: HashMap<u32, u32>,
    /// The definitions that only change the type of their first argument.
    casts: HashSet<u32>,
    /// The variables of the source.
    vars: HashMap<VarId, Binder>,
    /// The variables around a part of an accepted program.
    meanings: Vec<Meaning>,
    /// The nodes of the accepted program that are a `Bool` by the type of a variable or procedure.
    bools: HashSet<NodeId>,
    /// For each variable of the accepted program, the one in the source.
    pairs: HashMap<Binder, Binder>,
    /// The procedures that hold a branch.
    shared: HashMap<Binder, NodeId>,
    same: HashSet<(NodeId, NodeId)>,
    /// The code of each consumer of a `call-with-values` in the source.
    consumers: HashMap<NodeId, term::TermId>,
    /// The parts of procedures of the accepted program that untyped code can break.
    guarded: HashMap<NodeId, Vec<(usize, bool)>>,
    /// The procedures of the accepted program that take fewer arguments than the one that they call, and that untyped code could get.
    separate: HashSet<NodeId>,
}

/// A part of a procedure of the accepted program.
#[derive(Clone, Copy, Debug)]
struct KernelPart {
    whole: NodeId,
    count: usize,
    is_rest: bool,
}

impl<'a> Comparison<'a> {
    pub fn new(definitions: &'a mut Definitions, module: &'a Module) -> Made<Self> {
        let libraries = definitions.libraries_depth;
        let null = Lit::Other(definitions.null_base(), 0);
        let mut globals = HashMap::new();
        for (index, global) in (0..).zip(&definitions.globals) {
            if let Some(Global::Variable(level)) = global {
                globals.insert(*level, index);
            }
        }
        // Each form of the test for an enum or a variant is the one test of the runtime.
        let mut tests = HashMap::new();
        for number in definitions.first_struct..definitions.data.len() as u32 {
            let Some(Name::Overload(overload)) = definitions.enum_test(number).and_then(|name| definitions.names.get(&name)) else { continue };
            for name in &overload.alternatives {
                if let Some(Name::Variable(level)) = definitions.names.get(name) {
                    tests.insert(*level, number);
                }
            }
        }
        let mut casts = HashSet::new();
        for coercion in &definitions.coercions {
            casts.insert(coercion.total);
            casts.extend(coercion.program);
        }
        casts.extend(definitions.narrows.iter().map(|narrow| narrow.level));
        casts.extend(definitions.variant_tests.iter().filter_map(|known| known.last));
        let mut plain = Plain::new(null);
        for (name, answers) in &definitions.answers {
            for node in Self::forms_of(definitions, name) {
                let node = plain.add(node)?;
                plain.set_answers(node, *answers);
            }
        }
        for (_, name) in &definitions.joins {
            for node in Self::forms_of(definitions, name) {
                let node = plain.add(node)?;
                plain.set_join(node);
            }
        }
        Ok(Self {
            definitions,
            module,
            plain,
            libraries,
            globals,
            tests,
            casts,
            vars: HashMap::new(),
            meanings: Vec::new(),
            bools: HashSet::new(),
            pairs: HashMap::new(),
            shared: HashMap::new(),
            same: HashSet::new(), consumers: HashMap::new(), guarded: HashMap::new(), separate: HashSet::new(),
        })
    }

    /// Returns all nodes that stand for a library procedure.
    fn forms_of(definitions: &Definitions, name: &str) -> Vec<Node> {
        let mut forms = vec![Node::Library(name.to_string())];
        let mut names = vec![name];
        if let Some(Name::Overload(overload)) = definitions.names.get(name) {
            names = overload.alternatives.iter().chain(&overload.whole).map(String::as_str).collect();
        }
        for name in names {
            match definitions.names.get(name) {
                Some(Name::Variable(level)) => forms.push(Node::Defined(*level)),
                Some(Name::Constant(term)) => forms.push(Node::Constant(*term)),
                _ => {}
            }
        }
        forms
    }

    /// Compares all items.
    pub fn check(mut self, done: &[Done]) -> Result<(), (Refusal, usize)> {
        self.check_records().map_err(|refusal| (refusal, 0))?;
        let module = self.module;
        let mut done = done.iter().peekable();
        for (index, item) in module.items.iter().enumerate() {
            let found = done.next_if(|done| done.item == index).map(|done| done.term);
            self.item(item, found).map_err(|refusal| (refusal, index))?;
        }
        match done.next() {
            Some(done) => Err((DIFFERENT, done.item)),
            None => Ok(()),
        }
    }

    /// Checks that untyped code can use no record, since a record hides fields.
    fn check_records(&mut self) -> Made<()> {
        let definitions = &mut *self.definitions;
        let any = definitions.kernel.store.add(Term::Base(Base::Any))?;
        for (number, names) in (0..).zip(&definitions.data) {
            if names.form != DataForm::Record {
                continue;
            }
            let mut arguments = definitions.kernel.store.done();
            for _ in 0..names.params {
                arguments = definitions.kernel.store.add(Term::Arg(Count::Erased, any, arguments))?;
            }
            let record = definitions.kernel.store.add(Term::Data(number))?;
            let record = definitions.kernel.store.add(Term::App(Mode::Total, record, arguments))?;
            if definitions.kernel.fits(Context::EMPTY, record, any)?.is_some() {
                return Err(Refusal::Rule("untyped code can use a record"));
            }
        }
        Ok(())
    }

    fn item(&mut self, item: &Item, found: Option<TermId>) -> Made<()> {
        let context = self.definitions.scope.context;
        match (item, found) {
            (Item::Define { global, value, .. }, Some(term)) => {
                let Term::Assign(variable, found) = self.get(term) else { return Err(DIFFERENT) };
                let variable = self.kernel_value(context, variable)?;
                Self::require(*self.plain.get(variable) == Node::Global(global.0))?;
                let source = self.source_value(*value)?;
                let found = self.kernel_value(context, found)?;
                self.compare(source, found)
            }
            (Item::Expr { term: Ok(source), .. }, Some(term)) => {
                let source = self.source_value(*source)?;
                let found = self.kernel_value(context, term)?;
                self.compare(source, found)
            }
            // Untyped code is not elaborated. It can use nothing that it could break.
            (Item::Expr { uses, .. }, None) => {
                for used in uses {
                    Self::require(self.definitions.is_open_to_untyped(used).unwrap_or(false))?;
                }
                Ok(())
            }
            // A later `define-values` gives it its value, and the kernel's variable has none before.
            (Item::Define { value, .. }, None) if matches!(self.module.term(*value), term::Term::Unset) => Ok(()),
            (Item::Define { .. }, None) | (_, Some(_)) => Err(DIFFERENT),
            (_, None) => Ok(()),
        }
    }

    fn require(same: bool) -> Made<()> {
        if same {
            Ok(())
        } else {
            Err(DIFFERENT)
        }
    }

    fn get(&self, term: TermId) -> Term {
        self.definitions.kernel.store.get(term)
    }

    // The program in the source

    fn source_value(&mut self, id: term::TermId) -> Made<NodeId> {
        let module = self.module;
        self.plain.step()?;
        match module.term(id) {
            term::Term::Literal(literal) => self.source_literal(literal),
            term::Term::Quoted(items, tail) => {
                let mut list = match tail {
                    Some(tail) => self.source_value(*tail)?,
                    None => self.plain.null(),
                };
                for item in items.iter().rev() {
                    let item = self.source_value(*item)?;
                    list = self.plain.add(Node::Pair(item, list))?;
                }
                Ok(list)
            }
            term::Term::Local(var) => self.source_local(*var),
            term::Term::Global(global) => self.source_global(*global),
            term::Term::Builtin(name) => self.plain.add(Node::Library(name.clone())),
            term::Term::If { test, then, other } => {
                let tested = self.source_value(*test)?;
                let then = self.source_value(*then)?;
                let other = self.source_value(*other)?;
                self.plain.branch(tested, then, other)
            }
            term::Term::Sequence(terms) => {
                let Some((last, dropped)) = terms.split_last() else { return Err(DIFFERENT) };
                let mut values = Vec::with_capacity(dropped.len());
                for term in dropped {
                    let value = self.source_value(*term)?;
                    values.push((self.plain.bound(false), false, value));
                }
                let body = self.source_value(*last)?;
                self.bind_all(values, body)
            }
            term::Term::Let(..) | term::Term::Letrec(..) => self.source_definitions(id),
            term::Term::Loop { name, bindings, body } => {
                let mut arguments = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    arguments.push(self.source_value(binding.value)?);
                }
                let binder = self.plain.binder();
                self.vars.insert(*name, binder);
                let vars: Vec<VarId> = bindings.iter().map(|binding| binding.var).collect();
                let procedure = self.source_procedure(&vars, *body)?;
                let itself = self.source_local(*name)?;
                let start = self.plain.call(itself, arguments)?;
                self.plain.add(Node::Rec(binder, procedure, start))
            }
            term::Term::SetLocal(var, value) => {
                let variable = self.source_local(*var)?;
                let value = self.source_value(*value)?;
                self.plain.add(Node::Assign(variable, value))
            }
            term::Term::SetGlobal(global, value) => {
                let variable = self.source_global(*global)?;
                let value = self.source_value(*value)?;
                self.plain.add(Node::Assign(variable, value))
            }
            term::Term::Lambda(lambda) => self.source_lambda(lambda),
            term::Term::CaseLambda(lambdas) => match lambdas.as_slice() {
                [lambda] => self.source_lambda(lambda),
                _ => self.source_clauses(lambdas),
            },
            term::Term::Call(callee, arguments) => self.source_call(*callee, arguments),
            term::Term::The(_, value) => self.source_value(*value),
            term::Term::Match { value, arms } => self.source_match(*value, arms),
            term::Term::Guard { var, handler, body } => {
                let body = self.source_value(*body)?;
                let handler = self.source_procedure(&[*var], *handler)?;
                let Node::Lambda(params, handler) = self.plain.get(handler).clone() else { return Err(DIFFERENT) };
                self.plain.add(Node::Guard(params[0], handler, body))
            }
            term::Term::Handle { body, arms } => {
                let body = self.source_value(*body)?;
                let mut read = Vec::with_capacity(arms.len());
                for arm in arms {
                    let effect = self.source_value(arm.effect)?;
                    let procedure = self.source_procedure(&[arm.value, arm.resume], arm.body)?;
                    let Node::Lambda(params, body) = self.plain.get(procedure).clone() else { return Err(DIFFERENT) };
                    read.push(HandledArm { effect, request: params[0], resume: params[1], body });
                }
                self.plain.add(Node::Handle(body, read))
            }
            term::Term::Receive { vars, values, body } => {
                let value = self.source_value(*values)?;
                if let [var] = vars.as_slice() {
                    let assigned = self.module.vars[var.0 as usize].assigned;
                    let binder = self.plain.bound(assigned);
                    self.vars.insert(*var, binder);
                    let body = self.source_value(*body)?;
                    return self.plain.bind(binder, assigned, value, body);
                }
                let procedure = self.source_procedure(vars, *body)?;
                let Node::Lambda(params, body) = self.plain.get(procedure).clone() else { return Err(DIFFERENT) };
                self.plain.add(Node::Receive(params, None, value, body))
            }
            // The elaborator does not support these.
            term::Term::Unset | term::Term::Assert(..) | term::Term::Inst(..) => Err(DIFFERENT),
        }
    }

    fn source_literal(&mut self, literal: &Literal) -> Made<NodeId> {
        let store = &mut self.definitions.kernel.store;
        let literal = match literal {
            Literal::Int(value) => Lit::int(*value).ok_or(DIFFERENT)?,
            Literal::BigInt(digits) => Lit::Big(store.text_id(digits)?),
            Literal::Float(value) => Lit::Float(value.to_bits()),
            Literal::Number(text) => Lit::Number(store.text_id(text)?),
            Literal::Bool(value) => Lit::Bool(*value),
            Literal::String(text) => Lit::String(store.text_id(text)?),
            Literal::Nil => Lit::Nil,
            Literal::None => Lit::None,
            Literal::Void => Lit::Void,
            Literal::Null => return Ok(self.plain.null()),
            Literal::Char(character) => self.source_name("char", &character.to_string())?,
            Literal::Symbol(name) => self.source_name("symbol", name)?,
            Literal::Keyword(name) => self.source_name("keyword", name)?,
            Literal::Vector | Literal::Data => return Err(DIFFERENT),
        };
        self.plain.add(Node::Literal(literal))
    }

    /// Returns the literal for a symbol, a keyword or a character. Each has its own number.
    fn source_name(&self, kind: &str, name: &str) -> Made<Lit> {
        let ty = self.definitions.literals.get(kind).ok_or(DIFFERENT)?;
        let Term::Base(Base::Other(kind)) = self.get(*ty) else { return Err(DIFFERENT) };
        let number = self.definitions.symbols.get(&(kind, name.to_string())).ok_or(DIFFERENT)?;
        Ok(Lit::Other(kind, *number))
    }

    fn source_binder(&self, var: VarId) -> Made<Binder> {
        self.vars.get(&var).copied().ok_or(DIFFERENT)
    }

    fn source_local(&mut self, var: VarId) -> Made<NodeId> {
        let binder = self.source_binder(var)?;
        self.plain.add(Node::Local(binder))
    }

    fn source_global(&mut self, global: GlobalId) -> Made<NodeId> {
        let mut number = self.definitions.first_struct;
        for decl in &self.module.types {
            match decl {
                TypeDecl::Struct { maker, predicate, .. } => {
                    if *maker == global {
                        return self.plain.add(Node::Maker(number));
                    }
                    if *predicate == global {
                        return self.plain.add(Node::IsStruct(number));
                    }
                    number += 1;
                }
                TypeDecl::Enum { predicate, variants, symbols, .. } => {
                    if *predicate == global {
                        return self.plain.add(Node::IsStruct(number));
                    }
                    number += 1;
                    if *symbols {
                        continue;
                    }
                    for variant in variants {
                        if variant.maker == Some(global) {
                            let maker = self.plain.add(Node::Maker(number))?;
                            // The variable of a variant without fields holds its one table.
                            return if variant.fields.is_empty() {
                                self.plain.call(maker, Vec::new())
                            } else {
                                Ok(maker)
                            };
                        }
                        if variant.predicate == Some(global) {
                            return self.plain.add(Node::IsStruct(number));
                        }
                        number += 1;
                    }
                }
            }
        }
        self.plain.add(Node::Global(global.0))
    }

    /// Returns the values of a `let`, which are outside the scope of its variables.
    /// Goes along a chain of `let`s and `letrec`s in a loop, since a body with many definitions is a long one.
    fn source_definitions(&mut self, id: term::TermId) -> Made<NodeId> {
        let module = self.module;
        let mut layers = Vec::new();
        let mut rest = id;
        loop {
            let (declared, values, body) = match module.term(rest) {
                term::Term::Let(bindings, body) => (&[][..], self.source_bindings(bindings)?, *body),
                term::Term::Letrec(bindings, body) => (bindings.as_slice(), self.source_assignments(bindings)?, *body),
                _ => break,
            };
            layers.push((declared, values));
            rest = body;
        }
        let mut body = self.source_value(rest)?;
        for (declared, values) in layers.into_iter().rev() {
            body = self.bind_all(values, body)?;
            for binding in declared.iter().rev() {
                let binder = self.source_binder(binding.var)?;
                body = self.plain.add(Node::Declare(binder, body))?;
            }
        }
        Ok(body)
    }

    /// Returns the steps that give the variables of a `letrec` their values.
    fn source_assignments(&mut self, bindings: &[Binding]) -> Made<Vec<(Binder, bool, NodeId)>> {
        for binding in bindings {
            let binder = self.plain.binder();
            self.vars.insert(binding.var, binder);
        }
        let mut steps = Vec::with_capacity(bindings.len());
        for binding in bindings {
            // The kernel's variable has no value before its first `set!` either.
            if matches!(self.module.term(binding.value), term::Term::Unset) {
                continue;
            }
            let variable = self.source_local(binding.var)?;
            let value = self.source_value(binding.value)?;
            let step = self.plain.add(Node::Assign(variable, value))?;
            steps.push((self.plain.bound(false), false, step));
        }
        Ok(steps)
    }

    fn source_bindings(&mut self, bindings: &[Binding]) -> Made<Vec<(Binder, bool, NodeId)>> {
        let mut values = Vec::with_capacity(bindings.len());
        for binding in bindings {
            values.push(self.source_value(binding.value)?);
        }
        let mut bound = Vec::with_capacity(bindings.len());
        for (binding, value) in bindings.iter().zip(values) {
            let assigned = self.module.vars[binding.var.0 as usize].assigned;
            let binder = self.plain.bound(assigned);
            self.vars.insert(binding.var, binder);
            bound.push((binder, assigned, value));
        }
        Ok(bound)
    }

    fn bind_all(&mut self, values: Vec<(Binder, bool, NodeId)>, body: NodeId) -> Made<NodeId> {
        let mut body = body;
        for (binder, assigned, value) in values.into_iter().rev() {
            body = self.plain.bind(binder, assigned, value, body)?;
        }
        Ok(body)
    }

    fn source_lambda(&mut self, lambda: &Lambda) -> Made<NodeId> {
        if !Range::of_lambda(lambda).is_plain() {
            return self.source_clauses(std::slice::from_ref(lambda));
        }
        self.source_whole(lambda)
    }

    /// Returns the procedure that gets all arguments, and the rest arguments as a list.
    fn source_whole(&mut self, lambda: &Lambda) -> Made<NodeId> {
        let vars: Vec<VarId> = lambda.params.iter().chain(&lambda.rest).map(|param| param.var).collect();
        self.source_procedure(&vars, lambda.body)
    }

    /// Returns a procedure with these clauses as one with a part for each number of arguments.
    fn source_clauses(&mut self, lambdas: &[Lambda]) -> Made<NodeId> {
        let ranges: Vec<Range> = lambdas.iter().map(Range::of_lambda).collect();
        let dispatch = Dispatch::of(&ranges);
        let (mut values, mut wholes) = (Vec::with_capacity(lambdas.len()), Vec::with_capacity(lambdas.len()));
        for lambda in lambdas {
            let whole = self.source_whole(lambda)?;
            let binder = self.plain.bound(false);
            values.push((binder, false, whole));
            wholes.push(self.plain.add(Node::Local(binder))?);
        }
        let mut parts = Vec::new();
        for route in dispatch.routes() {
            let (range, whole) = (ranges[route.clause], wholes[route.clause]);
            parts.push(if route.count == range.most && (route.is_rest || !range.has_rest) {
                whole
            } else {
                self.source_part(&lambdas[route.clause], whole, route.count)?
            });
        }
        let made = self.plain.add(Node::Clauses(Shape::of(&dispatch), parts))?;
        self.bind_all(values, made)
    }

    /// Returns the procedure that takes `count` arguments, works out the defaults of the other parameters from left to right, and calls `whole`.
    fn source_part(&mut self, lambda: &Lambda, whole: NodeId, count: usize) -> Made<NodeId> {
        let (mut params, mut values, mut arguments) = (Vec::new(), Vec::new(), Vec::new());
        for (index, param) in lambda.params.iter().enumerate() {
            let value = if let (true, Some(default)) = (index >= count, param.default) {
                Some(self.source_value(default)?)
            } else {
                None
            };
            let binder = self.plain.bound(false);
            match value {
                Some(value) => values.push((binder, false, value)),
                None => params.push(binder),
            }
            self.vars.insert(param.var, binder);
            arguments.push(self.plain.add(Node::Local(binder))?);
        }
        if lambda.rest.is_some() {
            let mut list = self.plain.null();
            let mut items = Vec::new();
            for _ in lambda.params.len()..count {
                let binder = self.plain.bound(false);
                params.push(binder);
                items.push(self.plain.add(Node::Local(binder))?);
            }
            for item in items.into_iter().rev() {
                list = self.plain.add(Node::Pair(item, list))?;
            }
            arguments.push(list);
        }
        let call = self.plain.call(whole, arguments)?;
        let body = self.bind_all(values, call)?;
        self.plain.add(Node::Lambda(params, body))
    }

    /// A parameter that a `set!` names is a new variable with the value of the argument.
    fn source_procedure(&mut self, vars: &[VarId], body: term::TermId) -> Made<NodeId> {
        let mut params = Vec::with_capacity(vars.len());
        let mut copies = Vec::new();
        for var in vars {
            let param = self.plain.bound(false);
            params.push(param);
            self.vars.insert(*var, param);
            if self.module.vars[var.0 as usize].assigned {
                let value = self.plain.add(Node::Local(param))?;
                let copy = self.plain.bound(true);
                self.vars.insert(*var, copy);
                copies.push((copy, true, value));
            }
        }
        let body = self.source_value(body)?;
        let body = self.bind_all(copies, body)?;
        self.plain.add(Node::Lambda(params, body))
    }

    fn source_call(&mut self, callee: term::TermId, arguments: &[term::TermId]) -> Made<NodeId> {
        let module = self.module;
        let term::Term::Builtin(name) = module.term(callee) else {
            let function = self.source_value(callee)?;
            let arguments = self.source_values(arguments)?;
            return self.plain.call(function, arguments);
        };
        match (self.definitions.special(name).map(str::to_string).as_deref(), arguments) {
            (None, _) => {
                let arguments = self.source_values(arguments)?;
                self.library_call(name, arguments)
            }
            (Some("field"), [table, key]) if let Some(name) = self.source_key(*key) => {
                let table = self.source_value(*table)?;
                self.plain.add(Node::Field(table, name))
            }
            (Some("set-field"), [table, key, new]) if let Some(name) = self.source_key(*key) => {
                let table = self.source_value(*table)?;
                let new = self.source_value(*new)?;
                self.plain.add(Node::SetField(table, name, new))
            }
            (Some("field" | "set-field"), _) => {
                let arguments = self.source_values(arguments)?;
                self.library_call(name, arguments)
            }
            (Some("values"), [only]) => self.source_value(*only),
            (Some("values"), _) => {
                let arguments = self.source_values(arguments)?;
                self.plain.add(Node::Values(arguments))
            }
            (Some("receive"), [producer, consumer]) => {
                let mut values = Vec::with_capacity(2);
                let mut functions = Vec::with_capacity(2);
                for function in [producer, consumer] {
                    let value = self.source_value(*function)?;
                    let binder = self.plain.bound(false);
                    values.push((binder, false, value));
                    functions.push(self.plain.add(Node::Local(binder))?);
                }
                self.consumers.insert(functions[1], *consumer);
                let value = self.plain.call(functions[0], Vec::new())?;
                let body = self.plain.add(Node::Pass(value, functions[1]))?;
                self.bind_all(values, body)
            }
            _ => Err(DIFFERENT),
        }
    }

    /// Returns the name of a field, if the key is a constant symbol.
    fn source_key(&self, key: term::TermId) -> Option<String> {
        match self.module.term(key) {
            term::Term::Literal(Literal::Symbol(name)) => Some(name.clone()),
            _ => None,
        }
    }

    /// Returns the library call that reads or writes a constant key. The source looks the same for a field of a struct and for a table whose keys are symbols.
    fn field_call(&mut self, form: &str, mut arguments: Vec<NodeId>, key: &str) -> Made<NodeId> {
        let special = self.definitions.specials.iter().find(|(_, special)| *special == form).map(|(name, _)| name.clone());
        let key = self.source_name("symbol", key)?;
        arguments.insert(1, self.plain.add(Node::Literal(key))?);
        let function = self.plain.add(Node::Library(special.ok_or(DIFFERENT)?))?;
        self.plain.call(function, arguments)
    }

    fn source_values(&mut self, terms: &[term::TermId]) -> Made<Vec<NodeId>> {
        let mut values = Vec::with_capacity(terms.len());
        for term in terms {
            values.push(self.source_value(*term)?);
        }
        Ok(values)
    }

    /// Returns a call of a library procedure, as its `overload:` or `inline:` describes it.
    fn library_call(&mut self, name: &str, arguments: Vec<NodeId>) -> Made<NodeId> {
        let found = self.definitions.names.get(name).cloned();
        if let Some(Name::Inline(inline)) = &found {
            return self.inlined(inline, arguments);
        }
        let function = self.plain.add(Node::Library(name.to_string()))?;
        if let Some(Name::Overload(overload)) = &found
            && arguments.len() > 2
        {
            if overload.fold {
                let mut value = self.plain.call(function, vec![arguments[0], arguments[1]])?;
                for argument in &arguments[2..] {
                    value = self.plain.call(function, vec![value, *argument])?;
                }
                return Ok(value);
            }
            if overload.chain {
                return self.chained(function, arguments);
            }
        }
        self.plain.call(function, arguments)
    }

    /// `(< a b c)` evaluates all arguments, and then compares neighbors until one comparison is false.
    fn chained(&mut self, function: NodeId, arguments: Vec<NodeId>) -> Made<NodeId> {
        let (mut values, mut locals) = (Vec::with_capacity(arguments.len()), Vec::with_capacity(arguments.len()));
        for argument in arguments {
            let binder = self.plain.bound(false);
            values.push((binder, false, argument));
            locals.push(self.plain.add(Node::Local(binder))?);
        }
        let mut result = None;
        for pair in locals.windows(2).rev() {
            let test = self.plain.call(function, pair.to_vec())?;
            result = Some(match result {
                None => test,
                Some(rest) => {
                    let no = self.plain.bool(false)?;
                    self.plain.branch(test, rest, no)?
                }
            });
        }
        let result = result.ok_or(DIFFERENT)?;
        self.bind_all(values, result)
    }

    fn inlined(&mut self, inline: &Inline, arguments: Vec<NodeId>) -> Made<NodeId> {
        Self::require(inline.params.len() == arguments.len())?;
        let (mut values, mut params) = (Vec::with_capacity(arguments.len()), HashMap::new());
        for (param, argument) in inline.params.iter().zip(arguments) {
            let binder = self.plain.bound(false);
            values.push((binder, false, argument));
            params.insert(param.as_str(), binder);
        }
        let body = self.inline_body(&inline.body, &params)?;
        self.bind_all(values, body)
    }

    fn inline_body(&mut self, form: &SExpr, params: &HashMap<&str, Binder>) -> Made<NodeId> {
        self.plain.step()?;
        if let SExprKind::Bool(value) = form.kind {
            return self.plain.bool(value);
        }
        if let Some(name) = form.symbol() {
            return match params.get(name) {
                Some(binder) => self.plain.add(Node::Local(*binder)),
                None => self.plain.add(Node::Library(name.to_string())),
            };
        }
        let Some((name, parts)) = form.call() else { return Err(Refusal::Rule("an `inline:` has a form that cannot be compared")) };
        let mut values = Vec::with_capacity(parts.len());
        for part in parts {
            values.push(self.inline_body(part, params)?);
        }
        match (name, values.as_slice()) {
            ("if", [test, then, other]) => self.plain.branch(*test, *then, *other),
            _ if params.contains_key(name) || !self.definitions.names.contains_key(name) => Err(Refusal::Rule("an `inline:` has a form that cannot be compared")),
            _ => self.library_call(name, values),
        }
    }

    /// A `match` on structs tests for one after the other, and then reads the fields.
    fn source_match(&mut self, value: term::TermId, arms: &[term::MatchArm]) -> Made<NodeId> {
        let value = self.source_value(value)?;
        let (whole, is_new) = self.matched(value);
        let mut result = self.plain.add(Node::Unreachable)?;
        for arm in arms.iter().rev() {
            result = match &arm.pattern {
                Pattern::Wildcard => self.source_value(arm.body)?,
                Pattern::Variant(name, vars) => {
                    let number = self.definitions.structs.get(name).copied().ok_or(DIFFERENT)?;
                    let fields = self.definitions.data[number as usize].variants[0].fields.clone();
                    Self::require(fields.len() == vars.len())?;
                    let mut binders = Vec::with_capacity(fields.len());
                    for var in vars {
                        let binder = self.plain.bound(false);
                        if let Some(var) = var {
                            Self::require(!self.module.vars[var.0 as usize].assigned)?;
                            self.vars.insert(*var, binder);
                        }
                        binders.push(binder);
                    }
                    let body = self.source_value(arm.body)?;
                    self.fields_of(whole, number, binders, &fields, body, result)?
                }
                Pattern::Test(global) => {
                    let body = self.source_value(arm.body)?;
                    let test = self.source_global(*global)?;
                    let value = self.plain.add(Node::Local(whole))?;
                    let test = self.plain.call(test, vec![value])?;
                    self.plain.branch(test, body, result)?
                }
                Pattern::Symbol(name) => {
                    let body = self.source_value(arm.body)?;
                    let test = self.symbol_test(whole, name)?;
                    self.plain.branch(test, body, result)?
                }
            };
        }
        if is_new {
            self.plain.bind(whole, false, value, result)
        } else {
            Ok(result)
        }
    }

    /// Returns the variable with the value of a `match`, and whether it is a new one.
    fn matched(&mut self, value: NodeId) -> (Binder, bool) {
        match self.plain.fixed_local(value) {
            Some(known) => (known, false),
            None => (self.plain.bound(false), true),
        }
    }

    /// Returns the test whether a variable has this symbol.
    fn symbol_test(&mut self, whole: Binder, name: &str) -> Made<NodeId> {
        let symbol = self.source_name("symbol", name)?;
        let symbol = self.plain.add(Node::Literal(symbol))?;
        let whole = self.plain.add(Node::Local(whole))?;
        let test = self.plain.add(Node::Library("eq?".to_string()))?;
        self.plain.call(test, vec![whole, symbol])
    }

    /// Returns `(if (struct? whole) (let ((x whole.x) ...) body) other)`.
    fn fields_of(&mut self, whole: Binder, number: u32, binders: Vec<Binder>, names: &[String], body: NodeId, other: NodeId) -> Made<NodeId> {
        let whole = self.plain.add(Node::Local(whole))?;
        let mut body = body;
        for (binder, name) in binders.into_iter().zip(names).rev() {
            // A pattern names all fields, and reading one of a struct that nothing uses does nothing.
            if self.plain.mentions(body, binder)? {
                let field = self.plain.add(Node::Field(whole, name.clone()))?;
                body = self.plain.bind(binder, false, field, body)?;
            }
        }
        let test = self.plain.add(Node::IsStruct(number))?;
        let test = self.plain.call(test, vec![whole])?;
        self.plain.branch(test, body, other)
    }

    // The accepted program

    /// Returns a term without the steps that only change its type.
    fn bare(&self, term: TermId) -> TermId {
        let mut term = term;
        while let Term::The(_, inner) | Term::Up(_, inner) | Term::Down(_, inner, _) = self.get(term) {
            term = inner;
        }
        term
    }

    /// Translates `term` below one more variable.
    fn below(&mut self, context: Context, entry: Entry, meaning: Meaning, term: TermId) -> Made<NodeId> {
        let inside = self.definitions.kernel.extend(context, entry)?;
        self.meanings.push(meaning);
        let result = self.kernel_value(inside, term);
        self.meanings.pop();
        result
    }

    fn kernel_value(&mut self, context: Context, term: TermId) -> Made<NodeId> {
        self.plain.step()?;
        let typed = term;
        let term = self.bare(term);
        match self.get(term) {
            Term::Var(index) => self.kernel_variable(context, index),
            Term::Lit(literal) => self.plain.add(Node::Literal(literal)),
            Term::Prim(_) => self.plain.add(Node::Constant(term)),
            Term::IsData(number) => match self.definitions.data.get(number as usize) {
                Some(data) if data.form == DataForm::Struct => self.plain.add(Node::IsStruct(number)),
                _ => Err(DIFFERENT),
            },
            Term::Ctor(number, _) => match self.definitions.data.get(number as usize) {
                Some(data) if data.form == DataForm::Struct => self.plain.add(Node::Maker(number)),
                _ => Err(DIFFERENT),
            },
            Term::Body(..) | Term::Lam(..) => self.kernel_lambda(context, term, typed),
            Term::App(mode, function, arguments) => self.kernel_call(context, term, mode, function, arguments),
            Term::AppAny(function, arguments) => {
                let function = self.kernel_value(context, function)?;
                let arguments = self.kernel_arguments(context, arguments)?;
                self.plain.call(function, arguments)
            }
            Term::Let(Count::Many, ty, value, body) => {
                let entry = Entry { value: Some(value), ..Entry::plain(Count::Many, ty) };
                self.kernel_let(context, entry, false, value, body)
            }
            // A proof does not exist when the program runs.
            Term::Let(Count::Erased, ty, value, body) => {
                let entry = Entry { value: Some(value), ..Entry::plain(Count::Erased, ty) };
                self.below(context, entry, Meaning::Erased, body)
            }
            Term::LetRun(Count::Many, assigned, ty, value, body) => {
                let entry = if assigned {
                    Entry::late(ty)
                } else {
                    Entry::plain(Count::Many, ty)
                };
                self.kernel_let(context, entry, assigned, value, body)
            }
            Term::LetRec(ty, value, body) => {
                let binder = self.plain.binder();
                let value = self.below(context, Entry::late(ty), Meaning::Value(binder), value)?;
                let body = self.below(context, Entry::late(ty), Meaning::Value(binder), body)?;
                self.plain.add(Node::Rec(binder, value, body))
            }
            Term::Guard(body, handler) => {
                let body = self.kernel_value(context, body)?;
                let any = self.definitions.kernel.store.base(Base::Any)?;
                let binder = self.plain.bound(false);
                let handler = self.below(context, Entry::plain(Count::Many, any), Meaning::Value(binder), handler)?;
                self.plain.add(Node::Guard(binder, handler, body))
            }
            Term::Handle(body, arms) => {
                let body = self.kernel_value(context, body)?;
                let mut read = Vec::new();
                let mut rest = arms;
                while let Term::Arm(count, effect, request_type, resume_type, arm, next) = self.get(rest) {
                    let effect = self.kernel_value(context, effect)?;
                    let (request, resume) = (self.plain.bound(false), self.plain.bound(false));
                    let inside = self.definitions.kernel.extend(context, Entry::plain(Count::Many, request_type))?;
                    self.meanings.push(Meaning::Value(request));
                    let arm = self.below(inside, Entry::plain(count, resume_type), Meaning::Value(resume), arm);
                    self.meanings.pop();
                    read.push(HandledArm { effect, request, resume, body: arm? });
                    rest = next;
                }
                self.plain.add(Node::Handle(body, read))
            }
            Term::Declare(ty, body) => {
                let binder = self.plain.binder();
                let body = self.below(context, Entry::late(ty), Meaning::Value(binder), body)?;
                self.plain.add(Node::Declare(binder, body))
            }
            Term::Assign(variable, value) => {
                let variable = self.kernel_value(context, variable)?;
                let value = self.kernel_value(context, value)?;
                self.plain.add(Node::Assign(variable, value))
            }
            Term::Ite(test, yes, then, no, other) => {
                let test = self.kernel_value(context, test)?;
                let then = self.below(context, Entry::plain(Count::Erased, yes), Meaning::Erased, then)?;
                let other = self.below(context, Entry::plain(Count::Erased, no), Meaning::Erased, other)?;
                self.plain.branch(test, then, other)
            }
            Term::Match(_, value, cases) => self.kernel_match(context, value, cases),
            // A part of a procedure is the procedure itself.
            Term::Field(index, value) if let Some(part) = self.kernel_part(context, index, value)? => self.kernel_part_value(context, typed, part),
            Term::Field(index, value) => {
                let name = self.kernel_field(context, index, value)?;
                let value = self.kernel_value(context, value)?;
                self.plain.add(Node::Field(value, name))
            }
            Term::SetField(index, value, new) => {
                let name = self.kernel_field(context, index, value)?;
                let value = self.kernel_value(context, value)?;
                let new = self.kernel_value(context, new)?;
                self.plain.add(Node::SetField(value, name, new))
            }
            _ => Err(DIFFERENT),
        }
    }

    fn is_bool(&self, ty: TermId) -> bool {
        matches!(self.get(ty), Term::Base(Base::Bool))
    }

    /// Returns the level of a variable that is not one of the program around it.
    fn outer_level(&self, index: u32) -> Option<u32> {
        let outer = index.checked_sub(self.meanings.len() as u32)?;
        self.definitions.scope.depth.checked_sub(1 + outer)
    }

    fn kernel_variable(&mut self, context: Context, index: u32) -> Made<NodeId> {
        let node = match self.outer_level(index) {
            Some(level) => match self.globals.get(&level) {
                Some(global) => self.plain.add(Node::Global(*global))?,
                None if let Some(number) = self.tests.get(&level) => self.plain.add(Node::IsStruct(*number))?,
                None if level < self.libraries => self.plain.add(Node::Defined(level))?,
                None => return Err(DIFFERENT),
            },
            None => match self.meanings.iter().rev().nth(index as usize) {
                Some(Meaning::Value(binder)) => self.plain.add(Node::Local(*binder))?,
                _ => return Err(DIFFERENT),
            },
        };
        if let Some(entry) = self.definitions.kernel.store.entry(context, index)
            && self.is_bool(entry.ty)
        {
            self.bools.insert(node);
        }
        Ok(node)
    }

    /// `typed` is the same procedure with the type that it gets there.
    fn kernel_lambda(&mut self, context: Context, term: TermId, typed: TermId) -> Made<NodeId> {
        let (mut inside, mut rest) = (context, term);
        let mut params = Vec::new();
        let outside = self.meanings.len();
        while let Term::Lam(count, domain, next) = self.get(rest) {
            inside = self.definitions.kernel.extend(inside, Entry::plain(count, domain))?;
            if count == Count::Erased {
                self.meanings.push(Meaning::Erased);
            } else {
                let binder = self.plain.bound(false);
                params.push(binder);
                self.meanings.push(Meaning::Value(binder));
            }
            rest = next;
        }
        let Term::Body(_, body) = self.get(rest) else { return Err(DIFFERENT) };
        let body = self.kernel_value(inside, body)?;
        self.meanings.truncate(outside);
        let count = params.len();
        let node = self.plain.add(Node::Lambda(params, body))?;
        // The comparison can take this for the procedure that it calls, so the same rule holds as for a part.
        if let Some(called) = self.plain.passes_to(node)
            && self.guarded.get(&called).is_some_and(|guarded| guarded.iter().any(|part| *part != (count, false)))
        {
            let typing = self.definitions.kernel.infer(Place::Runtime, context, typed)?;
            let ty = self.definitions.kernel.exposed(context, typing.ty)?;
            if self.hides(called, ty) {
                self.separate.insert(node);
            }
        }
        Ok(node)
    }

    fn kernel_let(&mut self, context: Context, entry: Entry, assigned: bool, value: TermId, body: TermId) -> Made<NodeId> {
        let value = self.kernel_value(context, value)?;
        let binder = self.plain.bound(assigned);
        let body = self.below(context, entry, Meaning::Value(binder), body)?;
        self.plain.bind(binder, assigned, value, body)
    }

    /// Returns the arguments that exist when the program runs.
    fn run_arguments(&self, arguments: TermId) -> Vec<TermId> {
        let (mut list, mut rest) = (Vec::new(), arguments);
        while let Term::Arg(count, argument, next) = self.get(rest) {
            if count != Count::Erased {
                list.push(argument);
            }
            rest = next;
        }
        list
    }

    fn kernel_arguments(&mut self, context: Context, arguments: TermId) -> Made<Vec<NodeId>> {
        let mut nodes = Vec::new();
        for argument in self.run_arguments(arguments) {
            nodes.push(self.kernel_value(context, argument)?);
        }
        Ok(nodes)
    }

    fn kernel_call(&mut self, context: Context, term: TermId, mode: Mode, function: TermId, arguments: TermId) -> Made<NodeId> {
        let function = self.bare(function);
        match self.get(function) {
            Term::Ctor(number, ctor) => {
                let data = self.definitions.data.get(number as usize).ok_or(DIFFERENT)?;
                let variant = data.variants.get(ctor as usize).ok_or(DIFFERENT)?;
                match (data.form, &variant.native) {
                    (DataForm::Clauses, _) => return self.kernel_clauses(context, number, term),
                    (DataForm::Values, _) => {
                        let parts = self.kernel_arguments(context, arguments)?;
                        return self.plain.add(Node::Values(parts));
                    }
                    (DataForm::Record, _) => {
                        let names = variant.fields.clone();
                        return self.struct_of(context, mode, &names, arguments);
                    }
                    (DataForm::Defined, Some(NativeForm::Null)) => return Ok(self.plain.null()),
                    (DataForm::Defined, Some(NativeForm::Pair)) => {
                        let parts = self.kernel_arguments(context, arguments)?;
                        let [first, second] = *parts.as_slice() else { return Err(DIFFERENT) };
                        return self.plain.add(Node::Pair(first, second));
                    }
                    (DataForm::Enum, Some(NativeForm::Part)) => {
                        // An enum is its variant when the program runs.
                        let parts = self.kernel_arguments(context, arguments)?;
                        let [part] = *parts.as_slice() else { return Err(DIFFERENT) };
                        return Ok(part);
                    }
                    (DataForm::Symbols, Some(NativeForm::Symbol(_))) => {
                        let literal = self.definitions.symbol_literal(number, ctor).ok_or(DIFFERENT)?;
                        return self.plain.add(Node::Literal(literal));
                    }
                    (DataForm::Struct, _) => {}
                    _ => return Err(DIFFERENT),
                }
            }
            Term::Var(index) if self.outer_level(index).is_some_and(|level| self.casts.contains(&level)) => return self.converted(context, arguments),
            _ => {}
        }
        let gives_bool = self.gives_bool(context, function);
        let mut whole = None;
        if let Term::Field(index, value) = self.get(function) {
            whole = self.kernel_part(context, index, value)?;
        }
        let takes_rest = whole.is_some_and(|part| part.is_rest);
        let function = match whole {
            Some(part) => part.whole,
            None => self.kernel_value(context, function)?,
        };
        let mut arguments = self.kernel_arguments(context, arguments)?;
        if takes_rest {
            // The runtime makes the list from the rest arguments.
            let list = arguments.pop().ok_or(DIFFERENT)?;
            match self.plain.items(list)? {
                Some(items) => arguments.extend(items),
                None => arguments.push(self.plain.add(Node::Spread(list))?),
            }
        }
        let call = self.plain.call(function, arguments)?;
        if gives_bool {
            self.bools.insert(call);
        }
        Ok(call)
    }

    /// Returns whether each result of a function is a `Bool`, by its type.
    fn gives_bool(&self, context: Context, function: TermId) -> bool {
        match self.get(function) {
            Term::Prim(Prim::Is(_) | Prim::IsNil | Prim::Arith(NumOp::Less | NumOp::Equal, _)) | Term::IsData(_) => true,
            Term::Var(index) => {
                let Some(entry) = self.definitions.kernel.store.entry(context, index) else { return false };
                let mut rest = entry.ty;
                while let Term::Pi(_, _, next) = self.get(rest) {
                    rest = next;
                }
                match self.get(rest) {
                    Term::Ret(_, result) => self.is_bool(result),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Returns the value that a `coerce:` or `narrow:` gets. Its other arguments convert the parts of the value, so they have to give their argument itself.
    fn converted(&mut self, context: Context, arguments: TermId) -> Made<NodeId> {
        let arguments = self.kernel_arguments(context, arguments)?;
        let Some((value, converters)) = arguments.split_first() else { return Err(DIFFERENT) };
        for converter in converters {
            let is_identity = match self.plain.get(*converter) {
                Node::Lambda(params, body) => params.len() == 1 && self.plain.is_local(*body, params[0]),
                _ => false,
            };
            Self::require(is_identity)?;
        }
        Ok(*value)
    }

    /// Returns the struct that a record is built from.
    fn struct_of(&mut self, context: Context, mode: Mode, names: &[String], arguments: TermId) -> Made<NodeId> {
        // A total term reads no field that can change.
        Self::require(mode == Mode::Total)?;
        let parts = self.kernel_arguments(context, arguments)?;
        Self::require(parts.len() == names.len())?;
        let mut whole = None;
        for (part, name) in parts.into_iter().zip(names) {
            let Node::Field(value, found) = self.plain.get(part) else { return Err(DIFFERENT) };
            Self::require(found == name && whole.is_none_or(|whole| whole == *value))?;
            whole = Some(*value);
        }
        let whole = whole.ok_or(DIFFERENT)?;
        // Evaluating anything else twice could do something twice.
        let mut path = whole;
        while let Node::Field(inner, _) = self.plain.get(path) {
            path = *inner;
        }
        Self::require(matches!(self.plain.get(path), Node::Local(_)))?;
        Ok(whole)
    }

    /// Returns the number of the struct or record that a term gives, and how many parameters its type has.
    fn kernel_struct(&mut self, context: Context, term: TermId) -> Made<(u32, u32)> {
        let typing = self.definitions.kernel.infer(Place::Runtime, context, term)?;
        let ty = self.definitions.kernel.exposed(context, typing.ty)?;
        let number = self.definitions.data_of(ty).ok_or(DIFFERENT)?;
        let data = self.definitions.data.get(number as usize).ok_or(DIFFERENT)?;
        // Other data is no table when the program runs.
        Self::require(data.form.is_table() && data.variants.len() == 1)?;
        Ok((number, data.params as u32))
    }

    /// Returns which part of a procedure a field is, or nothing if `value` is no procedure with parts.
    fn kernel_part(&mut self, context: Context, index: u32, value: TermId) -> Made<Option<KernelPart>> {
        let typing = self.definitions.kernel.infer(Place::Runtime, context, value)?;
        let ty = self.definitions.kernel.exposed(context, typing.ty)?;
        let Some(number) = self.definitions.data_of(ty) else { return Ok(None) };
        let Some(shape) = self.definitions.shape_of(number) else { return Ok(None) };
        let index = index.checked_sub(self.definitions.data[number as usize].params as u32).ok_or(DIFFERENT)? as usize;
        let (count, is_rest) = match (shape.counts.get(index), shape.rest) {
            (Some(count), _) => (*count, false),
            (None, Some(count)) if index == shape.counts.len() => (count, true),
            _ => return Err(DIFFERENT),
        };
        let whole = self.kernel_value(context, value)?;
        self.guarded.insert(whole, self.definitions.guarded_parts(ty));
        Ok(Some(KernelPart { whole, count, is_rest }))
    }

    /// Returns a part that is used as a procedure. When the program runs, it is the whole procedure, which also takes other arguments.
    fn kernel_part_value(&mut self, context: Context, term: TermId, part: KernelPart) -> Made<NodeId> {
        let typing = self.definitions.kernel.infer(Place::Runtime, context, term)?;
        let ty = self.definitions.kernel.exposed(context, typing.ty)?;
        // The whole procedure does not take the rest arguments as a list.
        Self::require(!part.is_rest && !self.hides(part.whole, ty))?;
        Ok(part.whole)
    }

    fn hides(&self, whole: NodeId, kept: TermId) -> bool {
        self.guarded.get(&whole).is_some_and(|guarded| self.definitions.hides(guarded, kept))
    }

    /// Returns a procedure with parts. If each of them is that part of one procedure, or only passes its arguments on to it, it is that procedure.
    fn kernel_clauses(&mut self, context: Context, number: u32, term: TermId) -> Made<NodeId> {
        let Term::App(_, _, arguments) = self.get(term) else { return Err(DIFFERENT) };
        let shape = self.definitions.shape_of(number).cloned().ok_or(DIFFERENT)?;
        let values = self.run_arguments(arguments);
        let counts: Vec<(usize, bool)> = shape.counts.iter().map(|count| (*count, false)).chain(shape.rest.map(|count| (count, true))).collect();
        Self::require(values.len() == counts.len())?;
        let (mut parts, mut origins) = (Vec::with_capacity(values.len()), Vec::with_capacity(values.len()));
        for (value, (count, is_rest)) in values.into_iter().zip(counts) {
            let part = match self.get(self.bare(value)) {
                Term::Field(index, whole) => self.kernel_part(context, index, whole)?,
                _ => None,
            };
            if let Some(part) = part {
                Self::require((part.count, part.is_rest) == (count, is_rest))?;
                parts.push(part.whole);
                origins.push(Some(part.whole));
                continue;
            }
            let node = self.kernel_value(context, value)?;
            parts.push(node);
            // A procedure that gets a list and passes it on as one argument does not pass on the rest arguments.
            origins.push(if is_rest {
                self.plain.passes_rest_to(node)
            } else {
                self.plain.passes_to(node)
            });
        }
        let Some(first) = origins.first().copied().flatten() else { return self.plain.add(Node::Clauses(shape, parts)) };
        if origins.iter().any(|origin| *origin != Some(first)) || !matches!(self.plain.get(first), Node::Local(_) | Node::Defined(_)) {
            // A part on its own would be the whole procedure in the new one.
            Self::require(!origins.iter().zip(&parts).any(|(origin, part)| *origin == Some(*part)))?;
            return self.plain.add(Node::Clauses(shape, parts));
        }
        let typing = self.definitions.kernel.infer(Place::Runtime, context, term)?;
        let ty = self.definitions.kernel.exposed(context, typing.ty)?;
        Self::require(!self.hides(first, ty))?;
        Ok(first)
    }

    fn kernel_field(&mut self, context: Context, index: u32, value: TermId) -> Made<String> {
        let (number, params) = self.kernel_struct(context, value)?;
        let index = index.checked_sub(params).ok_or(DIFFERENT)?;
        let name = self.definitions.data[number as usize].variants[0].fields.get(index as usize);
        name.cloned().ok_or(DIFFERENT)
    }

    /// A `match` on a struct is written as the same test and fields that the source has. The test is never false.
    fn kernel_match(&mut self, context: Context, value: TermId, cases: TermId) -> Made<NodeId> {
        let typing = self.definitions.kernel.infer(Place::Runtime, context, value)?;
        let ty = self.definitions.kernel.exposed(context, typing.ty)?;
        let number = self.definitions.data_of(ty).ok_or(DIFFERENT)?;
        let data = self.definitions.data.get(number as usize).ok_or(DIFFERENT)?;
        if matches!(data.form, DataForm::Enum | DataForm::Symbols) {
            return self.kernel_cases(context, number, value, cases);
        }
        if data.form == DataForm::Values {
            return self.kernel_receive(context, value, cases);
        }
        Self::require(data.form == DataForm::Struct)?;
        let names = data.variants[0].fields.clone();
        let value = self.kernel_value(context, value)?;
        let Term::Case(arm, rest) = self.get(cases) else { return Err(DIFFERENT) };
        Self::require(matches!(self.get(rest), Term::Done))?;
        let arm = self.kernel_lambda(context, arm, arm)?;
        let Node::Lambda(params, body) = self.plain.get(arm).clone() else { return Err(DIFFERENT) };
        Self::require(params.len() == names.len())?;
        let (whole, is_new) = self.matched(value);
        let other = self.plain.add(Node::Unreachable)?;
        let body = self.fields_of(whole, number, params, &names, body, other)?;
        if is_new {
            self.plain.bind(whole, false, value, body)
        } else {
            Ok(body)
        }
    }

    /// A `match` on several values is a `let-values`, where the runtime also takes those of untyped code.
    fn kernel_receive(&mut self, context: Context, value: TermId, cases: TermId) -> Made<NodeId> {
        let mut value = self.bare(value);
        let mut taken = None;
        if let Term::App(_, function, arguments) = self.get(value)
            && let Term::Var(index) = self.get(self.bare(function))
            && let Some(level) = self.outer_level(index)
            && let Some(found) = self.definitions.receivers.iter().find(|(_, receiver)| **receiver == level).map(|(taken, _)| *taken)
        {
            let Term::Arg(_, untyped, _) = self.get(arguments) else { return Err(DIFFERENT) };
            value = untyped;
            taken = Some(found);
        }
        let value = self.kernel_value(context, value)?;
        let Term::Case(arm, rest) = self.get(cases) else { return Err(DIFFERENT) };
        Self::require(matches!(self.get(rest), Term::Done))?;
        let arm = self.kernel_lambda(context, arm, arm)?;
        let Node::Lambda(params, body) = self.plain.get(arm).clone() else { return Err(DIFFERENT) };
        Self::require(taken.is_none_or(|taken: Taken| taken.vars() == params.len()))?;
        self.plain.add(Node::Receive(params, taken, value, body))
    }

    /// Returns what a `match` on an enum does for each variant. The part of each constructor is the matched value itself.
    fn kernel_cases(&mut self, context: Context, number: u32, value: TermId, cases: TermId) -> Made<NodeId> {
        let value = self.kernel_value(context, value)?;
        let (whole, is_new) = self.matched(value);
        let count = self.definitions.data[number as usize].variants.len() as u32;
        let mut arms = Vec::with_capacity(count as usize);
        let mut rest = cases;
        while let Term::Case(arm, next) = self.get(rest) {
            let outside = self.meanings.len();
            let (mut inside, mut body) = (context, arm);
            while let Term::Lam(param, domain, next) = self.get(body) {
                inside = self.definitions.kernel.extend(inside, Entry::plain(param, domain))?;
                self.meanings.push(if param == Count::Erased {
                    Meaning::Erased
                } else {
                    Meaning::Value(whole)
                });
                body = next;
            }
            let Term::Body(_, body) = self.get(body) else { return Err(DIFFERENT) };
            let body = self.kernel_value(inside, body)?;
            self.meanings.truncate(outside);
            arms.push((arms.len() as u32, body));
            rest = next;
        }
        Self::require(arms.len() as u32 == count)?;
        let node = self.plain.add(Node::Cases(whole, number, arms))?;
        if is_new {
            self.plain.bind(whole, false, value, node)
        } else {
            Ok(node)
        }
    }

    // The comparison

    /// Checks that a node of the accepted program does what one of the source does.
    fn compare(&mut self, source: NodeId, found: NodeId) -> Made<()> {
        let (mut source, mut found) = (source, found);
        let mut passed = Vec::new();
        // The last part is compared in this loop, since a quoted list can be long.
        while !self.same.contains(&(source, found)) {
            self.plain.step()?;
            passed.push((source, found));
            match self.compare_step(source, found)? {
                Some(next) => (source, found) = next,
                None => break,
            }
        }
        self.same.extend(passed);
        Ok(())
    }

    /// Returns whether the accepted program reads a field here that it does not use. That is always a field of a struct, so it does nothing. In the source it could be a
    /// strict table without that key, which is an error, so a read there is never left out.
    fn is_unused_field(&mut self, wanted: &Node, var: Binder, value: NodeId, body: NodeId) -> Made<bool> {
        let Node::Field(whole, name) = self.plain.get(value).clone() else { return Ok(false) };
        if let Node::Let { value: wanted, .. } = wanted
            && matches!(self.plain.get(*wanted), Node::Field(_, wanted) if *wanted == name)
        {
            return Ok(false);
        }
        Ok(self.plain.fixed_local(whole).is_some() && !self.plain.mentions(body, var)?)
    }

    /// Compares two nodes except for their last parts, which are the result.
    fn compare_step(&mut self, source: NodeId, found: NodeId) -> Made<Option<(NodeId, NodeId)>> {
        match (self.plain.get(source).clone(), self.plain.get(found).clone()) {
            // Steps that only the accepted program has
            (wanted, Node::Let { var, assigned: false, value, body }) if self.is_unused_field(&wanted, var, value, body)? => Ok(Some((source, body))),
            (_, Node::Call(function, arguments)) if let Some(branch) = self.shared_branch(function) => {
                Self::require(arguments.is_empty())?;
                Ok(Some((source, branch)))
            }
            (wanted, Node::Let { var, assigned: false, value, body }) if let Some(branch) = self.branch_of(&wanted, value) => {
                self.shared.insert(var, branch);
                Ok(Some((source, body)))
            }
            (Node::Library(name), Node::Lambda(params, body)) if self.definitions.takes_its_type(&name) => {
                Self::require(self.is_library_body(&name, &params, body))?;
                Ok(None)
            }
            // A value that is used as a procedure of a less generic type is a procedure that calls it.
            (Node::Library(_) | Node::Maker(_) | Node::IsStruct(_), Node::Lambda(..)) => Ok(Some((source, self.called_by(found)?))),
            (Node::Local(var), Node::Lambda(..)) if self.plain.is_fixed(var) => Ok(Some((source, self.called_by(found)?))),
            // If the variable can change, it is read once. Another value is also worked out once.
            (Node::Local(_) | Node::Global(_) | Node::Call(..) | Node::Field(..) | Node::If(..), Node::Let { var, assigned: false, value, body }) => {
                let called = self.called_by(body)?;
                Self::require(self.plain.is_local(called, var))?;
                Ok(Some((source, value)))
            }
            (_, Node::Cases(whole, number, arms)) => {
                for (index, arm) in arms {
                    let wanted = self.source_case(source, whole, number, index)?;
                    self.compare(wanted, arm)?;
                }
                Ok(None)
            }
            (wanted, Node::If(test, then, other)) if *self.plain.get(other) == Node::Unreachable => {
                if let Node::If(wanted_test, wanted_then, _) = wanted
                    && self.is_same_test(wanted_test, test)
                {
                    return Ok(Some((wanted_then, then)));
                }
                Ok(Some((source, then)))
            }
            // The same step in both
            (Node::If(test, then, other), Node::If(found_test, found_then, found_other)) => {
                self.compare(test, found_test)?;
                for (source, found, outcome) in [(then, found_then, true), (other, found_other, false)] {
                    let is_kept = self.plain.is_value_of(source, test);
                    // The value of a `Bool` is `#t` or `#f`.
                    let is_known = *self.plain.get(found) == Node::Literal(Lit::Bool(outcome)) && self.bools.contains(&found_test);
                    if !is_kept || !(is_known || self.plain.is_value_of(found, found_test)) {
                        self.compare(source, found)?;
                    }
                }
                Ok(None)
            }
            (Node::Let { var, assigned, value, body }, Node::Let { var: found_var, assigned: found_assigned, value: found_value, body: found_body }) => {
                Self::require(assigned == found_assigned)?;
                self.compare(value, found_value)?;
                self.pair(var, found_var)?;
                Ok(Some((body, found_body)))
            }
            (Node::Declare(var, body), Node::Declare(found_var, found_body)) => {
                self.pair(var, found_var)?;
                Ok(Some((body, found_body)))
            }
            (Node::Rec(var, value, body), Node::Rec(found_var, found_value, found_body)) => {
                self.pair(var, found_var)?;
                self.compare(value, found_value)?;
                Ok(Some((body, found_body)))
            }
            (Node::Handle(body, arms), Node::Handle(found_body, found_arms)) => {
                Self::require(arms.len() == found_arms.len())?;
                for (arm, found) in arms.into_iter().zip(found_arms) {
                    self.compare(arm.effect, found.effect)?;
                    self.pair(arm.request, found.request)?;
                    self.pair(arm.resume, found.resume)?;
                    self.compare(arm.body, found.body)?;
                }
                Ok(Some((body, found_body)))
            }
            (Node::Guard(var, handler, body), Node::Guard(found_var, found_handler, found_body)) => {
                self.compare(body, found_body)?;
                self.pair(var, found_var)?;
                Ok(Some((handler, found_handler)))
            }
            (Node::Lambda(params, body), Node::Lambda(found_params, found_body)) => {
                Self::require(params.len() == found_params.len())?;
                for (param, found) in params.into_iter().zip(found_params) {
                    self.pair(param, found)?;
                }
                Ok(Some((body, found_body)))
            }
            (Node::Call(function, arguments), Node::Call(found_function, found_arguments)) => {
                Self::require(arguments.len() == found_arguments.len())?;
                self.compare(function, found_function)?;
                for (argument, found) in arguments.into_iter().zip(found_arguments) {
                    self.compare(argument, found)?;
                }
                Ok(None)
            }
            (Node::Values(values), Node::Values(found_values)) => {
                Self::require(values.len() == found_values.len())?;
                for (value, found) in values.into_iter().zip(found_values) {
                    self.compare(value, found)?;
                }
                Ok(None)
            }
            // A conversion of each value
            (wanted, Node::Receive(vars, None, value, body)) if self.gives_again(&vars, body) && !matches!(wanted, Node::Receive(ref vars, _, _, body) if self.gives_again(vars, body)) => {
                Ok(Some((source, value)))
            }
            (Node::Receive(vars, _, value, body), Node::Receive(found_vars, taken, found_value, found_body)) => {
                Self::require(vars.len() == found_vars.len() && taken.is_none_or(|taken| !taken.has_rest))?;
                self.compare(value, found_value)?;
                for (var, found) in vars.into_iter().zip(found_vars) {
                    self.pair(var, found)?;
                }
                Ok(Some((body, found_body)))
            }
            (Node::Pass(value, consumer), Node::Receive(vars, taken, found_value, body)) => {
                // The consumer is what checks the number of values, and it has to refuse every other one.
                Self::require(taken.is_none_or(|taken| self.takes_only(consumer, taken)))?;
                self.compare(value, found_value)?;
                let Node::Call(function, mut arguments) = self.plain.get(body).clone() else { return Err(DIFFERENT) };
                if taken.is_some_and(|taken| taken.has_rest) {
                    let Some(Node::Spread(list)) = arguments.pop().map(|last| self.plain.get(last)) else { return Err(DIFFERENT) };
                    arguments.push(*list);
                }
                Self::require(self.plain.are_locals(&arguments, &vars) && !vars.iter().any(|var| self.plain.is_local(function, *var)))?;
                Ok(Some((consumer, function)))
            }
            // Both are untyped.
            (Node::Pass(value, consumer), Node::Call(function, arguments)) if self.receive_name().is_some_and(|name| self.is_library(function, name)) => {
                let (Node::Call(producer, none), [found_producer, found_consumer]) = (self.plain.get(value).clone(), arguments.as_slice()) else { return Err(DIFFERENT) };
                Self::require(none.is_empty())?;
                self.compare(producer, *found_producer)?;
                Ok(Some((consumer, *found_consumer)))
            }
            // The producer returns one value.
            (Node::Pass(value, consumer), Node::Call(function, arguments)) => {
                let [argument] = *arguments.as_slice() else { return Err(DIFFERENT) };
                self.compare(value, argument)?;
                Ok(Some((consumer, function)))
            }
            (Node::Clauses(shape, parts), Node::Clauses(found_shape, found_parts)) => {
                Self::require(shape == found_shape && parts.len() == found_parts.len())?;
                for (part, found) in parts.into_iter().zip(found_parts) {
                    self.compare(part, found)?;
                }
                Ok(None)
            }
            (Node::Assign(first, second), Node::Assign(found_first, found_second)) | (Node::Pair(first, second), Node::Pair(found_first, found_second)) => {
                self.compare(first, found_first)?;
                Ok(Some((second, found_second)))
            }
            (Node::Field(value, name), Node::Field(found_value, found_name)) => {
                Self::require(name == found_name)?;
                Ok(Some((value, found_value)))
            }
            (Node::SetField(value, name, new), Node::SetField(found_value, found_name, found_new)) => {
                Self::require(name == found_name)?;
                self.compare(value, found_value)?;
                Ok(Some((new, found_new)))
            }
            (Node::Field(value, name), Node::Call(..)) => {
                let call = self.field_call("field", vec![value], &name)?;
                Ok(Some((call, found)))
            }
            (Node::SetField(value, name, new), Node::Call(..)) => {
                let call = self.field_call("set-field", vec![value, new], &name)?;
                Ok(Some((call, found)))
            }
            (Node::Local(var), Node::Local(found)) => {
                Self::require(self.pairs.get(&self.plain.original(found)) == Some(&self.plain.original(var)))?;
                Ok(None)
            }
            (Node::Library(name), found @ (Node::Defined(_) | Node::Constant(_))) => {
                Self::require(Self::forms_of(self.definitions, &name).contains(&found))?;
                Ok(None)
            }
            // These have no parts.
            (wanted, got) => {
                Self::require(source == found && !matches!(wanted, Node::If(..)) && !matches!(got, Node::Library(_)))?;
                Ok(None)
            }
        }
    }

    /// Returns whether the body of a `let-values` is its own values.
    fn gives_again(&self, vars: &[Binder], body: NodeId) -> bool {
        matches!(self.plain.get(body), Node::Values(values) if self.plain.are_locals(values, vars))
    }

    /// Returns whether a consumer in the source takes exactly this, and raises an error for any other number of values.
    fn takes_only(&self, consumer: NodeId, taken: Taken) -> bool {
        self.consumers.get(&consumer).is_some_and(|consumer| self.definitions.taken_by(self.module, *consumer) == Some(taken))
    }

    /// Returns whether a node of the accepted program is the library procedure `name`.
    fn is_library(&self, node: NodeId, name: &str) -> bool {
        Self::forms_of(self.definitions, name).contains(self.plain.get(node))
    }

    /// Returns the name of `call-with-values`.
    fn receive_name(&self) -> Option<&str> {
        self.definitions.specials.iter().find(|(_, form)| *form == "receive").map(|(name, _)| name.as_str())
    }

    /// Returns whether a procedure with this body does what `values` or `call-with-values` does.
    fn is_library_body(&self, name: &str, params: &[Binder], body: NodeId) -> bool {
        match (self.definitions.special(name), params) {
            (Some("values"), [only]) => self.plain.is_local(body, *only),
            (Some("values"), _) => self.gives_again(params, body),
            (Some("receive"), [producer, consumer]) => {
                let (value, function) = match self.plain.get(body) {
                    Node::Call(function, arguments) if self.is_library(*function, name) => return self.plain.are_locals(arguments, params),
                    Node::Receive(vars, None, value, body) => match self.plain.get(*body) {
                        Node::Call(function, arguments) if self.plain.are_locals(arguments, vars) => (*value, *function),
                        _ => return false,
                    },
                    Node::Call(function, arguments) if let [value] = arguments.as_slice() => (*value, *function),
                    _ => return false,
                };
                let calls_producer = matches!(self.plain.get(value), Node::Call(made, arguments) if arguments.is_empty() && self.plain.is_local(*made, *producer));
                calls_producer && self.plain.is_local(function, *consumer)
            }
            _ => false,
        }
    }

    /// Returns what the source does if the variable `whole` of the accepted program is the variant `index` of the enum `number`. Each test of a `match` is then known.
    fn source_case(&mut self, source: NodeId, whole: Binder, number: u32, index: u32) -> Made<NodeId> {
        let Some(wanted) = self.pairs.get(&self.plain.original(whole)).copied() else { return Ok(source) };
        let mut source = source;
        while let Node::If(test, then, other) = *self.plain.get(source) {
            self.plain.step()?;
            let Some(holds) = self.known_test(test, wanted, number, index) else { break };
            source = if holds {
                then
            } else {
                other
            };
        }
        Ok(source)
    }

    /// Returns what a test for a variant gives for the variant `index` of the enum `number`, or nothing if it is another test.
    fn known_test(&mut self, test: NodeId, whole: Binder, number: u32, index: u32) -> Option<bool> {
        let Node::Call(function, arguments) = self.plain.get(test) else { return None };
        let count = self.definitions.data[number as usize].variants.len() as u32;
        match (self.plain.get(*function), arguments.as_slice()) {
            (Node::IsStruct(tested), [value]) if self.plain.is_local(*value, whole) => {
                // The variants are the data types after the enum.
                let position = tested.checked_sub(number + 1).filter(|position| *position < count)?;
                Some(position == index)
            }
            (Node::Library(name), [value, symbol]) if name == "eq?" && self.plain.is_local(*value, whole) => {
                let Node::Literal(symbol) = *self.plain.get(*symbol) else { return None };
                Some(self.definitions.symbol_literal(number, index) == Some(symbol))
            }
            _ => None,
        }
    }

    /// Notes which variable of the source a variable of the accepted program is.
    fn pair(&mut self, source: Binder, found: Binder) -> Made<()> {
        let known = self.pairs.insert(found, source);
        Self::require(known.is_none_or(|known| known == source))
    }

    fn shared_branch(&self, function: NodeId) -> Option<NodeId> {
        match self.plain.get(function) {
            Node::Local(var) => self.shared.get(var).copied(),
            _ => None,
        }
    }

    /// Returns the branch in a procedure without parameters, unless the source has the procedure itself here.
    fn branch_of(&self, wanted: &Node, value: NodeId) -> Option<NodeId> {
        let Node::Lambda(params, branch) = self.plain.get(value) else { return None };
        if !params.is_empty() {
            return None;
        }
        if let Node::Let { value, .. } = wanted
            && matches!(self.plain.get(*value), Node::Lambda(params, _) if params.is_empty())
        {
            return None;
        }
        Some(*branch)
    }

    /// Returns the procedure that `found` calls with its own parameters in the same order.
    fn called_by(&self, found: NodeId) -> Made<NodeId> {
        Self::require(!self.separate.contains(&found))?;
        let Node::Lambda(params, body) = self.plain.get(found) else { return Err(DIFFERENT) };
        let Node::Call(function, arguments) = self.plain.get(*body) else { return Err(DIFFERENT) };
        Self::require(params.len() == arguments.len())?;
        for (param, argument) in params.iter().zip(arguments) {
            Self::require(self.plain.is_local(*argument, *param) && !self.plain.is_local(*function, *param))?;
        }
        // Anything else would be evaluated at another time than in the source.
        Self::require(matches!(
            self.plain.get(*function),
            Node::Local(_) | Node::Defined(_) | Node::Constant(_) | Node::Maker(_) | Node::IsStruct(_)
        ))?;
        Ok(*function)
    }

    /// Returns whether two nodes test the same variable for the same struct.
    fn is_same_test(&self, source: NodeId, found: NodeId) -> bool {
        let (Node::Call(test, whole), Node::Call(found_test, found_whole)) = (self.plain.get(source), self.plain.get(found)) else { return false };
        let ([whole], [found_whole]) = (whole.as_slice(), found_whole.as_slice()) else { return false };
        let (Node::Local(whole), Node::Local(found_whole)) = (self.plain.get(*whole), self.plain.get(*found_whole)) else { return false };
        test == found_test && matches!(self.plain.get(*test), Node::IsStruct(_)) && self.pairs.get(&self.plain.original(*found_whole)) == Some(&self.plain.original(*whole))
    }
}

impl Definitions {
    /// Checks that the terms for the kernel do what the source says.
    pub(super) fn check_same(&mut self, module: &Module, done: &[Done]) -> Result<(), Problem> {
        let result = match Comparison::new(self, module) {
            Ok(comparison) => comparison.check(done),
            Err(refusal) => Err((refusal, 0)),
        };
        let Err((refusal, item)) = result else { return Ok(()) };
        let span = module.items.get(item).map(Self::span_of).unwrap_or_default();
        Err(self.as_problem(refusal.into(), span))
    }
}

#[cfg(test)]
#[path = "tests/same_program.rs"]
mod tests;
