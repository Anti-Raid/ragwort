//! A front end for the tests of the checker: it resolves the names of a module and gives the checker its terms.
//!
//! In ragwort itself the expander will do this, so this front end knows no macros. Untyped code is only searched for the module
//! variables that it uses, so it may contain any form.

use std::collections::{HashMap, HashSet};

use crate::elab::Definitions;
use crate::sexpr::{SExpr, SExprKind, Shape};
use crate::term::{
    Arity, Binding, FieldDecl, GlobalId, HandleArm, Item, Lambda, Literal, MatchArm, Module, Param, Pattern, Problem, Span, Term, TermId, TypeDecl,
    TypeExpr, Use, VarId, VariantDecl,
};

pub struct Front<'a> {
    definitions: &'a Definitions,
    module: Module,
    globals: HashMap<String, GlobalId>,
    type_names: HashSet<String>,
    /// The macros of the module, which have no type.
    macros: HashSet<String>,
    declared: HashMap<String, (TypeExpr, Span)>,
    scopes: Vec<HashMap<String, VarId>>,
    all_typed: bool,
    problems: Vec<Problem>,
}

/// What a name stands for.
enum Name {
    Local(VarId),
    Global(GlobalId),
}

type Lowered<T> = Result<T, Problem>;

impl<'a> Front<'a> {
    pub fn read(source: &str, definitions: &'a Definitions) -> Result<Module, Vec<Problem>> {
        let forms = match SExpr::read_all(source) {
            Ok(forms) => forms,
            Err(problem) => return Err(vec![problem]),
        };
        let mut front = Self {
            definitions,
            module: Module::default(),
            globals: HashMap::new(),
            type_names: HashSet::new(),
            macros: HashSet::new(),
            declared: HashMap::new(),
            scopes: Vec::new(),
            all_typed: forms.iter().any(|form| matches!(form.call(), Some(("rg/typed", [])))),
            problems: Vec::new(),
        };
        for form in &forms {
            if let Err(problem) = front.declare(form) {
                front.problems.push(problem);
            }
        }
        for form in &forms {
            front.scopes.clear();
            if let Err(problem) = front.item(form) {
                front.problems.push(problem);
            }
        }
        let mut missing: Vec<_> = front.declared.drain().collect();
        missing.sort_by_key(|(_, (_, span))| span.start);
        for (name, (_, span)) in missing {
            front.module.items.push(Item::Missing { name, span });
        }
        if front.problems.is_empty() {
            Ok(front.module)
        } else {
            Err(front.problems)
        }
    }

    fn add_global(&mut self, name: &str, span: Span) -> Lowered<GlobalId> {
        if self.globals.contains_key(name) {
            return Err(Problem { message: format!("`{name}` is defined twice"), span });
        }
        let id = self.module.global(name);
        self.globals.insert(name.to_string(), id);
        Ok(id)
    }

    /// Returns the name that a definition binds. `(define ((f a) b) ..)` binds `f`.
    fn defined_name(target: &SExpr) -> Lowered<&SExpr> {
        let mut target = target;
        while let SExprKind::List(_, items, _) = &target.kind {
            target = items.first().ok_or_else(|| target.problem("expected a name"))?;
        }
        match target.symbol() {
            Some(_) => Ok(target),
            None => Err(target.problem("expected a name")),
        }
    }

    /// Adds the names that a top-level form binds. Functions can use later ones.
    fn declare(&mut self, form: &SExpr) -> Lowered<()> {
        match form.call() {
            Some(("define" | "define:", [target, ..])) => {
                let name = Self::defined_name(target)?;
                self.add_global(&name.name("a name")?, name.span)?;
            }
            Some(("host-declare", [name, ..])) => {
                self.add_global(&name.name("a name")?, name.span)?;
            }
            Some(("define-syntax" | "define-syntax-rule", [target, ..])) => {
                self.macros.insert(Self::defined_name(target)?.name("a name")?);
            }
            Some(("declare", [name, ty])) => {
                let ty = TypeExpr::read(ty)?;
                self.declared.insert(name.name("a name")?, (ty, form.span));
            }
            Some(("declare", _)) => return Err(form.problem("expected `(declare name Type)`")),
            Some(("struct:", [name, fields])) => {
                let name = name.name("a type name")?;
                self.type_names.insert(name.clone());
                let fields = Self::fields(fields.list("the fields `([name Type] ...)`")?)?;
                let maker = self.add_global(&name, form.span)?;
                let predicate = self.add_global(&format!("{name}?"), form.span)?;
                self.module.types.push(TypeDecl::Struct { name, fields, maker, predicate, imported: false, span: form.span });
            }
            Some(("struct:", _)) => return Err(form.problem("expected `(struct: Name ([field Type] ...))`")),
            Some(("enum:", [name, variants @ ..])) => self.declare_enum(form, name, variants)?,
            _ => {}
        }
        Ok(())
    }

    fn declare_enum(&mut self, form: &SExpr, name: &SExpr, variants: &[SExpr]) -> Lowered<()> {
        let name = name.name("a type name")?;
        self.type_names.insert(name.clone());
        let (symbols, variants) = match variants.split_first() {
            Some((SExpr { kind: SExprKind::Keyword(keyword), span }, rest)) => {
                if keyword != "symbols" {
                    return Err(Problem { message: format!("unsupported enum modifier `#:{keyword}`"), span: *span });
                }
                (true, rest)
            }
            _ => (false, variants),
        };
        if variants.is_empty() {
            return Err(form.problem("an enum needs a variant"));
        }
        let predicate = self.add_global(&format!("{name}?"), form.span)?;
        let mut declared = Vec::with_capacity(variants.len());
        for variant in variants {
            let (variant_name, fields) = match variant.call() {
                Some((variant_name, fields)) if !symbols => (variant_name.to_string(), Self::fields(fields)?),
                _ => (variant.name("a variant")?, Vec::new()),
            };
            let mut maker = None;
            let mut predicate = None;
            if !symbols {
                let full = format!("{name}:{variant_name}");
                maker = Some(self.add_global(&full, variant.span)?);
                predicate = Some(self.add_global(&format!("{full}?"), variant.span)?);
                self.type_names.insert(full);
            }
            declared.push(VariantDecl { name: variant_name, fields, maker, predicate, span: variant.span });
        }
        self.module.types.push(TypeDecl::Enum { name, symbols, variants: declared, predicate, imported: false, span: form.span });
        Ok(())
    }

    fn fields(forms: &[SExpr]) -> Lowered<Vec<FieldDecl>> {
        let mut fields = Vec::with_capacity(forms.len());
        for form in forms {
            let (name, ty, mutable) = match form.items() {
                Some([name, ty]) => (name, ty, false),
                Some([name, ty, SExpr { kind: SExprKind::Keyword(keyword), .. }]) if keyword == "mutable" => (name, ty, true),
                _ => return Err(form.problem("expected `[field Type]` or `[field Type #:mutable]`")),
            };
            fields.push(FieldDecl { name: name.name("a field name")?, ty: TypeExpr::read(ty)?, mutable, span: form.span });
        }
        Ok(fields)
    }

    fn item(&mut self, form: &SExpr) -> Lowered<()> {
        let span = form.span;
        match form.call() {
            Some(("rg/typed", [])) | Some(("struct:" | "enum:" | "declare" | "require", _)) => {}
            Some(("host-declare", [name, arity @ ..])) => {
                let Some(Name::Global(global)) = self.find(&name.name("a name")?) else { return Ok(()) };
                let arity = match arity {
                    [] => None,
                    [SExpr { kind: SExprKind::Int(count), .. }] => usize::try_from(*count).ok(),
                    [other, ..] => return Err(other.problem("expected the number of arguments")),
                };
                self.module.items.push(Item::Host { global, arity, span });
            }
            Some(("export" | "provide", names)) => {
                for name in names {
                    // `(all-defined-out)` and the like name nothing by themselves.
                    if let Some(text) = name.symbol()
                        && !self.macros.contains(text)
                    {
                        let global = self.globals.get(text).copied().ok_or_else(|| text.to_string());
                        self.module.items.push(Item::Export { global, span: name.span });
                    }
                }
            }
            Some((head @ ("define" | "define:"), [target, rest @ ..])) => {
                let name = Self::defined_name(target)?.name("a name")?;
                let Some(Name::Global(global)) = self.find(&name) else { return Ok(()) };
                let declared = self.declared.remove(&name).map(|(ty, _)| ty);
                if head == "define" && !self.all_typed && declared.is_none() {
                    let mut scan = Scan::new(self);
                    scan.definition(target, rest);
                    let uses = scan.finish();
                    self.module.items.push(Item::Untyped { global, arity: Self::arity(target, rest), uses, span });
                } else {
                    let (ty, value) = self.typed_value(form, target, rest)?;
                    self.module.items.push(Item::Define { global, ty: declared.or(ty), value, span });
                }
            }
            Some(("define-syntax" | "define-syntax-rule" | "define-for-syntax" | "begin-for-syntax" | "provide-for-syntax", _)) => {}
            _ => {
                let mut scan = Scan::new(self);
                scan.form(form);
                let uses = scan.finish();
                let term = self.term(form);
                self.module.items.push(Item::Expr { uses, term, span });
            }
        }
        Ok(())
    }

    /// Returns the arity of the procedure that an untyped definition binds, if it is one.
    fn arity(target: &SExpr, rest: &[SExpr]) -> Option<Arity> {
        let (params, tail) = match (&target.kind, rest) {
            (SExprKind::List(_, items, tail), _) if items[0].symbol().is_some() => (&items[1..], tail.is_some()),
            (SExprKind::Symbol(_), [value]) => match &value.items()?.split_first()? {
                (head, [params, ..]) if matches!(head.symbol(), Some("lambda" | "λ")) => match &params.kind {
                    SExprKind::List(_, items, tail) => (items.as_slice(), tail.is_some()),
                    _ => (&[][..], true),
                },
                _ => return None,
            },
            _ => return None,
        };
        let optional = params.iter().filter(|param| param.items().is_some()).count();
        Some(Arity { required: params.len() - optional, optional, rest: tail })
    }

    /// Returns the type and the value of a typed definition.
    fn typed_value(&mut self, form: &SExpr, target: &SExpr, rest: &[SExpr]) -> Lowered<(Option<TypeExpr>, TermId)> {
        match (&target.kind, rest) {
            (SExprKind::Symbol(_), [value]) => Ok((None, self.term(value)?)),
            (SExprKind::Symbol(_), [ty, value]) => Ok((Some(TypeExpr::read(ty)?), self.term(value)?)),
            (SExprKind::List(Shape::Square, items, None), [value]) if items.len() == 2 => {
                Ok((Some(TypeExpr::read(&items[1])?), self.term(value)?))
            }
            (SExprKind::List(Shape::Round, items, tail), _) if items[0].symbol().is_some() => {
                let lambda = self.lambda(form, &items[1..], tail.as_deref(), rest, true)?;
                Ok((None, self.module.add(Term::Lambda(lambda), form.span)))
            }
            _ => Err(form.problem("expected `(define: (name [param Type] ...) -> Type body ...)` or `(define: [name Type] value)`")),
        }
    }

    /// Returns the type variables of `(f [a b] [x a] ..)`: symbols in brackets of which none but the first can be a type.
    fn type_vars(&self, params: &[SExpr]) -> Option<Vec<String>> {
        let first = params.first()?;
        if !first.is_square() {
            return None;
        }
        let mut names = Vec::new();
        for item in first.items()? {
            let name = item.symbol()?;
            if !name.starts_with(|c: char| c.is_ascii_lowercase()) || name.ends_with('?') || (!names.is_empty() && self.type_names.contains(name)) {
                return None;
            }
            names.push(name.to_string());
        }
        if names.is_empty() {
            None
        } else {
            Some(names)
        }
    }

    fn lambda(&mut self, form: &SExpr, params: &[SExpr], rest: Option<&SExpr>, body: &[SExpr], can_be_generic: bool) -> Lowered<Lambda> {
        let type_vars = if can_be_generic {
            self.type_vars(params)
        } else {
            None
        };
        let params = if type_vars.is_some() {
            &params[1..]
        } else {
            params
        };
        let (ret, body) = match body {
            [arrow, ret, body @ ..] if arrow.symbol() == Some("->") => (Some(TypeExpr::read(ret)?), body),
            _ => (None, body),
        };
        self.scopes.push(HashMap::new());
        let mut lowered = Vec::with_capacity(params.len());
        for param in params {
            let default = match param.items() {
                Some([_, _, default]) => Some(self.term(default)?),
                _ => None,
            };
            if default.is_none() && lowered.last().is_some_and(|last: &Param| last.default.is_some()) {
                return Err(param.problem("a required parameter cannot follow an optional one"));
            }
            lowered.push(self.param(param, default)?);
        }
        let rest = match rest {
            Some(rest) => Some(self.param(rest, None)?),
            None => None,
        };
        let body = self.body(form, body)?;
        self.scopes.pop();
        Ok(Lambda { type_vars: type_vars.unwrap_or_default(), params: lowered, rest, ret, body })
    }

    fn param(&mut self, form: &SExpr, default: Option<TermId>) -> Lowered<Param> {
        let (name, ty) = match form.items() {
            Some([name, ty] | [name, ty, _]) => (name, Some(TypeExpr::read(ty)?)),
            Some(_) => return Err(form.problem("expected `[name Type]`")),
            None => (form, None),
        };
        let var = self.bind(&name.name("a parameter")?);
        Ok(Param { var, ty, default, span: form.span })
    }

    fn bind(&mut self, name: &str) -> VarId {
        let var = self.module.local(name);
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), var);
        }
        var
    }

    fn find(&self, name: &str) -> Option<Name> {
        for scope in self.scopes.iter().rev() {
            if let Some(var) = scope.get(name) {
                return Some(Name::Local(*var));
            }
        }
        self.globals.get(name).copied().map(Name::Global)
    }

    fn call_builtin(&mut self, name: &str, args: Vec<TermId>, span: Span) -> Lowered<TermId> {
        if !self.definitions.has_procedure(name) {
            return Err(Problem { message: format!("no definition file has `{name}`"), span });
        }
        let callee = self.module.add(Term::Builtin(name.to_string()), span);
        Ok(self.module.add(Term::Call(callee, args), span))
    }

    fn literal(&mut self, literal: Literal, span: Span) -> TermId {
        self.module.add(Term::Literal(literal), span)
    }

    fn variable(&mut self, name: &str, span: Span) -> Lowered<TermId> {
        let term = match self.find(name) {
            Some(Name::Local(var)) => Term::Local(var),
            Some(Name::Global(global)) => Term::Global(global),
            None if self.definitions.has_procedure(name) => Term::Builtin(name.to_string()),
            None => match name.rsplit_once('.') {
                Some((table, key)) if name.split('.').all(|part| !part.is_empty()) => {
                    let table = self.variable(table, span)?;
                    let key = self.literal(Literal::Symbol(key.to_string()), span);
                    return self.call_builtin("table-ref", vec![table, key], span);
                }
                _ => return Err(Problem { message: format!("unbound variable `{name}`"), span }),
            },
        };
        Ok(self.module.add(term, span))
    }

    fn terms(&mut self, forms: &[SExpr]) -> Lowered<Vec<TermId>> {
        let mut terms = Vec::with_capacity(forms.len());
        for form in forms {
            terms.push(self.term(form)?);
        }
        Ok(terms)
    }

    fn sequence(&mut self, form: &SExpr, forms: &[SExpr]) -> Lowered<TermId> {
        let terms = self.terms(forms)?;
        match terms.as_slice() {
            [] => Err(form.problem("expected a body")),
            [only] => Ok(*only),
            _ => Ok(self.module.add(Term::Sequence(terms), form.span)),
        }
    }

    /// Lowers a body, whose definitions see each other as in `letrec*`.
    fn body(&mut self, form: &SExpr, forms: &[SExpr]) -> Lowered<TermId> {
        let mut last_definition = None;
        for (index, inner) in forms.iter().enumerate() {
            if matches!(inner.call(), Some(("define" | "define:", [_, ..]))) {
                last_definition = Some(index);
            }
        }
        let Some(last_definition) = last_definition else {
            return self.sequence(form, forms);
        };
        self.scopes.push(HashMap::new());
        let (head, tail) = forms.split_at(last_definition + 1);
        let mut vars = Vec::with_capacity(head.len());
        for inner in head {
            let name = match inner.call() {
                Some(("define" | "define:", [target, ..])) => Self::defined_name(target)?.name("a name")?,
                _ => "_".to_string(),
            };
            vars.push(self.bind(&name));
        }
        let mut bindings = Vec::with_capacity(head.len());
        for (inner, var) in head.iter().zip(vars) {
            let (ty, value) = match inner.call() {
                Some(("define" | "define:", [target, rest @ ..])) => self.typed_value(inner, target, rest)?,
                _ => {
                    // The value of an expression between definitions is dropped.
                    let term = self.term(inner)?;
                    let void = self.literal(Literal::Void, inner.span);
                    (None, self.module.add(Term::Sequence(vec![term, void]), inner.span))
                }
            };
            bindings.push(Binding { var, ty, value });
        }
        let body = self.sequence(form, tail)?;
        self.scopes.pop();
        Ok(self.module.letrec(bindings, body, form.span))
    }

    fn quoted(&mut self, form: &SExpr) -> TermId {
        let literal = match &form.kind {
            SExprKind::Int(value) => Literal::Int(*value),
            SExprKind::BigInt(digits) => Literal::BigInt(digits.clone()),
            SExprKind::Float(value) => Literal::Float(*value),
            SExprKind::Number(text) => Literal::Number(text.clone()),
            SExprKind::Bool(value) => Literal::Bool(*value),
            SExprKind::Char(character) => Literal::Char(*character),
            SExprKind::String(text) => Literal::String(text.clone()),
            SExprKind::Symbol(name) => Literal::Symbol(name.clone()),
            SExprKind::Keyword(name) => Literal::Keyword(name.clone()),
            SExprKind::Nil => Literal::Nil,
            SExprKind::None => Literal::None,
            SExprKind::Vector => Literal::Vector,
            SExprKind::Interpolated(_) | SExprKind::List(Shape::Curly, ..) => Literal::Data,
            SExprKind::List(_, items, None) if items.is_empty() => Literal::Null,
            SExprKind::List(_, items, tail) => {
                let mut quoted = Vec::with_capacity(items.len());
                for item in items {
                    quoted.push(self.quoted(item));
                }
                let tail = tail.as_ref().map(|tail| self.quoted(tail));
                return self.module.add(Term::Quoted(quoted, tail), form.span);
            }
        };
        self.literal(literal, form.span)
    }

    fn quasiquoted(&mut self, form: &SExpr) -> Lowered<TermId> {
        if let Some(("unquote", [inner])) = form.call() {
            return self.term(inner);
        }
        let SExprKind::List(_, items, tail) = &form.kind else {
            return Ok(self.quoted(form));
        };
        let mut result = match tail {
            Some(tail) => self.quasiquoted(tail)?,
            None => self.literal(Literal::Null, form.span),
        };
        for item in items.iter().rev() {
            result = if let Some(("unquote-splicing", [spliced])) = item.call() {
                let spliced = self.term(spliced)?;
                self.call_builtin("append", vec![spliced, result], item.span)?
            } else {
                let first = self.quasiquoted(item)?;
                self.call_builtin("cons", vec![first, result], item.span)?
            };
        }
        Ok(result)
    }

    fn term(&mut self, form: &SExpr) -> Lowered<TermId> {
        let span = form.span;
        match &form.kind {
            SExprKind::Symbol(name) => self.variable(name, span),
            SExprKind::List(Shape::Curly, items, None) => {
                let items = self.terms(items)?;
                self.call_builtin("table", items, span)
            }
            SExprKind::Interpolated(parts) => {
                let mut strings = Vec::with_capacity(parts.len());
                for part in parts {
                    let value = self.term(part)?;
                    strings.push(self.call_builtin("to-string", vec![value], part.span)?);
                }
                self.call_builtin("string-append", strings, span)
            }
            SExprKind::List(_, items, tail) => {
                let ([head, args @ ..], None) = (items.as_slice(), tail) else {
                    return Err(form.problem("expected an expression"));
                };
                if let Some(name) = head.symbol()
                    && self.find(name).is_none()
                    && let Some(term) = self.core_form(form, name, args)?
                {
                    return Ok(term);
                }
                let callee = self.term(head)?;
                let args = self.terms(args)?;
                Ok(self.module.add(Term::Call(callee, args), span))
            }
            _ => Ok(self.quoted(form)),
        }
    }

    fn if_term(&mut self, test: TermId, then: TermId, other: TermId, span: Span) -> TermId {
        self.module.add(Term::If { test, then, other }, span)
    }

    /// Makes `(let ((t value)) (if t t other))`. `other` is lowered already, so `t` cannot hide a name of it.
    fn value_or(&mut self, value: TermId, other: TermId, span: Span) -> TermId {
        let (var, [test, kept]) = self.hidden_variable(span);
        let body = self.if_term(test, kept, other, span);
        self.module.add(Term::Let(vec![Binding { var, ty: None, value }], body), span)
    }

    /// Returns a variable that no name means, and two terms that read it.
    fn hidden_variable(&mut self, span: Span) -> (VarId, [TermId; 2]) {
        let var = self.module.local("t");
        self.module.vars[var.0 as usize].hidden = true;
        (var, [(); 2].map(|()| self.module.add(Term::Local(var), span)))
    }

    /// Makes `(let ((t value)) (if t then t))`, as the expander does.
    fn value_and(&mut self, value: TermId, then: TermId, span: Span) -> TermId {
        let (var, [test, kept]) = self.hidden_variable(span);
        let body = self.if_term(test, then, kept, span);
        self.module.add(Term::Let(vec![Binding { var, ty: None, value }], body), span)
    }

    /// Lowers a form that starts with the keyword `name`, or returns `None` if it is no keyword.
    fn core_form(&mut self, form: &SExpr, name: &str, args: &[SExpr]) -> Lowered<Option<TermId>> {
        let span = form.span;
        let term = match (name, args) {
            ("quote", [datum]) => return Ok(Some(self.quoted(datum))),
            ("quasiquote", [datum]) => return self.quasiquoted(datum).map(Some),
            ("begin", body) => return self.sequence(form, body).map(Some),
            ("if", [test, then, other @ ..]) if other.len() < 2 => {
                let test = self.term(test)?;
                let then = self.term(then)?;
                let other = match other {
                    [other] => self.term(other)?,
                    _ => self.literal(Literal::Void, span),
                };
                Term::If { test, then, other }
            }
            ("when" | "unless", [test, body @ ..]) => {
                let test = self.term(test)?;
                let body = self.sequence(form, body)?;
                let void = self.literal(Literal::Void, span);
                if name == "when" {
                    Term::If { test, then: body, other: void }
                } else {
                    Term::If { test, then: void, other: body }
                }
            }
            ("cond", clauses) => {
                let otherwise = self.literal(Literal::Void, span);
                return self.cond(clauses, otherwise).map(Some);
            }
            ("case", [value, clauses @ ..]) => return self.case(value, clauses, span).map(Some),
            ("and", []) => Term::Literal(Literal::Bool(true)),
            ("or", []) => Term::Literal(Literal::Bool(false)),
            ("and", [tests @ .., last]) => {
                let mut result = self.term(last)?;
                for test in tests.iter().rev() {
                    let value = self.term(test)?;
                    result = self.value_and(value, result, span);
                }
                return Ok(Some(result));
            }
            ("or", [tests @ .., last]) => {
                let mut result = self.term(last)?;
                for test in tests.iter().rev() {
                    let value = self.term(test)?;
                    result = self.value_or(value, result, test.span);
                }
                return Ok(Some(result));
            }
            ("let", [loop_name, bindings, body @ ..]) if loop_name.symbol().is_some() => return self.named_let(form, loop_name, bindings, body).map(Some),
            ("let", [bindings, body @ ..]) => {
                let mut values = Vec::new();
                for binding in bindings.list("the bindings")? {
                    values.push(self.binding(binding)?);
                }
                self.scopes.push(HashMap::new());
                let mut lowered = Vec::with_capacity(values.len());
                for (name, ty, value) in values {
                    lowered.push(Binding { var: self.bind(&name), ty, value });
                }
                let body = self.body(form, body)?;
                self.scopes.pop();
                Term::Let(lowered, body)
            }
            ("let*", [bindings, body @ ..]) => {
                let bindings = bindings.list("the bindings")?;
                let mut lowered = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    let (name, ty, value) = self.binding(binding)?;
                    self.scopes.push(HashMap::new());
                    lowered.push(Binding { var: self.bind(&name), ty, value });
                }
                let mut result = self.body(form, body)?;
                for binding in lowered.into_iter().rev() {
                    self.scopes.pop();
                    result = self.module.add(Term::Let(vec![binding], result), span);
                }
                return Ok(Some(result));
            }
            ("letrec" | "letrec*", [bindings, body @ ..]) => {
                let bindings = bindings.list("the bindings")?;
                self.scopes.push(HashMap::new());
                let mut vars = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    let target = binding.items().and_then(<[SExpr]>::first).ok_or_else(|| binding.problem("expected `(name value)`"))?;
                    vars.push(self.bind(&Self::defined_name(target)?.name("a name")?));
                }
                let mut lowered = Vec::with_capacity(bindings.len());
                for (binding, var) in bindings.iter().zip(vars) {
                    let (_, ty, value) = self.binding(binding)?;
                    lowered.push(Binding { var, ty, value });
                }
                let body = self.body(form, body)?;
                self.scopes.pop();
                return Ok(Some(self.module.letrec(lowered, body, form.span)));
            }
            ("let-values", [clauses, body @ ..]) => return self.let_values(form, clauses, body).map(Some),
            ("set!", [target, value]) => {
                let value = self.term(value)?;
                let name = target.name("a variable")?;
                match self.find(&name) {
                    Some(Name::Local(var)) => {
                        self.module.vars[var.0 as usize].assigned = true;
                        Term::SetLocal(var, value)
                    }
                    Some(Name::Global(global)) => {
                        self.module.globals[global.0 as usize].assigned = true;
                        Term::SetGlobal(global, value)
                    }
                    None => match name.rsplit_once('.') {
                        Some((table, key)) => {
                            let table = self.variable(table, target.span)?;
                            let key = self.literal(Literal::Symbol(key.to_string()), target.span);
                            return self.call_builtin("table-set!", vec![table, key, value], span).map(Some);
                        }
                        None => return Err(target.problem(&format!("unbound variable `{name}`"))),
                    },
                }
            }
            ("lambda" | "λ" | "typed-lambda", [params, body @ ..]) => match &params.kind {
                SExprKind::List(_, items, tail) => Term::Lambda(self.lambda(form, items, tail.as_deref(), body, false)?),
                _ => Term::Lambda(self.lambda(form, &[], Some(params), body, false)?),
            },
            ("case-lambda", clauses) => {
                let mut lowered = Vec::with_capacity(clauses.len());
                for clause in clauses {
                    let [params, body @ ..] = clause.list("a clause")? else { return Err(clause.problem("expected a clause")) };
                    lowered.push(match &params.kind {
                        SExprKind::List(_, items, tail) => self.lambda(clause, items, tail.as_deref(), body, false)?,
                        _ => self.lambda(clause, &[], Some(params), body, false)?,
                    });
                }
                Term::CaseLambda(lowered)
            }
            ("inst", [callee, args @ ..]) if !args.is_empty() => {
                let callee = self.term(callee)?;
                let mut types = Vec::with_capacity(args.len());
                for arg in args {
                    types.push(TypeExpr::read(arg)?);
                }
                Term::Inst(callee, types)
            }
            ("the", [ty, value]) => Term::The(TypeExpr::read(ty)?, self.term(value)?),
            ("assert-type", [ty, value]) => Term::Assert(TypeExpr::read(ty)?, self.term(value)?),
            ("match", [value, arms @ ..]) => {
                let value = self.term(value)?;
                let mut lowered = Vec::with_capacity(arms.len());
                for arm in arms {
                    let [pattern, body @ ..] = arm.list("an arm `[pattern body ...]`")? else { return Err(arm.problem("expected an arm")) };
                    self.scopes.push(HashMap::new());
                    let pattern = self.pattern(pattern)?;
                    let body = self.body(arm, body)?;
                    self.scopes.pop();
                    lowered.push(MatchArm { pattern, body, span: arm.span });
                }
                Term::Match { value, arms: lowered }
            }
            // The effects are worked out first, as by the macro of the library.
            ("handle", [body, arms @ ..]) => {
                let body = self.term(body)?;
                let mut lowered = Vec::with_capacity(arms.len());
                let mut effects = Vec::with_capacity(arms.len());
                for arm in arms {
                    let [head, arm_body @ ..] = arm.list("an arm `[(effect value k) body ...]`")? else {
                        return Err(arm.problem("expected an arm"));
                    };
                    let [effect, value, resume] = head.list("`(effect value k)`")? else { return Err(head.problem("expected `(effect value k)`")) };
                    let var = self.module.local(effect.symbol().unwrap_or("this effect"));
                    effects.push(Binding { var, ty: None, value: self.term(effect)? });
                    let effect = self.module.add(Term::Local(var), effect.span);
                    self.scopes.push(HashMap::new());
                    let value = self.bind(&value.name("a variable")?);
                    let resume = self.bind(&resume.name("a variable")?);
                    let body = self.body(arm, arm_body)?;
                    self.scopes.pop();
                    lowered.push(HandleArm { effect, value, resume, body, span: arm.span });
                }
                let handle = self.module.add(Term::Handle { body, arms: lowered }, span);
                if effects.is_empty() {
                    return Ok(Some(handle));
                }
                Term::Let(effects, handle)
            }
            ("rg/guard" | "guard", [spec, body @ ..]) => {
                let [var, clauses @ ..] = spec.list("`(name handler)`")? else { return Err(spec.problem("expected `(name handler)`")) };
                self.scopes.push(HashMap::new());
                let var = self.bind(&var.name("a variable")?);
                let handler = if name == "rg/guard" {
                    self.sequence(spec, clauses)?
                } else {
                    let raised = self.module.add(Term::Local(var), spec.span);
                    let again = self.call_builtin("raise", vec![raised], spec.span)?;
                    self.cond(clauses, again)?
                };
                self.scopes.pop();
                self.scopes.push(HashMap::new());
                let body = self.body(form, body)?;
                self.scopes.pop();
                Term::Guard { var, handler, body }
            }
            (
                "quote" | "quasiquote" | "if" | "when" | "unless" | "case" | "let" | "let*" | "letrec" | "letrec*" | "let-values" | "set!" | "lambda" | "λ"
                | "typed-lambda" | "inst" | "the" | "assert-type" | "match" | "handle" | "rg/guard" | "guard" | "define"
                | "define:",
                _,
            ) => return Err(form.problem(&format!("malformed `{name}`"))),
            _ => return Ok(None),
        };
        Ok(Some(self.module.add(term, span)))
    }

    fn binding(&mut self, form: &SExpr) -> Lowered<(String, Option<TypeExpr>, TermId)> {
        let [target, value] = form.list("`(name value)`")? else { return Err(form.problem("expected `(name value)`")) };
        let (name, ty) = match target.items() {
            Some([name, ty]) => (name, Some(TypeExpr::read(ty)?)),
            Some(_) => return Err(target.problem("expected `[name Type]`")),
            None => (target, None),
        };
        Ok((name.name("a variable")?, ty, self.term(value)?))
    }

    fn named_let(&mut self, form: &SExpr, loop_name: &SExpr, bindings: &SExpr, body: &[SExpr]) -> Lowered<TermId> {
        let mut values = Vec::new();
        for binding in bindings.list("the bindings")? {
            values.push(self.binding(binding)?);
        }
        self.scopes.push(HashMap::new());
        let name = self.bind(&loop_name.name("a name")?);
        self.scopes.push(HashMap::new());
        let mut lowered = Vec::with_capacity(values.len());
        for (name, ty, value) in values {
            lowered.push(Binding { var: self.bind(&name), ty, value });
        }
        let body = self.body(form, body)?;
        self.scopes.pop();
        self.scopes.pop();
        Ok(self.module.add(Term::Loop { name, bindings: lowered, body }, form.span))
    }

    fn let_values(&mut self, form: &SExpr, clauses: &SExpr, body: &[SExpr]) -> Lowered<TermId> {
        let mut values = Vec::new();
        for clause in clauses.list("the clauses")? {
            let [vars, value] = clause.list("`((name ...) value)`")? else { return Err(clause.problem("expected `((name ...) value)`")) };
            values.push((vars.list("the variables")?, self.term(value)?));
        }
        self.scopes.push(HashMap::new());
        let mut bound = Vec::with_capacity(values.len());
        for (names, value) in values {
            let mut vars = Vec::with_capacity(names.len());
            for name in names {
                vars.push(self.bind(&name.name("a variable")?));
            }
            bound.push((vars, value));
        }
        let mut result = self.body(form, body)?;
        self.scopes.pop();
        for (vars, values) in bound.into_iter().rev() {
            result = self.module.add(Term::Receive { vars, values, body: result }, form.span);
        }
        Ok(result)
    }

    /// Lowers the clauses of a `cond`. `otherwise` is its value if no test is true.
    fn cond(&mut self, clauses: &[SExpr], otherwise: TermId) -> Lowered<TermId> {
        let mut result = otherwise;
        for (index, clause) in clauses.iter().enumerate().rev() {
            let span = clause.span;
            result = match clause.list("a clause")? {
                [head, body @ ..] if head.symbol() == Some("else") && self.find("else").is_none() => {
                    if index + 1 != clauses.len() {
                        return Err(clause.problem("`else` must be the last clause"));
                    }
                    self.sequence(clause, body)?
                }
                [test] => {
                    let value = self.term(test)?;
                    self.value_or(value, result, span)
                }
                [test, arrow, receiver] if arrow.symbol() == Some("=>") => {
                    let value = self.term(test)?;
                    let receiver = self.term(receiver)?;
                    let var = self.module.local("t");
                    let test = self.module.add(Term::Local(var), span);
                    let arg = self.module.add(Term::Local(var), span);
                    let then = self.module.add(Term::Call(receiver, vec![arg]), span);
                    let body = self.if_term(test, then, result, span);
                    self.module.add(Term::Let(vec![Binding { var, ty: None, value }], body), span)
                }
                [test, body @ ..] => {
                    let test = self.term(test)?;
                    let then = self.body(clause, body)?;
                    self.if_term(test, then, result, span)
                }
                [] => return Err(clause.problem("expected a clause")),
            };
        }
        Ok(result)
    }

    fn case(&mut self, value: &SExpr, clauses: &[SExpr], span: Span) -> Lowered<TermId> {
        let value = self.term(value)?;
        let var = self.module.local("t");
        let mut result = self.literal(Literal::Void, span);
        for clause in clauses.iter().rev() {
            let [keys, body @ ..] = clause.list("a clause")? else { return Err(clause.problem("expected a clause")) };
            let then = self.sequence(clause, body)?;
            if keys.symbol() == Some("else") {
                result = then;
                continue;
            }
            let key = self.module.add(Term::Local(var), clause.span);
            let keys = self.quoted(keys);
            let test = self.call_builtin("memv", vec![key, keys], clause.span)?;
            result = self.if_term(test, then, result, clause.span);
        }
        Ok(self.module.add(Term::Let(vec![Binding { var, ty: None, value }], result), span))
    }

    fn pattern(&mut self, form: &SExpr) -> Lowered<Pattern> {
        if let Some(("quote", [symbol])) = form.call() {
            return Ok(Pattern::Symbol(symbol.name("a symbol")?));
        }
        let (name, args) = match (form.symbol(), form.call()) {
            (Some("_"), _) => return Ok(Pattern::Wildcard),
            (Some(name), _) => (name, &[][..]),
            (None, Some(call)) => call,
            (None, None) => return Err(form.problem("expected a pattern")),
        };
        if !self.type_names.contains(name) {
            return Err(form.problem(&format!("`{name}` is not a variant")));
        }
        let mut vars = Vec::with_capacity(args.len());
        for arg in args {
            let field = arg.name("a variable")?;
            if field == "_" {
                vars.push(None);
            } else {
                vars.push(Some(self.bind(&field)));
            }
        }
        Ok(Pattern::Variant(name.to_string(), vars))
    }
}

/// Finds the module variables that untyped code uses. It knows the forms that bind names, and takes any other form for a call.
struct Scan<'f, 'a> {
    front: &'f mut Front<'a>,
    scopes: Vec<HashSet<String>>,
    uses: Vec<Use>,
}

impl<'f, 'a> Scan<'f, 'a> {
    fn new(front: &'f mut Front<'a>) -> Self {
        Self { front, scopes: Vec::new(), uses: Vec::new() }
    }

    fn finish(self) -> Vec<Use> {
        self.uses
    }

    fn is_local(&self, name: &str) -> bool {
        self.scopes.iter().any(|scope| scope.contains(name))
    }

    /// Adds all symbols of `form` to the innermost scope.
    fn bind_all(&mut self, form: &SExpr) {
        match &form.kind {
            SExprKind::Symbol(name) => {
                if let Some(scope) = self.scopes.last_mut() {
                    scope.insert(name.clone());
                }
            }
            SExprKind::List(_, items, tail) => {
                for item in items.iter().chain(tail.as_deref()) {
                    self.bind_all(item);
                }
            }
            _ => {}
        }
    }

    /// Binds parameters, of which `[name default]` has an expression.
    fn params(&mut self, form: &SExpr) {
        let SExprKind::List(_, items, tail) = &form.kind else {
            self.bind_all(form);
            return;
        };
        for item in items {
            match item.items() {
                Some([name, default @ ..]) => {
                    self.forms(default);
                    self.bind_all(name);
                }
                _ => self.bind_all(item),
            }
        }
        if let Some(tail) = tail {
            self.bind_all(tail);
        }
    }

    fn variable(&mut self, name: &str, span: Span, writes: bool) {
        if self.is_local(name) {
            return;
        }
        if let Some(&global) = self.front.globals.get(name) {
            self.uses.push(Use { global, span, writes });
            if writes {
                self.front.module.globals[global.0 as usize].assigned = true;
            }
        } else if let Some((table, _)) = name.rsplit_once('.') {
            // Writing a field reads the variable that holds the table.
            self.variable(table, span, false);
        }
    }

    fn definition(&mut self, target: &SExpr, rest: &[SExpr]) {
        self.scopes.push(HashSet::new());
        let mut target = target;
        while let SExprKind::List(_, items, tail) = &target.kind {
            let params = SExpr { kind: SExprKind::List(Shape::Round, items[1..].to_vec(), tail.clone()), span: target.span };
            self.params(&params);
            target = &items[0];
        }
        self.body(rest);
        self.scopes.pop();
    }

    fn body(&mut self, forms: &[SExpr]) {
        self.scopes.push(HashSet::new());
        for form in forms {
            if let Some(("define" | "define:" | "define-values" | "define-syntax" | "define-syntax-rule", [target, ..])) = form.call() {
                match Front::defined_name(target) {
                    Ok(name) => self.bind_all(name),
                    Err(_) => self.bind_all(target),
                }
            }
        }
        self.forms(forms);
        self.scopes.pop();
    }

    fn forms(&mut self, forms: &[SExpr]) {
        for form in forms {
            self.form(form);
        }
    }

    fn quasiquoted(&mut self, form: &SExpr) {
        if let Some(("unquote" | "unquote-splicing", [inner])) = form.call() {
            self.form(inner);
        } else if let SExprKind::List(_, items, tail) = &form.kind {
            for item in items.iter().chain(tail.as_deref()) {
                self.quasiquoted(item);
            }
        }
    }

    fn form(&mut self, form: &SExpr) {
        match &form.kind {
            SExprKind::Symbol(name) => self.variable(name, form.span, false),
            SExprKind::Interpolated(parts) => self.forms(parts),
            SExprKind::List(_, items, tail) => {
                match form.call() {
                    Some((head, args)) if !self.is_local(head) && !self.front.globals.contains_key(head) => self.keyword(head, args),
                    _ => self.forms(items),
                }
                if let Some(tail) = tail {
                    self.form(tail);
                }
            }
            _ => {}
        }
    }

    fn keyword(&mut self, head: &str, args: &[SExpr]) {
        self.scopes.push(HashSet::new());
        match (head, args) {
            ("quote" | "syntax" | "quasisyntax" | "define-syntax" | "define-syntax-rule" | "let-syntax" | "letrec-syntax" | "syntax-case", _) => {}
            ("quasiquote", [datum]) => self.quasiquoted(datum),
            ("define" | "define:", [target, rest @ ..]) => self.definition(target, rest),
            ("lambda" | "λ" | "typed-lambda", [params, body @ ..]) => {
                self.params(params);
                self.body(body);
            }
            ("case-lambda", clauses) => {
                for clause in clauses {
                    if let Some([params, body @ ..]) = clause.items() {
                        self.scopes.push(HashSet::new());
                        self.params(params);
                        self.body(body);
                        self.scopes.pop();
                    }
                }
            }
            ("let", [name, bindings, body @ ..]) if name.symbol().is_some() => {
                self.bind_values("let", bindings);
                self.bind_all(name);
                self.body(body);
            }
            ("let" | "let*" | "letrec" | "letrec*" | "let-values" | "let*-values", [bindings, body @ ..]) => {
                self.bind_values(head, bindings);
                self.body(body);
            }
            ("rg/guard" | "guard", [spec, body @ ..]) => {
                self.body(body);
                if let Some([name, clauses @ ..]) = spec.items() {
                    self.bind_all(name);
                    self.forms(clauses);
                }
            }
            ("match", [value, arms @ ..]) => {
                self.form(value);
                for arm in arms {
                    if let Some([pattern, body @ ..]) = arm.items() {
                        self.scopes.push(HashSet::new());
                        self.bind_all(pattern);
                        self.body(body);
                        self.scopes.pop();
                    }
                }
            }
            ("set!", [target, value]) => {
                if let Some(name) = target.symbol() {
                    self.variable(name, target.span, true);
                }
                self.form(value);
            }
            _ => self.forms(args),
        }
        self.scopes.pop();
    }

    /// Reads the values of the bindings of `head`, and binds their names where they are visible.
    fn bind_values(&mut self, head: &str, bindings: &SExpr) {
        let Some(bindings) = bindings.items() else { return };
        if head.starts_with("letrec") {
            self.bind_names(bindings);
        }
        for binding in bindings {
            if let Some([names, values @ ..]) = binding.items() {
                self.forms(values);
                if head.starts_with("let*") {
                    self.bind_all(names);
                }
            }
        }
        self.bind_names(bindings);
    }

    fn bind_names(&mut self, bindings: &[SExpr]) {
        for binding in bindings {
            if let Some([names, ..]) = binding.items() {
                self.bind_all(names);
            }
        }
    }
}
