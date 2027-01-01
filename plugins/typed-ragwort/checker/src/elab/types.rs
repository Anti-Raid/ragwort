//! Types as they are written, and how they are shown in messages.

use ragwort_typekernel::{Base, Count, Entry, Level, Mode, Term, TermId};

use super::clauses::Written;
use super::effects::KernelType;
use super::library::Params;
use super::terms::Code;
use crate::term::{SignatureExpr, TypeExpr, TypeExprKind};
use super::{DataForm, Definitions, Elab, Scope, TypeName};
use crate::sexpr::SExpr;
use crate::term::Span;

impl Definitions {
    pub(super) fn sort(&mut self) -> Elab<TermId> {
        Ok(self.kernel.store.sort(Level::Type(0))?)
    }

    /// Reads a type. It can mention the variables in `scope`.
    pub(super) fn ty(&mut self, scope: &Scope, form: &SExpr) -> Elab<TermId> {
        let result = self.type_form(scope, form);
        self.located(result, form.span)
    }

    fn type_form(&mut self, scope: &Scope, form: &SExpr) -> Elab<TermId> {
        if let Some(name) = form.symbol() {
            return self.named_type(scope, name, form.span);
        }
        let Some((head, rest)) = form.call() else {
            return Err(form.problem("expected a type").into());
        };
        match (head, rest) {
            // These have a part for each number of arguments, as in a program.
            ("->" | "case->", _) if head == "case->" || Params::has_sections(form) => {
                let ty = TypeExpr::read(form)?;
                self.written(scope, &ty)
            }
            ("->", [params, result]) => self.function_type(scope, params.list("the types of the parameters")?, result, Mode::Prog),
            ("=>", [params, result]) => self.function_type(scope, params.list("the types of the parameters")?, result, Mode::Total),
            ("forall", [vars, ty]) => self.generic_type(scope, vars.list("the type variables")?, ty),
            ("Nullable", [ty]) => {
                let inner = self.ty(scope, ty)?;
                self.nullable(scope, inner)
            }
            ("Record", fields) => {
                let (mut names, mut types) = (Vec::with_capacity(fields.len()), Vec::with_capacity(fields.len()));
                for field in fields {
                    let [name, ty] = field.list("`[name Type]`")? else { return Err(field.problem("expected `[name Type]`").into()) };
                    names.push(name.name("a name")?);
                    types.push(self.ty(scope, ty)?);
                }
                self.record_type(&names, &types, form.span)
            }
            ("Where", [param, test]) => {
                let [name, ty] = param.list("`[name Type]`")? else { return Err(param.problem("expected `[name Type]`").into()) };
                let ty = self.ty(scope, ty)?;
                let inside = self.extend(scope, &name.name("a name")?, Entry::plain(Count::Many, ty))?;
                let bool_type = self.add(Term::Base(Base::Bool))?;
                let test = self.check(&inside, Code::Form(test), bool_type)?;
                let test = self.finished(test.term, inside.depth, form.span)?;
                self.add(Term::Such(ty, test))
            }
            ("=", [left, right]) => {
                let left = self.infer(scope, Code::Form(left), None)?;
                let right = self.check(scope, Code::Form(right), left.ty)?;
                let left_term = self.finished(left.term, scope.depth, form.span)?;
                let ty = self.finished(left.ty, scope.depth, form.span)?;
                let right = self.finished(right.term, scope.depth, form.span)?;
                self.add(Term::Eq(ty, left_term, right))
            }
            _ => self.applied_type(scope, head, rest, form.span),
        }
    }

    pub(super) fn nullable(&mut self, scope: &Scope, inner: TermId) -> Elab<TermId> {
        let exposed = self.exposed(scope, inner)?;
        // These have `#nil` already, so it is the same type.
        if matches!(self.kernel.store.get(exposed), Term::Nullable(_) | Term::Base(Base::Any | Base::Nil)) {
            return Ok(inner);
        }
        self.add(Term::Nullable(inner))
    }

    fn named_type(&mut self, scope: &Scope, name: &str, span: Span) -> Elab<TermId> {
        if let Some(variable) = self.local(scope, name)? {
            return Ok(variable.term);
        }
        if name == "Type" {
            return self.sort();
        }
        if !self.types.contains_key(name)
            && let Some(inner) = name.strip_suffix('?')
            && self.types.contains_key(inner)
        {
            return Err(self.problem("nullable-suffix", &[("name", name.to_string()), ("type", inner.to_string())], span).into());
        }
        self.applied_type(scope, name, &[], span)
    }

    fn applied_type(&mut self, scope: &Scope, name: &str, arguments: &[SExpr], span: Span) -> Elab<TermId> {
        let Some(named) = self.types.get(name).copied() else {
            return Err(self.problem("unknown-type", &[("name", name.to_string())], span).into());
        };
        let (function, params) = match named {
            TypeName::Base(ty) => (ty, 0),
            TypeName::Data(data) => (self.add(Term::Data(data))?, self.data[data as usize].params),
            TypeName::Kernel(_) => (self.kernel.store.done(), KernelType::PARAMS),
            TypeName::Defined { level, params } => {
                let index = scope.depth - 1 - level;
                (self.kernel.store.var(index)?, params)
            }
        };
        if arguments.len() != params {
            let values = [("name", name.to_string()), ("expected", params.to_string()), ("count", arguments.len().to_string())];
            return Err(self.problem("type-arguments", &values, span).into());
        }
        if let (TypeName::Kernel(kind), [first, second]) = (named, arguments) {
            let (first, second) = (self.ty(scope, first)?, self.ty(scope, second)?);
            return self.kernel_type(kind, first, second);
        }
        if let TypeName::Data(_) = named {
            // All parameters are types. The kernel may not know the data type yet, in its own declaration.
            let mut list = Vec::with_capacity(params);
            for argument in arguments {
                list.push((Count::Erased, self.ty(scope, argument)?));
            }
            let list = self.argument_list(&list)?;
            return self.add(Term::App(Mode::Total, function, list));
        }
        if params == 0 {
            return Ok(function);
        }
        let mut ty = self.type_of_constant(scope, function)?;
        let mut list = Vec::with_capacity(params);
        for argument in arguments {
            let exposed = self.exposed(scope, ty)?;
            let Term::Pi(count, domain, rest) = self.kernel.store.get(exposed) else { break };
            let argument = if self.is_sort(scope, domain)? {
                self.ty(scope, argument)?
            } else {
                let value = self.check(scope, Code::Form(argument), domain)?;
                self.finished(value.term, scope.depth, span)?
            };
            list.push((count, argument));
            ty = self.kernel.store.inst(rest, argument)?;
        }
        let list = self.argument_list(&list)?;
        self.add(Term::App(Mode::Total, function, list))
    }

    pub(super) fn is_sort(&mut self, scope: &Scope, ty: TermId) -> Elab<bool> {
        let ty = self.exposed(scope, ty)?;
        Ok(matches!(self.kernel.store.get(ty), Term::Sort(Level::Type(_))))
    }

    /// Each parameter is a type, or `[name Type]` if later types mention it.
    fn function_type(&mut self, scope: &Scope, params: &[SExpr], result: &SExpr, mode: Mode) -> Elab<TermId> {
        let Some((param, rest)) = params.split_first() else {
            let result = self.result_form(scope, result)?;
            return self.add(Term::Ret(mode, result));
        };
        let (name, ty) = match param.items() {
            Some([name, ty]) if param.is_square() => (name.name("a name")?, ty),
            _ => (String::new(), param),
        };
        let domain = self.ty(scope, ty)?;
        let inside = self.extend(scope, &name, Entry::plain(Count::Many, domain))?;
        let rest = self.function_type(&inside, rest, result, mode)?;
        self.add(Term::Pi(Count::Many, domain, rest))
    }

    fn generic_type(&mut self, scope: &Scope, vars: &[SExpr], ty: &SExpr) -> Elab<TermId> {
        let Some((var, rest)) = vars.split_first() else {
            let function = self.ty(scope, ty)?;
            if !matches!(self.kernel.store.get(function), Term::Pi(..) | Term::Ret(..)) {
                return Err(self.unsupported("a generic type that is no procedure", ty.span));
            }
            return Ok(function);
        };
        let sort = self.sort()?;
        let inside = self.extend(scope, &var.name("a type variable")?, Entry::plain(Count::Erased, sort))?;
        let rest = self.generic_type(&inside, rest, ty)?;
        self.add(Term::Pi(Count::Erased, sort, rest))
    }

    // Messages

    /// Returns the type as it is written in programs.
    pub(super) fn show(&self, scope: &Scope, ty: TermId) -> String {
        let mut names: Vec<String> = scope.locals.iter().map(|local| local.name.clone()).collect();
        self.show_term(&mut names, ty)
    }

    fn show_term(&self, names: &mut Vec<String>, term: TermId) -> String {
        if let Some((name, _)) = self.types.iter().find(|(_, named)| matches!(named, TypeName::Base(ty) if *ty == term)) {
            return name.clone();
        }
        match self.kernel.store.get(term) {
            Term::Var(index) => match names.len().checked_sub(1 + index as usize) {
                Some(position) if !names[position].is_empty() => names[position].clone(),
                _ => self.global_name(index as usize - names.len().min(index as usize)).unwrap_or_else(|| "_".to_string()),
            },
            Term::Data(data) => self.data[data as usize].name.clone(),
            Term::Ctor(data, ctor) => self.data[data as usize].variants[ctor as usize].name.clone(),
            Term::App(_, function, arguments) if matches!(self.kernel.store.get(function), Term::Data(data) if self.data[data as usize].form == DataForm::Record) => {
                let mut text = "(Record".to_string();
                let Some(data) = self.data_of(term) else { return text };
                let mut rest = arguments;
                for name in &self.data[data as usize].variants[0].fields {
                    let Term::Arg(_, ty, next) = self.kernel.store.get(rest) else { break };
                    text += &format!(" [{name} {}]", self.show_term(names, ty));
                    rest = next;
                }
                text + ")"
            }
            Term::App(..) if let Some((vars, signatures)) = self.signatures_back(term) => self.show_clauses(names, vars, &signatures),
            Term::App(_, function, arguments) => {
                let mut text = self.show_term(names, function);
                let is_type = matches!(self.kernel.store.get(function), Term::Data(_));
                let mut rest = arguments;
                let mut count = 0;
                while let Term::Arg(argument_count, argument, next) = self.kernel.store.get(rest) {
                    // Programs do not write the erased arguments of a procedure.
                    if is_type || argument_count != Count::Erased {
                        text = format!("{text} {}", self.show_term(names, argument));
                        count += 1;
                    }
                    rest = next;
                }
                let is_values = self.types_of_values(term).is_some();
                if count == 0 && !is_values {
                    text
                } else {
                    format!("({text})")
                }
            }
            Term::Pi(..) | Term::Ret(..) => self.show_function(names, term),
            Term::Effect(..) | Term::Resumption(..) if let Some((name, first, second, is_below)) = self.kernel_type_parts(term) => {
                let first = self.show_term(names, first);
                let outside = names.len();
                names.resize(outside + usize::from(is_below), String::new());
                let second = self.show_term(names, second);
                names.truncate(outside);
                format!("({name} {first} {second})")
            }
            // The kernel has a nested one from a generic type, which means the same.
            Term::Nullable(inner) if matches!(self.kernel.store.get(inner), Term::Nullable(_)) => self.show_term(names, inner),
            Term::Nullable(inner) => format!("(Nullable {})", self.show_term(names, inner)),
            Term::Eq(_, left, right) => format!("(= {} {})", self.show_term(names, left), self.show_term(names, right)),
            Term::Such(..) => "(Where ...)".to_string(),
            Term::Sort(_) => "Type".to_string(),
            Term::Up(_, inner) | Term::The(_, inner) => self.show_term(names, inner),
            Term::Base(Base::Other(_)) => "_".to_string(),
            _ => self.kernel.store.show(term),
        }
    }

    /// Returns a type as a program writes it, or nothing if no program can. `names` are those of the type variables around it.
    pub(super) fn written_back(&self, ty: TermId, names: &mut Vec<String>) -> Option<TypeExpr> {
        let kind = match self.kernel.store.get(ty) {
            Term::Base(_) => {
                let (name, _) = self.types.iter().find(|(_, named)| matches!(named, TypeName::Base(base) if *base == ty))?;
                TypeExprKind::Named(name.clone())
            }
            Term::Var(index) => TypeExprKind::Named(names.iter().rev().nth(index as usize).filter(|name| !name.is_empty())?.clone()),
            // A nested one is the same type.
            Term::Nullable(inner) if matches!(self.kernel.store.get(inner), Term::Nullable(_)) => return self.written_back(inner, names),
            Term::Nullable(inner) => TypeExprKind::Nullable(Box::new(self.written_back(inner, names)?)),
            Term::App(..) if let Some((vars, signatures)) = self.signatures_back(ty) => self.clauses_back(names, vars, &signatures)?,
            Term::App(_, _, arguments) => {
                let data = self.data_of(ty)?;
                let mut written = Vec::new();
                let mut rest = arguments;
                while let Term::Arg(_, argument, next) = self.kernel.store.get(rest) {
                    written.push(self.written_back(argument, names)?);
                    rest = next;
                }
                let known = &self.data[data as usize];
                match known.form {
                    DataForm::Struct | DataForm::Enum | DataForm::Symbols => TypeExprKind::Struct(data.checked_sub(self.first_struct)?),
                    DataForm::Record => TypeExprKind::Record(known.variants[0].fields.clone(), written),
                    DataForm::Values => TypeExprKind::Values(written),
                    DataForm::Clauses => return None,
                    DataForm::Defined | DataForm::Opaque => TypeExprKind::Apply(known.name.clone(), written),
                }
            }
            Term::Effect(..) | Term::Resumption(..) => {
                let (name, first, second, is_below) = self.kernel_type_parts(ty)?;
                let name = name.to_string();
                let first = self.written_back(first, names)?;
                let outside = names.len();
                names.resize(outside + usize::from(is_below), String::new());
                let second = self.written_back(second, names);
                names.truncate(outside);
                TypeExprKind::Apply(name, vec![first, second?])
            }
            Term::Pi(Count::Erased, ..) => {
                let outside = names.len();
                let mut rest = ty;
                while let Term::Pi(Count::Erased, _, next) = self.kernel.store.get(rest) {
                    names.push(format!("t{}", names.len()));
                    rest = next;
                }
                let vars = names[outside..].to_vec();
                let inner = self.written_back(rest, names);
                names.truncate(outside);
                TypeExprKind::Forall(vars, Box::new(inner?))
            }
            Term::Pi(..) | Term::Ret(..) => TypeExprKind::Fn(self.signature_back(ty, names)?),
            _ => return None,
        };
        Some(TypeExpr { kind, span: Span::default() })
    }

    /// Returns the type of a procedure, which other modules take for one that may raise an error or never end.
    fn signature_back(&self, ty: TermId, names: &mut Vec<String>) -> Option<SignatureExpr> {
        let outside = names.len();
        let mut params = Vec::new();
        let mut rest = ty;
        while let Term::Pi(Count::Many, domain, next) = self.kernel.store.get(rest) {
            params.push(self.written_back(domain, names));
            // A program cannot mention the argument in a type, so this name has to stay unused.
            names.push(String::new());
            rest = next;
        }
        let ret = match self.kernel.store.get(rest) {
            Term::Ret(_, result) => self.written_back(result, names),
            _ => None,
        };
        names.truncate(outside);
        let params: Option<Vec<TypeExpr>> = params.into_iter().collect();
        Some(SignatureExpr { params: params?, optional: 0, rest: None, ret: Box::new(ret?) })
    }

    /// Returns the type of a procedure with several numbers of arguments as a program writes it.
    fn clauses_back(&self, names: &mut Vec<String>, vars: usize, signatures: &[Written]) -> Option<TypeExprKind> {
        let outside = names.len();
        for _ in 0..vars {
            names.push(format!("t{}", names.len()));
        }
        let own = names[outside..].to_vec();
        let mut read = Vec::with_capacity(signatures.len());
        for signature in signatures {
            read.push(self.written_signature_back(names, signature));
        }
        names.truncate(outside);
        let read: Option<Vec<SignatureExpr>> = read.into_iter().collect();
        let mut read = read?;
        let kind = if read.len() == 1 {
            TypeExprKind::Fn(read.remove(0))
        } else {
            TypeExprKind::CaseFn(read)
        };
        if own.is_empty() {
            return Some(kind);
        }
        Some(TypeExprKind::Forall(own, Box::new(TypeExpr { kind, span: Span::default() })))
    }

    fn written_signature_back(&self, names: &mut Vec<String>, signature: &Written) -> Option<SignatureExpr> {
        let outside = names.len();
        let mut params = Vec::with_capacity(signature.params.len());
        for param in &signature.params {
            params.push(self.written_back(*param, names));
            names.push(String::new());
        }
        let rest = signature.rest.map(|rest| self.written_back(rest, names));
        names.resize(outside + signature.depth as usize, String::new());
        let ret = self.written_back(signature.result, names);
        names.truncate(outside);
        let params: Option<Vec<TypeExpr>> = params.into_iter().collect();
        let rest = match rest {
            Some(rest) => Some(Box::new(rest?)),
            None => None,
        };
        Some(SignatureExpr { params: params?, optional: signature.optional, rest, ret: Box::new(ret?) })
    }

    fn show_clauses(&self, names: &mut Vec<String>, vars: usize, signatures: &[Written]) -> String {
        let outside = names.len();
        for _ in 0..vars {
            names.push(format!("t{}", names.len()));
        }
        let own = names[outside..].join(" ");
        let mut shown = Vec::with_capacity(signatures.len());
        for signature in signatures {
            let inside = names.len();
            let mut params = Vec::with_capacity(signature.params.len() + 3);
            for (index, param) in signature.params.iter().enumerate() {
                if index + signature.optional == signature.params.len() {
                    params.push("#:opt".to_string());
                }
                params.push(self.show_term(names, *param));
                names.push(String::new());
            }
            if let Some(rest) = signature.rest {
                params.push(format!("#:rest {}", self.show_term(names, rest)));
            }
            names.resize(inside + signature.depth as usize, String::new());
            shown.push((params.join(" "), self.show_term(names, signature.result)));
            names.truncate(inside);
        }
        names.truncate(outside);
        let text = match shown.as_slice() {
            [(params, result)] => format!("(-> ({params}) {result})"),
            _ => format!("(case-> {})", shown.iter().map(|(params, result)| format!("(({params}) -> {result})")).collect::<Vec<_>>().join(" ")),
        };
        if vars == 0 {
            text
        } else {
            format!("(forall ({own}) {text})")
        }
    }

    fn show_function(&self, names: &mut Vec<String>, ty: TermId) -> String {
        let outside = names.len();
        let mut vars = Vec::new();
        let mut params = Vec::new();
        let mut rest = ty;
        while let Term::Pi(count, domain, next) = self.kernel.store.get(rest) {
            if count == Count::Erased {
                let name = format!("t{}", names.len());
                vars.push(name.clone());
                names.push(name);
            } else {
                params.push(self.show_term(names, domain));
                names.push(String::new());
            }
            rest = next;
        }
        let (arrow, result) = match self.kernel.store.get(rest) {
            Term::Ret(Mode::Total, result) => ("=>", self.show_term(names, result)),
            Term::Ret(Mode::Prog, result) => ("->", self.show_term(names, result)),
            _ => ("->", "_".to_string()),
        };
        names.truncate(outside);
        let function = format!("({arrow} ({}) {result})", params.join(" "));
        if vars.is_empty() {
            function
        } else {
            format!("(forall ({}) {function})", vars.join(" "))
        }
    }
}
