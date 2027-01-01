//! Finds the types of terms, and writes the casts where a value goes to a wider type.

use ragwort_typekernel::{Base, Lit, NumOp, Refusal, TermId as Type};

use crate::builtins::{BuiltinId, Operation};
use crate::term::{Binding, GlobalId, Lambda, Literal, Span, Term, TermId, VarId};
use crate::ty::{Prim, TyKind};

use super::code::{CodeId, Expr, ListTest};
use super::types::{GenericSignature, HostSignature, Shape, Structs, Variables};
use super::{Elaborator, Failure, Global, Step};

/// What is known about the type of a term from where it stands.
#[derive(Clone, Copy, Debug)]
pub(super) enum Want {
    Infer,
    Check(Type),
    /// The value is dropped. The code for the term has the type `Void`.
    Drop,
}

/// An argument of a call. One that has its code already comes from a procedure that is used as a value.
#[derive(Clone, Copy, Debug)]
pub(super) enum Arg {
    Term(TermId),
    Code(CodeId),
}

impl Elaborator<'_> {
    pub(super) fn visit(&mut self, term: TermId, want: Want) -> Step<CodeId> {
        if self.depth == Self::MAX_DEPTH {
            return Err(Refusal::Limit.into());
        }
        self.depth += 1;
        let result = self.visit_inside(term, want);
        self.depth -= 1;
        result
    }

    fn visit_inside(&mut self, term: TermId, want: Want) -> Step<CodeId> {
        let module = self.module;
        let span = module.span(term);
        match module.term(term) {
            Term::If { test, then, other }
                if matches!(module.term(*other), Term::WasFalse(_)) && !matches!(want, Want::Drop) && !self.is_exact(*test, false) =>
            {
                self.and(*test, *then, want, span)
            }
            Term::If { test, then, other } => self.condition(*test, *then, *other, want, span),
            Term::Sequence(terms) => {
                let Some((last, first)) = terms.split_last() else {
                    return Err(Failure::problem(span, "expected a body"));
                };
                let mut dropped = Vec::with_capacity(first.len());
                for term in first {
                    dropped.push(self.visit(*term, Want::Drop)?);
                }
                let mut code = self.visit(*last, want)?;
                for first in dropped.into_iter().rev() {
                    code = self.then(first, code, span);
                }
                Ok(code)
            }
            Term::Let(bindings, body) => {
                let mut values = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    let value = self.bound_value(binding)?;
                    values.push(value);
                }
                for (binding, value) in bindings.iter().zip(&values) {
                    self.code.bind(binding.var, self.code.ty(*value));
                    self.note_test(binding.var, *value);
                }
                let mut body = self.visit(*body, want)?;
                for (binding, value) in bindings.iter().zip(values).rev() {
                    body = self.let_(binding.var, value, body, span);
                }
                Ok(body)
            }
            Term::Letrec(bindings, body) => self.letrec(bindings, *body, want, span),
            Term::Loop { name, bindings, body } => self.named_let(term, *name, bindings, *body, want),
            _ => {
                let code = self.leaf(term, want)?;
                self.fit(code, want)
            }
        }
    }

    fn infer(&mut self, term: TermId) -> Step<CodeId> {
        self.visit(term, Want::Infer)
    }

    /// Makes the code for a value from that of a term.
    pub(super) fn fit(&mut self, code: CodeId, want: Want) -> Step<CodeId> {
        match want {
            Want::Infer => Ok(code),
            Want::Check(ty) => self.widen(code, ty),
            Want::Drop => {
                let void = self.base(Base::Void)?;
                if self.code.ty(code) == void {
                    return Ok(code);
                }
                let span = self.code.span(code);
                let nothing = self.literal(Lit::Void, span)?;
                Ok(self.then(code, nothing, span))
            }
        }
    }

    pub(super) fn widen(&mut self, code: CodeId, to: Type) -> Step<CodeId> {
        let from = self.code.ty(code);
        if from == to {
            return Ok(code);
        }
        // Going back from a narrower type needs no step.
        if let Expr::Narrow { value, .. } | Expr::NarrowList { value, .. } = self.code.expr(code)
            && self.code.ty(*value) == to
        {
            return Ok(*value);
        }
        let span = self.code.span(code);
        if !self.structs.fits(&self.kernel.store, from, to) {
            let mut message = format!("type mismatch: expected `{}`, got `{}`", self.show(to), self.show(from));
            if self.shape(to) == Shape::Base(Base::Any) {
                message.push_str(" (type is not AnySafe)");
            }
            return Err(Failure::problem(span, message));
        }
        if self.structs.is_up(&self.kernel.store, from, to) {
            return Ok(self.code.add(Expr::Widen(code), to, span));
        }
        if self.structs.converts(&self.kernel.store, from, to) {
            return Ok(self.code.add(Expr::Convert(code), to, span));
        }
        Err(Failure::missing(span, &format!("a `{}` as a `{}`", self.show(from), self.show(to))))
    }

    pub(super) fn then(&mut self, first: CodeId, second: CodeId, span: Span) -> CodeId {
        let ty = self.code.ty(second);
        self.code.add(Expr::Then { first, second }, ty, span)
    }

    pub(super) fn let_(&mut self, var: VarId, value: CodeId, body: CodeId, span: Span) -> CodeId {
        let ty = self.code.ty(body);
        self.code.add(Expr::Let { var, value, body }, ty, span)
    }

    /// Makes an `if` whose branches may have different types.
    pub(super) fn branches(&mut self, test: CodeId, proof: Option<VarId>, then: CodeId, other: CodeId, span: Span) -> Step<CodeId> {
        let (first, second) = (self.code.ty(then), self.code.ty(other));
        let Some(ty) = self.structs.join(&mut self.kernel.store, first, second)? else {
            let message = format!("cannot join `{}` and `{}`: say which type is meant with `(the T ...)`", self.show(first), self.show(second));
            return Err(Failure::problem(span, message));
        };
        let (then, other) = (self.widen(then, ty)?, self.widen(other, ty)?);
        Ok(self.code.add(Expr::If { test, proof, then, other }, ty, span))
    }

    // Variables

    /// Returns the value of a variable, as one of the type that is written on it.
    fn bound_value(&mut self, binding: &Binding) -> Step<CodeId> {
        let want = match &binding.ty {
            Some(ty) => Want::Check(self.structs.read(&mut self.kernel.store, ty)?),
            // Each value that a `set!` gives it has to fit too.
            None if self.code.is_assigned(binding.var) => Want::Check(self.base(Base::Any)?),
            None => Want::Infer,
        };
        self.visit(binding.value, want)
    }

    fn letrec(&mut self, bindings: &[Binding], body: TermId, want: Want, span: Span) -> Step<CodeId> {
        for binding in bindings {
            let ty = match &binding.ty {
                Some(ty) => Some(self.structs.read(&mut self.kernel.store, ty)?),
                None => self.written_type(binding.value)?,
            };
            if let Some(ty) = ty {
                self.code.set_var_type(binding.var, ty);
            }
        }
        let mut values = Vec::with_capacity(bindings.len());
        for binding in bindings {
            let value = match self.code.var_type(binding.var) {
                Some(ty) => self.visit(binding.value, Want::Check(ty))?,
                None => {
                    let value = self.infer(binding.value)?;
                    self.code.set_var_type(binding.var, self.code.ty(value));
                    value
                }
            };
            values.push((binding.var, value));
        }
        let body = self.visit(body, want)?;
        let ty = self.code.ty(body);
        Ok(self.code.add(Expr::Letrec { bindings: values, body }, ty, span))
    }

    /// Makes a loop from a procedure that calls itself. The first values are outside the scope of its name.
    fn named_let(&mut self, term: TermId, name: VarId, bindings: &[Binding], body: TermId, want: Want) -> Step<CodeId> {
        if matches!(want, Want::Drop) {
            if !self.used_loops.contains(&name) {
                self.dropped_loops.insert(name);
                let result = self.loop_code(term, name, bindings, body, want);
                self.dropped_loops.remove(&name);
                if !self.used_loops.contains(&name) {
                    return result;
                }
            }
            // The body uses the result of the loop, so it has to be the real one.
            let code = self.named_let(term, name, bindings, body, Want::Infer)?;
            return self.fit(code, want);
        }
        self.loop_code(term, name, bindings, body, want)
    }

    fn loop_code(&mut self, term: TermId, name: VarId, bindings: &[Binding], body: TermId, want: Want) -> Step<CodeId> {
        let span = self.module.span(term);
        let (mut values, mut vars, mut params) = (Vec::with_capacity(bindings.len()), Vec::with_capacity(bindings.len()), Vec::with_capacity(bindings.len()));
        for binding in bindings {
            let value = self.bound_value(binding)?;
            self.code.bind(binding.var, self.code.ty(value));
            params.push(self.code.ty(value));
            vars.push(binding.var);
            values.push(value);
        }
        let (result, inside) = match want {
            Want::Check(ty) => (ty, want),
            Want::Drop => (self.base(Base::Void)?, want),
            Want::Infer => match self.loops.get(&term) {
                Some(ty) => (*ty, Want::Check(*ty)),
                None => {
                    // The branches that do not call the loop say what it returns. To find out, a call of it counts as one that never returns.
                    let never = self.base(Base::Never)?;
                    let guess = Structs::function(&mut self.kernel.store, &params, never)?;
                    self.code.set_var_type(name, guess);
                    let found = self.visit(body, Want::Infer)?;
                    self.loops.insert(term, self.code.ty(found));
                    return self.loop_code(term, name, bindings, body, want);
                }
            },
        };
        let ty = Structs::function(&mut self.kernel.store, &params, result)?;
        self.code.set_var_type(name, ty);
        let body = self.visit(body, inside)?;
        let procedure = self.code.add(Expr::Lambda { params: vars, body }, ty, span);
        let callee = self.code.add(Expr::Local(name), ty, span);
        let call = self.code.add(Expr::Call { callee, args: values }, result, span);
        Ok(self.code.add(Expr::Letrec { bindings: vec![(name, procedure)], body: call }, result, span))
    }

    pub(super) fn local(&mut self, var: VarId, span: Span) -> Step<CodeId> {
        if let Some(code) = self.narrowed(var, span) {
            return Ok(code);
        }
        match self.code.var_type(var) {
            Some(ty) => Ok(self.code.add(Expr::Local(var), ty, span)),
            None => {
                let name = &self.module.vars[var.0 as usize].name;
                Err(Failure::problem(span, format!("the type of `{name}` is not known here: write it at its definition")))
            }
        }
    }

    fn global(&mut self, global: GlobalId, span: Span) -> Step<CodeId> {
        match self.globals[global.0 as usize] {
            Global::Variable(ty) => Ok(self.code.add(Expr::Global(global), ty, span)),
            Global::Maker(kind) => {
                let mut params = Vec::new();
                for field in &self.structs.list[kind as usize].fields {
                    params.push(field.ty);
                }
                let result = self.structs.struct_type(&mut self.kernel.store, kind)?;
                let ty = Structs::function(&mut self.kernel.store, &params, result)?;
                Ok(self.code.add(Expr::Maker(kind), ty, span))
            }
            Global::Test(_) => Err(Failure::missing(span, "the test of a struct as a value")),
            Global::Unknown => {
                let name = &self.module.globals[global.0 as usize].name;
                Err(Failure::problem(span, format!("the type of `{name}` is not known here: write it at its definition")))
            }
        }
    }

    // Terms without branches

    fn leaf(&mut self, term: TermId, want: Want) -> Step<CodeId> {
        let module = self.module;
        let span = module.span(term);
        match module.term(term) {
            Term::Literal(literal) => self.literal_code(literal, span),
            // Every other test is in a variable, see `and`.
            Term::WasFalse(_) => Ok(self.literal(Lit::Bool(false), span)?),
            Term::Local(var) => {
                if self.dropped_loops.contains(var) {
                    self.used_loops.insert(*var);
                }
                self.local(*var, span)
            }
            Term::Global(global) => self.global(*global, span),
            Term::Builtin(id) => self.builtin_value(term, *id, want, span),
            Term::SetLocal(var, value) => {
                let Some(ty) = self.code.var_type(*var) else {
                    let name = &module.vars[var.0 as usize].name;
                    return Err(Failure::problem(span, format!("the type of `{name}` is not known here: write it at its definition")));
                };
                let value = self.visit(*value, Want::Check(ty))?;
                let void = self.base(Base::Void)?;
                Ok(self.code.add(Expr::SetLocal(*var, value), void, span))
            }
            Term::SetGlobal(global, value) => {
                let Global::Variable(ty) = self.globals[global.0 as usize] else {
                    let name = &module.globals[global.0 as usize].name;
                    return Err(Failure::problem(span, format!("`{name}` cannot be assigned")));
                };
                let value = self.visit(*value, Want::Check(ty))?;
                let void = self.base(Base::Void)?;
                Ok(self.code.add(Expr::SetGlobal(*global, value), void, span))
            }
            Term::Lambda(lambda) => self.lambda(lambda, want, span),
            Term::Call(callee, args) => self.call(*callee, args, want, span),
            Term::The(ty, value) => {
                let ty = self.structs.read(&mut self.kernel.store, ty)?;
                self.visit(*value, Want::Check(ty))
            }
            Term::Quoted(items, tail) => self.quoted(items, *tail, want, span),
            Term::Receive { .. } => Err(Failure::missing(span, "several values")),
            Term::CaseLambda(_) => Err(Failure::missing(span, "`case-lambda`")),
            Term::Guard { .. } => Err(Failure::missing(span, "`guard`")),
            Term::Match { .. } => Err(Failure::missing(span, "`match`")),
            Term::Assert(..) => Err(Failure::missing(span, "`assert-type`")),
            Term::Inst(..) => Err(Failure::missing(span, "a generic procedure")),
            Term::MakeEffect(_) | Term::Perform { .. } | Term::Handle { .. } => Err(Failure::missing(span, "effects")),
            Term::If { .. } | Term::Sequence(_) | Term::Let(..) | Term::Letrec(..) | Term::Loop { .. } => self.visit(term, want),
        }
    }

    fn literal_code(&mut self, literal: &Literal, span: Span) -> Step<CodeId> {
        let value = match literal {
            Literal::Int(value) => Lit::Int(*value),
            Literal::BigInt(digits) => Lit::Big(self.kernel.store.text_id(digits)?),
            Literal::Float(value) => Lit::Float(value.to_bits()),
            Literal::Number(text) => Lit::Number(self.kernel.store.text_id(text)?),
            Literal::Bool(value) => Lit::Bool(*value),
            Literal::String(text) => Lit::String(self.kernel.store.text_id(text)?),
            Literal::Char(character) => Lit::Other(Prim::Char as u32, u32::from(*character)),
            Literal::Symbol(name) => self.symbol(Prim::Symbol, name),
            Literal::Keyword(name) => self.symbol(Prim::Keyword, name),
            Literal::Nil => Lit::Nil,
            Literal::None => Lit::None,
            Literal::Null => Lit::Other(Prim::Null as u32, 0),
            Literal::Void => Lit::Void,
            Literal::Vector | Literal::Data => return Err(Failure::missing(span, "this constant")),
        };
        Ok(self.literal(value, span)?)
    }

    /// Returns the literal for a symbol or a keyword. The same name has the same number.
    fn symbol(&mut self, prim: Prim, name: &str) -> Lit {
        let key = (prim as u32, name.to_string());
        if let Some(number) = self.symbol_numbers.get(&key) {
            return Lit::Other(prim as u32, *number);
        }
        let number = self.symbols.len() as u32;
        self.symbols.push(name.to_string());
        self.symbol_numbers.insert(key, number);
        Lit::Other(prim as u32, number)
    }

    fn lambda(&mut self, lambda: &Lambda, want: Want, span: Span) -> Step<CodeId> {
        Self::check_form(lambda, span)?;
        let expected = match want {
            Want::Check(ty) => match self.shape(ty) {
                Shape::Function(params, result) => Some((params, result)),
                Shape::Nullable(inner) => return self.lambda(lambda, Want::Check(inner), span),
                _ => None,
            },
            _ => None,
        };
        if let Some((params, _)) = &expected
            && params.len() != lambda.params.len()
        {
            return Err(Failure::problem(span, format!("this procedure takes {} arguments, but {} are expected", lambda.params.len(), params.len())));
        }
        let (mut params, mut vars) = (Vec::with_capacity(lambda.params.len()), Vec::with_capacity(lambda.params.len()));
        for (index, param) in lambda.params.iter().enumerate() {
            let ty = match (&param.ty, &expected) {
                (Some(ty), _) => self.structs.read(&mut self.kernel.store, ty)?,
                (None, Some((expected, _))) => expected[index],
                (None, None) => return Err(Failure::problem(param.span, "this parameter needs a type")),
            };
            self.code.bind(param.var, ty);
            params.push(ty);
            vars.push(param.var);
        }
        let result = match (&lambda.ret, expected) {
            (Some(ret), _) => Want::Check(self.structs.read(&mut self.kernel.store, ret)?),
            (None, Some((_, result))) => Want::Check(result),
            (None, None) => Want::Infer,
        };
        let body = self.visit(lambda.body, result)?;
        let ty = Structs::function(&mut self.kernel.store, &params, self.code.ty(body))?;
        Ok(self.code.add(Expr::Lambda { params: vars, body }, ty, span))
    }

    // Calls

    fn call(&mut self, callee: TermId, args: &[TermId], want: Want, span: Span) -> Step<CodeId> {
        let module = self.module;
        match module.term(callee) {
            Term::Builtin(id) => {
                let args: Vec<Arg> = args.iter().map(|arg| Arg::Term(*arg)).collect();
                return self.call_builtin(callee, *id, &args, want, span);
            }
            Term::Global(global) => match self.globals[global.0 as usize] {
                Global::Maker(kind) => {
                    let mut types = Vec::new();
                    for field in &self.structs.list[kind as usize].fields {
                        types.push(field.ty);
                    }
                    let name = &module.globals[global.0 as usize].name;
                    let fields = self.args(name, &types, args, span)?;
                    let ty = self.structs.struct_type(&mut self.kernel.store, kind)?;
                    return Ok(self.code.add(Expr::Make { kind, fields }, ty, span));
                }
                Global::Test(kind) => {
                    let name = &module.globals[global.0 as usize].name;
                    let args: Vec<Arg> = args.iter().map(|arg| Arg::Term(*arg)).collect();
                    let value = self.tested(name, &args, span)?;
                    let value = self.tested_any(value)?;
                    let narrow = self.structs.struct_type(&mut self.kernel.store, kind)?;
                    let ty = self.base(Base::Bool)?;
                    return Ok(self.code.add(Expr::IsStruct { kind, value, narrow }, ty, span));
                }
                Global::Variable(_) | Global::Unknown => {}
            },
            _ => {}
        }
        let name = match module.term(callee) {
            Term::Global(global) => module.globals[global.0 as usize].name.as_str(),
            Term::Local(var) => module.vars[var.0 as usize].name.as_str(),
            _ => "this procedure",
        };
        let callee = match (module.term(callee), want) {
            // Such a call does not use the result of a loop.
            (Term::Local(var), Want::Drop) => self.local(*var, module.span(callee))?,
            _ => self.infer(callee)?,
        };
        match self.shape(self.code.ty(callee)) {
            Shape::Function(params, result) => {
                let args = self.args(name, &params, args, span)?;
                Ok(self.code.add(Expr::Call { callee, args }, result, span))
            }
            Shape::Base(Base::Any) => {
                let any = self.base(Base::Any)?;
                let args = self.args(name, &vec![any; args.len()], args, span)?;
                Ok(self.code.add(Expr::CallAny { callee, args }, any, span))
            }
            _ => Err(Failure::problem(span, format!("`{name}` is no procedure, but `{}`", self.show(self.code.ty(callee))))),
        }
    }

    /// Elaborates the argument of a test, which can have any type.
    fn tested(&mut self, name: &str, args: &[Arg], span: Span) -> Step<CodeId> {
        match args {
            [arg] => self.visit_arg(*arg, Want::Infer),
            _ => Err(Failure::problem(span, format!("`{name}` takes 1 arguments, got {}", args.len()))),
        }
    }

    /// Returns the argument of a test as an `Any`.
    fn tested_any(&mut self, value: CodeId) -> Step<CodeId> {
        let any = self.base(Base::Any)?;
        if !self.structs.fits(&self.kernel.store, self.code.ty(value), any) {
            return Err(Failure::missing(self.code.span(value), "a test of a value that untyped code cannot use"));
        }
        self.widen(value, any)
    }

    pub(super) fn visit_arg(&mut self, arg: Arg, want: Want) -> Step<CodeId> {
        match arg {
            Arg::Term(term) => self.visit(term, want),
            Arg::Code(code) => self.fit(code, want),
        }
    }

    pub(super) fn arg_span(&self, arg: Arg) -> Span {
        match arg {
            Arg::Term(term) => self.module.span(term),
            Arg::Code(code) => self.code.span(code),
        }
    }

    fn args(&mut self, name: &str, params: &[Type], args: &[TermId], span: Span) -> Step<Vec<CodeId>> {
        if params.len() != args.len() {
            return Err(Failure::problem(span, format!("`{name}` takes {} arguments, got {}", params.len(), args.len())));
        }
        let mut codes = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(params) {
            codes.push(self.visit(*arg, Want::Check(*param))?);
        }
        Ok(codes)
    }

    /// Elaborates a call of the library procedure that `callee` names.
    fn call_builtin(&mut self, callee: TermId, id: BuiltinId, args: &[Arg], want: Want, span: Span) -> Step<CodeId> {
        let builtins = self.builtins;
        let builtin = builtins.get(id);
        if builtin.untyped_only {
            return Err(Failure::problem(span, format!("`{}` is only for untyped code: call the constructor of the type", builtin.name)));
        }
        if let Some(op) = Self::arithmetic(&builtin.name) {
            return self.numbers(op, &builtin.name, args, span);
        }
        if let Some(base) = self.tested_base(id) {
            let value = self.tested(&builtin.name, args, span)?;
            let ty = self.base(Base::Bool)?;
            if base == Base::Nil && matches!(self.shape(self.code.ty(value)), Shape::Nullable(_)) {
                return Ok(self.code.add(Expr::IsNil { value }, ty, span));
            }
            if builtin.name == "null?" {
                if matches!(self.shape(self.code.ty(value)), Shape::List(_)) {
                    return Ok(self.code.add(Expr::TestList { value, test: ListTest::Null }, ty, span));
                }
                self.refuse_nullable_list(value)?;
            }
            let value = self.tested_any(value)?;
            let narrow = self.base(base)?;
            return Ok(self.code.add(Expr::IsBase { id, base, value, narrow }, ty, span));
        }
        if matches!(builtin.name.as_str(), "pair?" | "list?") {
            return self.pair_test(id, args, span);
        }
        match builtin.operation {
            Some(Operation::Cons) if args.len() == 2 => return self.cons(args[0], args[1], want, span),
            Some(Operation::List) => return self.list(args, want, span),
            Some(Operation::PairAccess) if args.len() == 1 => return self.halves(&builtin.name, args[0], span),
            Some(Operation::NumberTest) if args.len() == 2 => {
                if let Some(code) = self.comparison(&builtin.name, args, span)? {
                    return Ok(code);
                }
            }
            Some(Operation::Not) if args.len() == 1 => {
                let test = self.visit_arg(args[0], Want::Infer)?;
                let (no, yes) = (self.literal(Lit::Bool(false), span)?, self.literal(Lit::Bool(true), span)?);
                return self.branches(test, None, no, yes, span);
            }
            Some(Operation::TableRef) if args.len() == 2 => {
                let table = self.visit_arg(args[0], Want::Infer)?;
                if let Shape::Struct(kind) = self.shape(self.code.ty(table)) {
                    let (index, ty, _) = self.field(kind, args[1])?;
                    return Ok(self.code.add(Expr::Field { value: table, index }, ty, span));
                }
                return Err(Failure::missing(span, "tables that are no `struct:`"));
            }
            Some(Operation::TableSet) if args.len() == 3 => {
                let table = self.visit_arg(args[0], Want::Infer)?;
                let Shape::Struct(kind) = self.shape(self.code.ty(table)) else {
                    return Err(Failure::missing(span, "tables that are no `struct:`"));
                };
                let (index, ty, mutable) = self.field(kind, args[1])?;
                if !mutable {
                    let owner = &self.structs.list[kind as usize];
                    let message = format!("cannot mutate immutable field `'{}` of struct `{}`", owner.fields[index as usize].name, owner.name);
                    return Err(Failure::problem(self.arg_span(args[1]), message));
                }
                let new = self.visit_arg(args[2], Want::Check(ty))?;
                let void = self.base(Base::Void)?;
                return Ok(self.code.add(Expr::SetField { value: table, index, new }, void, span));
            }
            _ => {}
        }
        if let TyKind::Fn(signature) = self.types.kind(builtin.scheme.body)
            && !signature.takes(args.len())
        {
            return Err(Failure::problem(span, format!("`{}` takes {} arguments, got {}", builtin.name, signature.arity(), args.len())));
        }
        if let Some(operation) = builtin.operation {
            return match self.on_numbers(id, operation, args, span)? {
                Some(code) => Ok(code),
                // The signatures of these procedures leave something out, such as the number of values.
                None => Err(Failure::missing(span, &format!("the library procedure `{}`", builtin.name))),
            };
        }
        let Some(host) = HostSignature::of(self.types, &builtin.scheme, args.len()) else {
            return self.call_generic(callee, id, args, span);
        };
        let mut codes = Vec::with_capacity(args.len());
        for (arg, base) in args.iter().zip(host.params) {
            let param = self.base(base)?;
            codes.push(self.visit_arg(*arg, Want::Check(param))?);
        }
        let ty = self.base(host.result)?;
        Ok(self.code.add(Expr::Builtin { id, args: codes }, ty, span))
    }

    /// Elaborates a call of a library procedure that is generic or has lists.
    fn call_generic(&mut self, callee: TermId, id: BuiltinId, args: &[Arg], span: Span) -> Step<CodeId> {
        let builtin = self.builtins.get(id);
        let missing = Failure::missing(span, &format!("the library procedure `{}`", builtin.name));
        let Some(signature) = GenericSignature::of(self.types, &builtin.scheme, args.len()) else { return Err(missing) };
        let (mut types, mut known) = (Vec::with_capacity(signature.variables.len()), std::collections::HashMap::new());
        if !signature.variables.is_empty() {
            let Some(instances) = &self.instances else { return Err(missing) };
            let Some(found) = instances.calls.get(&callee).filter(|found| found.len() == signature.variables.len()) else { return Err(missing) };
            for (variable, ty) in signature.variables.iter().zip(found) {
                let Some(ty) = GenericSignature::translate(&mut self.kernel.store, &instances.types, *ty, Variables::Known(&known), 0)? else { return Err(missing) };
                types.push(ty);
                // No type of a call has a variable of the procedure in it, so the order says nothing.
                known.insert(*variable, ty);
            }
        }
        let mut codes = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(&signature.params) {
            let Some(param) = GenericSignature::translate(&mut self.kernel.store, self.types, *param, Variables::Known(&known), 0)? else { return Err(missing) };
            codes.push(self.visit_arg(*arg, Want::Check(param))?);
        }
        let Some(ty) = GenericSignature::translate(&mut self.kernel.store, self.types, signature.result, Variables::Known(&known), 0)? else { return Err(missing) };
        Ok(self.code.add(Expr::Generic { id, types, args: codes }, ty, span))
    }

    /// Makes a procedure of the expected type that calls the library procedure, as in `(foldl + 0 xs)`.
    fn builtin_value(&mut self, term: TermId, id: BuiltinId, want: Want, span: Span) -> Step<CodeId> {
        let Shape::Function(params, result) = self.expected_shape(want) else {
            return Err(Failure::missing(span, &format!("the library procedure `{}` as a value", self.builtins.get(id).name)));
        };
        let (mut vars, mut args) = (Vec::with_capacity(params.len()), Vec::with_capacity(params.len()));
        for param in &params {
            let var = self.code.new_var(None, false);
            self.code.bind(var, *param);
            vars.push(var);
            args.push(Arg::Code(self.code.add(Expr::Local(var), *param, span)));
        }
        let body = self.call_builtin(term, id, &args, Want::Check(result), span)?;
        let body = self.widen(body, result)?;
        let ty = Structs::function(&mut self.kernel.store, &params, result)?;
        Ok(self.code.add(Expr::Lambda { params: vars, body }, ty, span))
    }

    // Lists

    /// Returns what is expected of a value, apart from `#nil`.
    fn expected_shape(&self, want: Want) -> Shape {
        match want {
            Want::Check(ty) => match self.shape(ty) {
                Shape::Nullable(inner) => self.shape(inner),
                shape => shape,
            },
            _ => Shape::Unknown,
        }
    }

    /// Refuses a test that would say more about the value than an `Any` can show, such as `(pair? xs)` where `xs` is a list or `#nil`.
    fn refuse_nullable_list(&self, value: CodeId) -> Step<()> {
        if let Shape::Nullable(inner) = self.shape(self.code.ty(value))
            && matches!(self.shape(inner), Shape::List(_) | Shape::Pair(..))
        {
            return Err(Failure::missing(self.code.span(value), "this test for a list that can be `#nil`: test with `nil?` first"));
        }
        Ok(())
    }

    fn pair_test(&mut self, id: BuiltinId, args: &[Arg], span: Span) -> Step<CodeId> {
        let name = &self.builtins.get(id).name;
        let value = self.tested(name, args, span)?;
        let ty = self.base(Base::Bool)?;
        let list = name == "list?";
        if matches!(self.shape(self.code.ty(value)), Shape::List(_)) {
            if list {
                return Err(Failure::missing(span, "`list?` for a list"));
            }
            return Ok(self.code.add(Expr::TestList { value, test: ListTest::Pair }, ty, span));
        }
        self.refuse_nullable_list(value)?;
        let value = self.tested_any(value)?;
        let any = self.base(Base::Any)?;
        let narrow = if list {
            Structs::list(&mut self.kernel.store, any)?
        } else {
            Structs::pair(&mut self.kernel.store, any, any)?
        };
        Ok(self.code.add(Expr::IsPair { id, list, value, narrow }, ty, span))
    }

    fn cons(&mut self, first: Arg, rest: Arg, want: Want, span: Span) -> Step<CodeId> {
        let (first_type, rest_type) = match self.expected_shape(want) {
            Shape::List(item) => {
                let first = self.visit_arg(first, Want::Check(item))?;
                let list = Structs::list(&mut self.kernel.store, item)?;
                let rest = self.visit_arg(rest, Want::Check(list))?;
                return Ok(self.code.add(Expr::Items { items: vec![first], tail: Some(rest) }, list, span));
            }
            Shape::Pair(first, rest) => (Want::Check(first), Want::Check(rest)),
            Shape::Base(Base::Any) => {
                let any = self.base(Base::Any)?;
                (Want::Check(any), Want::Check(any))
            }
            _ => (Want::Infer, Want::Infer),
        };
        let (mut first, mut rest) = (self.visit_arg(first, first_type)?, self.visit_arg(rest, rest_type)?);
        // A long chain of `cons` has one short type this way.
        if matches!(first_type, Want::Infer)
            && let Some(item) = self.structs.list_item(&mut self.kernel.store, self.code.ty(rest))?
            && let Some(item) = self.structs.join(&mut self.kernel.store, self.code.ty(first), item)?
        {
            let list = Structs::list(&mut self.kernel.store, item)?;
            first = self.widen(first, item)?;
            rest = self.widen(rest, list)?;
        }
        let ty = Structs::pair(&mut self.kernel.store, self.code.ty(first), self.code.ty(rest))?;
        Ok(self.code.add(Expr::Pair { first, rest }, ty, span))
    }

    fn list(&mut self, args: &[Arg], want: Want, span: Span) -> Step<CodeId> {
        let expected = match self.expected_shape(want) {
            Shape::List(item) => Want::Check(item),
            _ => Want::Infer,
        };
        let mut items = Vec::with_capacity(args.len());
        for arg in args {
            items.push(self.visit_arg(*arg, expected)?);
        }
        let item = match expected {
            Want::Check(item) => item,
            _ => {
                let mut item = self.base(Base::Never)?;
                for code in &items {
                    let ty = self.code.ty(*code);
                    item = match self.structs.join(&mut self.kernel.store, item, ty)? {
                        Some(joined) => joined,
                        None => {
                            let message = format!("cannot join list elements `{}` and `{}`", self.show(item), self.show(ty));
                            return Err(Failure::problem(self.code.span(*code), message));
                        }
                    };
                }
                item
            }
        };
        self.items(items, item, span)
    }

    fn items(&mut self, items: Vec<CodeId>, item: Type, span: Span) -> Step<CodeId> {
        let mut widened = Vec::with_capacity(items.len());
        for code in items {
            widened.push(self.widen(code, item)?);
        }
        let ty = Structs::list(&mut self.kernel.store, item)?;
        Ok(self.code.add(Expr::Items { items: widened, tail: None }, ty, span))
    }

    fn quoted(&mut self, terms: &[TermId], tail: Option<TermId>, want: Want, span: Span) -> Step<CodeId> {
        if let Some(tail) = tail {
            let [first] = terms else { return Err(Failure::missing(span, "a quoted list that does not end in `()`")) };
            return self.cons(Arg::Term(*first), Arg::Term(tail), want, span);
        }
        let args: Vec<Arg> = terms.iter().map(|term| Arg::Term(*term)).collect();
        self.list(&args, want, span)
    }

    /// Elaborates `car`, `cdr` and their combinations.
    fn halves(&mut self, name: &str, arg: Arg, span: Span) -> Step<CodeId> {
        let mut code = self.visit_arg(arg, Want::Infer)?;
        for letter in name[1..name.len() - 1].bytes().rev() {
            let (rest, whole) = (letter == b'd', self.code.ty(code));
            let ty = match self.shape(whole) {
                Shape::Pair(_, ty) if rest => ty,
                Shape::Pair(ty, _) => ty,
                Shape::List(_) if rest => whole,
                Shape::List(item) => item,
                Shape::Base(Base::Never) => return Err(Failure::missing(span, "a part of a value that never exists")),
                _ => {
                    let message = format!("type mismatch: `{name}` expected `(Pair A B)` or `(List T)`, got `{}`", self.show(whole));
                    return Err(Failure::problem(self.arg_span(arg), message));
                }
            };
            code = self.code.add(Expr::Half { value: code, rest }, ty, span);
        }
        Ok(code)
    }

    /// Returns the number and the type of the field that the constant `key` names, and whether it can change.
    fn field(&mut self, kind: u32, key: Arg) -> Step<(u32, Type, bool)> {
        let span = self.arg_span(key);
        let Arg::Term(key) = key else { return Err(Failure::missing(span, "a field whose name is computed")) };
        let Term::Literal(Literal::Symbol(name)) = self.module.term(key) else {
            return Err(Failure::missing(span, "a field whose name is computed"));
        };
        let owner = &self.structs.list[kind as usize];
        match owner.fields.iter().zip(0..).find(|(field, _)| field.name == *name) {
            Some((field, index)) => Ok((index, field.ty, field.mutable)),
            None => Err(Failure::problem(span, format!("struct `{}` has no field `'{name}`", owner.name))),
        }
    }

    fn arithmetic(name: &str) -> Option<NumOp> {
        match name {
            "+" => Some(NumOp::Add),
            "-" => Some(NumOp::Sub),
            "*" => Some(NumOp::Mul),
            "/" => Some(NumOp::Div),
            _ => None,
        }
    }
}
