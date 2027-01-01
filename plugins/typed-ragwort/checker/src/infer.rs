//! Calls, and the type variables of generic procedures.
//!
//! A call first finds the types of the arguments that have one of their own, and learns the type variables from them. The other
//! arguments, such as a `lambda` without types, are checked after that against what is known then. So each argument is checked once.

use std::collections::HashMap;

use crate::check::{Arg, Checker, Step, Want};
use crate::term::{Lambda, Literal, Span, Term, TermId};
use crate::ty::{Prim, Scheme, Signature, TyKind, TyVarId, TypeId, Types};

/// How a type variable must relate to the types that it was learned from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    /// It must hold them, and can be wider.
    Out,
    /// It must be the same type.
    Same,
    /// It is the type of a parameter, so it must be inside them.
    In,
}

impl Place {
    fn turned(self) -> Self {
        match self {
            Place::Out => Place::In,
            Place::In => Place::Out,
            Place::Same => Place::Same,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Solved {
    ty: TypeId,
    /// Whether something relies on exactly this type.
    fixed: bool,
}

/// The type variables of one call. They are new for each call, so a recursive call does not mix them up with those of its caller.
struct Solution {
    vars: Vec<(TyVarId, String)>,
    solved: HashMap<TyVarId, Solved>,
    /// What the expected type of the call says. It is used where the arguments say nothing.
    hints: HashMap<TyVarId, TypeId>,
}

impl Solution {
    fn types(&self) -> HashMap<TyVarId, TypeId> {
        self.solved.iter().map(|(var, solved)| (*var, solved.ty)).collect()
    }

    /// Returns the variables of `ty` that belong to this call.
    fn vars_of(&self, types: &Types, ty: TypeId) -> Vec<TyVarId> {
        let mut found = Vec::new();
        for (var, _) in &self.vars {
            let uses = types.uses_of(ty, *var);
            if uses.out || uses.other {
                found.push(*var);
            }
        }
        found
    }
}

/// A type that must fit a parameter once all variables are known.
struct Later {
    param: TypeId,
    actual: TypeId,
    span: Span,
}

impl Checker<'_> {
    pub(crate) fn check_arg(&mut self, arg: Arg, expected: TypeId) -> Step<()> {
        match arg {
            Arg::Term(term) => {
                self.visit(term, Want::Check(expected))?;
                Ok(())
            }
            Arg::Known(actual, span) => self.expect(span, expected, actual),
        }
    }

    pub(crate) fn arg_type(&mut self, arg: Arg) -> Step<TypeId> {
        match arg {
            Arg::Term(term) => self.infer(term),
            Arg::Known(ty, _) => Ok(ty),
        }
    }

    pub(crate) fn arg_span(&self, arg: Arg) -> Span {
        match arg {
            Arg::Term(term) => self.module.span(term),
            Arg::Known(_, span) => span,
        }
    }

    pub(crate) fn drop_args(&mut self, args: &[Arg]) -> Step<()> {
        for arg in args {
            if let Arg::Term(term) = arg {
                self.visit(*term, Want::Drop)?;
            }
        }
        Ok(())
    }

    pub(crate) fn call(&mut self, callee: TermId, args: &[Arg], want: Want, span: Span) -> Step<TypeId> {
        let module = self.module;
        let builtins = self.builtins;
        match module.term(callee) {
            Term::Builtin(id) => {
                let builtin = builtins.get(*id);
                if self.refuses(builtin, module.span(callee)) {
                    return Ok(Types::NEVER);
                }
                match builtin.operation {
                    Some(operation) => self.operation(operation, builtin, args, want, span),
                    None => {
                        self.arguments.clear();
                        let ty = self.call_scheme(&builtin.name, &builtin.scheme, args, want, span)?;
                        // The calls in the arguments ended before this one.
                        self.instances.insert(callee, std::mem::take(&mut self.arguments));
                        Ok(ty)
                    }
                }
            }
            Term::Global(global) => match self.global(*global, module.span(callee)) {
                Some(scheme) => self.call_scheme(&module.globals[global.0 as usize].name, &scheme, args, want, span),
                None => {
                    self.drop_args(args)?;
                    Ok(Types::NEVER)
                }
            },
            Term::Local(var) => {
                if let Some(ty) = self.call_loop(*var, args, want, span)? {
                    return Ok(ty);
                }
                let ty = self.infer(callee)?;
                self.call_scheme(&module.vars[var.0 as usize].name, &Scheme::mono(ty), args, want, span)
            }
            _ => {
                let ty = self.infer(callee)?;
                self.call_scheme("the procedure", &Scheme::mono(ty), args, want, span)
            }
        }
    }

    pub(crate) fn call_scheme(&mut self, name: &str, scheme: &Scheme, args: &[Arg], want: Want, span: Span) -> Step<TypeId> {
        let clauses = match self.types.kind(scheme.body).clone() {
            TyKind::Fn(signature) => vec![signature],
            TyKind::CaseFn(clauses) => clauses,
            TyKind::Any => {
                for arg in args {
                    self.check_arg(*arg, Types::ANY)?;
                }
                return Ok(Types::ANY);
            }
            TyKind::Never => {
                self.drop_args(args)?;
                return Ok(Types::NEVER);
            }
            _ => {
                self.problem(span, format!("`{name}` is no procedure, but `{}`", self.show(scheme.body)));
                self.drop_args(args)?;
                return Ok(Types::NEVER);
            }
        };
        let fitting: Vec<&Signature> = clauses.iter().filter(|clause| clause.takes(args.len())).collect();
        match fitting.as_slice() {
            [] => {
                let arities: Vec<String> = clauses.iter().map(Signature::arity).collect();
                self.problem(span, format!("`{name}` takes {} arguments, got {}", arities.join(" or "), args.len()));
                self.drop_args(args)?;
                Ok(Types::NEVER)
            }
            [signature] => self.call_signature(name, &scheme.vars, signature, args, want, span),
            several => {
                // The types of the arguments decide.
                let mut settled = Vec::with_capacity(args.len());
                for arg in args {
                    settled.push(match arg {
                        Arg::Term(term) if self.is_adaptive(*term) => *arg,
                        _ => Arg::Known(self.arg_type(*arg)?, self.arg_span(*arg)),
                    });
                }
                for signature in several {
                    if self.could_take(signature, &scheme.vars, &settled)? {
                        return self.call_signature(name, &scheme.vars, signature, &settled, want, span);
                    }
                }
                let mut shown = Vec::with_capacity(settled.len());
                for arg in &settled {
                    shown.push(match arg {
                        Arg::Known(ty, _) => format!("`{}`", self.show(*ty)),
                        Arg::Term(_) => "`lambda`".to_string(),
                    });
                }
                self.problem(span, format!("`{name}` takes no arguments of these types: {}", shown.join(", ")));
                Ok(Types::NEVER)
            }
        }
    }

    /// Returns whether each known type has the form that `signature` asks for.
    fn could_take(&mut self, signature: &Signature, vars: &[(TyVarId, String)], args: &[Arg]) -> Step<bool> {
        for (index, arg) in args.iter().enumerate() {
            let (Arg::Known(actual, _), Some(param)) = (arg, signature.param(index)) else { continue };
            let fits = match (self.types.kind(param), self.types.kind(*actual)) {
                (TyKind::Var(_), _) | (_, TyKind::Never) => true,
                (TyKind::Vector(_), TyKind::Vector(_)) | (TyKind::FrozenVector(_), TyKind::FrozenVector(_)) => true,
                (TyKind::Fn(_), TyKind::Fn(_) | TyKind::CaseFn(_)) => true,
                (TyKind::List(_), _) => self.types.list_item(*actual)?.is_some(),
                _ if vars.is_empty() || !self.types.has_vars(param) => self.types.is_subtype(*actual, param)?,
                _ => false,
            };
            if !fits {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Returns whether the type of a term depends on what is expected of it.
    fn is_adaptive(&self, term: TermId) -> bool {
        match self.module.term(term) {
            Term::Literal(Literal::Null | Literal::Symbol(_)) | Term::Quoted(..) | Term::MakeEffect(None) => true,
            Term::Lambda(lambda) => lambda.is_bare(),
            Term::CaseLambda(lambdas) => lambdas.iter().all(Lambda::is_bare),
            Term::Builtin(_) | Term::Global(_) => self.is_flexible(term),
            _ => false,
        }
    }

    /// Returns whether a term is a procedure whose result depends on the types of its arguments: a generic one, or `+`.
    pub(crate) fn is_flexible(&self, term: TermId) -> bool {
        match self.module.term(term) {
            Term::Builtin(id) => {
                let builtin = self.builtins.get(*id);
                builtin.operation.is_some() || !builtin.scheme.is_mono()
            }
            Term::Global(global) => self.is_generic(*global),
            _ => false,
        }
    }

    /// Checks a flexible procedure as a value of type `signature`, by calling it with values of the types of the parameters.
    pub(crate) fn check_procedure(&mut self, term: TermId, signature: &Signature, span: Span) -> Step<()> {
        let ty = self.result_for(term, signature, Want::Check(signature.ret), span)?;
        self.expect(span, signature.ret, ty)
    }

    /// Returns the result type of the procedure `term` for arguments of the types of `signature`.
    fn result_for(&mut self, term: TermId, signature: &Signature, want: Want, span: Span) -> Step<TypeId> {
        let module = self.module;
        let lambda = match module.term(term) {
            Term::Lambda(lambda) => Some(lambda),
            Term::CaseLambda(lambdas) => {
                let count = signature.params.len();
                lambdas.iter().find(|lambda| lambda.required() <= count && (lambda.rest.is_some() || count <= lambda.params.len()))
            }
            _ => {
                let args: Vec<Arg> = signature.params.iter().map(|param| Arg::Known(*param, span)).collect();
                return self.call(term, &args, want, span);
            }
        };
        let count = signature.params.len();
        match lambda {
            Some(lambda) if lambda.required() <= count && (lambda.rest.is_some() || count <= lambda.params.len()) => self.infer_result(lambda, signature),
            _ => {
                self.problem(span, format!("lambda arity mismatch: expected {count} parameters"));
                Ok(Types::NEVER)
            }
        }
    }

    fn call_signature(&mut self, name: &str, vars: &[(TyVarId, String)], signature: &Signature, args: &[Arg], want: Want, span: Span) -> Step<TypeId> {
        if vars.is_empty() {
            for (index, arg) in args.iter().enumerate() {
                if let Some(param) = signature.param(index) {
                    self.check_arg(*arg, param)?;
                }
            }
            return Ok(signature.ret);
        }
        let mut solution = Solution { vars: Vec::with_capacity(vars.len()), solved: HashMap::new(), hints: HashMap::new() };
        let mut renamed = HashMap::new();
        for (var, name) in vars {
            let fresh = self.new_type_var(name);
            renamed.insert(*var, self.types.intern(TyKind::Var(fresh))?);
            solution.vars.push((fresh, name.clone()));
        }
        let signature = self.types.replace_signature(signature, &renamed)?;
        if let Some(expected) = want.expected()
            && expected != Types::ANY
        {
            self.add_hints(&mut solution, signature.ret, expected)?;
        }
        let mut later = Vec::with_capacity(args.len());
        let mut literals = Vec::new();
        let mut procedures = Vec::new();
        for (index, arg) in args.iter().enumerate() {
            let Some(param) = signature.param(index) else { continue };
            let vars = solution.vars_of(&self.types, param);
            if vars.iter().all(|var| solution.solved.get(var).is_some_and(|solved| solved.fixed)) {
                let param = self.types.replace(param, &solution.types())?;
                self.check_arg(*arg, param)?;
                continue;
            }
            match arg {
                Arg::Term(term) if self.is_adaptive(*term) => match self.module.term(*term) {
                    Term::Literal(_) | Term::Quoted(..) | Term::MakeEffect(_) => literals.push((*term, param)),
                    _ => procedures.push((*term, param)),
                },
                _ => {
                    let actual = self.arg_type(*arg)?;
                    self.learn(&mut solution, param, actual, Place::Out)?;
                    later.push(Later { param, actual, span: self.arg_span(*arg) });
                }
            }
        }
        for (term, param) in literals {
            self.literal_arg(&mut solution, &mut later, term, param)?;
        }
        for (term, param) in procedures {
            self.procedure_arg(name, &mut solution, &mut later, term, param)?;
        }
        for (var, var_name) in solution.vars.clone() {
            if solution.solved.contains_key(&var) {
                continue;
            }
            let uses = self.types.uses_of(signature.ret, var);
            let hint = solution.hints.get(&var).copied();
            let mut refused = None;
            for Later { param, actual, span } in &later {
                let uses = self.types.uses_of(*param, var);
                if (uses.out || uses.other) && *actual != Types::NEVER {
                    refused = Some((*param, *actual, *span));
                }
            }
            if let Some((param, actual, span)) = refused {
                // The argument does not have the form of the parameter, so it told nothing about the variable.
                self.mismatch(span, param, actual)?;
                return Ok(Types::NEVER);
            }
            if hint.is_none() && uses.other {
                self.problem(span, format!("cannot infer the type `{var_name}` of `{name}`: write `(inst {name} T ...)`"));
            }
            solution.solved.insert(var, Solved { ty: hint.unwrap_or(Types::NEVER), fixed: true });
        }
        let solved = solution.types();
        for Later { param, actual, span } in later {
            let param = self.types.replace(param, &solved)?;
            self.expect(span, param, actual)?;
        }
        self.arguments.clear();
        for (var, _) in &solution.vars {
            self.arguments.push(solved.get(var).copied().unwrap_or(Types::NEVER));
        }
        self.types.replace(signature.ret, &solved)
    }

    /// Learns from the expected type of the result. A variable that has to be the same type there is known from it. Others get hints.
    fn add_hints(&mut self, solution: &mut Solution, ret: TypeId, expected: TypeId) -> Step<()> {
        let mut from_result = Solution { vars: solution.vars.clone(), solved: HashMap::new(), hints: HashMap::new() };
        let expected = match self.types.kind(ret) {
            TyKind::Nullable(_) => expected,
            _ => self.types.without_nil(expected),
        };
        self.learn(&mut from_result, ret, expected, Place::Out)?;
        for (var, solved) in from_result.solved {
            if solved.fixed {
                solution.solved.insert(var, solved);
            } else {
                solution.hints.insert(var, solved.ty);
            }
        }
        Ok(())
    }

    /// Returns `param` with what is known, and with hints for the rest, if that leaves no variable. What it uses is fixed from then on.
    fn settle(&mut self, solution: &mut Solution, param: TypeId) -> Step<Option<TypeId>> {
        let vars = solution.vars_of(&self.types, param);
        if !vars.iter().all(|var| solution.solved.contains_key(var) || solution.hints.contains_key(var)) {
            return Ok(None);
        }
        for var in vars {
            if let Some(solved) = solution.solved.get_mut(&var) {
                solved.fixed = true;
            } else if let Some(ty) = solution.hints.get(&var) {
                solution.solved.insert(var, Solved { ty: *ty, fixed: true });
            }
        }
        Ok(Some(self.types.replace(param, &solution.types())?))
    }

    fn literal_arg(&mut self, solution: &mut Solution, later: &mut Vec<Later>, term: TermId, param: TypeId) -> Step<()> {
        let span = self.module.span(term);
        let mut guessed = solution.hints.clone();
        guessed.extend(solution.types());
        let guess = self.types.replace(param, &guessed)?;
        let is_closed = solution.vars_of(&self.types, guess).is_empty();
        if matches!(self.module.term(term), Term::MakeEffect(_)) || (is_closed && self.literal_fits(term, guess)?) {
            match self.settle(solution, param)? {
                Some(expected) => {
                    self.visit(term, Want::Check(expected))?;
                }
                None => {
                    self.visit(term, Want::Infer)?;
                }
            }
            return Ok(());
        }
        let actual = self.infer(term)?;
        self.learn(solution, param, actual, Place::Out)?;
        later.push(Later { param, actual, span });
        Ok(())
    }

    /// Returns whether a literal is a value of type `ty`, without a report.
    fn literal_fits(&mut self, term: TermId, ty: TypeId) -> Step<bool> {
        let module = self.module;
        self.types.spend(1)?;
        let inner = self.types.without_nil(ty);
        match (module.term(term), self.types.kind(inner).clone()) {
            (Term::Literal(Literal::Symbol(name)), kind) if self.symbol_fits(name, &kind) => Ok(true),
            (Term::Literal(literal), _) => {
                let actual = self.literal(literal)?;
                self.types.is_subtype(actual, ty)
            }
            (Term::Quoted(items, None), TyKind::List(item)) => {
                for term in items {
                    if !self.literal_fits(*term, item)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Checks a procedure without types of its own as an argument. The types of its parameters must be known by now.
    fn procedure_arg(&mut self, name: &str, solution: &mut Solution, later: &mut Vec<Later>, term: TermId, param: TypeId) -> Step<()> {
        let span = self.module.span(term);
        if let Some(expected) = self.settle(solution, param)? {
            self.visit(term, Want::Check(expected))?;
            return Ok(());
        }
        let TyKind::Fn(signature) = self.types.kind(param).clone() else {
            let actual = self.infer(term)?;
            self.learn(solution, param, actual, Place::Out)?;
            later.push(Later { param, actual, span });
            return Ok(());
        };
        let mut known = Signature { params: Vec::with_capacity(signature.params.len()), ..signature.clone() };
        for (index, param) in signature.params.iter().enumerate() {
            match self.settle(solution, *param)? {
                Some(ty) => known.params.push(ty),
                None => {
                    self.problem(span, format!("cannot infer the type of parameter {} of this argument of `{name}`: write it", index + 1));
                    known.params.push(Types::NEVER);
                }
            }
        }
        let actual = self.result_for(term, &known, Want::Infer, span)?;
        self.learn(solution, signature.ret, actual, Place::Out)?;
        later.push(Later { param: signature.ret, actual, span });
        Ok(())
    }

    /// Learns the variables of `param` from a type that goes there. It reports nothing: a type that does not fit is found later.
    fn learn(&mut self, solution: &mut Solution, param: TypeId, actual: TypeId, place: Place) -> Step<()> {
        self.types.spend(1)?;
        if !self.types.has_vars(param) {
            return Ok(());
        }
        match (self.types.kind(param).clone(), self.types.kind(actual).clone()) {
            (TyKind::Var(var), _) => self.learn_var(solution, var, actual, place),
            (TyKind::Nullable(param), TyKind::Nullable(actual)) => self.learn(solution, param, actual, place),
            (TyKind::Nullable(_), TyKind::Prim(Prim::Nil)) => Ok(()),
            (TyKind::Nullable(param), _) => self.learn(solution, param, actual, place),
            (TyKind::List(param), _) => match self.types.list_item(actual)? {
                Some(actual) => self.learn(solution, param, actual, place),
                None => Ok(()),
            },
            (TyKind::FrozenVector(param), TyKind::FrozenVector(actual)) | (TyKind::Coro(param), TyKind::Coro(actual)) => {
                self.learn(solution, param, actual, place)
            }
            (TyKind::Pair(param_head, param_tail), TyKind::Pair(actual_head, actual_tail)) => {
                self.learn(solution, param_head, actual_head, place)?;
                self.learn(solution, param_tail, actual_tail, place)
            }
            (TyKind::Vector(param), TyKind::Vector(actual)) | (TyKind::Box(param), TyKind::Box(actual)) => {
                self.learn(solution, param, actual, Place::Same)
            }
            (TyKind::Table(param_key, param_value), TyKind::Table(actual_key, actual_value))
            | (TyKind::Effect { req: param_key, res: param_value }, TyKind::Effect { req: actual_key, res: actual_value }) => {
                self.learn(solution, param_key, actual_key, Place::Same)?;
                self.learn(solution, param_value, actual_value, Place::Same)
            }
            (TyKind::FrozenTable(param_key, param_value), TyKind::FrozenTable(actual_key, actual_value)) => {
                self.learn(solution, param_key, actual_key, Place::Same)?;
                self.learn(solution, param_value, actual_value, place)
            }
            (TyKind::Fn(param), TyKind::Fn(actual)) => self.learn_signature(solution, &param, &actual, place),
            (TyKind::Fn(param), TyKind::CaseFn(clauses)) => match clauses.iter().find(|clause| clause.takes(param.params.len())) {
                Some(actual) => self.learn_signature(solution, &param, actual, place),
                None => Ok(()),
            },
            (TyKind::Values(params), TyKind::Values(actuals)) if params.len() == actuals.len() => {
                for (param, actual) in params.into_iter().zip(actuals) {
                    self.learn(solution, param, actual, place)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn learn_signature(&mut self, solution: &mut Solution, param: &Signature, actual: &Signature, place: Place) -> Step<()> {
        for (index, taken) in param.params.iter().enumerate() {
            if let Some(actual) = actual.param(index) {
                self.learn(solution, *taken, actual, place.turned())?;
            }
        }
        self.learn(solution, param.ret, actual.ret, place)
    }

    fn learn_var(&mut self, solution: &mut Solution, var: TyVarId, actual: TypeId, place: Place) -> Step<()> {
        // The variables of the enclosing procedure stand for one unknown type each, and a variable stands for one value.
        if !solution.vars.iter().any(|(own, _)| *own == var) || matches!(self.types.kind(actual), TyKind::Values(_)) {
            return Ok(());
        }
        let solved = match (solution.solved.get(&var).copied(), place) {
            (Some(Solved { fixed: true, .. }), _) | (Some(_), Place::In) => return Ok(()),
            (_, Place::Same) => Solved { ty: actual, fixed: true },
            (None, _) => Solved { ty: actual, fixed: false },
            (Some(Solved { ty, .. }), Place::Out) => match self.types.join(ty, actual)? {
                Some(joined) => Solved { ty: joined, fixed: false },
                None => return Ok(()),
            },
        };
        solution.solved.insert(var, solved);
        Ok(())
    }
}
