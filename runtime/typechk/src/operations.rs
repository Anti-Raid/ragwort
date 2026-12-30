//! The procedures whose result types follow their arguments: arithmetic, pairs, containers and tables.

use crate::builtins::{Builtin, Operation};
use crate::check::{Arg, Checker, Step, Want};
use crate::term::{Literal, Span, Term};
use crate::ty::{Prim, TyKind, TypeId, Types};

impl Checker<'_> {
    pub(crate) fn operation(&mut self, operation: Operation, builtin: &Builtin, args: &[Arg], want: Want, span: Span) -> Step<TypeId> {
        let name = &builtin.name;
        // `Any` is the type of the combinations of `car` and `cdr`, which all take one argument.
        let arity = match self.types.kind(builtin.scheme.body) {
            TyKind::Fn(signature) => signature.takes(args.len()),
            _ => args.len() == 1,
        };
        if !arity {
            return self.call_scheme(name, &builtin.scheme, args, want, span);
        }
        let wanted = want.expected().map(|ty| self.types.without_nil(ty));
        let kind = wanted.map(|ty| self.types.kind(ty).clone());
        match operation {
            Operation::Arithmetic => {
                let mut result = Types::NEVER;
                for arg in args {
                    let ty = self.number(name, *arg)?;
                    result = Self::widest(result, ty);
                }
                // `(+)` is 0 and `(*)` is 1.
                if args.is_empty() {
                    Ok(Types::prim(Prim::Int))
                } else {
                    Ok(result)
                }
            }
            Operation::Divide => {
                let mut result = Types::NEVER;
                for arg in args {
                    let ty = self.number(name, *arg)?;
                    result = Self::widest(result, ty);
                }
                // The quotient of two integers can be a ratio.
                let is_integer = result == Types::prim(Prim::Int) || result == Types::prim(Prim::BigInt);
                if is_integer {
                    Ok(Types::prim(Prim::Number))
                } else {
                    Ok(result)
                }
            }
            Operation::NumberTest => {
                for arg in args {
                    self.number(name, *arg)?;
                }
                Ok(Types::prim(Prim::Bool))
            }
            Operation::Exact => {
                let ty = self.number(name, args[0])?;
                // `(exact 2.5)` is `5/2`.
                if ty == Types::prim(Prim::Float) {
                    Ok(Types::prim(Prim::Number))
                } else {
                    Ok(ty)
                }
            }
            Operation::Inexact => {
                let ty = self.number(name, args[0])?;
                // A `Number` can be complex.
                let is_integer = ty == Types::prim(Prim::Int) || ty == Types::prim(Prim::BigInt);
                if is_integer {
                    Ok(Types::prim(Prim::Float))
                } else {
                    Ok(ty)
                }
            }
            Operation::Not => {
                self.arg_type(args[0])?;
                Ok(Types::prim(Prim::Bool))
            }
            Operation::PairAccess => {
                let mut ty = self.arg_type(args[0])?;
                let arg_span = self.arg_span(args[0]);
                for letter in name[1..name.len() - 1].bytes().rev() {
                    ty = self.half_of_pair(name, letter, ty, arg_span)?;
                }
                Ok(ty)
            }
            Operation::Cons => match kind {
                Some(TyKind::List(item)) => {
                    self.check_arg(args[0], item)?;
                    let list = self.types.list(item)?;
                    self.check_arg(args[1], list)?;
                    self.types.intern(TyKind::Pair(item, list))
                }
                Some(TyKind::Pair(head, tail)) => {
                    self.check_arg(args[0], head)?;
                    self.check_arg(args[1], tail)?;
                    self.types.intern(TyKind::Pair(head, tail))
                }
                Some(TyKind::Any) => {
                    self.check_args(args, Types::ANY)?;
                    Ok(Types::ANY)
                }
                _ => {
                    let head = self.arg_type(args[0])?;
                    let tail = self.arg_type(args[1])?;
                    // A long chain of `cons` has one short type this way.
                    if let Some(item) = self.types.list_item(tail)?
                        && let Some(item) = self.types.join(head, item)?
                    {
                        let list = self.types.list(item)?;
                        return self.types.intern(TyKind::Pair(item, list));
                    }
                    self.types.intern(TyKind::Pair(head, tail))
                }
            },
            Operation::List => {
                if let Some(TyKind::List(item)) = kind {
                    self.check_args(args, item)?;
                    return self.types.list(item);
                }
                let mut item = Types::NEVER;
                for arg in args {
                    let ty = self.arg_type(*arg)?;
                    item = match self.types.join(item, ty)? {
                        Some(joined) => joined,
                        None => {
                            let message = format!("cannot join list elements `{}` and `{}`", self.show(item), self.show(ty));
                            self.problem(self.arg_span(*arg), message);
                            item
                        }
                    };
                }
                self.types.list(item)
            }
            Operation::Vector | Operation::Box => {
                let item = match (operation, kind) {
                    (Operation::Vector, Some(TyKind::Vector(item))) | (Operation::Box, Some(TyKind::Box(item))) => item,
                    _ => Types::ANY,
                };
                self.check_args(args, item)?;
                if operation == Operation::Vector {
                    self.types.intern(TyKind::Vector(item))
                } else {
                    self.types.intern(TyKind::Box(item))
                }
            }
            Operation::Table => {
                let (key, value) = match kind {
                    Some(TyKind::Table(key, value)) => (key, value),
                    _ => (Types::ANY, Types::ANY),
                };
                if !args.len().is_multiple_of(2) {
                    self.problem(span, "`table` takes a value for each key");
                }
                for (index, arg) in args.iter().enumerate() {
                    if index % 2 == 0 {
                        self.check_arg(*arg, key)?;
                    } else {
                        self.check_arg(*arg, value)?;
                    }
                }
                self.types.intern(TyKind::Table(key, value))
            }
            Operation::Values => {
                if let Some(TyKind::Values(types)) = &kind
                    && types.len() == args.len()
                {
                    for (arg, ty) in args.iter().zip(types) {
                        self.check_arg(*arg, *ty)?;
                    }
                    return self.types.intern(TyKind::Values(types.clone()));
                }
                if let (Some(expected), [arg]) = (want.expected(), args) {
                    self.check_arg(*arg, expected)?;
                    return Ok(expected);
                }
                let mut types = Vec::with_capacity(args.len());
                for arg in args {
                    types.push(self.arg_type(*arg)?);
                }
                self.types.intern(TyKind::Values(types))
            }
            Operation::Apply => self.apply_list(args, span),
            Operation::TableRef => self.table_ref(args, span),
            Operation::TableSet => self.table_set(args, span),
            Operation::TableDelete | Operation::TableHas => self.table_key(operation, name, args),
        }
    }

    fn check_args(&mut self, args: &[Arg], ty: TypeId) -> Step<()> {
        for arg in args {
            self.check_arg(*arg, ty)?;
        }
        Ok(())
    }

    /// Returns the type of an argument that has to be a number, or can be one.
    fn number(&mut self, name: &str, arg: Arg) -> Step<TypeId> {
        let ty = self.arg_type(arg)?;
        match self.types.kind(ty) {
            TyKind::Prim(prim) if prim.is_numeric() => Ok(ty),
            TyKind::Any | TyKind::Never => Ok(ty),
            _ => {
                self.problem(self.arg_span(arg), format!("`{name}` takes numbers, got `{}`", self.show(ty)));
                Ok(Types::NEVER)
            }
        }
    }

    /// Returns the type of the result of arithmetic on two types of numbers. An exact 0 can take the place of a float, as in
    /// `(* 0 1.5)`, so a mix of exact and inexact numbers is only a `Number`.
    fn widest(first: TypeId, second: TypeId) -> TypeId {
        let (int, big) = (Types::prim(Prim::Int), Types::prim(Prim::BigInt));
        if first == second || second == Types::NEVER {
            first
        } else if first == Types::NEVER {
            second
        } else if first == Types::ANY || second == Types::ANY {
            Types::ANY
        } else if (first == int || first == big) && (second == int || second == big) {
            big
        } else {
            Types::prim(Prim::Number)
        }
    }

    fn half_of_pair(&mut self, name: &str, letter: u8, ty: TypeId, span: Span) -> Step<TypeId> {
        let is_head = letter == b'a';
        match *self.types.kind(ty) {
            TyKind::Pair(head, _) if is_head => Ok(head),
            TyKind::Pair(_, tail) => Ok(tail),
            // An empty list raises an error at run time.
            TyKind::List(item) if is_head => Ok(item),
            TyKind::List(_) => Ok(ty),
            TyKind::Never => Ok(ty),
            _ => {
                self.problem(span, format!("type mismatch: `{name}` expected `(Pair A B)` or `(List T)`, got `{}`", self.show(ty)));
                Ok(Types::NEVER)
            }
        }
    }

    fn apply_list(&mut self, args: &[Arg], span: Span) -> Step<TypeId> {
        let callee = self.arg_type(args[0])?;
        let (last, given) = (args[args.len() - 1], &args[1..args.len() - 1]);
        let signature = match self.types.kind(callee).clone() {
            TyKind::Fn(signature) => signature,
            TyKind::Never => {
                self.drop_args(&args[1..])?;
                return Ok(callee);
            }
            _ => {
                self.expect(self.arg_span(args[0]), Types::ANY, callee)?;
                self.check_args(&args[1..], Types::ANY)?;
                return Ok(Types::ANY);
            }
        };
        for (index, arg) in given.iter().enumerate() {
            match signature.param(index) {
                Some(param) => self.check_arg(*arg, param)?,
                None => {
                    self.problem(span, format!("`apply` gives too many arguments: the procedure takes {}", signature.arity()));
                    self.drop_args(&args[1..])?;
                    return Ok(signature.ret);
                }
            }
        }
        // The list has any length, so its items must fit each parameter that is left. A wrong number of them raises an error at run time.
        let list = self.arg_type(last)?;
        let Some(item) = self.types.list_item(list)? else {
            self.problem(self.arg_span(last), format!("`apply` takes a list, got `{}`", self.show(list)));
            return Ok(signature.ret);
        };
        for param in signature.params.iter().skip(given.len()).chain(&signature.rest) {
            self.expect(self.arg_span(last), *param, item)?;
        }
        Ok(signature.ret)
    }

    // Tables.

    /// Returns the key if an argument is a quoted symbol.
    fn constant_key(&self, arg: Arg) -> Option<&str> {
        match arg {
            Arg::Term(term) => match self.module.term(term) {
                Term::Literal(Literal::Symbol(key)) => Some(key),
                _ => None,
            },
            Arg::Known(..) => None,
        }
    }

    /// Returns the type of the field that `key` names in the `struct:` or variant `ty`, and whether it can change. A key that is computed
    /// can name any field, which is only safe if untyped code could do the same.
    fn field(&mut self, table: TypeId, key: Arg) -> Step<Option<(TypeId, bool)>> {
        let span = self.arg_span(key);
        let Some(name) = self.constant_key(key).map(str::to_string) else {
            self.check_arg(key, Types::ANY)?;
            self.expect(span, Types::ANY, table)?;
            return Ok(Some((Types::ANY, true)));
        };
        let Some((owner, fields)) = self.types.fields(table) else { return Ok(None) };
        let found = fields.iter().find(|field| field.name == name).map(|field| (field.ty, field.mutable));
        if found.is_none() {
            self.problem(span, format!("struct `{owner}` has no field `'{name}`"));
        }
        Ok(found)
    }

    fn table_ref(&mut self, args: &[Arg], span: Span) -> Step<TypeId> {
        let table = self.arg_type(args[0])?;
        if self.types.fields(table).is_some() {
            let field = self.field(table, args[1])?;
            self.drop_args(&args[2..])?;
            return Ok(field.map_or(Types::NEVER, |(ty, _)| ty));
        }
        match *self.types.kind(table) {
            TyKind::Table(key, value) | TyKind::FrozenTable(key, value) => {
                self.check_arg(args[1], key)?;
                // Without a default, a key that is not there gives `#nil`.
                let Some(default) = args.get(2) else { return self.types.nullable(value) };
                let default_ty = self.arg_type(*default)?;
                match self.types.join(value, default_ty)? {
                    Some(joined) => Ok(joined),
                    None => {
                        self.mismatch(self.arg_span(*default), value, default_ty)?;
                        Ok(value)
                    }
                }
            }
            TyKind::Any => {
                self.check_args(&args[1..], Types::ANY)?;
                Ok(Types::ANY)
            }
            _ => self.no_table("table-ref", table, args, span),
        }
    }

    fn table_set(&mut self, args: &[Arg], span: Span) -> Step<TypeId> {
        let table = self.arg_type(args[0])?;
        let void = Types::prim(Prim::Void);
        if let Some((owner, _)) = self.types.fields(table) {
            let field = self.field(table, args[1])?;
            match field {
                Some((ty, mutable)) => {
                    if !mutable && let Some(name) = self.constant_key(args[1]).map(str::to_string) {
                        self.problem(self.arg_span(args[1]), format!("cannot mutate immutable field `'{name}` of struct `{owner}`"));
                    }
                    self.check_arg(args[2], ty)?;
                }
                None => self.drop_args(&args[2..])?,
            }
            return Ok(void);
        }
        match *self.types.kind(table) {
            TyKind::Table(key, value) => {
                self.check_arg(args[1], key)?;
                self.check_arg(args[2], value)?;
                Ok(void)
            }
            TyKind::Any => {
                self.check_args(&args[1..], Types::ANY)?;
                Ok(void)
            }
            _ => self.no_table("table-set!", table, args, span),
        }
    }

    /// Checks `table-delete!` and `table-has?`.
    fn table_key(&mut self, operation: Operation, name: &str, args: &[Arg]) -> Step<TypeId> {
        let table = self.arg_type(args[0])?;
        let result = Types::prim(Prim::Bool);
        if let Some((owner, _)) = self.types.fields(table) {
            if operation == Operation::TableDelete {
                self.problem(self.arg_span(args[0]), format!("cannot delete from sealed struct `{owner}`"));
            }
            self.check_arg(args[1], Types::ANY)?;
            return Ok(result);
        }
        match *self.types.kind(table) {
            TyKind::Table(key, _) => {
                self.check_arg(args[1], key)?;
                Ok(result)
            }
            TyKind::Any => {
                self.check_arg(args[1], Types::ANY)?;
                Ok(result)
            }
            TyKind::FrozenTable(key, _) if operation == Operation::TableHas => {
                self.check_arg(args[1], key)?;
                Ok(result)
            }
            _ => self.no_table(name, table, args, self.arg_span(args[0])),
        }
    }

    fn no_table(&mut self, name: &str, ty: TypeId, args: &[Arg], span: Span) -> Step<TypeId> {
        self.drop_args(&args[1..])?;
        if ty != Types::NEVER {
            self.problem(span, format!("`{name}` expected a table, got `{}`", self.show(ty)));
        }
        Ok(Types::NEVER)
    }
}
