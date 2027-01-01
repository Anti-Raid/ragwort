//! The types of ragwort's library procedures, read from `builtins.rgt`.

use std::collections::HashMap;

use crate::names::{TypeFailure, TypeNames};
use crate::narrow::Test;
use crate::sexpr::SExpr;
use crate::term::{Problem, Span, TypeExpr};
use crate::ty::{Kinds, Limit, Prim, Scheme, TyKind, TyVarId, TypeId, Types};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BuiltinId(pub(crate) u32);

/// A procedure whose result type depends on its arguments in a way that no signature says. Its signature is its type where it is used
/// as a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// Gives a number of the type of its arguments: `Int` for `Int`s, and so on.
    Arithmetic,
    Divide,
    /// Takes any numbers.
    NumberTest,
    Exact,
    Inexact,
    /// `car`, `cdr` and their combinations. The name says which.
    PairAccess,
    Cons,
    List,
    Vector,
    Box,
    Table,
    TableRef,
    TableSet,
    TableDelete,
    TableHas,
    Values,
    Apply,
    Not,
}

impl Operation {
    fn from_name(name: &str) -> Option<Self> {
        let operation = match name {
            "+" | "-" | "*" | "quotient" | "remainder" | "modulo" | "floor-quotient" | "floor-remainder" | "truncate-quotient"
            | "truncate-remainder" | "add1" | "sub1" | "abs" | "square" | "max" | "min" | "floor" | "ceiling" | "truncate" | "round" => {
                Self::Arithmetic
            }
            "/" => Self::Divide,
            "=" | "<" | ">" | "<=" | ">=" | "zero?" | "positive?" | "negative?" | "odd?" | "even?" | "nan?" | "infinite?" | "finite?"
            | "exact?" | "inexact?" => Self::NumberTest,
            "exact" | "inexact->exact" => Self::Exact,
            "inexact" | "exact->inexact" => Self::Inexact,
            "cons" => Self::Cons,
            "list" => Self::List,
            "vector" => Self::Vector,
            "box" => Self::Box,
            "table" => Self::Table,
            "table-ref" => Self::TableRef,
            "table-set!" => Self::TableSet,
            "table-delete!" => Self::TableDelete,
            "table-has?" => Self::TableHas,
            "values" => Self::Values,
            "apply" => Self::Apply,
            "not" => Self::Not,
            _ => {
                let letters = name.strip_prefix('c')?.strip_suffix('r')?;
                if letters.is_empty() || letters.len() > 4 || !letters.bytes().all(|letter| matches!(letter, b'a' | b'd')) {
                    return None;
                }
                Self::PairAccess
            }
        };
        Some(operation)
    }
}

#[derive(Clone, Debug)]
pub struct Builtin {
    pub name: String,
    pub library: String,
    /// `Any` for a procedure without a signature.
    pub scheme: Scheme,
    pub operation: Option<Operation>,
    pub test: Option<Test>,
    /// Whether only untyped code may use the procedure.
    pub untyped_only: bool,
}

#[derive(Debug, Default)]
pub struct Builtins {
    list: Vec<Builtin>,
    ids: HashMap<String, BuiltinId>,
}

impl Builtins {
    pub const SOURCE: &str = include_str!("builtins.rgt");

    pub fn load(types: &mut Types) -> Result<Self, Problem> {
        let names = TypeNames::new();
        let mut builtins = Self::default();
        let mut library = String::new();
        for form in SExpr::read_all(Self::SOURCE)? {
            match form.call() {
                Some(("library", [name])) => library = name.name("a library name")?,
                Some(("untyped", untyped)) => {
                    for name in untyped {
                        builtins.add(name, &library, Scheme::mono(Types::ANY), None)?;
                    }
                }
                Some(("untyped-only", [name])) => {
                    builtins.add(name, &library, Scheme::mono(Types::ANY), None)?;
                    if let Some(added) = builtins.list.last_mut() {
                        added.untyped_only = true;
                    }
                }
                Some(("declare", [name, ty])) => {
                    let scheme = names.scheme(types, &TypeExpr::read(ty)?, &[]).map_err(|failure| Self::failure(ty.span, failure))?;
                    builtins.add(name, &library, scheme, None)?;
                }
                Some(("predicate", [name, yes, sure @ ..])) if sure.len() < 2 => {
                    let mut resolved = Vec::with_capacity(2);
                    for ty in std::iter::once(yes).chain(sure) {
                        let ty_id = names.resolve(types, &TypeExpr::read(ty)?, &[]).map_err(|failure| Self::failure(ty.span, failure))?;
                        resolved.push(ty_id);
                    }
                    let yes = resolved[0];
                    let sure = types.kinds(resolved[resolved.len() - 1]).without(Kinds::OTHER);
                    let test = Test::Kinds { yes, possible: types.kinds(yes), sure };
                    // A test takes a value of any type, also one that is not safe as `Any`.
                    let var = types.fresh_var();
                    let body = Self::test_type(types, var).map_err(|limit| Self::failure(name.span, TypeFailure::Limit(limit)))?;
                    builtins.add(name, &library, Scheme { vars: vec![(var, "a".to_string())], body }, Some(test))?;
                }
                _ => return Err(form.problem("unknown entry in `builtins.rgt`")),
            }
        }
        Ok(builtins)
    }

    fn test_type(types: &mut Types, var: TyVarId) -> Result<TypeId, Limit> {
        let param = types.intern(TyKind::Var(var))?;
        types.function(vec![param], Types::prim(Prim::Bool))
    }

    fn failure(span: Span, failure: TypeFailure) -> Problem {
        match failure {
            TypeFailure::Problem(problem) => problem,
            TypeFailure::Limit(limit) => Problem { message: limit.message().to_string(), span },
        }
    }

    fn add(&mut self, form: &SExpr, library: &str, scheme: Scheme, test: Option<Test>) -> Result<(), Problem> {
        let name = form.name("a procedure name")?;
        if self.ids.contains_key(&name) {
            return Err(form.problem(&format!("`{name}` is in `builtins.rgt` twice")));
        }
        self.ids.insert(name.clone(), BuiltinId(self.list.len() as u32));
        let operation = Operation::from_name(&name);
        self.list.push(Builtin { name, library: library.to_string(), scheme, operation, test, untyped_only: false });
        Ok(())
    }

    pub fn id(&self, name: &str) -> Option<BuiltinId> {
        self.ids.get(name).copied()
    }

    pub fn get(&self, id: BuiltinId) -> &Builtin {
        &self.list[id.0 as usize]
    }

    pub fn iter(&self) -> impl Iterator<Item = &Builtin> {
        self.list.iter()
    }
}
