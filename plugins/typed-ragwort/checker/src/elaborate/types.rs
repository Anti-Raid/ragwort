//! Types in the elaborator. They are terms of the kernel, but the elaborator compares them by its own rules: the kernel then checks what they found.

use std::collections::HashMap;

use ragwort_typekernel::{Base, Count, Ctor, Data, Kernel, Level, Mode, Refusal, Store, Term, TermId as Type};

use crate::builtins::Operation;
use crate::term::{SignatureExpr, Span, TypeExpr, TypeExprKind};
use crate::ty::{Prim, TyKind, TyVarId, TypeId, Types};

use super::{Failure, Step};

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
}

#[derive(Clone, Debug)]
pub struct Struct {
    pub name: String,
    pub fields: Vec<Field>,
    /// Whether untyped code can use the values without breaking a type.
    pub safe: bool,
}

/// What a type is.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Shape {
    Base(Base),
    Nullable(Type),
    /// A procedure with these parameters and this result.
    Function(Vec<Type>, Type),
    List(Type),
    Pair(Type, Type),
    /// The struct with this number in the module.
    Struct(u32),
    Unknown,
}

/// The structs of a module, and what the names of types mean.
#[derive(Debug, Default)]
pub(super) struct Structs {
    pub list: Vec<Struct>,
    names: HashMap<String, u32>,
}

impl Structs {
    /// The numbers of the kernel's data types. Lists and pairs are ordinary declarations for it, and the structs of the module come after them.
    pub const LIST: u32 = 0;
    pub const PAIR: u32 = 1;
    const FIRST: u32 = 2;

    /// Returns the kernel's number for a struct of the module.
    pub fn data(number: u32) -> u32 {
        number + Self::FIRST
    }

    /// Declares `(List a)` and `(Pair a b)`. They are `BuiltinList` and `BuiltinPair` of `Containers.lean`, and the kernel checks them like any other declaration.
    pub fn declare_lists(kernel: &mut Kernel) -> Result<(), Refusal> {
        let store = &mut kernel.store;
        let sort = store.sort(Level::Type(0))?;
        let element = store.var(0)?;
        let whole = Self::list(store, element)?;
        let nil = store.function_type(&[(Count::Erased, sort)], Mode::Total, whole)?;
        // Each type is below the parameters before it.
        let rest_element = store.var(1)?;
        let rest = Self::list(store, rest_element)?;
        let whole_element = store.var(2)?;
        let whole = Self::list(store, whole_element)?;
        let cons = store.function_type(&[(Count::Erased, sort), (Count::Many, element), (Count::Many, rest)], Mode::Total, whole)?;
        let (first, second) = (store.var(3)?, store.var(2)?);
        let whole = Self::pair(store, first, second)?;
        let second = store.var(1)?;
        let pair = store.function_type(&[(Count::Erased, sort), (Count::Erased, sort), (Count::Many, second), (Count::Many, second)], Mode::Total, whole)?;
        let list_kind = store.function_type(&[(Count::Erased, sort)], Mode::Total, sort)?;
        let pair_kind = store.function_type(&[(Count::Erased, sort), (Count::Erased, sort)], Mode::Total, sort)?;
        let (nil, cons) = (Ctor { ty: nil, cells: vec![false] }, Ctor { ty: cons, cells: vec![false; 3] });
        kernel.declare(vec![Data { ty: list_kind, ctors: vec![nil, cons], positive: vec![true], safe: true, exact: Vec::new(), covariant: vec![true] }])?;
        let pair = Ctor { ty: pair, cells: vec![false; 4] };
        kernel.declare(vec![Data { ty: pair_kind, ctors: vec![pair], positive: vec![true; 2], safe: true, exact: Vec::new(), covariant: vec![true; 2] }])?;
        Ok(())
    }

    pub fn list(store: &mut Store, item: Type) -> Result<Type, Refusal> {
        Self::applied(store, Self::LIST, &[item])
    }

    pub fn pair(store: &mut Store, first: Type, rest: Type) -> Result<Type, Refusal> {
        Self::applied(store, Self::PAIR, &[first, rest])
    }

    fn applied(store: &mut Store, data: u32, types: &[Type]) -> Result<Type, Refusal> {
        let mut arguments = store.done();
        for ty in types.iter().rev() {
            arguments = store.add(Term::Arg(Count::Erased, *ty, arguments))?;
        }
        let function = store.add(Term::Data(data))?;
        store.add(Term::App(Mode::Total, function, arguments))
    }

    /// Adds a struct whose fields are not known yet. Returns `false` if the name is in use.
    pub fn name(&mut self, name: &str) -> bool {
        let number = self.list.len() as u32;
        self.add(name);
        self.names.insert(name.to_string(), number).is_none() && Self::basic(name).is_none()
    }

    /// Adds a struct that the module has no name for. Messages show `name`.
    pub fn add(&mut self, name: &str) {
        self.list.push(Struct { name: name.to_string(), fields: Vec::new(), safe: true });
    }

    /// Returns the basic type of this name.
    pub fn basic(name: &str) -> Option<Base> {
        match name {
            "Any" => Some(Base::Any),
            "Never" => Some(Base::Never),
            _ => Prim::ALL.into_iter().find(|prim| prim.as_str() == name).map(Self::base_of),
        }
    }

    /// Returns the kernel's name for a basic type.
    pub fn base_of(prim: Prim) -> Base {
        match prim {
            // Its `Int` has at most 63 bits, which programs cannot ask for.
            Prim::Int => Base::BigInt,
            Prim::Float => Base::Float,
            Prim::Bool => Base::Bool,
            Prim::Number => Base::Number,
            Prim::String => Base::String,
            Prim::Void => Base::Void,
            Prim::Nil => Base::Nil,
            Prim::None => Base::None,
            other => Base::Other(other as u32),
        }
    }

    /// Returns the kernel's name for a type of a library procedure, or nothing if it is no basic type.
    pub fn base_of_kind(kind: &TyKind) -> Option<Base> {
        match kind {
            TyKind::Prim(prim) => Some(Self::base_of(*prim)),
            TyKind::Any => Some(Base::Any),
            TyKind::Never => Some(Base::Never),
            _ => None,
        }
    }

    /// Returns the name that programs have for a basic type.
    fn base_name(base: Base) -> &'static str {
        for prim in Prim::ALL {
            if Self::base_of(prim) == base {
                return prim.as_str();
            }
        }
        match base {
            Base::Never => "Never",
            _ => "Any",
        }
    }

    /// Returns the type that `expr` means.
    pub fn read(&self, store: &mut Store, expr: &TypeExpr) -> Step<Type> {
        match &expr.kind {
            TypeExprKind::Named(name) => {
                if let Some(number) = self.names.get(name) {
                    return Ok(self.struct_type(store, *number)?);
                }
                match Self::basic(name) {
                    Some(base) => Ok(store.base(base)?),
                    None => Err(Failure::problem(expr.span, format!("unknown type `{name}`"))),
                }
            }
            TypeExprKind::Struct(number) if (*number as usize) < self.list.len() => Ok(self.struct_type(store, *number)?),
            TypeExprKind::Struct(_) => Err(Failure::problem(expr.span, "unknown struct")),
            TypeExprKind::Nullable(inner) => {
                let inner = self.read(store, inner)?;
                Ok(self.nullable(store, inner)?)
            }
            TypeExprKind::Fn(signature) => self.read_function(store, signature, expr.span),
            TypeExprKind::CaseFn(_) => Err(Failure::missing(expr.span, "the type `case->`")),
            TypeExprKind::Values(_) => Err(Failure::missing(expr.span, "the type `Values`")),
            TypeExprKind::Record(..) => Err(Failure::missing(expr.span, "the type `Record`")),
            TypeExprKind::Forall(..) => Err(Failure::missing(expr.span, "a generic type")),
            TypeExprKind::Apply(name, arguments) => match (name.as_str(), arguments.as_slice()) {
                ("List", [item]) => {
                    let item = self.read(store, item)?;
                    Ok(Self::list(store, item)?)
                }
                ("Pair", [first, rest]) => {
                    let (first, rest) = (self.read(store, first)?, self.read(store, rest)?);
                    Ok(Self::pair(store, first, rest)?)
                }
                ("List" | "Pair", _) => Err(Failure::problem(expr.span, format!("unknown type `({name} ...)` with {} arguments", arguments.len()))),
                _ => Err(Failure::missing(expr.span, &format!("the type `{name}`"))),
            },
        }
    }

    fn read_function(&self, store: &mut Store, signature: &SignatureExpr, span: Span) -> Step<Type> {
        if signature.optional > 0 || signature.rest.is_some() {
            return Err(Failure::missing(span, "a procedure type with `#:opt` or `#:rest`"));
        }
        let mut params = Vec::with_capacity(signature.params.len());
        for param in &signature.params {
            params.push(self.read(store, param)?);
        }
        let result = self.read(store, &signature.ret)?;
        Ok(Self::function(store, &params, result)?)
    }

    pub fn struct_type(&self, store: &mut Store, number: u32) -> Result<Type, Refusal> {
        Self::applied(store, Self::data(number), &[])
    }

    pub fn function(store: &mut Store, params: &[Type], result: Type) -> Result<Type, Refusal> {
        let mut counted = Vec::with_capacity(params.len());
        for param in params {
            counted.push((Count::Many, *param));
        }
        store.function_type(&counted, Mode::Prog, result)
    }

    /// Returns the type of `#nil` and the values of `ty`. It is `ty` itself if that has `#nil` already.
    pub fn nullable(&self, store: &mut Store, ty: Type) -> Result<Type, Refusal> {
        match Self::shape(store, ty) {
            Shape::Nullable(_) | Shape::Base(Base::Any | Base::Nil) => Ok(ty),
            Shape::Base(Base::Never) => store.base(Base::Nil),
            _ => store.add(Term::Nullable(ty)),
        }
    }

    pub fn shape(store: &Store, ty: Type) -> Shape {
        match store.get(ty) {
            Term::Base(base) => Shape::Base(base),
            Term::Nullable(inner) => Shape::Nullable(inner),
            Term::App(_, function, arguments) => match (store.get(function), store.get(arguments)) {
                (Term::Data(Self::LIST), Term::Arg(_, item, _)) => Shape::List(item),
                (Term::Data(Self::PAIR), Term::Arg(_, first, rest)) => match store.get(rest) {
                    Term::Arg(_, rest, _) => Shape::Pair(first, rest),
                    _ => Shape::Unknown,
                },
                (Term::Data(number), _) if number >= Self::FIRST => Shape::Struct(number - Self::FIRST),
                _ => Shape::Unknown,
            },
            Term::Pi(..) | Term::Ret(..) => {
                let (mut params, mut rest) = (Vec::new(), ty);
                loop {
                    match store.get(rest) {
                        Term::Pi(_, param, next) => {
                            params.push(param);
                            rest = next;
                        }
                        Term::Ret(_, result) => return Shape::Function(params, result),
                        _ => return Shape::Unknown,
                    }
                }
            }
            _ => Shape::Unknown,
        }
    }

    /// Returns whether untyped code can use values of the type without breaking a type.
    pub fn is_any_safe(&self, store: &Store, ty: Type) -> bool {
        match Self::shape(store, ty) {
            Shape::Base(_) => true,
            Shape::Nullable(inner) | Shape::List(inner) => self.is_any_safe(store, inner),
            Shape::Pair(first, rest) => self.is_any_safe(store, first) && self.is_any_safe(store, rest),
            Shape::Function(params, result) => params.iter().all(|param| store.get(*param) == Term::Base(Base::Any)) && self.is_any_safe(store, result),
            Shape::Struct(number) => self.list[number as usize].safe,
            Shape::Unknown => false,
        }
    }

    /// Finds out which structs untyped code can use. One that contains itself is safe if nothing else speaks against it, so this starts with all of them.
    pub fn find_safe(&mut self, store: &Store) {
        let mut changed = true;
        while changed {
            changed = false;
            for number in 0..self.list.len() {
                if !self.list[number].safe {
                    continue;
                }
                let safe = self.list[number].fields.iter().all(|field| {
                    if field.mutable {
                        store.get(field.ty) == Term::Base(Base::Any)
                    } else {
                        self.is_any_safe(store, field.ty)
                    }
                });
                if !safe {
                    self.list[number].safe = false;
                    changed = true;
                }
            }
        }
    }

    /// Returns whether each value of the type `from` can go where `to` is needed.
    pub fn fits(&self, store: &Store, from: Type, to: Type) -> bool {
        self.compare(store, from, to, true)
    }

    /// Returns whether the kernel allows a [`Term::Up`] from one type to the other. For the kernel, `#<null>` and pairs are no lists, so those need a new term.
    pub fn is_up(&self, store: &Store, from: Type, to: Type) -> bool {
        self.compare(store, from, to, false)
    }

    /// Returns whether a value of the type `from` can become one of the type `to`, by steps that take it apart where a [`Term::Up`] is not enough.
    pub fn converts(&self, store: &Store, from: Type, to: Type) -> bool {
        if self.is_up(store, from, to) {
            return true;
        }
        match (Self::shape(store, from), Self::shape(store, to)) {
            (Shape::Nullable(_), _) => false,
            (_, Shape::Nullable(inner)) => self.converts(store, from, inner),
            (Shape::Base(base), Shape::List(_)) => base == Self::base_of(Prim::Null),
            (Shape::Pair(first, rest), Shape::List(item)) => self.converts(store, first, item) && self.converts(store, rest, to),
            (Shape::Pair(first, rest), Shape::Pair(to_first, to_rest)) => self.converts(store, first, to_first) && self.converts(store, rest, to_rest),
            _ => false,
        }
    }

    /// Compares two types. `lists` says whether `#<null>` and pairs that end in a list count as lists.
    fn compare(&self, store: &Store, from: Type, to: Type, lists: bool) -> bool {
        if from == to {
            return true;
        }
        match (Self::shape(store, from), Self::shape(store, to)) {
            (Shape::Base(Base::Never), _) => true,
            (_, Shape::Base(Base::Any)) => self.is_any_safe(store, from),
            (Shape::Base(narrow), Shape::Base(wide)) => narrow.within(wide),
            (Shape::Base(Base::Nil), Shape::Nullable(_)) => true,
            (Shape::Nullable(from), Shape::Nullable(to)) | (Shape::List(from), Shape::List(to)) => self.compare(store, from, to, lists),
            (_, Shape::Nullable(to)) => self.compare(store, from, to, lists),
            (Shape::Pair(first, rest), Shape::Pair(to_first, to_rest)) => self.compare(store, first, to_first, lists) && self.compare(store, rest, to_rest, lists),
            (Shape::Base(base), Shape::List(_)) if lists => base == Self::base_of(Prim::Null),
            (Shape::Pair(first, rest), Shape::List(item)) if lists => self.compare(store, first, item, lists) && self.compare(store, rest, to, lists),
            (Shape::Function(from_params, from_result), Shape::Function(to_params, to_result)) => {
                from_params.len() == to_params.len()
                    && from_params.iter().zip(&to_params).all(|(from, to)| self.compare(store, *to, *from, lists))
                    && self.compare(store, from_result, to_result, lists)
            }
            _ => false,
        }
    }

    /// Returns the type of the items if each value of the type is a list.
    pub fn list_item(&self, store: &mut Store, ty: Type) -> Result<Option<Type>, Refusal> {
        let (mut items, mut rest) = (store.base(Base::Never)?, ty);
        loop {
            match Self::shape(store, rest) {
                Shape::Base(base) if base == Self::base_of(Prim::Null) => return Ok(Some(items)),
                Shape::List(item) => return self.join(store, items, item),
                Shape::Pair(first, next) => {
                    let Some(joined) = self.join(store, items, first)? else { return Ok(None) };
                    items = joined;
                    rest = next;
                }
                _ => return Ok(None),
            }
        }
    }

    /// Returns a type that both types fit, or nothing if only `Any` would do and untyped code could break a value of one of them.
    pub fn join(&self, store: &mut Store, first: Type, second: Type) -> Result<Option<Type>, Refusal> {
        if self.fits(store, first, second) {
            return Ok(Some(second));
        }
        if self.fits(store, second, first) {
            return Ok(Some(first));
        }
        let joined = match (Self::shape(store, first), Self::shape(store, second)) {
            (Shape::Base(first), Shape::Base(second)) if first.within(Base::Number) && second.within(Base::Number) => store.base(Base::Number)?,
            (Shape::Base(Base::Nil), _) => self.nullable(store, second)?,
            (_, Shape::Base(Base::Nil)) => self.nullable(store, first)?,
            (Shape::Nullable(inner), _) => {
                let Some(joined) = self.join(store, inner, second)? else { return Ok(None) };
                self.nullable(store, joined)?
            }
            (_, Shape::Nullable(inner)) => {
                let Some(joined) = self.join(store, first, inner)? else { return Ok(None) };
                self.nullable(store, joined)?
            }
            (Shape::Pair(first, rest), Shape::Pair(other_first, other_rest)) => {
                let (Some(first), Some(rest)) = (self.join(store, first, other_first)?, self.join(store, rest, other_rest)?) else { return self.join_any(store, first, second) };
                Self::pair(store, first, rest)?
            }
            _ => {
                if let (Some(one), Some(other)) = (self.list_item(store, first)?, self.list_item(store, second)?)
                    && let Some(item) = self.join(store, one, other)?
                {
                    return Ok(Some(Self::list(store, item)?));
                }
                return self.join_any(store, first, second);
            }
        };
        Ok(Some(joined))
    }

    fn join_any(&self, store: &mut Store, first: Type, second: Type) -> Result<Option<Type>, Refusal> {
        if self.is_any_safe(store, first) && self.is_any_safe(store, second) {
            return Ok(Some(store.base(Base::Any)?));
        }
        Ok(None)
    }

    /// See [`Elaborated::written`](super::Elaborated::written).
    pub fn written(store: &Store, ty: Type, depth: u32) -> Option<TypeExpr> {
        let depth = depth.checked_sub(1)?;
        let kind = match Self::shape(store, ty) {
            Shape::Base(base) => TypeExprKind::Named(Self::base_name(base).to_string()),
            Shape::Nullable(inner) => TypeExprKind::Nullable(Box::new(Self::written(store, inner, depth)?)),
            Shape::Function(params, result) => {
                let mut written = Vec::with_capacity(params.len());
                for param in params {
                    written.push(Self::written(store, param, depth)?);
                }
                let ret = Box::new(Self::written(store, result, depth)?);
                TypeExprKind::Fn(SignatureExpr { params: written, optional: 0, rest: None, ret })
            }
            Shape::List(item) => TypeExprKind::Apply("List".to_string(), vec![Self::written(store, item, depth)?]),
            Shape::Pair(first, rest) => TypeExprKind::Apply("Pair".to_string(), vec![Self::written(store, first, depth)?, Self::written(store, rest, depth)?]),
            Shape::Struct(number) => TypeExprKind::Struct(number),
            Shape::Unknown => return None,
        };
        Some(TypeExpr { kind, span: Span::default() })
    }

    /// Returns the type as a program writes it.
    pub fn show(&self, store: &Store, ty: Type) -> String {
        match Self::shape(store, ty) {
            Shape::Base(base) => Self::base_name(base).to_string(),
            Shape::Nullable(inner) => match Self::shape(store, inner) {
                Shape::Base(_) | Shape::Struct(_) => format!("{}?", self.show(store, inner)),
                _ => format!("(Nullable {})", self.show(store, inner)),
            },
            Shape::Function(params, result) => {
                let mut shown = Vec::with_capacity(params.len());
                for param in params {
                    shown.push(self.show(store, param));
                }
                format!("(-> ({}) {})", shown.join(" "), self.show(store, result))
            }
            Shape::List(item) => format!("(List {})", self.show(store, item)),
            Shape::Pair(first, rest) => format!("(Pair {} {})", self.show(store, first), self.show(store, rest)),
            Shape::Struct(number) => self.list[number as usize].name.clone(),
            Shape::Unknown => store.show(ty),
        }
    }
}

/// The types that a library procedure takes and returns if it is called with a certain number of arguments, all of them basic.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct HostSignature {
    pub params: Vec<Base>,
    pub result: Base,
}

impl HostSignature {
    /// Returns the signature of a procedure on numbers for `count` arguments of the type `number`, or nothing if `operation` is none. The table of library procedures cannot say that the types of the
    /// arguments pick that of the result.
    pub fn of_numbers(operation: Operation, number: Base, count: usize) -> Option<Self> {
        let result = match operation {
            Operation::Arithmetic => number,
            Operation::NumberTest => Base::Bool,
            // `(exact 2.5)` is `5/2`, and a `Number` can be complex.
            Operation::Exact if number == Base::Float => Base::Number,
            Operation::Inexact if number == Base::BigInt => Base::Float,
            Operation::Exact | Operation::Inexact => number,
            _ => return None,
        };
        Some(Self { params: vec![number; count], result })
    }

    /// Returns the signature of `scheme` for `count` arguments, or nothing if it has a part that is no basic type. A type variable that is the whole type of a
    /// parameter says that the procedure takes anything, so it counts as `Any`.
    pub fn of(types: &Types, scheme: &crate::ty::Scheme, count: usize) -> Option<Self> {
        let TyKind::Fn(signature) = types.kind(scheme.body) else { return None };
        if !signature.takes(count) {
            return None;
        }
        let mut params = Vec::with_capacity(count);
        for index in 0..count {
            let kind = types.kind(signature.param(index)?);
            params.push(match kind {
                TyKind::Var(_) => Base::Any,
                _ => Structs::base_of_kind(kind)?,
            });
        }
        Some(Self { params, result: Structs::base_of_kind(types.kind(signature.ret))? })
    }
}

/// What the type variables of a library procedure stand for.
#[derive(Clone, Copy)]
pub(super) enum Variables<'v> {
    /// The types of one call.
    Known(&'v HashMap<TyVarId, Type>),
    /// The same, where a type stays as the kernel writes it: `(Nullable Any)` does not become `Any`.
    Exact(&'v HashMap<TyVarId, Type>),
    /// The first parameters of the procedure, in this order. See [`GenericSignature`].
    Parameters(&'v [TyVarId]),
}

/// The type of a library procedure that is generic or has lists, if it is called with a certain number of arguments. For the kernel, the procedure is a variable of this type, so the signature is
/// trusted.
pub(super) struct GenericSignature {
    pub variables: Vec<TyVarId>,
    pub params: Vec<TypeId>,
    pub result: TypeId,
}

impl GenericSignature {
    /// Returns the signature for `count` arguments, or nothing if none or several take that many.
    pub fn of(types: &Types, scheme: &crate::ty::Scheme, count: usize) -> Option<Self> {
        let signatures = match types.kind(scheme.body) {
            TyKind::Fn(signature) => std::slice::from_ref(signature),
            TyKind::CaseFn(signatures) => signatures.as_slice(),
            _ => return None,
        };
        let mut fitting = signatures.iter().filter(|signature| signature.takes(count));
        let (Some(signature), None) = (fitting.next(), fitting.next()) else { return None };
        let mut params = Vec::with_capacity(count);
        for index in 0..count {
            params.push(signature.param(index)?);
        }
        let mut variables = Vec::with_capacity(scheme.vars.len());
        for (variable, _) in &scheme.vars {
            variables.push(*variable);
        }
        Some(Self { variables, params, result: signature.ret })
    }

    /// Returns the type of the procedure. It takes the types for its variables first.
    pub fn kernel_type(&self, store: &mut Store, types: &Types) -> Result<Option<Type>, Refusal> {
        let sort = store.sort(Level::Type(0))?;
        let mut params = vec![(Count::Erased, sort); self.variables.len()];
        let variables = Variables::Parameters(&self.variables);
        for (param, depth) in self.params.iter().zip(0..) {
            let Some(param) = Self::translate(store, types, *param, variables, depth)? else { return Ok(None) };
            params.push((Count::Many, param));
        }
        let Some(result) = Self::translate(store, types, self.result, variables, self.params.len() as u32)? else { return Ok(None) };
        store.function_type(&params, Mode::Prog, result).map(Some)
    }

    /// Returns a type of the checker as one of the kernel, or nothing if it has a part that the elaborator does not know. `depth` is the number of parameters between the type and those for the variables.
    pub fn translate(store: &mut Store, types: &Types, ty: TypeId, variables: Variables<'_>, depth: u32) -> Result<Option<Type>, Refusal> {
        if let Some(base) = Structs::base_of_kind(types.kind(ty)) {
            return store.base(base).map(Some);
        }
        match types.kind(ty).clone() {
            TyKind::Var(variable) => match variables {
                Variables::Known(known) | Variables::Exact(known) => Ok(known.get(&variable).copied()),
                Variables::Parameters(list) => match list.iter().rev().position(|found| *found == variable) {
                    Some(distance) => store.var(distance as u32 + depth).map(Some),
                    None => Ok(None),
                },
            },
            TyKind::Nullable(inner) => match Self::translate(store, types, inner, variables, depth)? {
                // `#nil` may be a value of the type already, which only the types of a call tell.
                Some(inner) if matches!(variables, Variables::Known(_)) => Structs::default().nullable(store, inner).map(Some),
                Some(inner) => store.add(Term::Nullable(inner)).map(Some),
                None => Ok(None),
            },
            TyKind::List(item) => match Self::translate(store, types, item, variables, depth)? {
                Some(item) => Structs::list(store, item).map(Some),
                None => Ok(None),
            },
            TyKind::Pair(first, rest) => {
                let (Some(first), Some(rest)) = (Self::translate(store, types, first, variables, depth)?, Self::translate(store, types, rest, variables, depth)?) else { return Ok(None) };
                Structs::pair(store, first, rest).map(Some)
            }
            TyKind::Struct(id) => Structs::default().struct_type(store, id.0).map(Some),
            TyKind::Fn(signature) if signature.optional == 0 && signature.rest.is_none() => {
                let mut params = Vec::with_capacity(signature.params.len());
                for (param, inside) in signature.params.iter().zip(0..) {
                    let Some(param) = Self::translate(store, types, *param, variables, depth + inside)? else { return Ok(None) };
                    params.push((Count::Many, param));
                }
                let Some(result) = Self::translate(store, types, signature.ret, variables, depth + params.len() as u32)? else { return Ok(None) };
                store.function_type(&params, Mode::Prog, result).map(Some)
            }
            _ => Ok(None),
        }
    }
}
