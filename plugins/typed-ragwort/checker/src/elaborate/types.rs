//! Types in the elaborator. They are terms of the kernel, but the elaborator compares them by its own rules: the kernel then checks what they found.

use std::collections::HashMap;

use ragwort_typekernel::{Base, Count, Mode, Refusal, Store, Term, TermId as Type};

use crate::term::{SignatureExpr, Span, TypeExpr, TypeExprKind};
use crate::ty::{Prim, TyKind, Types};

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
    /// The struct with this number in the kernel.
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
            TypeExprKind::Forall(..) => Err(Failure::missing(expr.span, "a generic type")),
            TypeExprKind::Apply(name, _) => Err(Failure::missing(expr.span, &format!("the type `{name}`"))),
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
        let function = store.add(Term::Data(number))?;
        store.call(function, &[])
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
            Term::App(_, function, _) => match store.get(function) {
                Term::Data(number) => Shape::Struct(number),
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
            Shape::Nullable(inner) => self.is_any_safe(store, inner),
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
        if from == to {
            return true;
        }
        match (Self::shape(store, from), Self::shape(store, to)) {
            (Shape::Base(Base::Never), _) => true,
            (_, Shape::Base(Base::Any)) => self.is_any_safe(store, from),
            (Shape::Base(narrow), Shape::Base(wide)) => narrow.within(wide),
            (Shape::Base(Base::Nil), Shape::Nullable(_)) => true,
            (Shape::Nullable(from), Shape::Nullable(to)) => self.fits(store, from, to),
            (_, Shape::Nullable(to)) => self.fits(store, from, to),
            (Shape::Function(from_params, from_result), Shape::Function(to_params, to_result)) => {
                from_params.len() == to_params.len()
                    && from_params.iter().zip(&to_params).all(|(from, to)| self.fits(store, *to, *from))
                    && self.fits(store, from_result, to_result)
            }
            _ => false,
        }
    }

    /// Returns the narrowest type that both types fit, or nothing if there is none except perhaps `Any`.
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
            _ => return Ok(None),
        };
        Ok(Some(joined))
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
            Shape::Struct(number) => self.list[number as usize].name.clone(),
            Shape::Unknown => store.show(ty),
        }
    }
}

/// The types that a library procedure takes and returns if it is called with a certain number of arguments, all of them basic.
pub(super) struct HostSignature {
    pub params: Vec<Base>,
    pub result: Base,
}

impl HostSignature {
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
