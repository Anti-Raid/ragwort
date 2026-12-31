//! What a test tells about the types of variables.

use crate::term::VarId;
use crate::ty::{EnumId, EnumKind, Kinds, Limit, Prim, TyKind, TypeId, Types, VariantId};

/// A test of one value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Test {
    /// A test of the kind of the value. It is true for all values of the kinds `sure`, and for no value outside `possible`. `yes` is the
    /// type of a value of unknown type that passes.
    Kinds { yes: TypeId, possible: Kinds, sure: Kinds },
    /// A test for a `struct:`, an `enum:` or one of its variants.
    Nominal(TypeId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fact {
    pub var: VarId,
    pub test: Test,
    pub holds: bool,
}

/// What is known if a test is true, and what if it is false. Only variables that no `set!` names have facts, so a fact never becomes
/// wrong.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Facts {
    pub yes: Vec<Fact>,
    pub no: Vec<Fact>,
}

impl Facts {
    /// Further facts are dropped, which is always right. Without a limit, a chain of variables that hold tests could double them at
    /// each step.
    const MAX: usize = 16;

    pub fn of(fact: Fact) -> Self {
        Self { yes: vec![fact], no: vec![Fact { holds: !fact.holds, ..fact }] }
    }

    pub fn negated(self) -> Self {
        Self { yes: self.no, no: self.yes }
    }

    /// Adds `more` to `facts`.
    pub fn add(facts: &mut Vec<Fact>, more: &[Fact]) {
        for fact in more {
            if facts.len() == Self::MAX {
                return;
            }
            if !facts.contains(fact) {
                facts.push(*fact);
            }
        }
    }
}

impl Types {
    /// Returns the type of a value of type `ty` for which `test` gave `holds`.
    pub fn narrow(&mut self, ty: TypeId, test: Test, holds: bool) -> Result<TypeId, Limit> {
        self.spend(1)?;
        if ty == Self::NEVER {
            return Ok(ty);
        }
        match (test, holds) {
            (Test::Kinds { yes, possible, .. }, true) => self.with_kinds(ty, yes, possible),
            (Test::Kinds { sure, .. }, false) => self.without_kinds(ty, sure),
            (Test::Nominal(target), true) => self.with_nominal(ty, target),
            (Test::Nominal(target), false) => self.without_nominal(ty, target),
        }
    }

    fn with_kinds(&mut self, ty: TypeId, yes: TypeId, possible: Kinds) -> Result<TypeId, Limit> {
        let kinds = self.kinds(ty);
        if !kinds.meets(possible) {
            return Ok(Self::NEVER);
        }
        match self.kind(ty).clone() {
            // A procedure of unknown type can be called as it is.
            TyKind::Any if matches!(self.kind(yes), TyKind::Fn(_)) => Ok(ty),
            TyKind::Any => Ok(yes),
            _ if kinds.is_inside(possible) => Ok(ty),
            TyKind::Nullable(inner) => {
                let narrowed = if self.kinds(inner).meets(possible) {
                    self.with_kinds(inner, yes, possible)?
                } else {
                    Self::NEVER
                };
                if Kinds::NIL.meets(possible) {
                    self.nullable(narrowed)
                } else {
                    Ok(narrowed)
                }
            }
            TyKind::List(item) => self.half_of_list(ty, item, possible),
            _ if self.is_subtype(yes, ty)? => Ok(yes),
            _ => Ok(ty),
        }
    }

    fn without_kinds(&mut self, ty: TypeId, sure: Kinds) -> Result<TypeId, Limit> {
        if self.kinds(ty).is_inside(sure) {
            return Ok(Self::NEVER);
        }
        match *self.kind(ty) {
            TyKind::Nullable(inner) => {
                let narrowed = self.without_kinds(inner, sure)?;
                if Kinds::NIL.meets(sure) {
                    Ok(narrowed)
                } else {
                    self.nullable(narrowed)
                }
            }
            TyKind::List(item) if sure.meets(Kinds::NULL | Kinds::PAIR) => self.half_of_list(ty, item, Kinds::ALL.without(sure)),
            _ => Ok(ty),
        }
    }

    /// Returns the type of a list `ty` that has one of `kinds`: it is empty, or it is a pair whose tail is a list again.
    fn half_of_list(&mut self, ty: TypeId, item: TypeId, kinds: Kinds) -> Result<TypeId, Limit> {
        match (kinds.meets(Kinds::NULL), kinds.meets(Kinds::PAIR)) {
            (true, true) => Ok(ty),
            (true, false) => Ok(Self::prim(Prim::Null)),
            (false, true) => self.intern(TyKind::Pair(item, ty)),
            (false, false) => Ok(Self::NEVER),
        }
    }

    fn with_nominal(&mut self, ty: TypeId, target: TypeId) -> Result<TypeId, Limit> {
        if ty == Self::ANY {
            return Ok(target);
        }
        if self.is_subtype(ty, target)? {
            return Ok(ty);
        }
        if self.is_subtype(target, ty)? {
            return Ok(target);
        }
        match *self.kind(ty) {
            TyKind::Nullable(inner) => self.with_nominal(inner, target),
            // A value has one type of its own, so it cannot have another one too.
            TyKind::Struct(_) | TyKind::Enum(_) | TyKind::EnumVariant(..) if !self.are_symbols(ty) => Ok(Self::NEVER),
            _ if !self.kinds(ty).meets(self.kinds(target)) => Ok(Self::NEVER),
            _ => Ok(ty),
        }
    }

    fn without_nominal(&mut self, ty: TypeId, target: TypeId) -> Result<TypeId, Limit> {
        if ty == Self::ANY {
            return Ok(ty);
        }
        if self.is_subtype(ty, target)? {
            return Ok(Self::NEVER);
        }
        match (self.kind(ty).clone(), self.kind(target).clone()) {
            (TyKind::Nullable(inner), _) => {
                let narrowed = self.without_nominal(inner, target)?;
                self.nullable(narrowed)
            }
            (TyKind::Enum(id), TyKind::EnumVariant(target_id, variant)) if id == target_id => self.other_variant(ty, id, variant),
            _ => Ok(ty),
        }
    }

    /// Returns the type of the enum `ty` without `variant`: the only other variant, or `ty` if there are several.
    fn other_variant(&mut self, ty: TypeId, id: EnumId, variant: VariantId) -> Result<TypeId, Limit> {
        match (self.enums[id.0 as usize].variants.len(), variant.0) {
            (1, _) => Ok(Self::NEVER),
            (2, position) => self.intern(TyKind::EnumVariant(id, VariantId(1 - position))),
            _ => Ok(ty),
        }
    }

    fn are_symbols(&self, ty: TypeId) -> bool {
        match self.kind(ty) {
            TyKind::Enum(id) | TyKind::EnumVariant(id, _) => self.enums[id.0 as usize].kind == EnumKind::Symbols,
            _ => false,
        }
    }
}
