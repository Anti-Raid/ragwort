//! Interned types, and the relations between them.

use std::collections::{HashMap, HashSet};
use std::ops::{BitAnd, BitOr};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StructId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EnumId(pub u32);

/// The position of a variant in its enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VariantId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TyVarId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Prim {
    Int,
    Float,
    Bool,
    BigInt,
    Number,
    String,
    Char,
    Symbol,
    Keyword,
    Bytes,
    Void,
    Nil,
    None,
    Null,
    Error,
    TableType,
    StringCursor,
    StringBuilder,
    StringBuffer,
    External,
    Syntax,
}

impl Prim {
    pub const ALL: [Prim; 21] = [
        Prim::Int,
        Prim::Float,
        Prim::Bool,
        Prim::BigInt,
        Prim::Number,
        Prim::String,
        Prim::Char,
        Prim::Symbol,
        Prim::Keyword,
        Prim::Bytes,
        Prim::Void,
        Prim::Nil,
        Prim::None,
        Prim::Null,
        Prim::Error,
        Prim::TableType,
        Prim::StringCursor,
        Prim::StringBuilder,
        Prim::StringBuffer,
        Prim::External,
        Prim::Syntax,
    ];

    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|prim| prim.as_str() == name)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Int => "Int",
            Self::Float => "Float",
            Self::Bool => "Bool",
            Self::BigInt => "BigInt",
            Self::Number => "Number",
            Self::String => "String",
            Self::Char => "Char",
            Self::Symbol => "Symbol",
            Self::Keyword => "Keyword",
            Self::Bytes => "Bytes",
            Self::Void => "Void",
            Self::Nil => "Nil",
            Self::None => "None",
            Self::Null => "Null",
            Self::Error => "Error",
            Self::TableType => "TableType",
            Self::StringCursor => "StringCursor",
            Self::StringBuilder => "StringBuilder",
            Self::StringBuffer => "StringBuffer",
            Self::External => "External",
            Self::Syntax => "Syntax",
        }
    }

    pub const fn is_numeric(self) -> bool {
        matches!(self, Self::Int | Self::Float | Self::BigInt | Self::Number)
    }

    fn kinds(self) -> Kinds {
        match self {
            Self::Int => Kinds::FIXNUM,
            Self::Float => Kinds::FLONUM,
            // Arithmetic on large integers can give a small one, so a `BigInt` is an exact integer of any size.
            Self::BigInt => Kinds::INTEGER,
            Self::Number => Kinds::NUMBER,
            Self::Bool => Kinds::BOOL,
            Self::String => Kinds::STRING,
            Self::Char => Kinds::CHAR,
            Self::Symbol => Kinds::SYMBOL,
            Self::Keyword => Kinds::KEYWORD,
            Self::Bytes => Kinds::BYTES,
            Self::Void => Kinds::VOID,
            Self::Nil => Kinds::NIL,
            Self::None => Kinds::NONE,
            Self::Null => Kinds::NULL,
            Self::Error => Kinds::ERROR,
            Self::TableType
            | Self::StringCursor
            | Self::StringBuilder
            | Self::StringBuffer
            | Self::External
            | Self::Syntax => Kinds::OTHER,
        }
    }
}

/// A set of runtime kinds. Predicates narrow by kind, so that two types without a subtype relation, such as a `struct:` and
/// `(Table Any Any)`, are not taken for disjoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kinds(u32);

impl Kinds {
    pub const EMPTY: Kinds = Kinds(0);
    pub const FIXNUM: Kinds = Kinds(1);
    pub const BIGNUM: Kinds = Kinds(1 << 1);
    pub const FLONUM: Kinds = Kinds(1 << 2);
    /// Ratios and complex numbers, which only `Number` holds.
    pub const OTHER_NUMBER: Kinds = Kinds(1 << 3);
    pub const BOOL: Kinds = Kinds(1 << 4);
    pub const STRING: Kinds = Kinds(1 << 5);
    pub const CHAR: Kinds = Kinds(1 << 6);
    pub const SYMBOL: Kinds = Kinds(1 << 7);
    pub const KEYWORD: Kinds = Kinds(1 << 8);
    pub const BYTES: Kinds = Kinds(1 << 9);
    pub const VOID: Kinds = Kinds(1 << 10);
    pub const NIL: Kinds = Kinds(1 << 11);
    pub const NONE: Kinds = Kinds(1 << 12);
    pub const NULL: Kinds = Kinds(1 << 13);
    pub const PAIR: Kinds = Kinds(1 << 14);
    pub const VECTOR: Kinds = Kinds(1 << 15);
    pub const BOX: Kinds = Kinds(1 << 16);
    pub const TABLE: Kinds = Kinds(1 << 17);
    pub const PROCEDURE: Kinds = Kinds(1 << 18);
    pub const COROUTINE: Kinds = Kinds(1 << 19);
    pub const ERROR: Kinds = Kinds(1 << 20);
    /// Kinds that no predicate of the checker tells apart.
    pub const OTHER: Kinds = Kinds(1 << 21);
    pub const INTEGER: Kinds = Kinds(0b11);
    pub const NUMBER: Kinds = Kinds(0b1111);
    pub const ALL: Kinds = Kinds((1 << 22) - 1);

    pub fn without(self, other: Kinds) -> Kinds {
        Kinds(self.0 & !other.0)
    }

    pub fn meets(self, other: Kinds) -> bool {
        self.0 & other.0 != 0
    }

    pub fn is_inside(self, other: Kinds) -> bool {
        self.0 & !other.0 == 0
    }
}

impl BitOr for Kinds {
    type Output = Kinds;

    fn bitor(self, other: Kinds) -> Kinds {
        Kinds(self.0 | other.0)
    }
}

impl BitAnd for Kinds {
    type Output = Kinds;

    fn bitand(self, other: Kinds) -> Kinds {
        Kinds(self.0 & other.0)
    }
}

/// A procedure type. The last `optional` parameters can be omitted, and `rest` is the type of each further argument.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Signature {
    pub params: Vec<TypeId>,
    pub optional: usize,
    pub rest: Option<TypeId>,
    pub ret: TypeId,
}

impl Signature {
    pub fn plain(params: Vec<TypeId>, ret: TypeId) -> Self {
        Self { params, optional: 0, rest: None, ret }
    }

    pub fn required(&self) -> usize {
        self.params.len() - self.optional
    }

    pub fn takes(&self, count: usize) -> bool {
        count >= self.required() && (self.rest.is_some() || count <= self.params.len())
    }

    /// Returns the type of the parameter for argument `index`.
    pub fn param(&self, index: usize) -> Option<TypeId> {
        self.params.get(index).copied().or(self.rest)
    }

    /// Describes the numbers of arguments that a call can have.
    pub fn arity(&self) -> String {
        match (self.rest, self.optional) {
            (Some(_), _) => format!("at least {}", self.required()),
            (None, 0) => self.params.len().to_string(),
            (None, _) => format!("{} to {}", self.required(), self.params.len()),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TyKind {
    Prim(Prim),
    Struct(StructId),
    Enum(EnumId),
    EnumVariant(EnumId, VariantId),
    List(TypeId),
    Pair(TypeId, TypeId),
    FrozenVector(TypeId),
    FrozenTable(TypeId, TypeId),
    Vector(TypeId),
    Box(TypeId),
    Table(TypeId, TypeId),
    Effect { req: TypeId, res: TypeId },
    Coro(TypeId),
    Fn(Signature),
    CaseFn(Vec<Signature>),
    Values(Vec<TypeId>),
    Nullable(TypeId),
    Any,
    Never,
    Var(TyVarId),
}

impl TyKind {
    /// Appends the types that this type is directly made of.
    fn parts(&self, out: &mut Vec<TypeId>) {
        match self {
            TyKind::Prim(_)
            | TyKind::Struct(_)
            | TyKind::Enum(_)
            | TyKind::EnumVariant(..)
            | TyKind::Any
            | TyKind::Never
            | TyKind::Var(_) => {}
            TyKind::List(item)
            | TyKind::FrozenVector(item)
            | TyKind::Vector(item)
            | TyKind::Box(item)
            | TyKind::Coro(item)
            | TyKind::Nullable(item) => out.push(*item),
            TyKind::Pair(first, second)
            | TyKind::FrozenTable(first, second)
            | TyKind::Table(first, second)
            | TyKind::Effect { req: first, res: second } => out.extend([*first, *second]),
            TyKind::Fn(signature) => signature.parts(out),
            TyKind::CaseFn(clauses) => {
                for clause in clauses {
                    clause.parts(out);
                }
            }
            TyKind::Values(items) => out.extend(items),
        }
    }
}

impl Signature {
    fn parts(&self, out: &mut Vec<TypeId>) {
        out.extend(&self.params);
        out.extend(self.rest);
        out.push(self.ret);
    }
}

/// A type with the type variables that each use replaces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scheme {
    pub vars: Vec<(TyVarId, String)>,
    pub body: TypeId,
}

impl Scheme {
    pub fn mono(body: TypeId) -> Self {
        Self { vars: Vec::new(), body }
    }

    pub fn is_mono(&self) -> bool {
        self.vars.is_empty()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub ty: TypeId,
    pub mutable: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructInfo {
    pub name: String,
    pub fields: Vec<Field>,
}

impl StructInfo {
    pub fn field(&self, name: &str) -> Option<&Field> {
        self.fields.iter().find(|field| field.name == name)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantInfo {
    pub name: String,
    pub fields: Vec<Field>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnumKind {
    /// Each variant is a sealed table.
    Tables,
    /// Each variant is a symbol.
    Symbols,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumInfo {
    pub name: String,
    pub kind: EnumKind,
    pub variants: Vec<VariantInfo>,
}

impl EnumInfo {
    pub fn variant(&self, name: &str) -> Option<VariantId> {
        let position = self.variants.iter().position(|variant| variant.name == name)?;
        Some(VariantId(position as u32))
    }
}

/// A limit that stops the checker. Untrusted source must not make it run or allocate without bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Types,
    TypeDepth,
    Work,
    Nesting,
}

impl Limit {
    pub const fn message(self) -> &'static str {
        match self {
            Limit::Types => "too many types: the checker stops here",
            Limit::TypeDepth => "type nested too deeply",
            Limit::Work => "out of fuel while checking types",
            Limit::Nesting => "code nested too deeply",
        }
    }
}

pub const DEFAULT_MAX_TYPES: usize = 65_536;
pub const DEFAULT_MAX_WORK: u64 = 20_000_000;
/// The relations on types recurse to this depth at most.
pub const MAX_TYPE_DEPTH: u32 = 64;
/// The work of storing a remembered relation. It bounds the memory of the caches.
const CACHE_WORK: u64 = 16;
/// The types that a message shows before it is cut.
const DISPLAY_PARTS: usize = 60;

#[derive(Clone, Copy, Debug)]
struct Facts {
    depth: u32,
    has_vars: bool,
}

/// Every type of a module. Equal types have the same id.
#[derive(Debug)]
pub struct Types {
    kinds: Vec<TyKind>,
    facts: Vec<Facts>,
    ids: HashMap<TyKind, TypeId>,
    max_types: usize,
    next_var: u32,
    work_left: u64,
    pub structs: Vec<StructInfo>,
    pub enums: Vec<EnumInfo>,
    any_safe: HashMap<TypeId, bool>,
    subtypes: HashMap<(TypeId, TypeId), bool>,
    joins: HashMap<(TypeId, TypeId), Option<TypeId>>,
}

impl Types {
    pub const ANY: TypeId = TypeId(0);
    pub const NEVER: TypeId = TypeId(1);

    pub fn new() -> Self {
        let mut types = Self {
            kinds: Vec::new(),
            facts: Vec::new(),
            ids: HashMap::new(),
            max_types: usize::MAX,
            next_var: 0,
            work_left: u64::MAX,
            structs: Vec::new(),
            enums: Vec::new(),
            any_safe: HashMap::new(),
            subtypes: HashMap::new(),
            joins: HashMap::new(),
        };
        types.add(TyKind::Any, Facts { depth: 0, has_vars: false });
        types.add(TyKind::Never, Facts { depth: 0, has_vars: false });
        for prim in Prim::ALL {
            types.add(TyKind::Prim(prim), Facts { depth: 0, has_vars: false });
        }
        types
    }

    /// Limits what is made and done from here on.
    pub fn limit(&mut self, types: usize, work: u64) {
        self.max_types = self.kinds.len().saturating_add(types);
        self.work_left = work;
    }

    pub const fn prim(prim: Prim) -> TypeId {
        TypeId(2 + prim as u32)
    }

    pub fn fresh_var(&mut self) -> TyVarId {
        let id = TyVarId(self.next_var);
        self.next_var += 1;
        id
    }

    pub fn kind(&self, id: TypeId) -> &TyKind {
        &self.kinds[id.0 as usize]
    }

    pub fn has_vars(&self, id: TypeId) -> bool {
        self.facts[id.0 as usize].has_vars
    }

    /// Spends `amount` units of the module's work.
    pub fn spend(&mut self, amount: u64) -> Result<(), Limit> {
        match self.work_left.checked_sub(amount) {
            Some(left) => {
                self.work_left = left;
                Ok(())
            }
            None => {
                self.work_left = 0;
                Err(Limit::Work)
            }
        }
    }

    fn add(&mut self, kind: TyKind, facts: Facts) -> TypeId {
        let id = TypeId(self.kinds.len() as u32);
        self.kinds.push(kind.clone());
        self.facts.push(facts);
        self.ids.insert(kind, id);
        id
    }

    pub fn intern(&mut self, kind: TyKind) -> Result<TypeId, Limit> {
        let kind = match kind {
            TyKind::Nullable(inner) => match self.kind(inner) {
                TyKind::Any | TyKind::Nullable(_) | TyKind::Prim(Prim::Nil) => return Ok(inner),
                TyKind::Never => return Ok(Self::prim(Prim::Nil)),
                _ => TyKind::Nullable(inner),
            },
            // One value is the value itself.
            TyKind::Values(items) if items.len() == 1 => return Ok(items[0]),
            other => other,
        };
        if let Some(&id) = self.ids.get(&kind) {
            return Ok(id);
        }
        if self.kinds.len() >= self.max_types {
            return Err(Limit::Types);
        }
        let mut parts = Vec::new();
        kind.parts(&mut parts);
        self.spend(1 + parts.len() as u64)?;
        let mut facts = Facts { depth: 0, has_vars: matches!(kind, TyKind::Var(_)) };
        for part in parts {
            let part = self.facts[part.0 as usize];
            facts.depth = facts.depth.max(part.depth + 1);
            facts.has_vars |= part.has_vars;
        }
        if facts.depth > MAX_TYPE_DEPTH {
            return Err(Limit::TypeDepth);
        }
        Ok(self.add(kind, facts))
    }

    pub fn nullable(&mut self, inner: TypeId) -> Result<TypeId, Limit> {
        self.intern(TyKind::Nullable(inner))
    }

    pub fn list(&mut self, item: TypeId) -> Result<TypeId, Limit> {
        self.intern(TyKind::List(item))
    }

    pub fn function(&mut self, params: Vec<TypeId>, ret: TypeId) -> Result<TypeId, Limit> {
        self.intern(TyKind::Fn(Signature::plain(params, ret)))
    }

    /// Returns the fields of the tables of `ty` with their owner's name, if `ty` is a `struct:` or a variant with a table of its own.
    pub fn fields(&self, ty: TypeId) -> Option<(String, &[Field])> {
        match *self.kind(ty) {
            TyKind::Struct(id) => {
                let info = &self.structs[id.0 as usize];
                Some((info.name.clone(), &info.fields))
            }
            TyKind::EnumVariant(id, variant) => {
                let info = &self.enums[id.0 as usize];
                if info.kind == EnumKind::Symbols {
                    return None;
                }
                let variant = &info.variants[variant.0 as usize];
                Some((format!("{}:{}", info.name, variant.name), &variant.fields))
            }
            _ => None,
        }
    }

    /// Returns the kinds that a value of `ty` can have at run time.
    pub fn kinds(&self, ty: TypeId) -> Kinds {
        match self.kind(ty) {
            TyKind::Prim(prim) => prim.kinds(),
            TyKind::Struct(_) | TyKind::Table(..) | TyKind::FrozenTable(..) => Kinds::TABLE,
            TyKind::Enum(id) | TyKind::EnumVariant(id, _) => match self.enums[id.0 as usize].kind {
                EnumKind::Tables => Kinds::TABLE,
                EnumKind::Symbols => Kinds::SYMBOL,
            },
            TyKind::List(_) => Kinds::NULL | Kinds::PAIR,
            TyKind::Pair(..) => Kinds::PAIR,
            TyKind::Vector(_) | TyKind::FrozenVector(_) => Kinds::VECTOR,
            TyKind::Box(_) => Kinds::BOX,
            // How the runtime stores an effect is not part of its type, so a predicate must not rule anything out.
            TyKind::Effect { .. } | TyKind::Any | TyKind::Var(_) | TyKind::Values(_) => Kinds::ALL,
            TyKind::Coro(_) => Kinds::COROUTINE,
            TyKind::Fn(_) | TyKind::CaseFn(_) => Kinds::PROCEDURE,
            TyKind::Nullable(inner) => self.kinds(*inner) | Kinds::NIL,
            TyKind::Never => Kinds::EMPTY,
        }
    }

    /// Returns `AnySafe(ty)`: whether untyped code can hold a value of `ty` without being able to break its type.
    ///
    /// Every rule is a conjunction, so a type is unsafe exactly if an unsafe type can be reached from it. One walk that visits
    /// each type once decides that, also for recursive types.
    pub fn is_any_safe(&mut self, ty: TypeId) -> Result<bool, Limit> {
        if let Some(&known) = self.any_safe.get(&ty) {
            return Ok(known);
        }
        let mut seen = HashSet::from([ty]);
        let mut queue = vec![ty];
        let mut parts = Vec::new();
        while let Some(next) = queue.pop() {
            self.spend(1)?;
            match self.any_safe.get(&next) {
                Some(true) => continue,
                Some(false) => {
                    self.any_safe.insert(ty, false);
                    return Ok(false);
                }
                None => {}
            }
            if !self.any_safe_parts(next, &mut parts) {
                self.any_safe.insert(ty, false);
                self.any_safe.insert(next, false);
                return Ok(false);
            }
            for part in parts.drain(..) {
                if seen.insert(part) {
                    queue.push(part);
                }
            }
        }
        self.spend(seen.len() as u64 * CACHE_WORK)?;
        for safe in seen {
            self.any_safe.insert(safe, true);
        }
        Ok(true)
    }

    /// Returns `false` if `ty` is unsafe by itself. Otherwise appends the types that must be safe for `ty` to be safe.
    fn any_safe_parts(&self, ty: TypeId, parts: &mut Vec<TypeId>) -> bool {
        match self.kind(ty) {
            TyKind::Prim(_) | TyKind::Never | TyKind::Any => true,
            TyKind::Var(_) | TyKind::Values(_) => false,
            TyKind::Nullable(item) | TyKind::List(item) | TyKind::FrozenVector(item) | TyKind::Coro(item) => {
                parts.push(*item);
                true
            }
            TyKind::Pair(first, second) | TyKind::FrozenTable(first, second) => {
                parts.extend([*first, *second]);
                true
            }
            TyKind::Vector(item) | TyKind::Box(item) => *item == Self::ANY,
            TyKind::Table(first, second) | TyKind::Effect { req: first, res: second } => *first == Self::ANY && *second == Self::ANY,
            TyKind::Fn(signature) => signature.any_safe_parts(parts),
            TyKind::CaseFn(clauses) => {
                for clause in clauses {
                    if !clause.any_safe_parts(parts) {
                        return false;
                    }
                }
                true
            }
            TyKind::Struct(id) => Field::any_safe_parts(&self.structs[id.0 as usize].fields, parts),
            TyKind::Enum(id) => {
                for variant in &self.enums[id.0 as usize].variants {
                    if !Field::any_safe_parts(&variant.fields, parts) {
                        return false;
                    }
                }
                true
            }
            TyKind::EnumVariant(id, variant) => Field::any_safe_parts(&self.enums[id.0 as usize].variants[variant.0 as usize].fields, parts),
        }
    }

    /// Returns whether each value of `sub` is a value of `sup`.
    pub fn is_subtype(&mut self, sub: TypeId, sup: TypeId) -> Result<bool, Limit> {
        if sub == sup || sub == Self::NEVER {
            return Ok(true);
        }
        if sup == Self::ANY {
            return self.is_any_safe(sub);
        }
        self.spend(1)?;
        if let Some(&known) = self.subtypes.get(&(sub, sup)) {
            return Ok(known);
        }
        let answer = self.compare(sub, sup)?;
        if self.facts[sub.0 as usize].depth > 0 && self.facts[sup.0 as usize].depth > 0 {
            self.spend(CACHE_WORK)?;
            self.subtypes.insert((sub, sup), answer);
        }
        Ok(answer)
    }

    fn compare(&mut self, sub: TypeId, sup: TypeId) -> Result<bool, Limit> {
        if let TyKind::Nullable(sup_inner) = *self.kind(sup) {
            let sub_inner = match *self.kind(sub) {
                TyKind::Prim(Prim::Nil) => return Ok(true),
                TyKind::Nullable(inner) => inner,
                _ => sub,
            };
            return self.is_subtype(sub_inner, sup_inner);
        }
        match (self.kind(sub).clone(), self.kind(sup).clone()) {
            (TyKind::Prim(sub), TyKind::Prim(Prim::Number)) => Ok(sub.is_numeric()),
            (TyKind::Prim(Prim::Int), TyKind::Prim(Prim::BigInt)) => Ok(true),
            (TyKind::EnumVariant(sub, _), TyKind::Enum(sup)) => Ok(sub == sup),
            (TyKind::Enum(id) | TyKind::EnumVariant(id, _), TyKind::Prim(Prim::Symbol)) => Ok(self.enums[id.0 as usize].kind == EnumKind::Symbols),
            (TyKind::Prim(Prim::Null), TyKind::List(_)) => Ok(true),
            (TyKind::Pair(head, tail), TyKind::List(item)) => Ok(self.is_subtype(head, item)? && self.is_subtype(tail, sup)?),
            (TyKind::List(sub), TyKind::List(sup))
            | (TyKind::FrozenVector(sub), TyKind::FrozenVector(sup))
            | (TyKind::Coro(sub), TyKind::Coro(sup)) => self.is_subtype(sub, sup),
            (TyKind::Pair(sub_head, sub_tail), TyKind::Pair(sup_head, sup_tail)) => {
                Ok(self.is_subtype(sub_head, sup_head)? && self.is_subtype(sub_tail, sup_tail)?)
            }
            (TyKind::FrozenTable(sub_key, sub_value), TyKind::FrozenTable(sup_key, sup_value)) => {
                Ok(sub_key == sup_key && self.is_subtype(sub_value, sup_value)?)
            }
            (TyKind::Fn(sub), TyKind::Fn(sup)) => self.is_sub_signature(&sub, &sup),
            (TyKind::CaseFn(clauses), TyKind::Fn(sup)) => {
                for clause in &clauses {
                    if self.is_sub_signature(clause, &sup)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            (TyKind::Fn(_) | TyKind::CaseFn(_), TyKind::CaseFn(clauses)) => {
                for clause in clauses {
                    let clause = self.intern(TyKind::Fn(clause))?;
                    if !self.is_subtype(sub, clause)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn is_sub_signature(&mut self, sub: &Signature, sup: &Signature) -> Result<bool, Limit> {
        if sub.required() > sup.required() || (sup.rest.is_some() && sub.rest.is_none()) {
            return Ok(false);
        }
        // One position past the longer list compares the rest parameters.
        for index in 0..=sub.params.len().max(sup.params.len()) {
            let Some(given) = sup.param(index) else { break };
            let Some(taken) = sub.param(index) else { return Ok(false) };
            if !self.is_subtype(given, taken)? {
                return Ok(false);
            }
        }
        self.is_subtype(sub.ret, sup.ret)
    }

    /// Returns the type of the items if every value of `ty` is a proper list.
    pub fn list_item(&mut self, ty: TypeId) -> Result<Option<TypeId>, Limit> {
        let mut items = Self::NEVER;
        let mut rest = ty;
        loop {
            match *self.kind(rest) {
                TyKind::Prim(Prim::Null) => return Ok(Some(items)),
                TyKind::List(item) => return self.join(items, item),
                TyKind::Pair(head, tail) => {
                    let Some(joined) = self.join(items, head)? else { return Ok(None) };
                    items = joined;
                    rest = tail;
                }
                _ => return Ok(None),
            }
        }
    }

    /// Returns a type that has the values of both types, or `None` if only `Any` would do and one of them is not `AnySafe`.
    pub fn join(&mut self, first: TypeId, second: TypeId) -> Result<Option<TypeId>, Limit> {
        if self.is_subtype(first, second)? {
            return Ok(Some(second));
        }
        if self.is_subtype(second, first)? {
            return Ok(Some(first));
        }
        if let Some(&known) = self.joins.get(&(first, second)) {
            return Ok(known);
        }
        let joined = match self.join_parts(first, second)? {
            Some(joined) => Some(joined),
            None if self.is_any_safe(first)? && self.is_any_safe(second)? => Some(Self::ANY),
            None => None,
        };
        self.spend(CACHE_WORK)?;
        self.joins.insert((first, second), joined);
        Ok(joined)
    }

    fn join_parts(&mut self, first: TypeId, second: TypeId) -> Result<Option<TypeId>, Limit> {
        let nil = Self::prim(Prim::Nil);
        let (first_inner, second_inner) = (self.without_nil(first), self.without_nil(second));
        if first_inner != first || second_inner != second || first == nil || second == nil {
            return match self.join(first_inner, second_inner)? {
                Some(inner) => Ok(Some(self.nullable(inner)?)),
                None => Ok(None),
            };
        }
        match (self.kind(first).clone(), self.kind(second).clone()) {
            (TyKind::EnumVariant(first, _), TyKind::EnumVariant(second, _)) if first == second => Ok(Some(self.intern(TyKind::Enum(first))?)),
            (TyKind::Prim(first), TyKind::Prim(second)) if first.is_numeric() && second.is_numeric() => Ok(Some(Self::prim(Prim::Number))),
            (TyKind::FrozenVector(first), TyKind::FrozenVector(second)) => match self.join(first, second)? {
                Some(item) => Ok(Some(self.intern(TyKind::FrozenVector(item))?)),
                None => Ok(None),
            },
            (TyKind::Pair(first_head, first_tail), TyKind::Pair(second_head, second_tail)) => {
                let (Some(head), Some(tail)) = (self.join(first_head, second_head)?, self.join(first_tail, second_tail)?) else { return Ok(None) };
                Ok(Some(self.intern(TyKind::Pair(head, tail))?))
            }
            _ => {
                let (Some(first), Some(second)) = (self.list_item(first)?, self.list_item(second)?) else { return Ok(None) };
                match self.join(first, second)? {
                    Some(item) => Ok(Some(self.list(item)?)),
                    None => Ok(None),
                }
            }
        }
    }

    /// Returns `T` for `T?`, `Never` for `Nil`, and any other type unchanged.
    pub fn without_nil(&self, ty: TypeId) -> TypeId {
        match *self.kind(ty) {
            TyKind::Nullable(inner) => inner,
            TyKind::Prim(Prim::Nil) => Self::NEVER,
            _ => ty,
        }
    }

    /// Returns whether a value can be tested for `ty` at run time.
    pub fn is_checkable(&self, ty: TypeId) -> bool {
        match self.kind(ty) {
            TyKind::Prim(_) | TyKind::Any | TyKind::Struct(_) | TyKind::Enum(_) | TyKind::EnumVariant(..) => true,
            TyKind::Nullable(item) | TyKind::List(item) | TyKind::FrozenVector(item) => self.is_checkable(*item),
            TyKind::Pair(first, second) | TyKind::FrozenTable(first, second) => self.is_checkable(*first) && self.is_checkable(*second),
            TyKind::Vector(item) | TyKind::Box(item) => *item == Self::ANY,
            TyKind::Table(key, value) => *key == Self::ANY && *value == Self::ANY,
            TyKind::Effect { .. } | TyKind::Coro(_) | TyKind::Fn(_) | TyKind::CaseFn(_) | TyKind::Values(_) | TyKind::Never | TyKind::Var(_) => false,
        }
    }

    /// Returns `ty` with each type variable of `solution` replaced.
    pub fn replace(&mut self, ty: TypeId, solution: &HashMap<TyVarId, TypeId>) -> Result<TypeId, Limit> {
        if solution.is_empty() || !self.has_vars(ty) {
            return Ok(ty);
        }
        self.spend(1)?;
        let kind = match self.kind(ty).clone() {
            TyKind::Var(var) => return Ok(solution.get(&var).copied().unwrap_or(ty)),
            TyKind::List(item) => TyKind::List(self.replace(item, solution)?),
            TyKind::FrozenVector(item) => TyKind::FrozenVector(self.replace(item, solution)?),
            TyKind::Vector(item) => TyKind::Vector(self.replace(item, solution)?),
            TyKind::Box(item) => TyKind::Box(self.replace(item, solution)?),
            TyKind::Coro(item) => TyKind::Coro(self.replace(item, solution)?),
            TyKind::Nullable(item) => TyKind::Nullable(self.replace(item, solution)?),
            TyKind::Pair(first, second) => TyKind::Pair(self.replace(first, solution)?, self.replace(second, solution)?),
            TyKind::FrozenTable(key, value) => TyKind::FrozenTable(self.replace(key, solution)?, self.replace(value, solution)?),
            TyKind::Table(key, value) => TyKind::Table(self.replace(key, solution)?, self.replace(value, solution)?),
            TyKind::Effect { req, res } => TyKind::Effect { req: self.replace(req, solution)?, res: self.replace(res, solution)? },
            TyKind::Fn(signature) => TyKind::Fn(self.replace_signature(&signature, solution)?),
            TyKind::CaseFn(clauses) => {
                let mut replaced = Vec::with_capacity(clauses.len());
                for clause in &clauses {
                    replaced.push(self.replace_signature(clause, solution)?);
                }
                TyKind::CaseFn(replaced)
            }
            TyKind::Values(items) => TyKind::Values(self.replace_all(&items, solution)?),
            kind @ (TyKind::Prim(_) | TyKind::Struct(_) | TyKind::Enum(_) | TyKind::EnumVariant(..) | TyKind::Any | TyKind::Never) => kind,
        };
        self.intern(kind)
    }

    fn replace_all(&mut self, items: &[TypeId], solution: &HashMap<TyVarId, TypeId>) -> Result<Vec<TypeId>, Limit> {
        let mut replaced = Vec::with_capacity(items.len());
        for &item in items {
            replaced.push(self.replace(item, solution)?);
        }
        Ok(replaced)
    }

    pub fn replace_signature(&mut self, signature: &Signature, solution: &HashMap<TyVarId, TypeId>) -> Result<Signature, Limit> {
        let rest = match signature.rest {
            Some(rest) => Some(self.replace(rest, solution)?),
            None => None,
        };
        Ok(Signature {
            params: self.replace_all(&signature.params, solution)?,
            optional: signature.optional,
            rest,
            ret: self.replace(signature.ret, solution)?,
        })
    }

    /// Returns where `var` occurs in `ty`.
    pub fn uses_of(&self, ty: TypeId, var: TyVarId) -> Uses {
        if !self.has_vars(ty) {
            return Uses::NONE;
        }
        match self.kind(ty) {
            TyKind::Var(found) => Uses { out: *found == var, other: false },
            TyKind::List(item) | TyKind::FrozenVector(item) | TyKind::Coro(item) | TyKind::Nullable(item) => self.uses_of(*item, var),
            TyKind::Pair(first, second) => self.uses_of(*first, var).and(self.uses_of(*second, var)),
            TyKind::FrozenTable(key, value) => self.uses_of(*key, var).fixed().and(self.uses_of(*value, var)),
            TyKind::Vector(item) | TyKind::Box(item) => self.uses_of(*item, var).fixed(),
            TyKind::Table(first, second) | TyKind::Effect { req: first, res: second } => self.uses_of(*first, var).and(self.uses_of(*second, var)).fixed(),
            TyKind::Fn(signature) => self.uses_in(signature, var),
            TyKind::CaseFn(clauses) => clauses.iter().fold(Uses::NONE, |uses, clause| uses.and(self.uses_in(clause, var))),
            TyKind::Values(items) => items.iter().fold(Uses::NONE, |uses, item| uses.and(self.uses_of(*item, var))),
            TyKind::Prim(_) | TyKind::Struct(_) | TyKind::Enum(_) | TyKind::EnumVariant(..) | TyKind::Any | TyKind::Never => Uses::NONE,
        }
    }

    fn uses_in(&self, signature: &Signature, var: TyVarId) -> Uses {
        let taken = signature.params.iter().chain(&signature.rest).fold(Uses::NONE, |uses, param| uses.and(self.uses_of(*param, var)));
        taken.fixed().and(self.uses_of(signature.ret, var))
    }

    /// Writes `ty` as source code would. `names` names type variables.
    pub fn show(&self, ty: TypeId, names: &HashMap<TyVarId, String>) -> String {
        let mut text = Text { types: self, names, out: String::new(), left: DISPLAY_PARTS };
        text.write(ty);
        text.out
    }
}

impl Default for Types {
    fn default() -> Self {
        Self::new()
    }
}

impl Signature {
    fn any_safe_parts(&self, parts: &mut Vec<TypeId>) -> bool {
        parts.push(self.ret);
        self.params.iter().chain(&self.rest).all(|param| *param == Types::ANY)
    }
}

impl Field {
    /// Untyped code can write a mutable field, so its type must be `Any`. The runtime refuses writes to the others.
    fn any_safe_parts(fields: &[Field], parts: &mut Vec<TypeId>) -> bool {
        for field in fields {
            if !field.mutable {
                parts.push(field.ty);
            } else if field.ty != Types::ANY {
                return false;
            }
        }
        true
    }
}

/// Where a type variable occurs in a type: `out` where the type may be widened, `other` where it must stay as it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Uses {
    pub out: bool,
    pub other: bool,
}

impl Uses {
    pub const NONE: Uses = Uses { out: false, other: false };

    fn and(self, more: Uses) -> Uses {
        Uses { out: self.out || more.out, other: self.other || more.other }
    }

    fn fixed(self) -> Uses {
        Uses { out: false, other: self.out || self.other }
    }
}

/// A type being written. `left` bounds the text, since a type can hold another one many times over.
struct Text<'a> {
    types: &'a Types,
    names: &'a HashMap<TyVarId, String>,
    out: String,
    left: usize,
}

impl Text<'_> {
    fn write(&mut self, ty: TypeId) {
        if self.left == 0 {
            self.out.push('…');
            return;
        }
        self.left -= 1;
        match self.types.kind(ty) {
            TyKind::Prim(prim) => self.out.push_str(prim.as_str()),
            TyKind::Any => self.out.push_str("Any"),
            TyKind::Never => self.out.push_str("Never"),
            TyKind::Var(var) => match self.names.get(var) {
                Some(name) => self.out.push_str(name),
                None => self.out.push_str(&format!("t{}", var.0)),
            },
            TyKind::Struct(id) => self.out.push_str(&self.types.structs[id.0 as usize].name),
            TyKind::Enum(id) => self.out.push_str(&self.types.enums[id.0 as usize].name),
            TyKind::EnumVariant(id, variant) => {
                let info = &self.types.enums[id.0 as usize];
                self.out.push_str(&format!("{}:{}", info.name, info.variants[variant.0 as usize].name));
            }
            TyKind::List(item) => self.apply("List", &[*item]),
            TyKind::Pair(head, tail) => self.apply("Pair", &[*head, *tail]),
            TyKind::FrozenVector(item) => self.apply("FrozenVector", &[*item]),
            TyKind::FrozenTable(key, value) => self.apply("FrozenTable", &[*key, *value]),
            TyKind::Vector(item) => self.apply("Vector", &[*item]),
            TyKind::Box(item) => self.apply("Box", &[*item]),
            TyKind::Table(key, value) => self.apply("Table", &[*key, *value]),
            TyKind::Effect { req, res } => self.apply("Effect", &[*req, *res]),
            TyKind::Coro(ret) => self.apply("Coro", &[*ret]),
            TyKind::Values(items) => self.apply("Values", items),
            TyKind::Fn(signature) => {
                self.out.push_str("(-> ");
                self.params(signature);
                self.out.push(' ');
                self.write(signature.ret);
                self.out.push(')');
            }
            TyKind::CaseFn(clauses) => {
                self.out.push_str("(case->");
                for clause in clauses {
                    self.out.push_str(" (");
                    self.params(clause);
                    self.out.push_str(" -> ");
                    self.write(clause.ret);
                    self.out.push(')');
                }
                self.out.push(')');
            }
            TyKind::Nullable(inner) => {
                let start = self.out.len();
                self.write(*inner);
                if self.out[start..].starts_with('(') {
                    self.out.insert_str(start, "(Nullable ");
                    self.out.push(')');
                } else {
                    self.out.push('?');
                }
            }
        }
    }

    fn apply(&mut self, name: &str, args: &[TypeId]) {
        self.out.push('(');
        self.out.push_str(name);
        for &arg in args {
            self.out.push(' ');
            self.write(arg);
        }
        self.out.push(')');
    }

    fn params(&mut self, signature: &Signature) {
        self.out.push('(');
        for (index, &param) in signature.params.iter().enumerate() {
            if index > 0 {
                self.out.push(' ');
            }
            if index == signature.required() {
                self.out.push_str("#:opt ");
            }
            self.write(param);
        }
        if let Some(rest) = signature.rest {
            if !signature.params.is_empty() {
                self.out.push(' ');
            }
            self.out.push_str("#:rest ");
            self.write(rest);
        }
        self.out.push(')');
    }
}
