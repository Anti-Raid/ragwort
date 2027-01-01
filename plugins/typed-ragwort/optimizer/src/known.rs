//! What the modules that were read say about their types, for the modules that import them.
#![forbid(unsafe_code)]

use std::collections::HashMap;

use ragwort::host::expanded::TableTypeId;
use ragwort_typechk::term::{SignatureExpr, TypeExpr, TypeExprKind};

/// A field of a [`KnownStruct`].
#[derive(Clone, Debug)]
pub struct KnownField {
    pub name: String,
    pub ty: TypeExpr,
    pub mutable: bool,
}

/// A `struct:`, an `enum:` or a variant of a module, with the variables that the form defines. The variants of an enum follow it. In its types, [`TypeExprKind::Struct`] is a number of [`Known`].
#[derive(Clone, Debug)]
pub struct KnownStruct {
    pub module: String,
    pub name: String,
    pub maker: u32,
    pub type_slot: u32,
    pub test: u32,
    pub fields: Vec<KnownField>,
    pub kind: KnownKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KnownKind {
    Struct,
    /// An enum with this many variants.
    Enum(u32),
    /// The variant at this position after its enum, from 1 on.
    Variant(u32),
}

/// A table type or an enum of a module that was loaded.
#[derive(Clone, Debug)]
pub struct KnownType {
    pub module: String,
    /// The variable that holds the type.
    pub type_slot: u32,
    /// The variable that holds its test, and the name of that variable.
    pub test: u32,
    pub test_name: String,
}

/// What a variable of a struct is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    Maker,
    Test,
    Type,
    /// The type of an enum, which the variable with its name holds.
    Enum,
}

#[derive(Clone, Debug, Default)]
pub struct Known {
    structs: Vec<KnownStruct>,
    /// The structs by the variables that their forms define.
    parts: HashMap<(String, u32), (u32, Part)>,
    table_types: Vec<KnownType>,
    /// The types of the typed variables of each module, or `None` for a type that is not known.
    variables: HashMap<(String, u32), Option<TypeExpr>>,
}

impl Known {
    /// Adds a struct whose fields come later, since they can mention it, and returns its number.
    pub fn add_struct(&mut self, made: KnownStruct) -> u32 {
        let number = self.structs.len() as u32;
        let own = match made.kind {
            KnownKind::Enum(_) => Part::Enum,
            _ => Part::Type,
        };
        for (slot, part) in [(made.maker, Part::Maker), (made.test, Part::Test), (made.type_slot, own)] {
            self.parts.insert((made.module.clone(), slot), (number, part));
        }
        self.structs.push(made);
        number
    }

    pub fn set_fields(&mut self, number: u32, fields: Vec<KnownField>) {
        self.structs[number as usize].fields = fields;
    }

    pub fn get(&self, number: u32) -> &KnownStruct {
        &self.structs[number as usize]
    }

    /// Adds a type of a module that later modules can require, typed or not. The types get the numbers that [`Known::table_type`] takes, in order.
    pub fn add_table_type(&mut self, made: KnownType) {
        self.table_types.push(made);
    }

    /// Returns the type of tables with this number, or `None` if it is of the module that is being read, or of a library.
    pub fn table_type(&self, id: TableTypeId) -> Option<&KnownType> {
        self.table_types.get(id.0 as usize)
    }

    /// Returns the struct that the variable `slot` of `module` belongs to, and what it is there.
    pub fn part(&self, module: &str, slot: u32) -> Option<(u32, Part)> {
        self.parts.get(&(module.to_string(), slot)).copied()
    }

    pub fn set_variable(&mut self, module: &str, slot: u32, ty: Option<TypeExpr>) {
        self.variables.insert((module.to_string(), slot), ty);
    }

    /// Returns the type of a typed variable, which is `None` if it is not known. Returns nothing for a variable of untyped code.
    pub fn variable(&self, module: &str, slot: u32) -> Option<&Option<TypeExpr>> {
        self.variables.get(&(module.to_string(), slot))
    }

    /// Returns `ty` with the numbers of structs replaced by those in `numbers`, or `None` if one is missing there. It recurses, and the checker limits how deeply types nest.
    pub fn renumbered(ty: &TypeExpr, numbers: &HashMap<u32, u32>) -> Option<TypeExpr> {
        let kind = match &ty.kind {
            TypeExprKind::Named(name) => TypeExprKind::Named(name.clone()),
            TypeExprKind::Nullable(inner) => TypeExprKind::Nullable(Box::new(Self::renumbered(inner, numbers)?)),
            TypeExprKind::Fn(signature) => TypeExprKind::Fn(Self::renumbered_signature(signature, numbers)?),
            TypeExprKind::CaseFn(clauses) => {
                let mut renumbered = Vec::with_capacity(clauses.len());
                for clause in clauses {
                    renumbered.push(Self::renumbered_signature(clause, numbers)?);
                }
                TypeExprKind::CaseFn(renumbered)
            }
            TypeExprKind::Values(items) => TypeExprKind::Values(Self::all_renumbered(items, numbers)?),
            TypeExprKind::Forall(names, body) => TypeExprKind::Forall(names.clone(), Box::new(Self::renumbered(body, numbers)?)),
            TypeExprKind::Apply(name, arguments) => TypeExprKind::Apply(name.clone(), Self::all_renumbered(arguments, numbers)?),
            TypeExprKind::Record(names, types) => TypeExprKind::Record(names.clone(), Self::all_renumbered(types, numbers)?),
            TypeExprKind::Struct(number) => TypeExprKind::Struct(*numbers.get(number)?),
        };
        Some(TypeExpr { kind, span: ty.span })
    }

    fn all_renumbered(types: &[TypeExpr], numbers: &HashMap<u32, u32>) -> Option<Vec<TypeExpr>> {
        let mut renumbered = Vec::with_capacity(types.len());
        for ty in types {
            renumbered.push(Self::renumbered(ty, numbers)?);
        }
        Some(renumbered)
    }

    fn renumbered_signature(signature: &SignatureExpr, numbers: &HashMap<u32, u32>) -> Option<SignatureExpr> {
        let rest = match &signature.rest {
            Some(rest) => Some(Box::new(Self::renumbered(rest, numbers)?)),
            None => None,
        };
        Some(SignatureExpr {
            params: Self::all_renumbered(&signature.params, numbers)?,
            optional: signature.optional,
            rest,
            ret: Box::new(Self::renumbered(&signature.ret, numbers)?),
        })
    }

    /// Adds the numbers of the structs that `ty` mentions to `out`.
    pub fn mentioned(ty: &TypeExpr, out: &mut Vec<u32>) {
        let mut todo = vec![ty];
        while let Some(ty) = todo.pop() {
            match &ty.kind {
                TypeExprKind::Named(_) => {}
                TypeExprKind::Nullable(inner) | TypeExprKind::Forall(_, inner) => todo.push(inner),
                TypeExprKind::Fn(signature) => Self::parts_of(signature, &mut todo),
                TypeExprKind::CaseFn(clauses) => {
                    for clause in clauses {
                        Self::parts_of(clause, &mut todo);
                    }
                }
                TypeExprKind::Values(items) | TypeExprKind::Apply(_, items) | TypeExprKind::Record(_, items) => todo.extend(items),
                TypeExprKind::Struct(number) => out.push(*number),
            }
        }
    }

    fn parts_of<'t>(signature: &'t SignatureExpr, out: &mut Vec<&'t TypeExpr>) {
        out.extend(&signature.params);
        out.extend(signature.rest.as_deref());
        out.push(&signature.ret);
    }
}
