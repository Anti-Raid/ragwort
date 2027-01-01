//! Turns an expanded module into the terms of the checker.
//!
//! The macros of `scheme/typed` leave the types in properties, and those of ordinary forms leave no trace but the code that they expand to. So `and`, `or`, sequences and named `let`s are found by
//! their shape. Any code of the same shape means the same, whichever macro made it.
#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};

use ragwort::host::expanded::{
    Binder, Binding, Clause, Datum, DatumId, Expression, ExpressionId, Form, Library as Origin, LocalId, Meaning, Module as Expanded, Place, Property, TableTypeId, TypeDeclaration, TypeKind, VariableSlot,
};
use ragwort::host::modules::{MODULES, SCHEME};
use ragwort_typechk::elab::Definitions;
use ragwort_typechk::sexpr::{SExpr, SExprKind, Shape};
use ragwort_typechk::term::{
    Arity, Binding as Bound, FieldDecl, GlobalId, HandleArm, Item, Lambda, Literal, MatchArm, Module, Param, Pattern, Problem, SignatureExpr, Span, Term, TermId, TypeDecl, TypeExpr, TypeExprKind, Use, VarId, VariantDecl,
};

use crate::early::{Early, Name};
use crate::known::{Known, KnownField, KnownKind, KnownStruct, Part};

type Read<T> = Result<T, Problem>;

/// A module for the checker.
pub struct Translated {
    pub module: Module,
    /// The number in [`Known`] of each type of the module.
    pub numbers: Vec<u32>,
    /// Whether the module has typed code.
    pub typed: bool,
}

/// What a variable of a `define-values` gets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Defined {
    Value,
    /// The list of the values after the others.
    Rest,
    /// Code that runs before the values are there mentions it.
    Early,
}

pub struct Translator<'m> {
    expanded: &'m Expanded,
    /// The name of the module's own file.
    file: &'m str,
    definitions: &'m Definitions,
    known: &'m mut Known,
    module: Module,
    numbers: Vec<u32>,
    /// The variables of the checker for the local variables, and how often the code names each of them.
    locals: HashMap<LocalId, VarId>,
    uses: HashMap<LocalId, usize>,
    /// The variables of each `define-values`.
    defined: HashMap<Name, Defined>,
    /// The local variables that are called without arguments.
    jumps: HashSet<LocalId>,
    /// The bodies of the procedures that are read where they are called. See [`Translator::is_jump`].
    bodies: HashMap<LocalId, ExpressionId>,
    /// The variables of the checker for imports.
    imports: HashMap<(String, u32), GlobalId>,
    /// The types that the module defines, by the variables that hold them. Another type can have the same name.
    own_types: HashMap<VariableSlot, TableTypeId>,
    typed: bool,
    depth: u32,
    /// How many more parts of constants and types may be read. Parts can be shared, so they can be more than the module has.
    left: u32,
    problems: Vec<Problem>,
}

impl<'m> Translator<'m> {
    /// Code, constants and types that nest more deeply are refused, since this recurses for them. The checker has the same limit for code.
    const MAX_DEPTH: u32 = 400;
    const MAX_PARTS: u32 = 1 << 20;

    /// Reads `expanded`, the module in `file`, for the checker. The structs of the module are added to `known`.
    pub fn translate(expanded: &'m Expanded, file: &'m str, definitions: &'m Definitions, known: &'m mut Known) -> Result<Translated, Vec<Problem>> {
        let (mut uses, mut jumps) = (HashMap::new(), HashSet::new());
        for expression in expanded.expressions() {
            match expression {
                Expression::Local(local) | Expression::SetLocal(local, _) => *uses.entry(*local).or_insert(0) += 1,
                Expression::Call(procedure, arguments) if arguments.is_empty() => {
                    if let Expression::Local(local) = expanded.expression(*procedure) {
                        jumps.insert(*local);
                    }
                }
                _ => {}
            }
        }
        let mut module = Module::default();
        for variable in &expanded.variables {
            let global = module.global(&variable.name);
            module.globals[global.0 as usize].assigned = variable.assigned;
        }
        let mut translator = Self {
            expanded,
            file,
            definitions,
            known,
            module,
            numbers: Vec::new(),
            locals: HashMap::new(),
            uses,
            defined: HashMap::new(),
            jumps,
            bodies: HashMap::new(),
            imports: HashMap::new(),
            own_types: HashMap::new(),
            typed: false,
            depth: 0,
            left: Self::MAX_PARTS,
            problems: Vec::new(),
        };
        translator.find_types();
        translator.declare_types();
        translator.find_defined_variables();
        for form in &expanded.forms {
            if let Err(problem) = translator.form(form) {
                translator.problems.push(problem);
            }
        }
        if !translator.problems.is_empty() {
            return Err(translator.problems);
        }
        Ok(Translated { module: translator.module, numbers: translator.numbers, typed: translator.typed })
    }

    /// Returns whether `module` is one of ragwort's own libraries.
    pub fn is_library(module: &str) -> bool {
        module == SCHEME.0 || MODULES.iter().any(|(name, _)| *name == module)
    }

    fn missing(span: Span, what: &str) -> Problem {
        Problem { message: format!("not supported yet: {what}"), span }
    }

    /// Returns the place of `id`, or `around` for code that is from no source or from another module.
    fn span(&self, id: ExpressionId, around: Span) -> Span {
        match self.expanded.place(id) {
            Some(Place { file, start, end }) if self.expanded.files.get(file as usize).is_some_and(|name| name == self.file) => Span::new(start as usize, end as usize),
            _ => around,
        }
    }

    // Types

    fn property<'p>(properties: &'p [Property], key: &str) -> Option<&'p Property> {
        properties.iter().find(|property| property.key == key)
    }

    /// Finds the constant for each type that the module defines, in the code that puts it into its variable.
    fn find_types(&mut self) {
        let expanded = self.expanded;
        let mut todo = Vec::new();
        for form in &expanded.forms {
            if let Form::DefineTypes(value) = form {
                todo.push(*value);
            }
        }
        while let Some(id) = todo.pop() {
            let expression = expanded.expression(id);
            if let Expression::SetVariable(slot, value) = expression
                && let Expression::Quote(datum) = expanded.expression(*value)
                && let Datum::TableType(ty) = *expanded.datum(*datum)
            {
                self.own_types.insert(*slot, ty);
            }
            todo.extend(expression.parts());
        }
    }

    /// Adds the types of the module. Any other type with variables is untyped code.
    fn declare_types(&mut self) {
        let expanded = self.expanded;
        let mut own = Vec::new();
        let mut rest = expanded.types.as_slice();
        while let Some((declared, others)) = rest.split_first() {
            let count = if declared.kind == TypeKind::Enum {
                others.iter().take_while(|other| other.kind == TypeKind::Variant).count()
            } else {
                0
            };
            let (variants, others) = others.split_at(count);
            rest = others;
            let named = if declared.kind == TypeKind::Enum {
                variants
            } else {
                std::slice::from_ref(declared)
            };
            let mut fields = Vec::with_capacity(named.len());
            for part in named {
                fields.extend(self.written_fields(part));
            }
            // Without types on all of them, it is untyped code.
            if fields.len() < named.len() {
                for part in std::iter::once(declared).chain(variants) {
                    for slot in [part.slot, part.type_slot, part.test] {
                        self.untyped_variable(GlobalId(slot.0), Span::default());
                    }
                }
                continue;
            }
            self.typed = true;
            // The checks for the type as a value need its constant. Without a constructor, the name itself is the type.
            if named.iter().any(|part| !part.constructor || !self.own_types.contains_key(&part.type_slot)) {
                self.problems.push(Self::missing(Span::default(), &format!("the options of `{}`", declared.name)));
                continue;
            }
            if declared.kind == TypeKind::Enum {
                self.declare_known(declared, KnownKind::Enum(count as u32));
                // Its variable holds the type, which has no tables of its own.
                self.untyped_variable(GlobalId(declared.slot.0), Span::default());
                own.push((declared, None));
                let mut decls = Vec::with_capacity(count);
                for (position, (variant, fields)) in (1..).zip(variants.iter().zip(fields)) {
                    self.declare_known(variant, KnownKind::Variant(position));
                    own.push((variant, Some(fields)));
                    decls.push(VariantDecl {
                        name: Self::variant_name(&declared.name, &variant.name).to_string(),
                        fields: Vec::new(),
                        maker: Some(GlobalId(variant.slot.0)),
                        predicate: Some(GlobalId(variant.test.0)),
                        span: Span::default(),
                    });
                }
                let predicate = GlobalId(declared.test.0);
                self.module.types.push(TypeDecl::Enum { name: declared.name.clone(), symbols: false, variants: decls, predicate, imported: false, span: Span::default() });
            } else {
                self.declare_known(declared, KnownKind::Struct);
                own.push((declared, fields.pop()));
                self.module.types.push(TypeDecl::Struct {
                    name: declared.name.clone(),
                    fields: Vec::new(),
                    maker: GlobalId(declared.slot.0),
                    predicate: GlobalId(declared.test.0),
                    imported: false,
                    span: Span::default(),
                });
            }
        }
        for (position, (declared, fields)) in own.into_iter().enumerate() {
            let Some(fields) = fields else { continue };
            match self.fields(declared, fields) {
                Ok(read) => {
                    let numbers = self.local_to_known();
                    let mut known = Vec::with_capacity(read.len());
                    for field in &read {
                        if let Some(ty) = Known::renumbered(&field.ty, &numbers) {
                            known.push(KnownField { name: field.name.clone(), ty, mutable: field.mutable });
                        }
                    }
                    self.known.set_fields(self.numbers[position], known);
                    self.set_fields(position, read);
                }
                Err(problem) => self.problems.push(problem),
            }
        }
    }

    /// Returns the property with the types of the fields, if the type has one.
    fn written_fields(&self, declared: &TypeDeclaration) -> Option<DatumId> {
        let variable = self.expanded.variables.get(declared.slot.0 as usize)?;
        Self::property(&variable.properties, "fields")?.datum
    }

    fn declare_known(&mut self, declared: &TypeDeclaration, kind: KnownKind) {
        let made = KnownStruct {
            module: self.expanded.name.clone(),
            name: declared.name.clone(),
            maker: declared.slot.0,
            type_slot: declared.type_slot.0,
            test: declared.test.0,
            fields: Vec::new(),
            kind,
        };
        let number = self.known.add_struct(made);
        self.numbers.push(number);
    }

    /// Returns `Circle` for the variant `Shape:Circle`.
    fn variant_name<'n>(whole: &str, variant: &'n str) -> &'n str {
        variant.strip_prefix(whole).and_then(|rest| rest.strip_prefix(':')).unwrap_or(variant)
    }

    /// Sets the fields of the struct or variant at this position, where the variants of an enum count as structs after it.
    fn set_fields(&mut self, position: usize, read: Vec<FieldDecl>) {
        let mut at = 0;
        for decl in &mut self.module.types {
            match decl {
                TypeDecl::Struct { fields, .. } => {
                    if at == position {
                        *fields = read;
                        return;
                    }
                    at += 1;
                }
                TypeDecl::Enum { variants, .. } => {
                    if let Some(variant) = position.checked_sub(at + 1).and_then(|index| variants.get_mut(index)) {
                        variant.fields = read;
                        return;
                    }
                    at += 1 + variants.len();
                }
            }
        }
    }

    fn local_to_known(&self) -> HashMap<u32, u32> {
        (0..).zip(self.numbers.iter().copied()).collect()
    }

    fn wrong_fields(declared: &TypeDeclaration) -> Problem {
        Problem { message: format!("the property `fields` of `{}` does not have its fields", declared.name), span: Span::default() }
    }

    /// Reads the property `(fields ((name Type) ...))` of a struct. A field can also have `#:mutable`, but the module says itself which ones have it.
    fn fields(&mut self, declared: &TypeDeclaration, fields: DatumId) -> Read<Vec<FieldDecl>> {
        let expanded = self.expanded;
        let listed = match expanded.datum(fields) {
            Datum::List(items, None) => items.as_slice(),
            Datum::Null => &[],
            _ => return Err(Self::wrong_fields(declared)),
        };
        if listed.len() != declared.fields.len() {
            return Err(Self::wrong_fields(declared));
        }
        let mut read = Vec::with_capacity(listed.len());
        for (field, written) in declared.fields.iter().zip(listed) {
            let Datum::List(parts, None) = expanded.datum(*written) else { return Err(Self::wrong_fields(declared)) };
            let [name, ty, ..] = parts.as_slice() else { return Err(Self::wrong_fields(declared)) };
            if self.name_of(*name) != Some(&field.name) {
                return Err(Self::wrong_fields(declared));
            }
            read.push(FieldDecl { name: field.name.clone(), ty: self.type_expr(*ty, Span::default())?, mutable: field.mutable, span: Span::default() });
        }
        Ok(read)
    }

    /// Returns the text of a name in a property, whatever it means.
    fn name_of(&self, id: DatumId) -> Option<&'m str> {
        let expanded = self.expanded;
        match expanded.datum(id) {
            Datum::Symbol(name) => Some(name),
            _ => expanded.name(id).map(|name| name.name),
        }
    }

    /// Returns the type that `properties` give, if they do.
    fn written_type(&mut self, properties: &[Property], span: Span) -> Read<Option<TypeExpr>> {
        match Self::property(properties, "type") {
            Some(Property { datum: Some(datum), .. }) => self.type_expr(*datum, span).map(Some),
            Some(_) => Err(Problem { message: "expected a type".to_string(), span }),
            None => Ok(None),
        }
    }

    fn type_expr(&mut self, id: DatumId, span: Span) -> Read<TypeExpr> {
        let mut structs = Vec::new();
        let form = self.type_form(id, span, &mut structs, 0)?;
        let mut ty = TypeExpr::read(&form)?;
        Self::name_structs(&mut ty, &structs);
        Ok(ty)
    }

    /// The names that stand for the structs of a type until it is read. No program can write them.
    fn placeholder(index: usize) -> String {
        format!("\u{0}{index}")
    }

    /// Returns the type `id` as the checker's own data. A name that means a struct becomes a placeholder, and the struct goes to `structs`.
    fn type_form(&mut self, id: DatumId, span: Span, structs: &mut Vec<u32>, depth: u32) -> Read<SExpr> {
        self.spend(span, depth)?;
        let expanded = self.expanded;
        let kind = match expanded.datum(id) {
            Datum::Symbol(name) => SExprKind::Symbol(name.clone()),
            Datum::Keyword(name) => SExprKind::Keyword(name.clone()),
            Datum::Null => SExprKind::List(Shape::Round, Vec::new(), None),
            Datum::List(items, None) => {
                let mut read = Vec::with_capacity(items.len());
                for item in items {
                    read.push(self.type_form(*item, span, structs, depth + 1)?);
                }
                // The macros write `T?` as `(? T)`.
                if let ([mark, _], [_, ty]) = (read.as_slice(), items.as_slice())
                    && mark.symbol() == Some("?")
                {
                    return Err(TypeExpr::short_nullable(self.name_of(*ty).unwrap_or("T"), span));
                }
                SExprKind::List(Shape::Round, read, None)
            }
            Datum::Vector(_) => {
                let Some(name) = expanded.name(id) else { return Err(Problem { message: "expected a type".to_string(), span }) };
                let found = match name.means {
                    Meaning::Variable(slot) => self.known.part(&expanded.name, slot.0),
                    Meaning::Import { module, slot } => self.known.part(module, slot.0),
                    Meaning::Other => None,
                };
                match found {
                    Some((number, Part::Maker | Part::Enum)) => {
                        let local = self.local_struct(number, span)?;
                        structs.push(local);
                        SExprKind::Symbol(Self::placeholder(structs.len() - 1))
                    }
                    _ => SExprKind::Symbol(name.name.to_string()),
                }
            }
            _ => return Err(Problem { message: "expected a type".to_string(), span }),
        };
        Ok(SExpr { kind, span })
    }

    fn name_structs(ty: &mut TypeExpr, structs: &[u32]) {
        match &mut ty.kind {
            TypeExprKind::Named(name) => {
                if let Some(number) = name.strip_prefix('\u{0}').and_then(|index| index.parse::<usize>().ok()).and_then(|index| structs.get(index)) {
                    ty.kind = TypeExprKind::Struct(*number);
                }
            }
            TypeExprKind::Nullable(inner) | TypeExprKind::Forall(_, inner) => Self::name_structs(inner, structs),
            TypeExprKind::Fn(signature) => Self::name_in_signature(signature, structs),
            TypeExprKind::CaseFn(clauses) => {
                for clause in clauses {
                    Self::name_in_signature(clause, structs);
                }
            }
            TypeExprKind::Values(items) | TypeExprKind::Apply(_, items) | TypeExprKind::Record(_, items) => {
                for item in items {
                    Self::name_structs(item, structs);
                }
            }
            TypeExprKind::Struct(_) => {}
        }
    }

    fn name_in_signature(signature: &mut SignatureExpr, structs: &[u32]) {
        for param in signature.params.iter_mut().chain(signature.rest.as_deref_mut()) {
            Self::name_structs(param, structs);
        }
        Self::name_structs(&mut signature.ret, structs);
    }

    fn spend(&mut self, span: Span, depth: u32) -> Read<()> {
        if depth > Self::MAX_DEPTH || self.left == 0 {
            return Err(Problem { message: "this is too large to check".to_string(), span });
        }
        self.left -= 1;
        Ok(())
    }

    // Structs of other modules

    /// Returns the position in this module's types of the struct with the number `number` in [`Known`]. Adds it and the structs that its fields mention if it is new here.
    fn local_struct(&mut self, number: u32, span: Span) -> Read<u32> {
        if let Some(position) = self.numbers.iter().position(|known| *known == number) {
            return Ok(position as u32);
        }
        let first = self.numbers.len();
        self.import_struct(number, span);
        // The list grows while the fields are read.
        let mut at = first;
        while at < self.numbers.len() {
            let mut mentioned = Vec::new();
            for field in &self.known.get(self.numbers[at]).fields {
                Known::mentioned(&field.ty, &mut mentioned);
            }
            for number in mentioned {
                if !self.numbers.contains(&number) {
                    self.import_struct(number, span);
                }
            }
            at += 1;
        }
        let numbers: HashMap<u32, u32> = self.numbers.iter().copied().zip(0..).collect();
        for position in first..self.numbers.len() {
            let mut read = Vec::new();
            for field in &self.known.get(self.numbers[position]).fields {
                let Some(ty) = Known::renumbered(&field.ty, &numbers) else { return Err(Problem { message: "internal error, please report it: an unknown struct".to_string(), span }) };
                read.push(FieldDecl { name: field.name.clone(), ty, mutable: field.mutable, span });
            }
            self.set_fields(position, read);
        }
        match self.numbers.iter().position(|known| *known == number) {
            Some(position) => Ok(position as u32),
            None => Err(Problem { message: "internal error, please report it: an unknown struct".to_string(), span }),
        }
    }

    /// Adds a struct of another module, or an enum with its variants.
    fn import_struct(&mut self, number: u32, span: Span) {
        // A variant comes with its whole enum.
        let number = match self.known.get(number).kind {
            KnownKind::Variant(position) => number - position,
            _ => number,
        };
        let made = self.known.get(number).clone();
        let is_taken = self.module.types.iter().any(|decl| matches!(decl, TypeDecl::Struct { name, .. } | TypeDecl::Enum { name, .. } if *name == made.name));
        let name = if is_taken {
            format!("{} of {}", made.name, made.module)
        } else {
            made.name.clone()
        };
        let decl = match made.kind {
            KnownKind::Enum(count) => {
                let predicate = self.import_part(number, made.test, &format!("{name}?"));
                let mut variants = Vec::with_capacity(count as usize);
                for variant in number + 1..=number + count {
                    let part = self.known.get(variant).clone();
                    let maker = self.import_part(variant, part.maker, &part.name);
                    let test = self.module.global(&format!("{}?", part.name));
                    self.imports.insert((part.module.clone(), part.test), test);
                    variants.push(VariantDecl { name: Self::variant_name(&made.name, &part.name).to_string(), fields: Vec::new(), maker: Some(maker), predicate: Some(test), span });
                }
                TypeDecl::Enum { name, symbols: false, variants, predicate, imported: true, span }
            }
            _ => {
                let maker = self.import_part(number, made.maker, &name);
                let predicate = self.module.global(&format!("{name}?"));
                self.imports.insert((made.module.clone(), made.test), predicate);
                TypeDecl::Struct { name, fields: Vec::new(), maker, predicate, imported: true, span }
            }
        };
        self.module.types.push(decl);
    }

    /// Adds the variable `slot` of a struct of another module, and the number of the struct.
    fn import_part(&mut self, number: u32, slot: u32, name: &str) -> GlobalId {
        let global = self.module.global(name);
        self.imports.insert((self.known.get(number).module.clone(), slot), global);
        self.numbers.push(number);
        global
    }

    // Variables

    fn untyped_variable(&mut self, global: GlobalId, span: Span) {
        self.module.items.push(Item::Untyped { global, arity: None, uses: Vec::new(), span });
    }

    /// Refuses the type of a struct as a value. With it, a program can make a struct whose fields have other types.
    fn refuse_type(&self, number: u32, span: Span) -> Read<()> {
        let made = self.known.get(number);
        if made.fields.iter().all(|field| matches!(&field.ty.kind, TypeExprKind::Named(name) if name == "Any")) {
            return Ok(());
        }
        Err(Problem { message: format!("the type of `{0}` cannot be used as a value, since `{0}` has typed fields", made.name), span })
    }

    /// Returns the variable of the checker for a variable of this module.
    fn own(&self, slot: VariableSlot, span: Span) -> Read<GlobalId> {
        if let Some((number, Part::Type)) = self.known.part(&self.expanded.name, slot.0) {
            self.refuse_type(number, span)?;
        }
        Ok(GlobalId(slot.0))
    }

    /// Returns the variable of the checker for a variable of another module that is no library.
    fn import(&mut self, module: &str, slot: u32, name: &str, span: Span) -> Read<GlobalId> {
        let key = (module.to_string(), slot);
        if let Some(global) = self.imports.get(&key) {
            return Ok(*global);
        }
        if let Some((number, part)) = self.known.part(module, slot) {
            if part == Part::Type {
                self.refuse_type(number, span)?;
            } else if part != Part::Enum {
                self.local_struct(number, span)?;
                if let Some(global) = self.imports.get(&key) {
                    return Ok(*global);
                }
            }
        }
        let ty = self.known.variable(module, slot).cloned();
        let global = self.module.global(name);
        match ty {
            Some(Some(ty)) => {
                let mut mentioned = Vec::new();
                Known::mentioned(&ty, &mut mentioned);
                for number in mentioned {
                    self.local_struct(number, span)?;
                }
                let numbers: HashMap<u32, u32> = self.numbers.iter().copied().zip(0..).collect();
                if let Some(ty) = Known::renumbered(&ty, &numbers) {
                    self.module.items.push(Item::Import { global, ty, span });
                }
            }
            Some(None) => return Err(Problem { message: format!("the type of `{name}` is not known here: write it in the module `{module}`"), span }),
            None => self.untyped_variable(global, span),
        }
        self.imports.insert(key, global);
        Ok(global)
    }

    // Top-level forms

    fn form(&mut self, form: &Form) -> Read<()> {
        let expanded = self.expanded;
        match form {
            Form::Define(slot, value) => {
                let span = self.span(*value, Span::default());
                let global = GlobalId(slot.0);
                let variable = expanded.variables.get(slot.0 as usize).ok_or_else(|| Problem { message: "internal error, please report it: an unknown variable".to_string(), span })?;
                if Self::property(&variable.properties, "typed").is_none() {
                    let uses = self.used(*value, span)?;
                    self.module.items.push(Item::Untyped { global, arity: self.arity(*value), uses, span });
                    return Ok(());
                }
                self.typed = true;
                let ty = self.written_type(&variable.properties, span)?;
                let (ty, value) = self.definition(Name::Variable(*slot), &variable.name, ty, *value, span)?;
                self.module.items.push(Item::Define { global, ty, value, span });
            }
            Form::Expression(value) => {
                let span = self.span(*value, Span::default());
                let uses = self.used(*value, span)?;
                let term = self.term(*value, span);
                self.module.items.push(Item::Expr { uses, term, span });
            }
            Form::DefineTypes(value) => {
                let mut own = Vec::new();
                for declared in &expanded.types {
                    own.extend([declared.slot.0, declared.type_slot.0, declared.test.0]);
                }
                let mut uses = self.used_with(*value, Span::default(), true)?;
                uses.retain(|used| !own.contains(&used.global.0));
                if !uses.is_empty() {
                    let term = Err(Self::missing(Span::default(), "typed code in the definition of a type"));
                    self.module.items.push(Item::Expr { uses, term, span: Span::default() });
                }
            }
        }
        Ok(())
    }

    /// Returns the numbers of arguments that the untyped procedure `value` takes, if it is one with one clause.
    fn arity(&self, value: ExpressionId) -> Option<Arity> {
        let Expression::Lambda(clause) = self.expanded.expression(self.bare(value)) else { return None };
        let optional = clause.parameters.iter().filter(|parameter| parameter.default.is_some()).count();
        Some(Arity { required: clause.parameters.len() - optional, optional, rest: clause.rest.is_some() })
    }

    /// Returns the variables of modules that the untyped code `value` uses.
    fn used(&mut self, value: ExpressionId, span: Span) -> Read<Vec<Use>> {
        self.used_with(value, span, false)
    }

    /// Returns the variables that the untyped code `value` uses. `defines_types` is set for the code that defines types, which has them as constants.
    fn used_with(&mut self, value: ExpressionId, span: Span, defines_types: bool) -> Read<Vec<Use>> {
        let expanded = self.expanded;
        let (mut todo, mut uses) = (vec![(value, span)], Vec::new());
        while let Some((id, around)) = todo.pop() {
            let span = self.span(id, around);
            let expression = expanded.expression(id);
            match expression {
                Expression::Variable(slot) => uses.push(Use { global: self.own_or_type(*slot, span, defines_types)?, span, writes: false }),
                Expression::SetVariable(slot, _) => uses.push(Use { global: GlobalId(slot.0), span, writes: true }),
                Expression::Import { module, slot, name } if !Self::is_library(module) => {
                    let global = self.used_import(module, slot.0, name.as_deref().unwrap_or("a variable"), span)?;
                    uses.push(Use { global, span, writes: false });
                }
                // A test for a struct has the type of the struct, but gives it to nobody.
                Expression::Primitive { name, arguments, spread: false, .. } if name == "table-of-type?" && arguments.len() == 2 => {
                    todo.push((arguments[0], span));
                    continue;
                }
                Expression::Quote(datum) if !defines_types => self.check_constant(*datum, span)?,
                _ => {}
            }
            for part in expression.parts().into_iter().rev() {
                todo.push((part, span));
            }
        }
        Ok(uses)
    }

    fn own_or_type(&self, slot: VariableSlot, span: Span, defines_types: bool) -> Read<GlobalId> {
        if defines_types {
            return Ok(GlobalId(slot.0));
        }
        self.own(slot, span)
    }

    /// Returns the variable for an import that untyped code uses. One whose type is not known gets a variable that untyped code cannot use.
    fn used_import(&mut self, module: &str, slot: u32, name: &str, span: Span) -> Read<GlobalId> {
        if let Some(None) = self.known.variable(module, slot) {
            return Err(Problem { message: format!("untyped code cannot use `{name}`: its type is not known, so write it in the module `{module}`"), span });
        }
        self.import(module, slot, name, span)
    }

    /// Refuses a constant with the type of a struct that has typed fields. See [`Translator::refuse_type`].
    fn check_constant(&self, datum: DatumId, span: Span) -> Read<()> {
        let Datum::TableType(id) = *self.expanded.datum(datum) else { return Ok(()) };
        let own = self.expanded.types.iter().find(|declared| self.own_types.get(&declared.type_slot) == Some(&id));
        let part = match (own, self.known.table_type(id)) {
            (Some(declared), _) => self.known.part(&self.expanded.name, declared.type_slot.0),
            (None, Some(made)) => self.known.part(&made.module, made.type_slot),
            (None, None) => None,
        };
        if let Some((number, _)) = part {
            self.refuse_type(number, span)?;
        }
        Ok(())
    }

    // Terms

    /// Returns the expression inside of the properties around `id`, but for a `type`, which means something.
    fn bare(&self, id: ExpressionId) -> ExpressionId {
        let mut id = id;
        while let Expression::Property(property, value) = self.expanded.expression(id) {
            if property.key == "type" {
                break;
            }
            id = *value;
        }
        id
    }

    /// Returns the fast and the safe version of an `rg/unsafe`, which the data of a module has as `(if (quote #t) fast safe)`.
    fn versions(module: &Expanded, value: ExpressionId) -> Option<(ExpressionId, ExpressionId)> {
        let Expression::If { test, then, other } = module.expression(value) else { return None };
        match module.expression(*test) {
            Expression::Quote(datum) if *module.datum(*datum) == Datum::Boolean(true) && module.place(*test).is_none() => Some((*then, *other)),
            _ => None,
        }
    }

    fn term(&mut self, id: ExpressionId, around: Span) -> Read<TermId> {
        let span = self.span(id, around);
        self.depth += 1;
        let term = if self.depth > Self::MAX_DEPTH {
            Err(Problem { message: "this code is nested too deeply to check".to_string(), span })
        } else {
            self.term_inside(id, span)
        };
        self.depth -= 1;
        term
    }

    fn terms(&mut self, ids: &[ExpressionId], span: Span) -> Read<Vec<TermId>> {
        let mut terms = Vec::with_capacity(ids.len());
        for &id in ids {
            terms.push(self.term(id, span)?);
        }
        Ok(terms)
    }

    fn term_inside(&mut self, id: ExpressionId, span: Span) -> Read<TermId> {
        let expanded = self.expanded;
        let term = match expanded.expression(id) {
            Expression::Quote(datum) => return self.constant(*datum, span, 0),
            Expression::Local(local) => Term::Local(self.local(*local, span)?),
            Expression::Variable(slot) => Term::Global(self.own(*slot, span)?),
            Expression::Import { module, slot, name } => {
                let name = name.as_deref().unwrap_or("a variable");
                if Self::is_library(module) {
                    return self.builtin(name, span);
                }
                Term::Global(self.import(module, slot.0, name, span)?)
            }
            Expression::If { test, then, other } => {
                let test = self.term(*test, span)?;
                Term::If { test, then: self.term(*then, span)?, other: self.term(*other, span)? }
            }
            Expression::Let(bindings, body) => return self.let_term(bindings, *body, span),
            Expression::Letrec(bindings, body) => {
                if let Some(handle) = self.handle_term(bindings, *body, span)? {
                    return Ok(handle);
                }
                for binding in bindings {
                    self.bind(&binding.binder);
                }
                self.find_defined(bindings);
                let mut bound = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    let ty = self.written_type(&binding.binder.properties, span)?;
                    let name = binding.binder.name.as_deref().unwrap_or("_");
                    let (ty, mut value) = self.definition(Name::Local(binding.binder.local), name, ty, binding.value, self.span(binding.value, span))?;
                    if self.is_dropped(&binding.binder) {
                        // An expression between definitions, whose value can have any type.
                        let void = self.module.add(Term::Literal(Literal::Void), span);
                        value = self.module.add(Term::Sequence(vec![value, void]), span);
                    }
                    bound.push(Bound { var: self.local(binding.binder.local, span)?, ty, value });
                }
                Term::Letrec(bound, self.term(*body, span)?)
            }
            Expression::SetLocal(local, value) => {
                let value = self.term(*value, span)?;
                let var = self.local(*local, span)?;
                self.module.vars[var.0 as usize].assigned = true;
                Term::SetLocal(var, value)
            }
            Expression::SetVariable(slot, value) => Term::SetGlobal(GlobalId(slot.0), self.term(*value, span)?),
            Expression::Call(procedure, arguments) => {
                if let Some(found) = self.loop_term(*procedure, arguments, span)? {
                    return Ok(found);
                }
                if let Expression::Local(local) = expanded.expression(*procedure)
                    && let Some(body) = self.bodies.get(local).copied()
                {
                    return self.term(body, span);
                }
                let procedure = self.term(*procedure, span)?;
                Term::Call(procedure, self.terms(arguments, span)?)
            }
            Expression::Primitive { library, name, arguments, spread } => return self.primitive(*library, name, arguments, *spread, span),
            Expression::Lambda(clause) => Term::Lambda(self.lambda(clause, span)?),
            Expression::CaseLambda(clauses) => {
                let mut read = Vec::with_capacity(clauses.len());
                for clause in clauses {
                    read.push(self.lambda(clause, span)?);
                }
                Term::CaseLambda(read)
            }
            Expression::Receive { binders, producer, body } => {
                let values = self.term(*producer, span)?;
                let mut vars = Vec::with_capacity(binders.len());
                for binder in binders {
                    if Self::property(&binder.properties, "type").is_some() {
                        return Err(Self::missing(span, "types on the variables of `let-values`"));
                    }
                    vars.push(self.bind(binder));
                }
                Term::Receive { vars, values, body: self.term(*body, span)? }
            }
            Expression::Guard { binder, body, handler } => {
                let body = self.term(*body, span)?;
                let var = self.bind(binder);
                Term::Guard { var, handler: self.term(*handler, span)?, body }
            }
            // The host decides which version runs, so the test is a value that says nothing.
            Expression::Property(property, value) if property.key == "unsafe" && let Some((fast, safe)) = Self::versions(expanded, *value) => {
                let test = self.module.add(Term::Literal(Literal::Bool(true)), span);
                let any = TypeExpr { kind: TypeExprKind::Named("Any".to_string()), span };
                let test = self.module.add(Term::The(any, test), span);
                Term::If { test, then: self.term(fast, span)?, other: self.term(safe, span)? }
            }
            Expression::Property(property, value) => {
                let ty = self.written_type(std::slice::from_ref(property), span)?;
                let value = self.term(*value, span)?;
                match ty {
                    Some(ty) => Term::The(ty, value),
                    None => return Ok(value),
                }
            }
            Expression::Switch { index, arms, other } => return self.switch(*index, arms, *other, span),
            Expression::Loop { .. } | Expression::Block(..) | Expression::Break(..) | Expression::Continue(..) => return Err(Self::missing(span, "`rg/loop` and `rg/block`")),
        };
        Ok(self.module.add(term, span))
    }

    // Variables

    fn bind(&mut self, binder: &Binder) -> VarId {
        let var = self.module.local(binder.name.as_deref().unwrap_or("_"));
        self.locals.insert(binder.local, var);
        var
    }

    fn local(&self, local: LocalId, span: Span) -> Read<VarId> {
        self.locals.get(&local).copied().ok_or_else(|| Problem { message: "internal error, please report it: an unknown local variable".to_string(), span })
    }

    fn uses(&self, local: LocalId) -> usize {
        self.uses.get(&local).copied().unwrap_or(0)
    }

    /// Returns whether the binding only runs its value: the source has no name for it, and nothing reads it.
    fn is_dropped(&self, binder: &Binder) -> bool {
        binder.name.is_none() && self.uses(binder.local) == 0
    }

    fn builtin(&mut self, name: &str, span: Span) -> Read<TermId> {
        if self.definitions.has_procedure(name) {
            Ok(self.module.add(Term::Builtin(name.to_string()), span))
        } else {
            Err(Self::missing(span, &format!("`{name}`, which has no type")))
        }
    }

    fn call_builtin(&mut self, name: &str, arguments: Vec<TermId>, span: Span) -> Read<TermId> {
        let procedure = self.builtin(name, span)?;
        Ok(self.module.add(Term::Call(procedure, arguments), span))
    }

    // Forms with a shape of their own

    fn is_local(&self, id: ExpressionId, local: LocalId) -> bool {
        matches!(self.expanded.expression(self.bare(id)), Expression::Local(found) if *found == local)
    }

    fn let_term(&mut self, bindings: &'m [Binding], body: ExpressionId, span: Span) -> Read<TermId> {
        if bindings.is_empty() {
            return self.term(body, span);
        }
        if bindings.iter().all(|binding| self.is_dropped(&binding.binder)) {
            let mut terms = Vec::with_capacity(bindings.len() + 1);
            for binding in bindings {
                terms.push(self.term(binding.value, span)?);
            }
            terms.push(self.term(body, span)?);
            return Ok(self.module.add(Term::Sequence(terms), span));
        }
        if let [binding] = bindings {
            if let Some(called) = self.jump_body(binding) {
                self.bodies.insert(binding.binder.local, called);
                return self.term(body, span);
            }
            if let Some(term) = self.and_or(binding, body, span)? {
                return Ok(term);
            }
        }
        let mut values = Vec::with_capacity(bindings.len());
        for binding in bindings {
            values.push(self.term(binding.value, span)?);
        }
        let mut bound = Vec::with_capacity(bindings.len());
        for (binding, value) in bindings.iter().zip(values) {
            bound.push(Bound { var: self.bind(&binding.binder), ty: self.written_type(&binding.binder.properties, span)?, value });
        }
        let body = self.term(body, span)?;
        Ok(self.module.add(Term::Let(bound, body), span))
    }

    /// Returns the body of a procedure without parameters that one place calls and nothing else uses. `match` makes one for each arm, and calls it after the test for the
    /// arm. Read at the call, the body can use what the test says. The program does the same, since making a procedure has no effect.
    fn jump_body(&self, binding: &'m Binding) -> Option<ExpressionId> {
        let local = binding.binder.local;
        if self.uses(local) != 1 || !self.jumps.contains(&local) || Self::property(&binding.binder.properties, "type").is_some() {
            return None;
        }
        match self.expanded.expression(self.bare(binding.value)) {
            Expression::Lambda(clause) if clause.parameters.is_empty() && clause.rest.is_none() => Some(clause.body),
            _ => None,
        }
    }

    /// Reads `(let ((t a)) (if t b t))` as `(and a b)` and `(let ((t a)) (if t t b))` as `(or a b)`, if nothing else reads `t`. The checker then learns from the test `a`.
    fn and_or(&mut self, binding: &'m Binding, body: ExpressionId, span: Span) -> Read<Option<TermId>> {
        let local = binding.binder.local;
        let Expression::If { test, then, other } = *self.expanded.expression(self.bare(body)) else { return Ok(None) };
        if !self.is_local(test, local) || self.uses(local) != 2 || Self::property(&binding.binder.properties, "type").is_some() {
            return Ok(None);
        }
        let is_and = self.is_local(other, local);
        if !is_and && !self.is_local(then, local) {
            return Ok(None);
        }
        let value = self.term(binding.value, span)?;
        let var = self.bind(&binding.binder);
        self.module.vars[var.0 as usize].hidden = true;
        let test = self.module.add(Term::Local(var), span);
        let kept = self.module.add(Term::Local(var), span);
        let (then, other) = if is_and {
            (self.term(then, span)?, kept)
        } else {
            (kept, self.term(other, span)?)
        };
        let body = self.module.add(Term::If { test, then, other }, span);
        Ok(Some(self.module.add(Term::Let(vec![Bound { var, ty: None, value }], body), span)))
    }

    /// Reads `((letrec ((loop (lambda (x ...) body))) loop) init ...)`, which a named `let` expands to.
    fn loop_term(&mut self, procedure: ExpressionId, arguments: &[ExpressionId], span: Span) -> Read<Option<TermId>> {
        let expanded = self.expanded;
        let Expression::Letrec(bindings, result) = expanded.expression(self.bare(procedure)) else { return Ok(None) };
        let [binding] = bindings.as_slice() else { return Ok(None) };
        let Expression::Lambda(clause) = expanded.expression(self.bare(binding.value)) else { return Ok(None) };
        let is_plain = clause.rest.is_none() && clause.parameters.len() == arguments.len() && clause.parameters.iter().all(|parameter| parameter.default.is_none());
        if !is_plain || !self.is_local(*result, binding.binder.local) || Self::property(&binding.binder.properties, "type").is_some() {
            return Ok(None);
        }
        let values = self.terms(arguments, span)?;
        let name = self.bind(&binding.binder);
        let mut bound = Vec::with_capacity(values.len());
        for (parameter, value) in clause.parameters.iter().zip(values) {
            bound.push(Bound { var: self.bind(&parameter.binder), ty: self.written_type(&parameter.binder.properties, span)?, value });
        }
        let body = self.term(clause.body, span)?;
        Ok(Some(self.module.add(Term::Loop { name, bindings: bound, body }, span)))
    }

    /// Reads what `handle` expands to. Only that macro can name the private procedure `%run` of the library, so it cannot be anything else.
    ///
    /// ```scheme
    /// (letrec ((handler (lambda (resumption performed value)
    ///                     (cond ((eq? performed tag) arm) ...))))
    ///   (%run (make-tagged-coroutine (lambda (start) (values #f #f body)) (list tag ...)) #f handler))
    /// ```
    fn handle_term(&mut self, bindings: &'m [Binding], body: ExpressionId, span: Span) -> Read<Option<TermId>> {
        let expanded = self.expanded;
        let Some([coroutine, _, _]) = self.effect_call(body, "%run") else { return Ok(None) };
        let unknown = Self::missing(span, "this `handle`");
        let ([binding], Some([procedure, _])) = (bindings, self.operation(*coroutine, "make-tagged-coroutine")) else { return Err(unknown) };
        let (Expression::Lambda(start), Expression::Lambda(handler)) = (expanded.expression(self.bare(*procedure)), expanded.expression(self.bare(binding.value))) else {
            return Err(unknown);
        };
        let (Some([_, _, body]), [resumption, performed, value]) = (self.operation(start.body, "values"), handler.parameters.as_slice()) else { return Err(unknown) };
        let body = self.term(*body, span)?;
        let mut arms = Vec::new();
        let mut rest = handler.body;
        while let Expression::If { test, then, other } = expanded.expression(self.bare(rest)) {
            let Some([found, effect]) = self.operation(*test, "eq?") else { return Err(unknown) };
            if !self.is_local(*found, performed.binder.local) {
                return Err(unknown);
            }
            let effect = self.term(*effect, span)?;
            // An arm that does not name `k` ends the body first, which has no meaning for the types.
            let mut inner = *then;
            if let Expression::Let(closed, next) = expanded.expression(self.bare(inner))
                && let [closed] = closed.as_slice()
                && self.operation(closed.value, "co/close").is_some_and(|arguments| matches!(arguments, [closed] if self.is_local(*closed, resumption.binder.local)))
            {
                inner = *next;
            }
            let Expression::Let(requests, next) = expanded.expression(self.bare(inner)) else { return Err(unknown) };
            let mut inner = *next;
            let [request] = requests.as_slice() else { return Err(unknown) };
            if !self.is_local(request.value, value.binder.local) {
                return Err(unknown);
            }
            let request = self.bind(&request.binder);
            let resume = match expanded.expression(self.bare(inner)) {
                Expression::Let(resumes, next) if let [resume] = resumes.as_slice() && self.effect_call(resume.value, "%resume").is_some() => {
                    inner = *next;
                    self.bind(&resume.binder)
                }
                _ => self.module.local("_"),
            };
            let place = self.span(inner, span);
            arms.push(HandleArm { effect, value: request, resume, body: self.term(inner, span)?, span: place });
            rest = *other;
        }
        Ok(Some(self.module.add(Term::Handle { body, arms }, span)))
    }

    // `define-values` expands to this, and to the same with definitions at the top level:
    //
    // (letrec* ((a (void)) (b (void))
    //           (_ (receive (t0 t1) producer (begin (set! a t0) (set! b t1) (void)))))
    //   body)

    /// Finds the variables that a `define-values` among these bindings defines.
    fn find_defined(&mut self, bindings: &[Binding]) {
        if !bindings.iter().any(|binding| self.is_dropped(&binding.binder) && self.values_set(binding.value).is_some()) {
            return;
        }
        let (mut early, mut empty) = (Early::new(self.expanded), HashSet::new());
        for binding in bindings {
            let name = Name::Local(binding.binder.local);
            if self.operation(binding.value, "void").is_some_and(<[_]>::is_empty) {
                empty.insert(name);
            } else if self.is_dropped(&binding.binder) {
                self.find_set(binding.value, &mut early, &mut empty);
            } else {
                early.define(name, binding.value);
            }
        }
    }

    /// The same for the top level of the module.
    fn find_defined_variables(&mut self) {
        let expanded = self.expanded;
        let (mut early, mut empty) = (Early::new(expanded), HashSet::new());
        for form in &expanded.forms {
            match form {
                Form::Define(slot, value) if self.operation(*value, "void").is_some_and(<[_]>::is_empty) => {
                    empty.insert(Name::Variable(*slot));
                }
                Form::Define(slot, value) => early.define(Name::Variable(*slot), *value),
                Form::Expression(value) => self.find_set(*value, &mut early, &mut empty),
                Form::DefineTypes(value) => early.run(*value),
            }
        }
    }

    /// Notes which of the variables in `empty` get their values in the code `value`, and whether other code could see them before.
    fn find_set(&mut self, value: ExpressionId, early: &mut Early<'m>, empty: &mut HashSet<Name>) {
        let Some((producer, set)) = self.values_set(value) else { return early.run(value) };
        early.run(producer);
        for (name, is_rest) in set {
            if !empty.remove(&name) {
                continue;
            }
            let defined = if early.is_mentioned(name) {
                Defined::Early
            } else if is_rest {
                Defined::Rest
            } else {
                Defined::Value
            };
            self.defined.insert(name, defined);
        }
    }

    /// Returns the producer, and the variables that get its values, each with whether it gets the list of the rest, if `id` does only that.
    fn values_set(&self, id: ExpressionId) -> Option<(ExpressionId, Vec<(Name, bool)>)> {
        let (given, rest, producer, body) = match self.expanded.expression(self.bare(id)) {
            Expression::Receive { binders, producer, body } => (binders.iter().map(|binder| binder.local).collect::<Vec<_>>(), None, *producer, *body),
            Expression::Primitive { library: Origin::Request, name, arguments, spread: false } if name == "receive" => {
                let [consumer, producer] = *arguments.as_slice() else { return None };
                let Expression::Lambda(clause) = self.expanded.expression(self.bare(consumer)) else { return None };
                let given = clause.parameters.iter().map(|parameter| parameter.binder.local).collect();
                (given, clause.rest.as_ref().map(|rest| rest.local), producer, clause.body)
            }
            _ => return None,
        };
        let mut body = self.bare(body);
        while let Expression::Let(bindings, inner) = self.expanded.expression(body)
            && bindings.is_empty()
        {
            body = self.bare(*inner);
        }
        let Expression::Let(steps, _) = self.expanded.expression(body) else { return None };
        let mut set = Vec::with_capacity(steps.len());
        for step in steps {
            let (name, value) = match self.expanded.expression(self.bare(step.value)) {
                Expression::SetLocal(local, value) => (Name::Local(*local), *value),
                Expression::SetVariable(slot, value) => (Name::Variable(*slot), *value),
                _ => return None,
            };
            let is_rest = rest.is_some_and(|rest| self.is_local(value, rest));
            if !is_rest && !given.iter().any(|given| self.is_local(value, *given)) {
                return None;
            }
            set.push((name, is_rest));
        }
        Some((producer, set))
    }

    /// Returns the type and the value of a variable at its definition. `define-values` gives it a value later.
    fn definition(&mut self, name: Name, binder: &str, ty: Option<TypeExpr>, value: ExpressionId, span: Span) -> Read<(Option<TypeExpr>, TermId)> {
        let Some(defined) = self.defined.get(&name).copied() else { return Ok((ty, self.term(value, span)?)) };
        if defined == Defined::Early {
            let any = TypeExprKind::Named("Any".to_string());
            if ty.is_some_and(|ty| ty.kind != any) {
                return Err(Problem { message: format!("`{binder}` could be read before it has its value, by code that runs until then"), span });
            }
            return Ok((Some(TypeExpr { kind: any, span }), self.term(value, span)?));
        }
        // The type of a rest parameter is that of its items.
        let ty = match ty {
            Some(ty) if defined == Defined::Rest => Some(TypeExpr { kind: TypeExprKind::Apply("List".to_string(), vec![ty]), span }),
            ty => ty,
        };
        Ok((ty, self.module.add(Term::Unset, span)))
    }

    /// Returns the arguments of a call of the procedure `name` of the library `scheme/effect`.
    fn effect_call(&self, id: ExpressionId, name: &str) -> Option<&'m [ExpressionId]> {
        let Expression::Call(procedure, arguments) = self.expanded.expression(self.bare(id)) else { return None };
        match self.expanded.expression(self.bare(*procedure)) {
            Expression::Import { module, name: Some(found), .. } if module == "scheme/effect" && found == name => Some(arguments),
            _ => None,
        }
    }

    /// Returns the arguments of the operation `name` of the runtime.
    fn operation(&self, id: ExpressionId, name: &str) -> Option<&'m [ExpressionId]> {
        match self.expanded.expression(self.bare(id)) {
            Expression::Primitive { name: found, arguments, spread: false, .. } if found == name => Some(arguments),
            _ => None,
        }
    }

    fn lambda(&mut self, clause: &'m Clause, span: Span) -> Read<Lambda> {
        let mut params = Vec::with_capacity(clause.parameters.len());
        for parameter in &clause.parameters {
            // A default sees the parameters before it.
            let default = match parameter.default {
                Some(default) => Some(self.term(default, span)?),
                None => None,
            };
            params.push(Param { var: self.bind(&parameter.binder), ty: self.written_type(&parameter.binder.properties, span)?, default, span });
        }
        let rest = match &clause.rest {
            Some(rest) => Some(Param { var: self.bind(rest), ty: self.written_type(&rest.properties, span)?, default: None, span }),
            None => None,
        };
        // A type right on the body is that of the result.
        let (ret, body) = match self.expanded.expression(clause.body) {
            Expression::Property(property, body) if property.key == "type" => (self.written_type(std::slice::from_ref(property), span)?, *body),
            _ => (None, clause.body),
        };
        Ok(Lambda { type_vars: Vec::new(), params, rest, ret, body: self.term(body, span)? })
    }

    // Operations of the runtime

    fn primitive(&mut self, library: Origin, name: &str, arguments: &'m [ExpressionId], spread: bool, span: Span) -> Read<TermId> {
        let expanded = self.expanded;
        if spread {
            return Err(Self::missing(span, "`rg/intr/apply`"));
        }
        match (library, name, arguments) {
            // `guard` raises what no clause takes again, with the trace that it had. The trace has no meaning for a type.
            (Origin::Machine, "caught-trace", []) => Ok(self.module.add(Term::Literal(Literal::Void), span)),
            (Origin::Request, "raise-again", &[raised, _]) => {
                let raised = self.term(raised, span)?;
                self.call_builtin("raise", vec![raised], span)
            }
            // `let-values` with a parameter for the rest. The consumer comes first, and working out a `lambda` does nothing, so the order makes no difference.
            (Origin::Request, "receive", &[consumer, producer]) if [consumer, producer].iter().all(|part| self.is_lambda(*part)) => {
                let arguments = self.terms(&[producer, consumer], span)?;
                self.call_builtin("call-with-values", arguments, span)
            }
            // `match` ends with this if no clause takes the value.
            (Origin::Request, "raise", &[raised]) if let Some(parts) = self.made_error(raised) => {
                let parts = self.terms(parts, span)?;
                self.call_builtin("error", parts, span)
            }
            (Origin::Intrinsic, "table-of-type?", &[value, ty]) if let Expression::Quote(datum) = expanded.expression(ty) && let Datum::TableType(id) = *expanded.datum(*datum) => {
                let test = self.type_test(id, span)?;
                let value = self.term(value, span)?;
                Ok(self.module.add(Term::Call(test, vec![value]), span))
            }
            (Origin::Intrinsic, "string-interpolate", &[printer, ref parts @ ..]) if matches!(expanded.expression(printer), Expression::Quote(datum) if *expanded.datum(*datum) == Datum::Boolean(false)) => {
                let mut texts = Vec::with_capacity(parts.len());
                for &part in parts {
                    let text = self.term(part, span)?;
                    texts.push(if matches!(self.module.term(text), Term::Literal(Literal::String(_))) {
                        text
                    } else {
                        self.call_builtin("to-string", vec![text], span)?
                    });
                }
                self.call_builtin("string-append", texts, span)
            }
            (Origin::Host, ..) => Err(Self::missing(span, "a function of the host")),
            (Origin::Machine, ..) => Err(Self::missing(span, &format!("`{name}`"))),
            _ => {
                let arguments = self.terms(arguments, span)?;
                self.call_builtin(name, arguments, span)
            }
        }
    }

    fn is_lambda(&self, id: ExpressionId) -> bool {
        matches!(self.expanded.expression(self.bare(id)), Expression::Lambda(_) | Expression::CaseLambda(_))
    }

    /// Returns the message and the other parts of the error that `id` makes, if it is such an operation.
    fn made_error(&self, id: ExpressionId) -> Option<&'m [ExpressionId]> {
        match self.expanded.expression(self.bare(id)) {
            Expression::Primitive { library: Origin::Intrinsic, name, arguments, spread: false } if name == "make-error" => Some(arguments),
            _ => None,
        }
    }

    /// Reads the jump table of a `match` on an enum, which has an arm for each variant, as a `match`.
    fn switch(&mut self, index: ExpressionId, arms: &'m [ExpressionId], other: ExpressionId, span: Span) -> Read<TermId> {
        let expanded = self.expanded;
        let missing = Self::missing(span, "a jump table");
        let Expression::Primitive { library: Origin::Intrinsic, name, arguments, spread: false } = expanded.expression(self.bare(index)) else { return Err(missing) };
        let ("variant-index", &[value, ty]) = (name.as_str(), arguments.as_slice()) else { return Err(missing) };
        let (Expression::Local(local), Expression::Quote(datum)) = (expanded.expression(self.bare(value)), expanded.expression(self.bare(ty))) else { return Err(missing) };
        let Datum::TableType(whole) = *expanded.datum(*datum) else { return Err(missing) };
        let other = self.term(other, span)?;
        let value = self.local(*local, span)?;
        let value = self.module.add(Term::Local(value), span);
        let mut read = Vec::with_capacity(arms.len() + 1);
        for (position, arm) in arms.iter().enumerate() {
            let test = self.variant_test(whole, position, span)?;
            read.push(MatchArm { pattern: Pattern::Test(test), body: self.term(*arm, span)?, span: self.span(*arm, span) });
        }
        read.push(MatchArm { pattern: Pattern::Wildcard, body: other, span });
        Ok(self.module.add(Term::Match { value, arms: read }, span))
    }

    /// Returns the variable with the test for the variant at `position` of the enum `whole`.
    fn variant_test(&mut self, whole: TableTypeId, position: usize, span: Span) -> Read<GlobalId> {
        let own = self.expanded.types.iter().position(|declared| self.own_types.get(&declared.type_slot) == Some(&whole));
        if let Some(at) = own {
            match self.expanded.types.get(at + 1 + position) {
                Some(variant) if variant.kind == TypeKind::Variant => Ok(GlobalId(variant.test.0)),
                _ => Err(Self::missing(span, "a jump table")),
            }
        } else {
            // The types of a module have their numbers in order, and the variants follow their enum.
            let variant = TableTypeId(whole.0 + 1 + position as u32);
            let (Some(made), Some(known)) = (self.known.table_type(whole).cloned(), self.known.table_type(variant).cloned()) else { return Err(Self::missing(span, "a jump table")) };
            if made.module != known.module {
                return Err(Self::missing(span, "a jump table"));
            }
            self.import(&known.module, known.test, &known.test_name, span)
        }
    }

    /// Returns the variable with the one table of a variant without fields, if the type `id` is one. The expander puts the table itself into the code.
    fn unit_variant(&mut self, id: TableTypeId, span: Span) -> Read<Option<GlobalId>> {
        let own = self.expanded.types.iter().find(|declared| self.own_types.get(&declared.type_slot) == Some(&id));
        if let Some(declared) = own {
            let is_typed = self.known.part(&self.expanded.name, declared.slot.0).is_some();
            return Ok(if is_typed && declared.kind == TypeKind::Variant {
                Some(GlobalId(declared.slot.0))
            } else {
                None
            });
        }
        let Some(made) = self.known.table_type(id).cloned() else { return Ok(None) };
        let Some((number, _)) = self.known.part(&made.module, made.type_slot) else { return Ok(None) };
        let known = self.known.get(number).clone();
        if matches!(known.kind, KnownKind::Variant(_)) {
            Ok(Some(self.import(&known.module, known.maker, &known.name, span)?))
        } else {
            Ok(None)
        }
    }

    /// Returns the test for the type `id`, which `match` has as a constant.
    fn type_test(&mut self, id: TableTypeId, span: Span) -> Read<TermId> {
        let own = self.expanded.types.iter().find(|declared| self.own_types.get(&declared.type_slot) == Some(&id));
        let test = if let Some(declared) = own {
            GlobalId(declared.test.0)
        } else if let Some(made) = self.known.table_type(id).cloned() {
            self.import(&made.module, made.test, &made.test_name, span)?
        } else {
            return Err(Self::missing(span, &format!("a test for the type `{}`", self.expanded.table_type(id))));
        };
        Ok(self.module.add(Term::Global(test), span))
    }

    // Constants

    fn constant(&mut self, id: DatumId, span: Span, depth: u32) -> Read<TermId> {
        self.spend(span, depth)?;
        let literal = match self.expanded.datum(id) {
            // The checker's small integers have 63 bits.
            Datum::Integer(number) if (number << 1) >> 1 == *number => Literal::Int(*number),
            Datum::Integer(number) => Literal::BigInt(number.to_string()),
            Datum::Number(text) if text.trim_start_matches('-').bytes().all(|byte| byte.is_ascii_digit()) => Literal::BigInt(text.clone()),
            Datum::Number(text) => Literal::Number(text.clone()),
            Datum::Real(real) => Literal::Float(*real),
            Datum::Boolean(truth) => Literal::Bool(*truth),
            Datum::Char(letter) => Literal::Char(*letter),
            Datum::String(text) => Literal::String(text.clone()),
            Datum::Symbol(name) => Literal::Symbol(name.clone()),
            Datum::Keyword(name) => Literal::Keyword(name.clone()),
            Datum::Null => Literal::Null,
            Datum::Nil => Literal::Nil,
            Datum::None => Literal::None,
            Datum::Void => Literal::Void,
            Datum::Vector(_) => Literal::Vector,
            Datum::TableType(_) => {
                self.check_constant(id, span)?;
                return Err(Self::missing(span, "the type of a table as a value"));
            }
            Datum::Table(ty) => {
                let maker = self.unit_variant(*ty, span)?;
                return Ok(match maker {
                    Some(maker) => self.module.add(Term::Global(maker), span),
                    None => self.module.add(Term::Literal(Literal::Data), span),
                });
            }
            Datum::Other(_) => Literal::Data,
            Datum::List(items, tail) => {
                let mut quoted = Vec::with_capacity(items.len());
                for &item in items {
                    quoted.push(self.constant(item, span, depth + 1)?);
                }
                let tail = match tail {
                    Some(tail) => Some(self.constant(*tail, span, depth + 1)?),
                    None => None,
                };
                return Ok(self.module.add(Term::Quoted(quoted, tail), span));
            }
        };
        Ok(self.module.add(Term::Literal(literal), span))
    }
}
