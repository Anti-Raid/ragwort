//! The rules for declarations of data types. See `ParamsOk`, `CtorOk`, `FieldsOk` and `Recursive` in `TypedEquality.lean`.
//!
//! A type may contain itself, but a total function that is a field may not take it as a parameter. Total code could otherwise run forever, and prove anything.

use crate::count::Count;
use crate::kernel::Kernel;
use crate::module::Data;
use crate::refusal::Refusal;
use crate::rule::Rule;
use crate::store::{Context, Entry};
use crate::term::{Base, Level, Mode, Term, TermId};

/// The declaration of a type whose constructors are being checked.
#[derive(Clone, Copy)]
struct Declared<'group> {
    data: &'group Data,
    /// The types that are declared together. The kernel does not know them yet.
    group: &'group [Data],
    /// The number of the first type of the group.
    first: u32,
    /// The number of this type.
    number: u32,
    /// The level of the type. All fields have to fit into it.
    level: u32,
}

/// The variables of a declaration.
#[derive(Clone)]
struct Fields {
    context: Context,
    /// The same variables, where the parameters are types whose values untyped code can use. The type may claim to be safe only for those.
    safe_context: Context,
    /// For each variable, whether it is a parameter that may be used only as the type of a value. The innermost variable is last.
    positive: Vec<bool>,
}

impl Declared<'_> {
    fn member(&self, data: u32) -> Option<&Data> {
        self.group.get(data.checked_sub(self.first)? as usize)
    }

    fn fits(&self, level: Level) -> Result<(), Refusal> {
        if level.number() <= self.level {
            Ok(())
        } else {
            Err(Refusal::Rule("this declaration has a part of a higher level than itself"))
        }
    }
}

impl Kernel {
    /// Checks data types that are declared together and may contain each other, and adds them. Returns the number of the first one, and the others follow it.
    ///
    /// Terms in the declarations refer to the new types by these numbers, see [`Kernel::next_data`].
    pub fn declare(&mut self, group: Vec<Data>) -> Result<u32, Refusal> {
        let first = self.next_data();
        for (index, data) in group.iter().enumerate() {
            let number = first + index as u32;
            self.check_data(&group, first, number, data)?;
        }
        self.module.data.extend(group);
        self.forget();
        Ok(first)
    }

    /// Returns the number that the next declared type gets.
    pub fn next_data(&self) -> u32 {
        self.module.data.len() as u32
    }

    fn check_data(&mut self, group: &[Data], first: u32, number: u32, data: &Data) -> Result<(), Refusal> {
        self.closed(data.ty)?;
        let level = self.check_params(data)?;
        let declared = Declared { data, group, first, number, level };
        for ctor in &data.ctors {
            self.closed(ctor.ty)?;
            self.check_ctor(declared, ctor.ty, &ctor.cells)?;
            if data.covariant.contains(&true) {
                self.check_covariant_ctor(declared, ctor.ty, &ctor.cells)?;
            }
        }
        Ok(())
    }

    fn closed(&self, ty: TermId) -> Result<(), Refusal> {
        if self.store.is_closed(ty) {
            Ok(())
        } else {
            Err(Refusal::Rule("a declaration cannot mention variables"))
        }
    }

    /// Adds a variable that no type may mention, since total code cannot read it.
    fn hide(&mut self, context: Context) -> Result<Context, Refusal> {
        let entry = self.hidden_entry()?;
        self.store.push(context, entry)
    }

    fn hidden_entry(&mut self) -> Result<Entry, Refusal> {
        let ty = self.store.base(Base::Void)?;
        Ok(Entry { late: true, ..Entry::plain(Count::Erased, ty) })
    }

    fn show(&mut self, context: Context, count: Count, ty: TermId) -> Result<Context, Refusal> {
        self.store.push(context, Entry::plain(count, ty))
    }

    /// Adds a field to the variables. Without a type, no later type may mention it.
    fn add_field(&mut self, fields: &mut Fields, count: Count, ty: Option<TermId>) -> Result<(), Refusal> {
        match ty {
            Some(ty) => {
                fields.context = self.show(fields.context, count, ty)?;
                fields.safe_context = self.show(fields.safe_context, count, ty)?;
            }
            None => {
                fields.context = self.hide(fields.context)?;
                fields.safe_context = self.hide(fields.safe_context)?;
            }
        }
        fields.positive.push(false);
        Ok(())
    }

    /// Adds a parameter of the data type to the variables. `ty` is its type, unless it is a positive one.
    fn add_parameter(&mut self, fields: &mut Fields, ty: Option<TermId>, exact: bool) -> Result<(), Refusal> {
        let entry = match ty {
            Some(ty) => Entry::plain(Count::Erased, ty),
            None => self.hidden_entry()?,
        };
        let any = self.store.base(Base::Any)?;
        let safe_entry = if exact {
            Entry { value: Some(any), ..entry }
        } else {
            Entry { safe: ty.is_some(), ..entry }
        };
        fields.context = self.store.push(fields.context, entry)?;
        fields.safe_context = self.store.push(fields.safe_context, safe_entry)?;
        fields.positive.push(ty.is_none());
        Ok(())
    }

    /// Checks the parameters of a data type, and returns the level of the type.
    fn check_params(&mut self, data: &Data) -> Result<u32, Refusal> {
        // The level stands at the end, and the parameters have to fit into it.
        let mut end = data.ty;
        while let Term::Pi(_, _, rest) = self.store.get(end) {
            end = rest;
        }
        let level = match self.store.get(end) {
            Term::Ret(Mode::Total, sort) => match self.store.get(sort) {
                Term::Sort(Level::Type(level)) => level,
                _ => return Err(Refusal::Rule("a data type has to be a `Type`")),
            },
            _ => return Err(Refusal::Rule("a data type has to be a `Type`")),
        };
        let mut context = Context::EMPTY;
        let mut rest = data.ty;
        let mut parameter = 0;
        while let Term::Pi(count, domain, next) = self.store.get(rest) {
            if count != Count::Erased {
                return Err(Refusal::Rule("a parameter of a data type has to be erased"));
            }
            if data.is_positive(parameter) {
                match self.store.get(domain) {
                    Term::Sort(Level::Type(number)) if number <= level => {}
                    _ => return Err(Refusal::Rule("a positive parameter has to be a type")),
                }
                context = self.hide(context)?;
                self.rule(Rule::ParamsPositive)?;
            } else {
                self.sort_of(context, domain)?;
                context = self.show(context, Count::Erased, domain)?;
                self.rule(Rule::ParamsFixed)?;
            }
            rest = next;
            parameter += 1;
        }
        self.rule(Rule::ParamsDone)?;
        Ok(level)
    }

    /// Checks a constructor. Its first parameters are those of the data type.
    fn check_ctor(&mut self, declared: Declared<'_>, ty: TermId, cells: &[bool]) -> Result<(), Refusal> {
        let data = declared.data;
        let mut fields = Fields { context: Context::EMPTY, safe_context: Context::EMPTY, positive: Vec::new() };
        let mut kind = data.ty;
        let mut rest = ty;
        let mut parameters = 0;
        while let Term::Pi(_, domain, next_kind) = self.store.get(kind) {
            let Term::Pi(Count::Erased, ctor_domain, next) = self.store.get(rest) else {
                return Err(Refusal::Rule("a constructor has to take the parameters of its type first"));
            };
            if ctor_domain != domain || cells.get(parameters as usize) != Some(&false) {
                return Err(Refusal::Rule("a constructor has to take the parameters of its type first"));
            }
            if data.is_positive(parameters) {
                self.add_parameter(&mut fields, None, data.is_exact(parameters))?;
                self.rule(Rule::CtorPositive)?;
            } else {
                self.add_parameter(&mut fields, Some(domain), data.is_exact(parameters))?;
                self.rule(Rule::CtorFixed)?;
            }
            kind = next_kind;
            rest = next;
            parameters += 1;
        }
        self.rule(Rule::CtorFields)?;
        self.check_fields(declared, fields, parameters, rest, &cells[parameters as usize..])
    }

    /// Checks the fields of a constructor. No type mentions a mutable field, or a field that contains the group.
    fn check_fields(&mut self, declared: Declared<'_>, fields: Fields, parameters: u32, ty: TermId, cells: &[bool]) -> Result<(), Refusal> {
        let mut fields = fields;
        let mut rest = ty;
        let mut count_of_fields = 0;
        let mut mode = Mode::Total;
        for cell in cells {
            let Term::Pi(count, domain, next) = self.store.get(rest) else {
                return Err(Refusal::Rule("a constructor has fewer fields than flags"));
            };
            if *cell {
                if count != Count::Many || self.store.lower(next)?.is_none() {
                    return Err(Refusal::Rule("no type can mention a mutable field"));
                }
                self.check_recursive(declared, &fields, domain)?;
                if declared.data.safe {
                    self.has_to_be_any(fields.safe_context, domain)?;
                }
                self.add_field(&mut fields, Count::Erased, None)?;
                mode = Mode::Prog;
                self.rule(Rule::FieldsCell)?;
            } else {
                self.check_field(declared, &mut fields, count, domain)?;
            }
            rest = next;
            count_of_fields += 1;
        }
        // The constructor returns the type with its own parameters.
        let mut arguments = self.store.done();
        for parameter in 0..parameters {
            let variable = self.store.var(count_of_fields + parameter)?;
            arguments = self.store.add(Term::Arg(Count::Erased, variable, arguments))?;
        }
        let function = self.store.add(Term::Data(declared.number))?;
        let result = self.store.apply(Mode::Total, function, arguments)?;
        if rest != self.store.add(Term::Ret(mode, result))? {
            return Err(Refusal::Rule("a constructor has to return its own type"));
        }
        self.rule(Rule::FieldsDone)
    }

    /// Checks a field that is not mutable, and adds it to the variables.
    fn check_field(&mut self, declared: Declared<'_>, fields: &mut Fields, count: Count, ty: TermId) -> Result<(), Refusal> {
        if let Some(level) = self.known_type(fields.context, ty)? {
            declared.fits(level)?;
            let rule = match (level, count) {
                (Level::Prop(_), Count::Erased) => Rule::FieldsProof,
                (Level::Type(_), Count::Erased) => Rule::FieldsErased,
                (Level::Type(_), Count::Many) => Rule::FieldsField,
                _ => return Err(Refusal::Rule("a field with the wrong count")),
            };
            if rule == Rule::FieldsField && declared.data.safe {
                self.any_safe(fields.safe_context, ty)?;
            }
            self.rule(rule)?;
            return self.add_field(fields, count, Some(ty));
        }
        if count == Count::Once {
            return Err(Refusal::Rule("a field with the wrong count"));
        }
        self.check_recursive(declared, fields, ty)?;
        self.rule(Rule::FieldsRecursive)?;
        self.add_field(fields, count, None)
    }

    /// Returns the sort of a type that has nothing to do with the group. The kernel does not know the types of the group yet, so it refuses the others.
    fn known_type(&mut self, context: Context, ty: TermId) -> Result<Option<Level>, Refusal> {
        Refusal::optional(self.sort_of(context, ty))
    }

    /// Checks the type of a field that may contain the types of the group.
    fn check_recursive(&mut self, declared: Declared<'_>, fields: &Fields, ty: TermId) -> Result<(), Refusal> {
        self.store.enter()?;
        let result = self.check_recursive_type(declared, fields, ty);
        self.store.leave();
        result
    }

    fn check_recursive_type(&mut self, declared: Declared<'_>, fields: &Fields, ty: TermId) -> Result<(), Refusal> {
        if let Some(Level::Type(level)) = self.known_type(fields.context, ty)? {
            declared.fits(Level::Type(level))?;
            if declared.data.safe {
                self.any_safe(fields.safe_context, ty)?;
            }
            return self.rule(Rule::RecursivePlain);
        }
        match self.store.get(ty) {
            Term::Var(index) => {
                if fields.positive.iter().rev().nth(index as usize) != Some(&true) {
                    return Err(Refusal::Rule("a field cannot have this type"));
                }
                self.rule(Rule::RecursiveVar)
            }
            Term::Nullable(inner) => {
                self.check_recursive(declared, fields, inner)?;
                self.rule(Rule::RecursiveNullable)
            }
            Term::BoxOf(inner) => {
                if declared.data.safe {
                    self.has_to_be_any(fields.safe_context, inner)?;
                }
                self.check_recursive(declared, fields, inner)?;
                self.rule(Rule::RecursiveBoxOf)
            }
            Term::App(Mode::Total, function, arguments) => {
                let Term::Data(number) = self.store.get(function) else {
                    return Err(Refusal::Rule("a field cannot have this type"));
                };
                if let Some(member) = declared.member(number) {
                    self.check_arguments(declared, fields, member, arguments)?;
                    return self.rule(Rule::RecursiveGroup);
                }
                let Some(known) = self.module.data.get(number as usize).cloned() else {
                    return Err(Refusal::Rule("unknown data type"));
                };
                self.check_arguments(declared, fields, &known, arguments)?;
                self.rule(Rule::RecursiveData)
            }
            // A function never enters `Any` with a type that mentions the group.
            Term::Pi(..) | Term::Ret(..) if declared.data.safe => Err(Refusal::Rule("untyped code could break a value of this type")),
            Term::Pi(..) | Term::Ret(..) => match self.store.ending(ty) {
                Some(Mode::Prog) => {
                    self.check_program(declared, fields, ty)?;
                    self.rule(Rule::RecursiveProgram)
                }
                _ => {
                    self.check_total(declared, fields, ty)?;
                    self.rule(Rule::RecursiveFunction)
                }
            },
            _ => Err(Refusal::Rule("a field cannot have this type")),
        }
    }

    /// Returns the variables below a parameter of a function that is a field.
    fn below_parameter(&mut self, fields: &Fields, count: Count, ty: Option<TermId>) -> Result<Fields, Refusal> {
        let mut inside = fields.clone();
        self.add_field(&mut inside, count, ty)?;
        Ok(inside)
    }

    /// Checks the type of a program. It may take and return the types of the group, since total code cannot call it.
    fn check_program(&mut self, declared: Declared<'_>, fields: &Fields, ty: TermId) -> Result<(), Refusal> {
        match self.store.get(ty) {
            Term::Ret(Mode::Prog, result) => {
                self.check_recursive(declared, fields, result)?;
                self.rule(Rule::RecursiveGives)
            }
            Term::Pi(count, domain, rest) => {
                if let Some(level) = self.known_type(fields.context, domain)? {
                    declared.fits(level)?;
                    let inside = self.below_parameter(fields, count, Some(domain))?;
                    self.check_program(declared, &inside, rest)?;
                    return self.rule(Rule::RecursiveTakesPlain);
                }
                self.check_recursive(declared, fields, domain)?;
                let inside = self.below_parameter(fields, count, None)?;
                self.check_program(declared, &inside, rest)?;
                self.rule(Rule::RecursiveTakes)
            }
            _ => Err(Refusal::Rule("a field cannot have this type")),
        }
    }

    /// Checks the type of a total function. It may only return the types of the group.
    fn check_total(&mut self, declared: Declared<'_>, fields: &Fields, ty: TermId) -> Result<(), Refusal> {
        match self.store.get(ty) {
            Term::Ret(Mode::Total, result) => {
                self.check_recursive(declared, fields, result)?;
                self.rule(Rule::RecursiveReturns)
            }
            Term::Pi(count, domain, rest) => {
                let Some(level) = self.known_type(fields.context, domain)? else {
                    return Err(Refusal::Rule("a total function in a field cannot take the type itself: total code could run forever"));
                };
                declared.fits(level)?;
                let inside = self.below_parameter(fields, count, Some(domain))?;
                self.check_total(declared, &inside, rest)?;
                self.rule(Rule::RecursiveNeeds)
            }
            _ => Err(Refusal::Rule("a field cannot have this type")),
        }
    }

    /// Checks the arguments of a data type in the type of a field. Only a positive parameter may get a type of the group.
    fn check_arguments(&mut self, declared: Declared<'_>, fields: &Fields, data: &Data, arguments: TermId) -> Result<(), Refusal> {
        if declared.data.safe && !data.safe {
            return Err(Refusal::Rule("untyped code could break a value of this type"));
        }
        let refusal = Refusal::Rule("wrong type arguments");
        let mut kind = data.ty;
        let mut rest = arguments;
        let mut parameter = 0;
        while let Term::Arg(count, argument, next) = self.store.get(rest) {
            let Term::Pi(Count::Erased, domain, next_kind) = self.store.get(kind) else {
                return Err(refusal);
            };
            if count != Count::Erased {
                return Err(refusal);
            }
            if data.is_positive(parameter) {
                if !matches!(self.store.get(domain), Term::Sort(Level::Type(_))) {
                    return Err(refusal);
                }
                self.check_recursive(declared, fields, argument)?;
                if declared.data.safe && data.is_exact(parameter) {
                    self.has_to_be_any(fields.safe_context, argument)?;
                }
                self.rule(Rule::RecursiveNested)?;
            } else {
                self.sort_of(fields.context, domain)?;
                self.check_erased(fields.context, argument, domain)?;
                if declared.data.safe {
                    self.any_safe(fields.safe_context, argument)?;
                    if data.is_exact(parameter) {
                        self.has_to_be_any(fields.safe_context, argument)?;
                    }
                }
                self.rule(Rule::RecursiveFixed)?;
            }
            kind = self.store.inst(next_kind, argument)?;
            rest = next;
            parameter += 1;
        }
        if rest != self.store.done() {
            return Err(refusal);
        }
        let Term::Ret(Mode::Total, sort) = self.store.get(kind) else {
            return Err(refusal);
        };
        let Term::Sort(level @ Level::Type(_)) = self.store.get(sort) else {
            return Err(refusal);
        };
        declared.fits(level)?;
        self.rule(Rule::RecursiveDone)
    }

    // Parameters that may get wider

    /// Checks that a value of this constructor keeps its type when the covariant parameters get wider.
    fn check_covariant_ctor(&mut self, declared: Declared<'_>, ty: TermId, cells: &[bool]) -> Result<(), Refusal> {
        // For each variable, whether it is a covariant parameter. The innermost variable is last.
        let mut wider = Vec::new();
        let parameters = self.store.pis(declared.data.ty);
        let mut rest = ty;
        for (position, cell) in cells.iter().enumerate() {
            let Term::Pi(_, domain, next) = self.store.get(rest) else {
                return Err(Refusal::Rule("a constructor has fewer fields than flags"));
            };
            let position = position as u32;
            if position < parameters {
                wider.push(declared.data.is_covariant(position));
                self.rule(Rule::CovariantCtorParam)?;
                rest = next;
                continue;
            }
            if *cell {
                // A mutable field can be written, so its type has to stay the same.
                self.stays_same(&wider, domain)?;
                self.rule(Rule::CovariantFieldsCell)?;
            } else {
                self.check_covariant(declared, &wider, domain)?;
                self.rule(Rule::CovariantFieldsField)?;
            }
            // The term of a field changes, so no type may mention it.
            let Some(lowered) = self.store.lower(next)? else {
                return Err(Refusal::Rule("this parameter cannot get wider"));
            };
            rest = lowered;
        }
        self.rule(Rule::CovariantFieldsDone)?;
        self.rule(Rule::CovariantCtorFields)
    }

    /// Checks that a type mentions no parameter that can get wider.
    fn stays_same(&mut self, wider: &[bool], ty: TermId) -> Result<(), Refusal> {
        for (index, is_wider) in wider.iter().rev().enumerate() {
            if *is_wider && self.store.mentions(ty, index as u32)? {
                return Err(Refusal::Rule("this parameter cannot get wider"));
            }
        }
        Ok(())
    }

    /// Checks that a type gets wider with the parameters.
    fn check_covariant(&mut self, declared: Declared<'_>, wider: &[bool], ty: TermId) -> Result<(), Refusal> {
        self.store.enter()?;
        let result = self.check_covariant_type(declared, wider, ty);
        self.store.leave();
        result
    }

    fn check_covariant_type(&mut self, declared: Declared<'_>, wider: &[bool], ty: TermId) -> Result<(), Refusal> {
        if Refusal::optional(self.stays_same(wider, ty))?.is_some() {
            return self.rule(Rule::CovariantPlain);
        }
        let refusal = Refusal::Rule("this parameter cannot get wider");
        match self.store.get(ty) {
            // It is one of the parameters, since it would stay the same otherwise.
            Term::Var(_) => self.rule(Rule::CovariantVar),
            Term::Nullable(inner) => {
                self.check_covariant(declared, wider, inner)?;
                self.rule(Rule::CovariantNullable)
            }
            Term::App(Mode::Total, function, arguments) => {
                let Term::Data(number) = self.store.get(function) else {
                    return Err(refusal);
                };
                let data = match declared.member(number) {
                    Some(member) => member.clone(),
                    None => self.module.data.get(number as usize).cloned().ok_or(refusal)?,
                };
                let mut rest = arguments;
                let mut parameter = 0;
                while let Term::Arg(Count::Erased, argument, next) = self.store.get(rest) {
                    let rule = if Refusal::optional(self.stays_same(wider, argument))?.is_some() {
                        Rule::CovariantSame
                    } else if data.is_covariant(parameter) {
                        self.check_covariant(declared, wider, argument)?;
                        Rule::CovariantWide
                    } else {
                        return Err(refusal);
                    };
                    self.rule(rule)?;
                    rest = next;
                    parameter += 1;
                }
                if rest != self.store.done() {
                    return Err(refusal);
                }
                self.rule(Rule::CovariantDone)?;
                self.rule(Rule::CovariantData)
            }
            _ => Err(refusal),
        }
    }
}
