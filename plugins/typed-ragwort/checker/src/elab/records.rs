//! `(Record [x T] ...)`: the type of every table with at least these fields.
//!
//! For the kernel, each list of field names is a generic data type, and a struct becomes a record as a new value made from its fields. The program that runs passes
//! the struct itself. `LeaveOut.same_outcome` in the proofs says that this is the same if two rules hold, which the kernel cannot see:
//!
//! 1. A record never becomes an `Any`, since untyped code would see the fields that the record hides. So its data type is not safe.
//! 2. Each field that the conversion reads is immutable, since the record would otherwise change with the struct.

use ragwort_typekernel::{Count, Ctor, Data, Level, Mode, Refusal, Term, TermId};

use super::{DataForm, DataNames, Definitions, Elab, Scope, Typed, VariantNames};
use crate::term::{Span, TypeExpr, TypeExprKind};

impl Definitions {
    /// Returns the type of the records with these fields. Their order does not matter.
    pub(super) fn record_type(&mut self, names: &[String], types: &[TermId], span: Span) -> Elab<TermId> {
        if names.is_empty() {
            // The value would not occur in its conversion, so nothing could check it.
            return Err(self.unsupported("a `Record` without fields", span));
        }
        let mut fields: Vec<(&String, TermId)> = names.iter().zip(types.iter().copied()).collect();
        fields.sort_by_key(|(name, _)| *name);
        let names: Vec<String> = fields.iter().map(|(name, _)| (*name).clone()).collect();
        let data = self.record_data(names, span)?;
        let arguments: Vec<(Count, TermId)> = fields.into_iter().map(|(_, ty)| (Count::Erased, ty)).collect();
        let arguments = self.argument_list(&arguments)?;
        let function = self.add(Term::Data(data))?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    /// Returns the data type for these sorted names. Its parameters are the types of the fields.
    fn record_data(&mut self, names: Vec<String>, span: Span) -> Elab<u32> {
        if let Some(pair) = names.windows(2).find(|pair| pair[0] == pair[1]) {
            return Err(self.problem("duplicate-field", &[("name", pair[0].clone())], span).into());
        }
        if let Some(data) = self.records.get(&names) {
            return Ok(*data);
        }
        let data = self.declare_product(names.len(), false, 0)?;
        let variant = VariantNames { name: String::new(), native: None, fields: names.clone(), mutable: vec![false; names.len()] };
        self.data.push(DataNames { name: "Record".to_string(), form: DataForm::Record, owner: None, params: names.len(), variants: vec![variant], safe: false });
        self.records.insert(names, data);
        Ok(data)
    }

    /// Declares a data type with one constructor, which has a field for each parameter. With `safe`, untyped code can use a value if it can use its fields.
    pub(super) fn declare_product(&mut self, count: usize, safe: bool, level: u32) -> Elab<u32> {
        let data = self.kernel.next_data();
        let sort = self.add(Term::Sort(Level::Type(level)))?;
        let params = vec![(Count::Erased, sort); count];
        let flags = vec![true; count];
        let count = count as u32;
        let kind = self.kernel.store.function_type(&params, Mode::Total, sort)?;
        let mut parts = params;
        for _ in 0..count {
            // Each field has one variable more between it and its parameter, and its parameter is one further in.
            parts.push((Count::Many, self.kernel.store.var(count - 1)?));
        }
        let mut arguments = Vec::with_capacity(flags.len());
        for index in 0..count {
            arguments.push((Count::Erased, self.kernel.store.var(2 * count - 1 - index)?));
        }
        let arguments = self.argument_list(&arguments)?;
        let function = self.add(Term::Data(data))?;
        let result = self.add(Term::App(Mode::Total, function, arguments))?;
        let ty = self.kernel.store.function_type(&parts, Mode::Total, result)?;
        let ctor = Ctor { ty, cells: vec![false; parts.len()] };
        self.kernel.declare(vec![Data { ty: kind, ctors: vec![ctor], positive: flags.clone(), safe, exact: Vec::new(), covariant: flags }])?;
        Ok(data)
    }

    /// Declares the data types of all records, and of procedures with several numbers of arguments, that `ty` mentions. The structs of a module are declared in one group, so the records in their fields come first.
    pub(super) fn declare_records(&mut self, ty: &TypeExpr) -> Elab<()> {
        let mut todo = vec![ty];
        while let Some(ty) = todo.pop() {
            self.declare_shapes(ty)?;
            match &ty.kind {
                TypeExprKind::Named(_) | TypeExprKind::Struct(_) => {}
                TypeExprKind::Nullable(inner) | TypeExprKind::Forall(_, inner) => todo.push(inner),
                TypeExprKind::Fn(signature) => todo.extend(signature.parts()),
                TypeExprKind::CaseFn(clauses) => {
                    for clause in clauses {
                        todo.extend(clause.parts());
                    }
                }
                TypeExprKind::Values(items) => {
                    self.values_data(items.len())?;
                    todo.extend(items);
                }
                TypeExprKind::Apply(_, items) => todo.extend(items),
                TypeExprKind::Record(names, types) if !names.is_empty() => {
                    let mut names = names.clone();
                    names.sort();
                    self.record_data(names, ty.span)?;
                    todo.extend(types);
                }
                TypeExprKind::Record(..) => {}
            }
        }
        Ok(())
    }

    fn is_record(&self, ty: TermId) -> Option<u32> {
        self.data_of(ty).filter(|data| self.data[*data as usize].form == DataForm::Record)
    }

    /// Returns a struct or a record as a record with fewer fields, or nothing if it does not fit.
    pub(super) fn as_record(&mut self, scope: &Scope, value: Typed, wanted: TermId) -> Elab<Option<Typed>> {
        let exposed = self.exposed(scope, wanted)?;
        let Some(record) = self.is_record(exposed) else { return Ok(None) };
        let source = self.exposed(scope, value.ty)?;
        let Some(data) = self.data_of(source).filter(|data| self.data[*data as usize].form.is_table()) else { return Ok(None) };
        let names = self.data[record as usize].variants[0].fields.clone();
        if self.hidden_by(data, &names).is_some() {
            return Ok(None);
        }
        if self.nesting == Self::MAX_NESTING || self.conversions == 0 {
            return Err(Refusal::Limit.into());
        }
        self.conversions -= 1;
        self.nesting += 1;
        let result = if value.mode == Mode::Total && self.is_path(value.term) {
            self.record_of(scope, value, record, &names, exposed)
        } else {
            self.record_of_value(scope, value, record, &names, exposed)
        };
        self.nesting -= 1;
        result
    }

    /// Returns the first field that stops a struct from being a record with these fields, and whether it is there.
    fn hidden_by(&self, data: u32, names: &[String]) -> Option<(String, bool)> {
        let variant = &self.data[data as usize].variants[0];
        for name in names {
            match variant.fields.iter().position(|field| field == name) {
                Some(index) if !variant.mutable[index] => {}
                found => return Some((name.clone(), found.is_some())),
            }
        }
        None
    }

    /// Says why a struct is no such record, if it is because of one field.
    pub(super) fn record_hint(&self, found: TermId, wanted: TermId, span: Span) -> Option<String> {
        let record = self.is_record(wanted)?;
        let data = self.data_of(found).filter(|data| self.data[*data as usize].form.is_table())?;
        let (name, exists) = self.hidden_by(data, &self.data[record as usize].variants[0].fields)?;
        let values = [("name", name), ("type", self.data[data as usize].name.clone())];
        let key = if exists {
            "record-mutable"
        } else {
            "no-field"
        };
        Some(self.problem(key, &values, span).message)
    }

    /// Returns whether a term is a variable or a field of one. The proofs need this form, and reading it again costs nothing.
    pub(super) fn is_path(&self, term: TermId) -> bool {
        let mut term = term;
        while let Term::Field(_, inner) = self.kernel.store.get(term) {
            term = inner;
        }
        matches!(self.kernel.store.get(term), Term::Var(_))
    }

    /// Puts the value into a variable first.
    fn record_of_value(&mut self, scope: &Scope, value: Typed, record: u32, names: &[String], wanted: TermId) -> Elab<Option<Typed>> {
        let value = Typed { term: self.resolve(value.term, scope.depth)?, ty: self.resolve(value.ty, scope.depth)?, mode: value.mode };
        let inside = self.extend(scope, "", Self::entry(value))?;
        let wanted = self.resolve(wanted, scope.depth)?;
        let wanted = self.kernel.store.shift(wanted, 1)?;
        let variable = self.variable(&inside, scope.depth)?;
        match self.record_of(&inside, variable, record, names, wanted)? {
            Some(made) => Ok(Some(self.wrapped(&inside, vec![(value, false)], made)?)),
            None => Ok(None),
        }
    }

    fn record_of(&mut self, scope: &Scope, value: Typed, record: u32, names: &[String], wanted: TermId) -> Elab<Option<Typed>> {
        let Term::App(_, _, params) = self.kernel.store.get(wanted) else { return Ok(None) };
        let mut types = Vec::with_capacity(names.len());
        let mut rest = params;
        while let Term::Arg(_, ty, next) = self.kernel.store.get(rest) {
            types.push(ty);
            rest = next;
        }
        let mut fields = Vec::with_capacity(names.len());
        for (name, ty) in names.iter().zip(&types) {
            let field = self.field(scope, value, name, Span::default())?;
            match self.try_convert(scope, field, *ty)? {
                // The proofs are about a conversion that is total.
                Some(field) if field.mode == Mode::Total => fields.push((Count::Many, field.term)),
                _ => return Ok(None),
            }
        }
        let mut arguments = Vec::with_capacity(2 * names.len());
        for ty in types {
            arguments.push((Count::Erased, self.resolve(ty, scope.depth)?));
        }
        arguments.extend(fields);
        let arguments = self.argument_list(&arguments)?;
        let constructor = self.add(Term::Ctor(record, 0))?;
        let term = self.add(Term::App(Mode::Total, constructor, arguments))?;
        Ok(Some(Typed { term, ty: self.resolve(wanted, scope.depth)?, mode: Mode::Total }))
    }
}
