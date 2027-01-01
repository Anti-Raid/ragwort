//! Reads the lists of an expanded module. See [`Module::read`].

use std::collections::{HashMap, HashSet};

use crate::host::base::{Cells, GcRef, Kind, objects};
use crate::host::{Fault, Host, Immediate, PrintMode, Root};
use ragwort_wasm_engine::layout::SHAPE_TYPED;

use super::{
    Binder, Binding, Clause, Datum, DatumId, Expression, ExpressionId, Field, Form, Label, Library, LocalId, Module, Node, Parameter, Place, Property, Provided, ProvidedKind, ReadError, VariableSlot,
    TableTypeId, TypeDeclaration, TypeKind, Variable,
};

/// The most list items that are read. Lists of a constant can share their ends, so the items can be more than the runtime has pairs.
const MOST_ITEMS: usize = 1 << 24;

type Read<T> = Result<T, ReadError>;

impl Module {
    /// Reads `data`, the module that [`Host::expand`] gave. May collect.
    ///
    /// `types` are types of tables that the caller knows, such as those of modules that this one requires. They get the first [`TableTypeId`]s, in the same order.
    pub fn read(host: &mut Host<'_>, data: &Root, types: &[Root]) -> Read<Self> {
        let mut names = Vec::with_capacity(types.len());
        for ty in types {
            let slot = host.push_root(ty)?;
            names.push(Reader::type_name(&host.print(slot, PrintMode::Display)?));
            host.base_mut().pop_to(slot)?;
        }
        let texts = Self::texts(host, data)?;
        let mut known = HashMap::with_capacity(types.len());
        for (ty, number) in types.iter().zip(0..) {
            if let Some(key) = Reader::type_key(host.read_root(ty)?)? {
                known.insert(key.word().bits(), TableTypeId(number));
            }
        }
        let module = Self { table_types: names, ..Self::default() };
        Reader { texts: &texts, module, expressions: Vec::new(), parts: Vec::new(), read: HashMap::new(), types: known, left: MOST_ITEMS }.module(host.read_root(data)?)
    }

    /// Returns the texts of the values that only the runtime can read, by the bits of the values.
    fn texts(host: &mut Host<'_>, data: &Root) -> Read<HashMap<u64, String>> {
        let found = Self::unread(host.read_root(data)?)?;
        let mut words = Vec::with_capacity(found.len());
        for value in &found {
            words.push(value.word());
        }
        let first = host.base_mut().push_args(&words)?;
        let mut texts = Vec::with_capacity(words.len());
        for index in 0..words.len() as u32 {
            let slot = first.above(index);
            texts.push(if host.base().slot(slot)?.kind() == Kind::String {
                host.read_string(slot)?
            } else {
                host.print(slot, PrintMode::Display)?
            });
        }
        host.base_mut().pop_to(first)?;
        // The values may have moved, but the same walk finds them in the same order.
        let found = Self::unread(host.read_root(data)?)?;
        Ok(found.into_iter().map(|value| value.word().bits()).zip(texts).collect())
    }

    /// Returns the values in `data` whose text only the runtime can read, each once.
    fn unread(data: GcRef<'_>) -> Read<Vec<GcRef<'_>>> {
        let (mut todo, mut seen, mut found) = (vec![data], HashSet::new(), Vec::new());
        while let Some(value) = todo.pop() {
            let wanted = match value.kind() {
                Kind::Pair | Kind::Vector | Kind::Symbol => true,
                Kind::Number => value.word().as_fixnum().is_none() && Reader::real(value)?.is_none(),
                Kind::String => Reader::short(value)?.is_none(),
                Kind::Char | Kind::Keyword | Kind::TableType | Kind::Table => true,
                _ => false,
            };
            if !wanted || !seen.insert(value.word().bits()) {
                continue;
            }
            if let Some(pair) = value.view_cells::<objects::Pair>()? {
                todo.extend([pair.tail(), pair.head()]);
            } else if let Some(vector) = value.view_cells::<objects::Vector>()? {
                todo.extend((0..vector.len()).rev().filter_map(|index| vector.item(index)));
            } else if let Some(symbol) = value.view_cells::<objects::Symbol>()? {
                todo.push(symbol.name());
            } else if let Some(key) = Reader::type_key(value)? {
                todo.push(key);
            } else if value.kind() != Kind::Table {
                found.push(value);
            }
        }
        Ok(found)
    }
}

struct Reader<'h> {
    /// See [`Module::texts`].
    texts: &'h HashMap<u64, String>,
    module: Module,
    /// The expressions that have a number but were not read yet, and the constants.
    expressions: Vec<(ExpressionId, GcRef<'h>)>,
    parts: Vec<(DatumId, GcRef<'h>)>,
    /// The numbers of the lists and vectors in constants, by their bits.
    read: HashMap<u64, DatumId>,
    /// The numbers of the types of tables, by the bits of their keys.
    types: HashMap<u64, TableTypeId>,
    /// How many more items may be read.
    left: usize,
}

impl<'h> Reader<'h> {
    fn module(mut self, data: GcRef<'h>) -> Read<Module> {
        let mut version = None;
        for entry in self.items(data, "the module")? {
            let items = self.items(entry, "an entry of the module")?;
            let Some((&head, items)) = items.split_first() else { return Err(ReadError::Malformed("an entry of the module")) };
            match self.text(head, "an entry of the module")?.as_str() {
                "version" => {
                    let [found] = items else { return Err(ReadError::Malformed("the version")) };
                    let found = found.word().as_fixnum().ok_or(ReadError::Malformed("the version"))?;
                    if found != Module::VERSION {
                        return Err(ReadError::Version(found));
                    }
                    version = Some(found);
                }
                "module" => {
                    let [name] = *items else { return Err(ReadError::Malformed("the module's name")) };
                    self.module.name = self.text(name, "the module's name")?;
                }
                "files" => {
                    for &file in items {
                        let file = self.optional_text(file, "a file")?.unwrap_or_default();
                        self.module.files.push(file);
                    }
                }
                "variables" => {
                    for &variable in items {
                        let [name, properties, assigned] = self.fixed(variable, "a variable")?;
                        let variable = Variable { name: self.text(name, "a variable")?, properties: self.properties(properties)?, assigned: Self::truth(assigned, "a variable")? };
                        self.module.variables.push(variable);
                    }
                }
                "types" => {
                    for &declared in items {
                        let declared = self.type_declaration(declared)?;
                        self.module.types.push(declared);
                    }
                }
                "provide" => {
                    for &provided in items {
                        let provided = self.provided(provided)?;
                        self.module.provides.push(provided);
                    }
                }
                "forms" => {
                    for &form in items {
                        let form = self.form(form)?;
                        self.module.forms.push(form);
                    }
                }
                // A later version may add entries.
                _ => {}
            }
        }
        if version.is_none() {
            return Err(ReadError::Malformed("the version"));
        }
        while let Some((id, value)) = self.expressions.pop() {
            let node = self.node(value)?;
            self.module.nodes[id.0 as usize] = node;
        }
        while let Some((id, value)) = self.parts.pop() {
            let datum = self.part(value)?;
            self.module.data[id.0 as usize] = datum;
        }
        if self.is_cyclic() {
            return Err(ReadError::Cyclic);
        }
        Ok(self.module)
    }

    fn type_declaration(&mut self, declared: GcRef<'h>) -> Read<TypeDeclaration> {
        const PART: &str = "a type";
        let [head, name, slot, type_slot, test, constructor, fields] = self.fixed(declared, PART)?;
        let kind = match self.text(head, PART)?.as_str() {
            "table" => TypeKind::Table,
            "enum" => TypeKind::Enum,
            "variant" => TypeKind::Variant,
            _ => return Err(ReadError::Malformed(PART)),
        };
        let mut read = Vec::new();
        for field in self.items(fields, "a field")? {
            let [name, properties, mutable] = self.fixed(field, "a field")?;
            read.push(Field { name: self.text(name, "a field")?, properties: self.properties(properties)?, mutable: Self::truth(mutable, "a field")? });
        }
        Ok(TypeDeclaration {
            kind,
            name: self.text(name, PART)?,
            slot: VariableSlot(Self::number(slot, PART)?),
            type_slot: VariableSlot(Self::number(type_slot, PART)?),
            test: VariableSlot(Self::number(test, PART)?),
            constructor: Self::truth(constructor, PART)?,
            fields: read,
        })
    }

    fn provided(&mut self, provided: GcRef<'h>) -> Read<Provided> {
        const PART: &str = "something provided";
        let items = self.items(provided, PART)?;
        let Some((&head, items)) = items.split_first() else { return Err(ReadError::Malformed(PART)) };
        let (name, what) = match (self.text(head, PART)?.as_str(), items) {
            ("variable", &[name, slot]) => (name, ProvidedKind::Variable(VariableSlot(Self::number(slot, PART)?))),
            ("syntax", &[name]) => (name, ProvidedKind::Syntax),
            ("import", &[name, module, slot, original]) => {
                (name, ProvidedKind::Import { module: self.text(module, PART)?, slot: VariableSlot(Self::number(slot, PART)?), original: self.optional_text(original, PART)? })
            }
            _ => return Err(ReadError::Malformed(PART)),
        };
        Ok(Provided { name: self.text(name, PART)?, what })
    }

    fn form(&mut self, form: GcRef<'h>) -> Read<Form> {
        const PART: &str = "a top-level form";
        let items = self.items(form, PART)?;
        let Some((&head, items)) = items.split_first() else { return Err(ReadError::Malformed(PART)) };
        match (self.text(head, PART)?.as_str(), items) {
            ("define", &[slot, value]) => Ok(Form::Define(VariableSlot(Self::number(slot, PART)?), self.expression(value))),
            ("expression", &[value]) => Ok(Form::Expression(self.expression(value))),
            ("define-types", &[value]) => Ok(Form::DefineTypes(self.expression(value))),
            _ => Err(ReadError::Malformed(PART)),
        }
    }

    /// Gives the expression `value` a number, and reads it later.
    fn expression(&mut self, value: GcRef<'h>) -> ExpressionId {
        let id = ExpressionId(self.module.nodes.len() as u32);
        self.module.nodes.push(Node { expression: Expression::Let(Vec::new(), id), place: None });
        self.expressions.push((id, value));
        id
    }

    fn all(&mut self, values: &[GcRef<'h>]) -> Vec<ExpressionId> {
        let mut ids = Vec::with_capacity(values.len());
        for &value in values {
            ids.push(self.expression(value));
        }
        ids
    }

    fn node(&mut self, value: GcRef<'h>) -> Read<Node> {
        const PART: &str = "an expression";
        let items = self.items(value, PART)?;
        let [head, place, items @ ..] = items.as_slice() else { return Err(ReadError::Malformed(PART)) };
        let place = self.place(*place)?;
        let expression = match (self.text(*head, PART)?.as_str(), items) {
            ("quote", &[value]) => Expression::Quote(self.datum(value)),
            ("undefined", &[]) => Expression::Undefined,
            ("local", &[local]) => Expression::Local(LocalId(Self::number(local, PART)?)),
            ("variable", &[slot]) => Expression::Variable(VariableSlot(Self::number(slot, PART)?)),
            ("import", &[module, slot, name]) => {
                Expression::Import { module: self.text(module, PART)?, slot: VariableSlot(Self::number(slot, PART)?), name: self.optional_text(name, PART)? }
            }
            ("if", &[test, then, other]) => Expression::If { test: self.expression(test), then: self.expression(then), other: self.expression(other) },
            ("switch", &[index, arms, other]) => {
                let arms = self.items(arms, PART)?;
                Expression::Switch { index: self.expression(index), arms: self.all(&arms), other: self.expression(other) }
            }
            ("let", &[bindings, body]) => Expression::Let(self.bindings(bindings)?, self.expression(body)),
            ("letrec", &[bindings, body]) => Expression::Letrec(self.bindings(bindings)?, self.expression(body)),
            ("set-local", &[local, value]) => Expression::SetLocal(LocalId(Self::number(local, PART)?), self.expression(value)),
            ("set-variable", &[slot, value]) => Expression::SetVariable(VariableSlot(Self::number(slot, PART)?), self.expression(value)),
            ("call", &[procedure, ref arguments @ ..]) => Expression::Call(self.expression(procedure), self.all(arguments)),
            (head @ ("primitive" | "apply-primitive"), &[library, name, ref arguments @ ..]) => {
                let library = match self.text(library, PART)?.as_str() {
                    "intrinsic" => Library::Intrinsic,
                    "request" => Library::Request,
                    "machine" => Library::Machine,
                    "host" => Library::Host,
                    _ => return Err(ReadError::Malformed(PART)),
                };
                Expression::Primitive { library, name: self.text(name, PART)?, arguments: self.all(arguments), spread: head == "apply-primitive" }
            }
            ("lambda", &[clause]) => Expression::Lambda(self.clause(clause)?),
            ("case-lambda", clauses) => {
                let mut read = Vec::with_capacity(clauses.len());
                for &clause in clauses {
                    read.push(self.clause(clause)?);
                }
                Expression::CaseLambda(read)
            }
            ("loop", &[label, bindings, body]) => Expression::Loop { label: Label(Self::number(label, PART)?), bindings: self.bindings(bindings)?, body: self.expression(body) },
            ("block", &[label, body]) => Expression::Block(Label(Self::number(label, PART)?), self.expression(body)),
            ("break", &[label, value]) => Expression::Break(Label(Self::number(label, PART)?), self.expression(value)),
            ("continue", &[label, ref values @ ..]) => Expression::Continue(Label(Self::number(label, PART)?), self.all(values)),
            ("receive", &[binders, producer, body]) => {
                let mut read = Vec::new();
                for binder in self.items(binders, PART)? {
                    read.push(self.binder(binder)?);
                }
                Expression::Receive { binders: read, producer: self.expression(producer), body: self.expression(body) }
            }
            ("guard", &[binder, body, handler]) => Expression::Guard { binder: self.binder(binder)?, body: self.expression(body), handler: self.expression(handler) },
            ("property", &[property, value]) => Expression::Property(self.property(property)?, self.expression(value)),
            _ => return Err(ReadError::Malformed(PART)),
        };
        Ok(Node { expression, place })
    }

    fn place(&mut self, place: GcRef<'h>) -> Read<Option<Place>> {
        const PART: &str = "a place";
        if place.kind() == Kind::Boolean {
            return Ok(None);
        }
        let [file, start, end] = self.fixed(place, PART)?;
        Ok(Some(Place { file: Self::number(file, PART)?, start: Self::number(start, PART)?, end: Self::number(end, PART)? }))
    }

    fn bindings(&mut self, bindings: GcRef<'h>) -> Read<Vec<Binding>> {
        let mut read = Vec::new();
        for binding in self.items(bindings, "a binding")? {
            let [binder, value] = self.fixed(binding, "a binding")?;
            read.push(Binding { binder: self.binder(binder)?, value: self.expression(value) });
        }
        Ok(read)
    }

    fn binder(&mut self, binder: GcRef<'h>) -> Read<Binder> {
        const PART: &str = "a binder";
        let [local, name, properties] = self.fixed(binder, PART)?;
        Ok(Binder { local: LocalId(Self::number(local, PART)?), name: self.optional_text(name, PART)?, properties: self.properties(properties)? })
    }

    fn clause(&mut self, clause: GcRef<'h>) -> Read<Clause> {
        const PART: &str = "a clause";
        let [id, parameters, rest, body] = self.fixed(clause, PART)?;
        let mut read = Vec::new();
        for parameter in self.items(parameters, PART)? {
            let (binder, default) = match *self.items(parameter, PART)?.as_slice() {
                [binder] => (binder, None),
                [binder, default] => (binder, Some(self.expression(default))),
                _ => return Err(ReadError::Malformed(PART)),
            };
            read.push(Parameter { binder: self.binder(binder)?, default });
        }
        let rest = if rest.kind() == Kind::Boolean {
            None
        } else {
            Some(self.binder(rest)?)
        };
        Ok(Clause { id: Self::number(id, PART)?, parameters: read, rest, body: self.expression(body) })
    }

    fn properties(&mut self, properties: GcRef<'h>) -> Read<Vec<Property>> {
        let mut read = Vec::new();
        for property in self.items(properties, "a property")? {
            read.push(self.property(property)?);
        }
        Ok(read)
    }

    fn property(&mut self, property: GcRef<'h>) -> Read<Property> {
        const PART: &str = "a property";
        let (key, datum) = match *self.items(property, PART)?.as_slice() {
            [key] => (key, None),
            [key, datum] => (key, Some(self.datum(datum))),
            _ => return Err(ReadError::Malformed(PART)),
        };
        Ok(Property { key: self.text(key, PART)?, datum })
    }

    // Constants

    /// Returns the name in `text`, which is how the runtime prints a type of tables.
    fn type_name(text: &str) -> String {
        text.trim_start_matches("#<table-type:").trim_end_matches('>').to_string()
    }

    /// Returns the symbol that only the type `value` and its tables have. For a table, this is only so if the type has no fields.
    fn type_key(value: GcRef<'h>) -> Read<Option<GcRef<'h>>> {
        let shape = match value.kind() {
            Kind::TableType => value.view_cells::<objects::Shape>()?,
            Kind::Table => Host::shape_of(value)?.filter(|shape| shape.count() == 0),
            _ => None,
        };
        Ok(shape.filter(|shape| shape.props() & SHAPE_TYPED != 0).map(|shape| shape.key()))
    }

    /// Returns the number of the type with this key.
    fn table_type(&mut self, key: GcRef<'h>) -> Read<TableTypeId> {
        let next = TableTypeId(self.module.table_types.len() as u32);
        let id = *self.types.entry(key.word().bits()).or_insert(next);
        if id == next {
            let name = self.text(key, "a type of tables")?;
            self.module.table_types.push(name);
        }
        Ok(id)
    }

    /// Gives the constant `value` a number, and reads it later. A list or a vector that has a number keeps it.
    fn datum(&mut self, value: GcRef<'h>) -> DatumId {
        let id = DatumId(self.module.data.len() as u32);
        if matches!(value.kind(), Kind::Pair | Kind::Vector) {
            let known = *self.read.entry(value.word().bits()).or_insert(id);
            if known != id {
                return known;
            }
        }
        self.module.data.push(Datum::Null);
        self.parts.push((id, value));
        id
    }

    fn part(&mut self, value: GcRef<'h>) -> Read<Datum> {
        const PART: &str = "a constant";
        let kind = value.kind();
        Ok(match kind {
            Kind::Number => {
                if let Some(number) = value.word().as_fixnum() {
                    Datum::Integer(number)
                } else if let Some(real) = Self::real(value)? {
                    Datum::Real(real)
                } else {
                    let text = self.text(value, PART)?;
                    match text.parse() {
                        Ok(number) => Datum::Integer(number),
                        Err(_) => Datum::Number(text),
                    }
                }
            }
            Kind::Boolean => Datum::Boolean(Self::truth(value, PART)?),
            Kind::Char => {
                let text = self.text(value, PART)?;
                let mut letters = text.chars();
                match (letters.next(), letters.next()) {
                    (Some(letter), None) => Datum::Char(letter),
                    _ => return Err(ReadError::Malformed(PART)),
                }
            }
            Kind::String => Datum::String(self.text(value, PART)?),
            Kind::Symbol => Datum::Symbol(self.text(value, PART)?),
            Kind::Keyword => Datum::Keyword(self.text(value, PART)?.trim_start_matches("#:").to_string()),
            Kind::TableType => match Self::type_key(value)? {
                Some(key) => Datum::TableType(self.table_type(key)?),
                None => return Err(ReadError::Malformed(PART)),
            },
            Kind::Table => match Self::type_key(value)? {
                Some(key) => Datum::Table(self.table_type(key)?),
                None => Datum::Other(kind),
            },
            Kind::Null => Datum::Null,
            Kind::Nil => Datum::Nil,
            Kind::None => Datum::None,
            Kind::Void => Datum::Void,
            Kind::Pair => {
                let (items, tail) = self.list(value)?;
                let mut read = Vec::with_capacity(items.len());
                for item in items {
                    read.push(self.datum(item));
                }
                let tail = if tail.kind() == Kind::Null {
                    None
                } else {
                    Some(self.datum(tail))
                };
                Datum::List(read, tail)
            }
            Kind::Vector => {
                let Some(vector) = value.view_cells::<objects::Vector>()? else { return Ok(Datum::Other(kind)) };
                self.spend(vector.len())?;
                let mut read = Vec::with_capacity(vector.len());
                for item in (0..vector.len()).filter_map(|index| vector.item(index)) {
                    read.push(self.datum(item));
                }
                Datum::Vector(read)
            }
            _ => Datum::Other(kind),
        })
    }

    /// Returns whether a constant contains itself.
    fn is_cyclic(&self) -> bool {
        #[derive(Clone, Copy, PartialEq)]
        enum State {
            New,
            Open,
            Done,
        }
        let data = &self.module.data;
        let mut states = vec![State::New; data.len()];
        for start in 0..data.len() {
            let mut todo = vec![start];
            while let Some(&at) = todo.last() {
                if states[at] != State::New {
                    // All parts of an open datum are done once it is on top again.
                    states[at] = State::Done;
                    todo.pop();
                    continue;
                }
                states[at] = State::Open;
                let (items, tail) = match &data[at] {
                    Datum::List(items, tail) => (items.as_slice(), *tail),
                    Datum::Vector(items) => (items.as_slice(), None),
                    _ => (&[][..], None),
                };
                for part in items.iter().copied().chain(tail) {
                    match states[part.0 as usize] {
                        State::New => todo.push(part.0 as usize),
                        State::Open => return true,
                        State::Done => {}
                    }
                }
            }
        }
        false
    }

    // Values

    fn spend(&mut self, items: usize) -> Read<()> {
        self.left = self.left.checked_sub(items).ok_or(ReadError::TooLarge)?;
        Ok(())
    }

    /// Returns the items of a list, and what is after them: `()` unless the list is improper.
    fn list(&mut self, list: GcRef<'h>) -> Read<(Vec<GcRef<'h>>, GcRef<'h>)> {
        let (mut items, mut rest) = (Vec::new(), list);
        while let Some(pair) = rest.view_cells::<objects::Pair>()? {
            self.spend(1)?;
            items.push(pair.head());
            rest = pair.tail();
        }
        Ok((items, rest))
    }

    fn items(&mut self, list: GcRef<'h>, part: &'static str) -> Read<Vec<GcRef<'h>>> {
        let (items, rest) = self.list(list)?;
        if rest.kind() != Kind::Null {
            return Err(ReadError::Malformed(part));
        }
        Ok(items)
    }

    fn fixed<const COUNT: usize>(&mut self, list: GcRef<'h>, part: &'static str) -> Read<[GcRef<'h>; COUNT]> {
        self.items(list, part)?.try_into().map_err(|_| ReadError::Malformed(part))
    }

    fn number(value: GcRef<'h>, part: &'static str) -> Read<u32> {
        value.word().as_fixnum().and_then(|number| u32::try_from(number).ok()).ok_or(ReadError::Malformed(part))
    }

    fn truth(value: GcRef<'h>, part: &'static str) -> Read<bool> {
        if value.kind() != Kind::Boolean {
            return Err(ReadError::Malformed(part));
        }
        Ok(value.word() == Immediate::from(true).word())
    }

    /// Returns the number that `value` holds if it is a flonum.
    fn real(value: GcRef<'_>) -> Result<Option<f64>, Fault> {
        if let Some(real) = value.word().as_f64() {
            return Ok(Some(real));
        }
        Ok(value.view_cells::<objects::BoxedFlonum>()?.map(|boxed| boxed.value()))
    }

    /// Returns the text of a string, symbol, number, character or keyword, as `display` writes it.
    fn text(&self, value: GcRef<'h>, part: &'static str) -> Read<String> {
        let mut value = value;
        if let Some(symbol) = value.view_cells::<objects::Symbol>()? {
            value = symbol.name();
        }
        if let Some(text) = Self::short(value)? {
            return Ok(text);
        }
        self.texts.get(&value.word().bits()).cloned().ok_or(ReadError::Malformed(part))
    }

    /// Returns the text of `value`, or `None` if it is `#f`.
    fn optional_text(&self, value: GcRef<'h>, part: &'static str) -> Read<Option<String>> {
        if value.kind() == Kind::Boolean {
            return Ok(None);
        }
        Ok(Some(self.text(value, part)?))
    }

    /// Returns the text of the string `value` if it is in the arena.
    fn short(value: GcRef<'_>) -> Result<Option<String>, Fault> {
        if let Some(text) = value.word().short_text()? {
            return Ok(Some(text.to_string()));
        }
        let flat: Option<Cells<'_, objects::FlatString>> = value.view_cells()?;
        match flat {
            Some(flat) => Ok(Some(flat.text()?.to_string())),
            None => Ok(None),
        }
    }
}
