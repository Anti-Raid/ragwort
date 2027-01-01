//! A module as data: its expanded code with its properties, as lists that a host can read. `docs/EXPANDED-MODULES.md` describes them.
//!
//! [`expand_with`] expands a module as [`load_with`](crate::load_with) does, but compiles and runs none of its forms. The properties are syntax, where each name also says which
//! variable of the program it refers to, if any. See [`crate::properties`].
//!
//! The expander puts properties and places on expressions for this ([`Core::Property`]). [`Written`] holds the properties on variables, which the core forms have no place for.

use std::collections::HashMap;

use ragwort_common_core::objects::ModuleFields;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::from_str;
use ragwort_common_types::syntax::{SyntaxSource, SyntaxSpan};
use ragwort_common_types::table::Shape;
use ragwort_compiler::front::module::{Form, Import, Provided};
use ragwort_compiler::front::table_types::{Member, Planned};
use ragwort_compiler::front::{CompileError, Core, Place, Position, Prim, Var};

use crate::expand::Expander;
use crate::properties::Property;
use crate::tree::Stx;
use crate::{Error, ExpandError};

/// The version of the format, which changes when a reader of the old one would misread the new one.
const VERSION: i64 = 1;

/// The units of work that each part of the data counts as. See [`Mutation::spend_work`].
const PART_WORK: u64 = 8;

/// A type that a form of the module defines.
struct Declared {
    /// The variable that the form's name is, such as `point`. It holds the constructor if the type has one.
    name: u32,
    kind: u32,
    test: u32,
    constructor: bool,
    fields: Vec<Field>,
}

/// A field of a type that a form defines.
pub(crate) struct Field {
    /// The name as the form writes it, with its properties.
    pub name: Stx,
    pub mutable: bool,
}

/// What the source says about the module's variables. A load leaves it empty.
#[derive(Default)]
pub(crate) struct Written<'gc> {
    on: bool,
    /// The properties on module variables, innermost first. Each is read once the module is expanded, since it can name a later definition.
    variables: Vec<(u32, Property<'gc>)>,
    declared: Vec<Declared>,
}

impl<'gc> Written<'gc> {
    pub fn variable(&mut self, slot: u32, property: Property<'gc>) {
        if self.on {
            self.variables.push((slot, property));
        }
    }

    /// Records the types that `planned` defines. `slots` holds the slot of each of its members, and `fields` the fields of each type.
    pub fn declared(&mut self, planned: &Planned<'gc>, slots: &[u32], fields: Vec<Vec<Field>>) {
        if !self.on {
            return;
        }
        let first = self.declared.len();
        for (&slot, &(_, number, member)) in slots.iter().zip(&planned.members) {
            let at = first + number;
            if at == self.declared.len() {
                self.declared.push(Declared { name: slot, kind: slot, test: slot, constructor: false, fields: Vec::new() });
            }
            let declared = &mut self.declared[at];
            match member {
                Member::Type => declared.kind = slot,
                Member::Name => declared.name = slot,
                Member::Make => {
                    declared.name = slot;
                    declared.constructor = true;
                }
                Member::Is => declared.test = slot,
            }
        }
        for (declared, fields) in self.declared[first..].iter_mut().zip(fields) {
            declared.fields = fields;
        }
    }
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Makes the expander keep places and all properties, for [`Expander::data`].
    pub(crate) fn keep_properties(&mut self) {
        self.engine.noting = true;
        self.written.on = true;
    }

    /// Returns the module as data, once each of its forms is lowered. Each of `forms` comes with whether it defines types.
    pub(crate) fn data(&mut self, forms: &[(Form<'gc>, bool)]) -> Result<Value<'gc>, Error> {
        let mut written = std::mem::take(&mut self.written);
        let mut variables: HashMap<u32, Vec<Value<'gc>>> = HashMap::new();
        for (slot, property) in std::mem::take(&mut written.variables).into_iter().rev() {
            let property = self.property_data(property)?;
            variables.entry(slot).or_default().push(property);
        }
        let mut fields = Vec::with_capacity(written.declared.len());
        for declared in &written.declared {
            let mut marked = Vec::with_capacity(declared.fields.len());
            for field in &declared.fields {
                let mut properties = Vec::new();
                for property in self.properties_on(field.name)? {
                    properties.push(self.property_data(property)?);
                }
                marked.push(properties);
            }
            fields.push(marked);
        }
        Writer { expander: self, written, files: Vec::new(), file_of: HashMap::new() }.module(&variables, &fields, forms)
    }
}

/// Returns a number of the data. Slots, variables and offsets have 32 bits.
fn slot_value<'gc>(number: u32) -> Value<'gc> {
    Value::fixnum(i64::from(number)).unwrap_or(Value::FALSE)
}

/// A step of writing an expression. The steps stand on a stack, so deeply nested code does not recurse.
enum Step<'c, 'gc> {
    /// Writes the expression, whose place is the value unless a property in it says otherwise.
    Core(&'c Core<'gc>, Value<'gc>),
    /// A part that is data already.
    Made(Value<'gc>),
    /// Replaces the last parts made, as many as the number says, with their list.
    List(usize),
}

struct Writer<'e, 'a, 'gc> {
    expander: &'e mut Expander<'a, 'gc>,
    written: Written<'gc>,
    /// The names of the files that the places are in.
    files: Vec<Value<'gc>>,
    /// The position in `files` of each source, by the bits of its value.
    file_of: HashMap<u64, u32>,
}

impl<'gc> Writer<'_, '_, 'gc> {
    fn mc(&self) -> &Mutation<'gc> {
        self.expander.engine.mc
    }

    fn list(&self, items: &[Value<'gc>]) -> Result<Value<'gc>, Error> {
        self.mc().spend_work(PART_WORK * (items.len() as u64 + 1)).map_err(CompileError::from)?;
        Ok(Pairs::new(self.mc()).list(items)?)
    }

    fn symbol(&mut self, name: &str) -> Result<Value<'gc>, Error> {
        Ok(self.expander.symbol(name)?.value(self.expander.engine.mc))
    }

    /// Returns `(head item ...)`, an entry of the module's data.
    fn entry(&mut self, head: &str, items: &[Value<'gc>]) -> Result<Value<'gc>, Error> {
        let head = self.symbol(head)?;
        let items = self.list(items)?;
        Ok(Pairs::new(self.mc()).cons(head, items)?.value(self.mc()))
    }

    fn module(mut self, properties: &HashMap<u32, Vec<Value<'gc>>>, fields: &[Vec<Vec<Value<'gc>>>], forms: &[(Form<'gc>, bool)]) -> Result<Value<'gc>, Error> {
        let mut written = Vec::with_capacity(forms.len());
        for (form, defines_types) in forms {
            let core = self.expression(form.core())?;
            written.push(match form {
                Form::Define(slot, _) => self.entry("define", &[slot_value(*slot), core])?,
                Form::Expr(_) if *defines_types => self.entry("define-types", &[core])?,
                Form::Expr(_) => self.entry("expression", &[core])?,
            });
        }
        let names = self.expander.engine.module.variables().to_vec();
        let mut variables = Vec::with_capacity(names.len());
        for (slot, name) in (0..).zip(names) {
            let properties = self.list(properties.get(&slot).map_or(&[], Vec::as_slice))?;
            let assigned = Value::boolean(self.expander.engine.module.is_assigned(slot));
            variables.push(self.list(&[name, properties, assigned])?);
        }
        let mut declared = Vec::with_capacity(fields.len());
        for (index, types) in fields.iter().enumerate() {
            declared.push(self.declared(index, types)?);
        }
        let provided = self.provided()?;
        let version = Value::fixnum(VERSION).unwrap_or(Value::FALSE);
        let name = self.expander.engine.module.name();
        let files = std::mem::take(&mut self.files);
        let entries = [
            self.entry("version", &[version])?,
            self.entry("module", &[name])?,
            self.entry("files", &files)?,
            self.entry("variables", &variables)?,
            self.entry("types", &declared)?,
            self.entry("provide", &provided)?,
            self.entry("forms", &written)?,
        ];
        self.list(&entries)
    }

    /// Writes the type that the module declares at `index`. `properties` holds the properties on each of its fields.
    fn declared(&mut self, index: usize, properties: &[Vec<Value<'gc>>]) -> Result<Value<'gc>, Error> {
        let mc = self.expander.engine.mc;
        let &Declared { name, kind, test, constructor, .. } = &self.written.declared[index];
        let module = &self.expander.engine.module;
        let label = module.variables().get(name as usize).copied().unwrap_or(Value::FALSE);
        let Some(shape) = module.held_type(kind).and_then(|kind| Shape::of_type(mc, kind)) else {
            return Err(CompileError::InvalidIrFound("a declared type without its value").into());
        };
        let head = if shape.is_enum(mc) {
            "enum"
        } else if shape.enum_of(mc).is_some() {
            "variant"
        } else {
            "table"
        };
        let mut fields = Vec::new();
        if !shape.is_enum(mc) {
            for position in 0..shape.len(mc) {
                let key = shape.key(mc, position).unwrap_or(Value::FALSE);
                let properties = self.list(properties.get(position).map_or(&[], Vec::as_slice))?;
                let mutable = Value::boolean(self.written.declared[index].fields.get(position).is_some_and(|field| field.mutable));
                fields.push(self.list(&[key, properties, mutable])?);
            }
        }
        let fields = self.list(&fields)?;
        self.entry(head, &[label, slot_value(name), slot_value(kind), slot_value(test), Value::boolean(constructor), fields])
    }

    fn provided(&mut self) -> Result<Vec<Value<'gc>>, Error> {
        let mut provided = Vec::new();
        for (name, what) in self.expander.engine.module.provided() {
            provided.push((name.to_string(), what));
        }
        let mut entries = Vec::with_capacity(provided.len());
        for (name, what) in provided {
            let name = self.symbol(&name)?;
            entries.push(match what {
                Provided::Variable(slot) => self.entry("variable", &[name, slot_value(slot)])?,
                Provided::Macro(..) | Provided::CompileTime(_) => self.entry("syntax", &[name])?,
                Provided::Forward(import, _) => {
                    let [module, slot, internal] = self.import(import)?;
                    self.entry("import", &[name, module, slot, internal])?
                }
            });
        }
        Ok(entries)
    }

    /// Returns the module that defines an imported variable, and the variable's slot and name there.
    fn import(&mut self, import: Import<'gc>) -> Result<[Value<'gc>; 3], Error> {
        let name = crate::expander::internal_name(self.mc(), import);
        Ok([import.module.name(self.mc()), slot_value(import.export.slot), name])
    }

    /// Returns `(file start end)`, or `#f` if the code is from no source.
    fn place(&mut self, source: Option<SyntaxSource<'gc>>, start: u32, end: u32) -> Result<Value<'gc>, Error> {
        let Some(source) = source else { return Ok(Value::FALSE) };
        let mc = self.expander.engine.mc;
        let bits = source.value(mc).to_bits();
        let file = match self.file_of.get(&bits) {
            Some(&file) => file,
            None => {
                let name = match source.name(mc) {
                    Some(name) => from_str(&self.expander.engine.strings, &String::from_utf8_lossy(name.bytes(mc))).map_err(ExpandError::from)?.value(),
                    None => Value::FALSE,
                };
                let file = u32::try_from(self.files.len()).unwrap_or(u32::MAX);
                self.files.push(name);
                self.file_of.insert(bits, file);
                file
            }
        };
        self.list(&[slot_value(file), slot_value(start), slot_value(end)])
    }

    fn span(&mut self, span: SyntaxSpan<'gc>) -> Result<Value<'gc>, Error> {
        self.place(span.source(), span.start(), span.end())
    }

    /// Returns the place of a form that knows only where it starts, or `around` if it does not know that.
    fn position(&mut self, at: Option<Position<'gc>>, around: Value<'gc>) -> Result<Value<'gc>, Error> {
        match at {
            Some(at) if around == Value::FALSE => self.place(SyntaxSource::of(at.source), at.offset, at.offset),
            _ => Ok(around),
        }
    }

    /// Returns `(id name (property ...))`, which binds the local variable `var`.
    fn binder(&mut self, var: Var) -> Result<Value<'gc>, Error> {
        let name = self.expander.engine.module.locals().name(var).unwrap_or(Value::FALSE);
        let mut properties = self.expander.engine.local_properties.remove(&var).unwrap_or_default();
        properties.reverse();
        let properties = self.list(&properties)?;
        self.list(&[slot_value(var.0), name, properties])
    }

    fn expression(&mut self, core: &Core<'gc>) -> Result<Value<'gc>, Error> {
        let (mut todo, mut made, mut parts) = (vec![Step::Core(core, Value::FALSE)], Vec::new(), Vec::new());
        while let Some(step) = todo.pop() {
            match step {
                Step::Core(core, place) => {
                    self.parts(core, place, &mut parts)?;
                    todo.extend(parts.drain(..).rev());
                }
                Step::Made(value) => made.push(value),
                Step::List(count) => {
                    let list = self.list(&made[made.len() - count..])?;
                    made.truncate(made.len() - count);
                    made.push(list);
                }
            }
        }
        made.pop().ok_or_else(|| CompileError::InvalidIrFound("an expression without data").into())
    }

    /// Adds the steps that write `core` to `out`.
    fn parts<'c>(&mut self, core: &'c Core<'gc>, place: Value<'gc>, out: &mut Vec<Step<'c, 'gc>>) -> Result<(), Error> {
        match core {
            Core::Property(property) => {
                let around = match self.span(property.span)? {
                    Value::FALSE => place,
                    found => found,
                };
                match property.property {
                    None => out.push(Step::Core(&property.value, around)),
                    Some(data) => {
                        self.head("property", around, out)?;
                        out.extend([Step::Made(data), Step::Core(&property.value, around), Step::List(4)]);
                    }
                }
            }
            Core::Quote(Value::UNDEFINED) => self.leaf("undefined", place, &[], out)?,
            Core::Quote(value) => self.leaf("quote", place, &[*value], out)?,
            Core::Ref(Place::Local(var)) => self.leaf("local", place, &[slot_value(var.0)], out)?,
            Core::Ref(Place::Slot { slot, .. }) => self.leaf("variable", place, &[slot_value(*slot)], out)?,
            Core::Import(import) => {
                let parts = self.import(*import)?;
                self.leaf("import", place, &parts, out)?;
            }
            Core::If(test, then, other) => self.form("if", place, &[], [&**test, &**then, &**other].into_iter(), out)?,
            Core::Switch(index, arms, other) => {
                self.head("switch", place, out)?;
                out.push(Step::Core(index, Value::FALSE));
                out.extend(arms.iter().map(|arm| Step::Core(arm, Value::FALSE)));
                out.extend([Step::List(arms.len()), Step::Core(other, Value::FALSE), Step::List(5)]);
            }
            Core::Let(binds, body) => {
                self.head("let", place, out)?;
                self.binds(binds, out)?;
                out.extend([Step::Core(body, Value::FALSE), Step::List(4)]);
            }
            Core::Letrec(binds, body) => {
                self.head("letrec", place, out)?;
                self.binds(binds, out)?;
                out.extend([Step::Core(body, Value::FALSE), Step::List(4)]);
            }
            Core::Set(Place::Local(var), value) => self.form("set-local", place, &[slot_value(var.0)], [&**value].into_iter(), out)?,
            Core::Set(Place::Slot { slot, .. }, value) => self.form("set-variable", place, &[slot_value(*slot)], [&**value].into_iter(), out)?,
            Core::App(procedure, args, at) => {
                let place = self.position(*at, place)?;
                self.form("call", place, &[], [&**procedure].into_iter().chain(args), out)?;
            }
            Core::Intrinsic(prim, args, at) => {
                let place = self.position(*at, place)?;
                self.primitive("primitive", *prim, args, place, out)?;
            }
            Core::ApplyIntrinsic(prim, args, at) => {
                let place = self.position(*at, place)?;
                self.primitive("apply-primitive", *prim, args, place, out)?;
            }
            Core::Lambda(lambda) => {
                let place = self.position(lambda.at, place)?;
                self.head("lambda", place, out)?;
                self.clause(lambda.id, lambda.params.iter().map(|&var| (var, None)), lambda.rest, &lambda.body, out)?;
                out.push(Step::List(3));
            }
            Core::OptionalLambda(lambda) => {
                let place = self.position(lambda.at, place)?;
                self.head("lambda", place, out)?;
                self.clause(lambda.id, lambda.params.iter().map(|formal| (formal.var, formal.default.as_ref())), lambda.rest, &lambda.body, out)?;
                out.push(Step::List(3));
            }
            Core::CaseLambda(case) => {
                let place = self.position(case.at, place)?;
                self.head("case-lambda", place, out)?;
                for clause in &case.clauses {
                    self.clause(clause.id, clause.params.iter().map(|&var| (var, None)), clause.rest, &clause.body, out)?;
                }
                out.push(Step::List(2 + case.clauses.len()));
            }
            Core::Loop(label, binds, body) => {
                self.head("loop", place, out)?;
                out.push(Step::Made(slot_value(label.0)));
                self.binds(binds, out)?;
                out.extend([Step::Core(body, Value::FALSE), Step::List(5)]);
            }
            Core::Block(label, body) => self.form("block", place, &[slot_value(label.0)], [&**body].into_iter(), out)?,
            Core::Break(label, value, _) => self.form("break", place, &[slot_value(label.0)], [&**value].into_iter(), out)?,
            Core::Continue(label, values, _) => self.form("continue", place, &[slot_value(label.0)], values.iter(), out)?,
            Core::Receive(vars, producer, body) => {
                let mut binders = Vec::with_capacity(vars.len());
                for &var in vars {
                    binders.push(self.binder(var)?);
                }
                let binders = self.list(&binders)?;
                self.form("receive", place, &[binders], [&**producer, &**body].into_iter(), out)?;
            }
            Core::Guard(guard) => {
                let binder = self.binder(guard.var)?;
                self.form("guard", place, &[binder], [&guard.body, &guard.handler].into_iter(), out)?;
            }
        }
        Ok(())
    }

    /// Adds the first two parts of an expression: what it is, and its place.
    fn head(&mut self, name: &str, place: Value<'gc>, out: &mut Vec<Step<'_, 'gc>>) -> Result<(), Error> {
        out.extend([Step::Made(self.symbol(name)?), Step::Made(place)]);
        Ok(())
    }

    /// Adds an expression without expressions in it.
    fn leaf(&mut self, name: &str, place: Value<'gc>, data: &[Value<'gc>], out: &mut Vec<Step<'_, 'gc>>) -> Result<(), Error> {
        self.form(name, place, data, std::iter::empty(), out)
    }

    /// Adds the expression `(name place data ... part ...)`.
    fn form<'c>(&mut self, name: &str, place: Value<'gc>, data: &[Value<'gc>], parts: impl Iterator<Item = &'c Core<'gc>>, out: &mut Vec<Step<'c, 'gc>>) -> Result<(), Error>
    where
        'gc: 'c,
    {
        let first = out.len();
        self.head(name, place, out)?;
        out.extend(data.iter().map(|&value| Step::Made(value)));
        out.extend(parts.map(|part| Step::Core(part, Value::FALSE)));
        out.push(Step::List(out.len() - first));
        Ok(())
    }

    /// Adds the list of the bindings `(binder value)`.
    fn binds<'c>(&mut self, binds: &'c [(Var, Core<'gc>)], out: &mut Vec<Step<'c, 'gc>>) -> Result<(), Error> {
        for (var, value) in binds {
            out.extend([Step::Made(self.binder(*var)?), Step::Core(value, Value::FALSE), Step::List(2)]);
        }
        out.push(Step::List(binds.len()));
        Ok(())
    }

    /// Adds the clause `(id ((binder default ...) ...) rest result body)` of a procedure. A parameter with a default has it after its binder.
    fn clause<'c>(
        &mut self,
        id: u32,
        params: impl Iterator<Item = (Var, Option<&'c Core<'gc>>)>,
        rest: Option<Var>,
        body: &'c Core<'gc>,
        out: &mut Vec<Step<'c, 'gc>>,
    ) -> Result<(), Error>
    where
        'gc: 'c,
    {
        out.push(Step::Made(slot_value(id)));
        let mut count = 0;
        for (var, default) in params {
            out.push(Step::Made(self.binder(var)?));
            out.extend(default.map(|default| Step::Core(default, Value::FALSE)));
            out.push(Step::List(1 + usize::from(default.is_some())));
            count += 1;
        }
        let rest = match rest {
            Some(rest) => self.binder(rest)?,
            None => Value::FALSE,
        };
        out.extend([Step::List(count), Step::Made(rest), Step::Core(body, Value::FALSE), Step::List(4)]);
        Ok(())
    }

    /// Adds a use of the primitive `prim`: `(head place library name arg ...)`.
    fn primitive<'c>(&mut self, head: &str, prim: Prim, args: &'c [Core<'gc>], place: Value<'gc>, out: &mut Vec<Step<'c, 'gc>>) -> Result<(), Error> {
        let (library, name) = match prim {
            Prim::Intrinsic(intrinsic) => ("intrinsic", Intrinsic::name(intrinsic)),
            Prim::Request(request) => ("request", request.name()),
            Prim::Machine(op) => ("machine", op.name()),
            Prim::Values => ("machine", "values"),
            Prim::Host { index, .. } => match self.expander.engine.module.callable().def(index) {
                Some(def) => ("host", def.name),
                None => return Err(CompileError::InvalidIrFound("an unknown host call").into()),
            },
            Prim::Slot(..) | Prim::Taken => return Err(CompileError::InvalidIrFound("a primitive of the compiler").into()),
        };
        let data = [self.symbol(library)?, self.symbol(name)?];
        self.form(head, place, &data, args.iter(), out)
    }
}
