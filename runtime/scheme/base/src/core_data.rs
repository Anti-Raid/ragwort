//! A module as data: its expanded code with the types that are written in it, as lists that a host can read. `docs/typed-ragwort/CORE-FORMS.md` describes them.
//!
//! [`expand_with`] expands a module as [`load_with`](crate::load_with) does, but compiles and runs none of its forms. The data does not say what a type means: a type is its syntax,
//! where each name also says which variable of the program it refers to, if any.
//!
//! The expander has notes on for this ([`Core::Note`]). [`Written`] holds what the source says about variables, which the core forms have no place for.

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
use ragwort_compiler::front::{CompileError, Core, Noted, Place, Position, Prim, Var};

use crate::expand::{Binding, Expander};
use crate::tree::{Stx, View};
use crate::{Error, ExpandError};

/// The version of the format, which changes when a reader of the old one would misread the new one.
const VERSION: i64 = 1;

/// The units of work that each part of the data counts as. See [`Mutation::spend_work`].
const PART_WORK: u64 = 8;

/// The types written on a `lambda`, as data: one for each positional parameter, and that of the result.
#[derive(Default)]
pub(crate) struct LambdaTypes<'gc> {
    pub params: Vec<Option<Value<'gc>>>,
    pub result: Option<Value<'gc>>,
}

impl LambdaTypes<'_> {
    pub fn is_empty(&self) -> bool {
        self.result.is_none() && self.params.iter().all(Option::is_none)
    }
}

/// A type that a form of the module defines.
struct Declared {
    /// The variable that the form's name is, such as `point`. It holds the constructor if the type has one.
    name: u32,
    kind: u32,
    test: u32,
    constructor: bool,
    /// Whether each field can change, if the form says so.
    mutable: Vec<bool>,
    /// The types of the fields, of a `struct:` form.
    types: Vec<Stx>,
}

/// What the source says about the module's variables. A load leaves it empty.
#[derive(Default)]
pub(crate) struct Written<'gc> {
    on: bool,
    /// The types of module variables, by slot. Each is read once the module is expanded, since it can name a later definition.
    variables: HashMap<u32, Stx>,
    locals: HashMap<Var, Value<'gc>>,
    /// The result types of procedures, by [`Lambda::id`](ragwort_compiler::front::Lambda::id).
    results: HashMap<u32, Value<'gc>>,
    declared: Vec<Declared>,
}

impl<'gc> Written<'gc> {
    pub fn variable(&mut self, slot: u32, ty: Option<Stx>) {
        if let Some(ty) = ty.filter(|_| self.on) {
            self.variables.insert(slot, ty);
        }
    }

    pub fn locals(&mut self, vars: &[Var], types: Vec<Option<Value<'gc>>>) {
        for (&var, ty) in vars.iter().zip(types) {
            if let Some(ty) = ty {
                self.locals.insert(var, ty);
            }
        }
    }

    /// Records the types of `lambda`, a procedure with one clause.
    pub fn lambda(&mut self, lambda: &Core<'gc>, types: LambdaTypes<'gc>) {
        let (id, vars) = match lambda {
            Core::Lambda(lambda) => (lambda.id, lambda.params.clone()),
            Core::OptionalLambda(lambda) => (lambda.id, lambda.params.iter().map(|formal| formal.var).collect()),
            _ => return,
        };
        self.locals(&vars, types.params);
        if let Some(result) = types.result {
            self.results.insert(id, result);
        }
    }

    /// Records the types that `planned` defines. `slots` holds the slot of each of its members.
    pub fn declared(&mut self, planned: &Planned<'gc>, slots: &[u32]) {
        if !self.on {
            return;
        }
        let first = self.declared.len();
        for (&slot, &(_, number, member)) in slots.iter().zip(&planned.members) {
            let at = first + number;
            if at == self.declared.len() {
                self.declared.push(Declared { name: slot, kind: slot, test: slot, constructor: false, mutable: Vec::new(), types: Vec::new() });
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
    }

    /// Records whether each field of the last type can change.
    pub fn mutable_fields(&mut self, mutable: impl Iterator<Item = bool>) {
        if let Some(declared) = self.declared.last_mut() {
            declared.mutable = mutable.collect();
        }
    }

    /// Records the types of the fields of the last type.
    pub fn field_types(&mut self, types: Vec<Stx>) {
        if let Some(declared) = self.declared.last_mut() {
            declared.types = types;
        }
    }
}

/// A step of making a type's data. The steps stand on a stack, so a deeply nested type does not recurse.
enum TypeStep {
    Part(Stx),
    /// Replaces the last parts made, as many as the number says, with their list. With `true`, the last of them is the list's tail.
    List(usize, bool),
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Makes the expander keep places and types, for [`Expander::data`]. The forms can then not be compiled.
    pub(crate) fn keep_notes(&mut self) {
        self.engine.noting = true;
        self.written.on = true;
    }

    /// Returns the type `ty` as data, or `None` if there is none or if no one asks for it.
    pub(crate) fn type_data(&mut self, ty: Option<Stx>) -> Result<Option<Value<'gc>>, ExpandError> {
        let Some(ty) = ty.filter(|_| self.engine.has_notes()) else { return Ok(None) };
        let mc = self.engine.mc;
        let (mut todo, mut made) = (vec![TypeStep::Part(ty)], Vec::new());
        while let Some(step) = todo.pop() {
            mc.spend_work(PART_WORK).map_err(|_| self.error(ragwort_common_types::Error::OutOfWork, ty))?;
            match step {
                TypeStep::Part(part) => match self.engine.tree.view(part)? {
                    View::Id => made.push(self.type_name(part)?),
                    View::Datum(value) => made.push(value),
                    View::Vector(_) => made.push(self.strip(part)?),
                    View::List(items, tail) => {
                        todo.push(TypeStep::List(items.len() + usize::from(tail.is_some()), tail.is_some()));
                        todo.extend(tail.map(TypeStep::Part));
                        todo.extend(items.into_iter().rev().map(TypeStep::Part));
                    }
                },
                TypeStep::List(count, dotted) => {
                    let mut items = made.split_off(made.len() - count);
                    let tail = items.pop_if(|_| dotted).unwrap_or(Value::NULL);
                    made.push(Pairs::new(mc).list_with_tail(items, tail)?);
                }
            }
        }
        Ok(made.pop())
    }

    /// Returns the data of a name in a type. It is the symbol if nothing in the program binds the name, and else a vector: see `CORE-FORMS.md`. `P?` is `(? P)`.
    fn type_name(&mut self, id: Stx) -> Result<Value<'gc>, ExpandError> {
        let mc = self.engine.mc;
        let text = self.text(id).unwrap_or_default();
        if let Some(base) = text.strip_suffix('?').filter(|base| !base.is_empty()) {
            let base = self.named_after(id, base)?;
            let (mark, base) = (self.symbol("?")?.value(mc), self.type_name(base)?);
            return Ok(Pairs::new(mc).list(&[mark, base])?);
        }
        let symbol = self.symbol(&text)?.value(mc);
        let (module, slot) = match self.resolve(id)? {
            Binding::Free | Binding::Keyword(_) | Binding::Core(_) => return Ok(symbol),
            Binding::Slot(slot) => (Value::TRUE, slot_value(slot)),
            Binding::Import(import) => (import.module.name(mc), slot_value(import.export.slot)),
            _ => (Value::FALSE, Value::FALSE),
        };
        Ok(ragwort_common_types::vector::Vectors::new(mc).immutable_from_slice(&[symbol, module, slot])?.value(mc))
    }

    /// Returns the module as data, once each of its forms is lowered. Each of `forms` comes with whether it defines types.
    pub(crate) fn data(&mut self, forms: &[(Form<'gc>, bool)]) -> Result<Value<'gc>, Error> {
        let mut written = std::mem::take(&mut self.written);
        let mut variables = HashMap::new();
        for (slot, ty) in std::mem::take(&mut written.variables) {
            variables.extend(self.type_data(Some(ty))?.map(|ty| (slot, ty)));
        }
        let mut fields = Vec::with_capacity(written.declared.len());
        for declared in &written.declared {
            let mut types = Vec::with_capacity(declared.types.len());
            for &ty in &declared.types {
                types.push(self.type_data(Some(ty))?);
            }
            fields.push(types);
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
    /// Writes the expression, whose place is the value unless a note in it says otherwise.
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

    fn module(mut self, types: &HashMap<u32, Value<'gc>>, fields: &[Vec<Option<Value<'gc>>>], forms: &[(Form<'gc>, bool)]) -> Result<Value<'gc>, Error> {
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
            let ty = types.get(&slot).copied().unwrap_or(Value::FALSE);
            let assigned = Value::boolean(self.expander.engine.module.is_assigned(slot));
            variables.push(self.list(&[name, ty, assigned])?);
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

    /// Writes the type that the module declares at `index`. `types` holds the types of its fields, if the form gives them.
    fn declared(&mut self, index: usize, types: &[Option<Value<'gc>>]) -> Result<Value<'gc>, Error> {
        let mc = self.expander.engine.mc;
        let &Declared { name, kind, test, constructor, ref mutable, .. } = &self.written.declared[index];
        let mutable = mutable.clone();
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
                let ty = types.get(position).copied().flatten().unwrap_or(Value::FALSE);
                let changes = Value::boolean(mutable.get(position).copied().unwrap_or(false));
                fields.push(self.list(&[key, ty, changes])?);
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

    /// Returns `(id name type)`, which binds the local variable `var`.
    fn binder(&mut self, var: Var) -> Result<Value<'gc>, Error> {
        let name = self.expander.engine.module.locals().name(var).unwrap_or(Value::FALSE);
        let ty = self.written.locals.get(&var).copied().unwrap_or(Value::FALSE);
        self.list(&[slot_value(var.0), name, ty])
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
            Core::Note(note) => {
                let around = match self.span(note.span)? {
                    Value::FALSE => place,
                    found => found,
                };
                match note.what {
                    Noted::Place => out.push(Step::Core(&note.value, around)),
                    Noted::Type(ty) => {
                        self.head("the", around, out)?;
                        out.extend([Step::Made(ty), Step::Core(&note.value, around), Step::List(4)]);
                    }
                    Noted::Typed => {
                        self.head("typed", around, out)?;
                        out.extend([Step::Core(&note.value, around), Step::List(3)]);
                    }
                }
            }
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
        let result = self.written.results.get(&id).copied().unwrap_or(Value::FALSE);
        out.extend([Step::List(count), Step::Made(rest), Step::Made(result), Step::Core(body, Value::FALSE), Step::List(5)]);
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
