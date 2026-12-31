//! Notes: what a program says about its code without changing what the code does.
//!
//! ```text
//! #^"Adds one."                          ; short for #^(doc "Adds one.")
//! (define (inc #^(type Int) n)           ; on a name
//!   #^(inline always) (add n 1))         ; on an expression
//! ```
//!
//! A note is `(key)` or `(key datum)`. The datum is syntax, which nothing evaluates. No key has a meaning here. The types of typed code are notes with the key `type`, which the macros
//! of the library `scheme/typed` write.
//!
//! The reader puts a note on an identifier into the identifier, so a macro sees a plain name ([`Tree::notes`](crate::tree::Tree::notes)). A note on anything else becomes the form
//! `(rg/note (key datum) form)`: a macro that takes a list apart would lose a note that is a part of the list. On a definition, the note goes to each variable that the form defines.
//!
//! A form that binds a name gives the variable the notes on the name, so all uses of the variable have them. If several notes have the same key, the outermost one counts, which is
//! the one that was added last.
//!
//! Notes have two readers:
//!
//! - A macro gets those of a name with `(syntax-note id 'key)`. The binding value of an identifier carries the ones of its variable, see [`Engine::note_slot`], so a load keeps them until
//!   its forms are compiled, and with the module for the variables that it provides.
//! - A host gets all of them with [`crate::core_data`], also those of expressions, which a load leaves out.
//!
//! Nothing checks a note, so a reader must not trust it.

use std::fmt;

use ragwort_common_types::gc::Value;
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::vector::Vectors;
use ragwort_compiler::front::steps::Step;
use ragwort_compiler::front::Var;

use crate::expand::{Call, Ex, Expander, Form, Keyword};
use crate::expander::{Binding, Engine, Expand};
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// The units of work that each part of a note counts as. See [`ragwort_common_types::gc::Mutation::spend_work`].
const PART_WORK: u64 = 8;

/// A note of the source.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Note<'gc> {
    /// A symbol.
    pub key: Value<'gc>,
    pub datum: Option<Stx>,
}

/// A step of making a note's data. The steps stand on a stack, so a deeply nested datum does not recurse.
enum DataStep {
    Part(Stx),
    /// Replaces the last parts made, as many as the number says, with their list. With `true`, the last of them is the list's tail.
    List(usize, bool),
}

impl<'a, 'gc, K: Copy + PartialEq + fmt::Debug> Engine<'a, 'gc, K> {
    /// Reads `(key)` or `(key datum)`.
    pub(crate) fn read_note(&mut self, stx: Stx) -> Result<Note<'gc>, ExpandError> {
        let (key, datum) = match *self.proper(stx)?.as_slice() {
            [key] => (key, None),
            [key, datum] => (key, Some(datum)),
            _ => return Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        };
        match self.tree.symbol(key) {
            Some(symbol) => Ok(Note { key: symbol.value(self.mc), datum }),
            None => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        }
    }

    /// Returns the notes that are written on the identifier `id` itself, outermost first.
    pub(crate) fn notes_on(&mut self, id: Stx) -> Result<Vec<Note<'gc>>, ExpandError> {
        let Some(list) = self.tree.notes(id)? else { return Ok(Vec::new()) };
        let mut notes = Vec::new();
        for note in self.proper(list)? {
            notes.push(self.read_note(note)?);
        }
        Ok(notes)
    }

    /// Adds `notes`, outermost first, to the local variable `var`. Call it before the code that can see `var` is expanded.
    pub(crate) fn note_locals(&mut self, var: Var, notes: &[Note<'gc>]) -> Result<(), ExpandError> {
        for &note in notes.iter().rev() {
            if self.has_notes() {
                let data = self.note_data(note)?;
                self.local_notes.entry(var).or_default().push(data);
            }
            self.note_local(var, note.key, note.datum)?;
        }
        Ok(())
    }

    /// Returns `note` as data: `(key)` or `(key datum)`, where each name in the datum says what it refers to.
    pub(crate) fn note_data(&mut self, note: Note<'gc>) -> Result<Value<'gc>, ExpandError> {
        let mc = self.mc;
        let Some(datum) = note.datum else { return Ok(Pairs::new(mc).list(&[note.key])?) };
        let datum = self.resolved(datum)?;
        Ok(Pairs::new(mc).list(&[note.key, datum])?)
    }

    /// Returns `datum` as data, where each name says what it refers to.
    fn resolved(&mut self, datum: Stx) -> Result<Value<'gc>, ExpandError> {
        let mc = self.mc;
        let (mut todo, mut made) = (vec![DataStep::Part(datum)], Vec::new());
        while let Some(step) = todo.pop() {
            mc.spend_work(PART_WORK).map_err(|_| self.error(ragwort_common_types::Error::OutOfWork, datum))?;
            match step {
                DataStep::Part(part) => match self.tree.view(part)? {
                    View::Id => made.push(self.resolved_name(part)?),
                    View::Datum(value) => made.push(value),
                    View::Vector(_) => made.push(self.strip(part)?),
                    View::List(items, tail) => {
                        todo.push(DataStep::List(items.len() + usize::from(tail.is_some()), tail.is_some()));
                        todo.extend(tail.map(DataStep::Part));
                        todo.extend(items.into_iter().rev().map(DataStep::Part));
                    }
                },
                DataStep::List(count, dotted) => {
                    let mut items = made.split_off(made.len() - count);
                    let tail = items.pop_if(|_| dotted).unwrap_or(Value::NULL);
                    made.push(Pairs::new(mc).list_with_tail(items, tail)?);
                }
            }
        }
        made.pop().ok_or_else(|| self.error(ExpandErrorKind::BadSyntax, datum))
    }

    /// Returns the data of a name. It is the symbol if nothing in the program binds the name, and else a vector: see `docs/typed-ragwort/CORE-FORMS.md`.
    fn resolved_name(&mut self, id: Stx) -> Result<Value<'gc>, ExpandError> {
        let mc = self.mc;
        let text = self.text(id).unwrap_or_default();
        let symbol = self.symbol(&text)?.value(mc);
        let (module, slot) = match self.resolve(id)? {
            Binding::Free | Binding::Keyword(_) | Binding::Core(_) => return Ok(symbol),
            Binding::Slot(slot) => (Value::TRUE, slot),
            Binding::Import(import) => (ragwort_common_core::objects::ModuleFields::name(import.module, mc), import.export.slot),
            _ => return Ok(Vectors::new(mc).immutable_from_slice(&[symbol, Value::FALSE, Value::FALSE])?.value(mc)),
        };
        let slot = Value::fixnum(i64::from(slot)).unwrap_or(Value::FALSE);
        Ok(Vectors::new(mc).immutable_from_slice(&[symbol, module, slot])?.value(mc))
    }
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Adds `notes`, outermost first, to the module variable in `slot`.
    pub(crate) fn note_slots(&mut self, slot: u32, notes: &[Note<'gc>]) -> Result<(), ExpandError> {
        for &note in notes.iter().rev() {
            // Many notes can be around many definitions.
            self.engine.tree.scopes.charge(size_of::<(u32, Note)>())?;
            self.written.variable(slot, note);
            self.engine.note_slot(slot, note.key, note.datum)?;
        }
        Ok(())
    }

    /// Returns the form that the note of `stx` is on, if `stx` is `(rg/note note form)`.
    pub(crate) fn noted_form(&mut self, stx: Stx) -> Result<Option<Stx>, ExpandError> {
        let Some(head) = self.engine.tree.first(stx)?.filter(|&head| self.is_id(head)) else { return Ok(None) };
        if self.resolve(head)? != Binding::Keyword(Keyword::Form(Form::Note)) {
            return Ok(None);
        }
        Ok(match self.engine.tree.view(stx)? {
            View::List(parts, None) => match *parts.as_slice() {
                [_, _, form] => Some(form),
                _ => None,
            },
            _ => None,
        })
    }

    /// Returns what the notes around `stx` are on.
    pub(crate) fn without_notes(&mut self, mut stx: Stx) -> Result<Stx, ExpandError> {
        while let Some(form) = self.noted_form(stx)? {
            stx = form;
        }
        Ok(stx)
    }

    /// Expands the identifier `id`, which stands for an expression.
    pub(crate) fn noted_reference(&mut self, id: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        if !self.engine.has_notes() {
            return self.reference(id);
        }
        let mut notes = Vec::new();
        for note in self.notes_on(id)? {
            notes.push(self.note_data(note)?);
        }
        let reference = Call::Run(Box::new(move |this: &mut Self| this.reference(id)));
        Ok(Step::then(reference, move |this: &mut Self, mut core| {
            for note in notes.into_iter().rev() {
                core = this.noted(id, note, core);
            }
            Ok(Step::Done(core))
        }))
    }

    /// Expands `value`, on which the form `stx` puts `note`.
    pub(crate) fn noted_value(&mut self, stx: Stx, note: Note<'gc>, value: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        if !self.engine.has_notes() {
            return Ok(Step::Tail(Call::Expr(value)));
        }
        let note = self.note_data(note)?;
        Self::expr(value, move |this, value| Ok(Step::Done(this.noted(stx, note, value))))
    }

    /// Returns the note that the macro `name` made an expression.
    fn macro_note(&mut self, name: Stx) -> Result<Value<'gc>, ExpandError> {
        let (key, name) = (self.symbol("macro")?.value(self.engine.mc), self.strip(name)?);
        Ok(Pairs::new(self.engine.mc).list(&[key, name])?)
    }

    /// Expands `made`, what the use `stx` of the macro `name` expands to.
    pub(crate) fn made_by_macro(&mut self, stx: Stx, name: Stx, made: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        if !self.engine.has_notes() {
            return Ok(Step::Tail(Call::Expr(made)));
        }
        let note = self.macro_note(name)?;
        Self::expr(made, move |this, core| {
            let core = this.with_place(stx, core);
            Ok(Step::Done(this.noted(stx, note, core)))
        })
    }

    /// Returns the expression `(rg/note (macro name) value)`, for a form of a body that is expanded before its expressions are.
    pub(crate) fn with_macro_note(&mut self, name: Stx, value: Stx) -> Result<Stx, ExpandError> {
        let name = self.strip(name)?;
        let (key, name) = (self.introduce("macro", value)?, self.value(name, value)?);
        let note = self.list(&[key, name], value)?;
        self.with_note(note, value)
    }

    /// Returns the expression `(rg/note note value)`.
    pub(crate) fn with_note(&mut self, note: Stx, value: Stx) -> Result<Stx, ExpandError> {
        let form = self.introduce("rg/note", value)?;
        self.list(&[form, note, value], value)
    }
}
