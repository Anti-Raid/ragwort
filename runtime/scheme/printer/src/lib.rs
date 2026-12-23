//! Writes values as Scheme text, as R7RS's `write` and `display` do.
//!
//! - The output of `write` reads back as the value that was written. The exceptions are values with no
//!   read syntax: tables, structs, and procedures and other objects that are written as `#<...>`.
//! - A symbol that would not read back as itself is written between `|`s, in the form that the parser reads.
//! - A table is written as `#table((key . value) ...)`, with its entries in the order in which they were added.
//!   That form does not read back.
//!
//! Cycles, shared data and the output limit:
//!
//! - Pairs and immutable vectors cannot change after they are created. So every cycle goes through
//!   a mutable vector, an external vector, a struct or a table.
//! - `write` and `display` label each of those containers that a cycle leads back to. The first
//!   occurrence is written as `#n=` and the datum, and each later occurrence as `#n#`. So printing always terminates.
//! - Labels are the only output that the reader does not read back. A cyclic value has no other written form.
//! - `write` and `display` write a datum that is shared without a cycle in full each time. That output
//!   can be exponentially long, so printing fails with [`PrintError::TooLong`] once the output exceeds the caller's limit.
//! - The walk that finds cycles stops at the same limit. Each datum that the walk visits adds
//!   at least one byte to the output.
//! - Neither the walk nor the printer recurses on the native stack.

#[cfg(test)]
#[path = "tests/printer.rs"]
mod tests;

use std::collections::HashMap;
use std::fmt::{self, Write as _};
use std::hash::{BuildHasherDefault, Hasher};

use ragwort_parser_scheme::{ends_name, is_dotted, might_be_number, starts_numeric};
use ragwort_common_types::Error;
use ragwort_common_types::bytevector::Bytevectors;
use ragwort_common_types::external::ExternalRef;
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::num::{Complexes, Nums};
use ragwort_common_types::pair::Pair;
use ragwort_common_types::string::{self, StrError, Strings};
use ragwort_common_types::symbol::{Keyword, Symbol};
use ragwort_common_types::syntax::{Abbreviation, Syntax, SyntaxKind};
use ragwort_common_types::table::Table;
use ragwort_common_types::vector::{EveryVector, ExternVector, Vector};
use ragwort_common_core::{Fault, Fuel, PrinterDef};
use ragwort_common_core::failure::Failure;
use ragwort_common_core::report::{CodeInfo, Name, Raised, Report, Reports};
use ragwort_common_core::objects::{Condition, ConditionFields, EphemeronTable, StringBuffer, StringBuilder, WeakRef};
use ragwort_common_core::objects::{Struct, StructFields, StructType, StructTypeFields};
use ragwort_common_core::structs::{Structs, TypeFlags};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// Writes as `write` does: the text can be read back, and cycles are labelled.
    Write,
    /// Writes as `display` does: strings and characters are written as their text, and symbols as their names.
    Display,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PrintError {
    /// The text grew past the limit.
    TooLong,
    /// The arena reported an error while a number was being converted to text.
    Arena(Error),
}

impl From<Error> for PrintError {
    fn from(error: Error) -> Self {
        Self::Arena(error)
    }
}

impl From<fmt::Error> for PrintError {
    fn from(_: fmt::Error) -> Self {
        Self::TooLong
    }
}

impl fmt::Display for PrintError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLong => formatter.write_str("text too long to print"),
            Self::Arena(error) => write!(formatter, "{error:?} while printing"),
        }
    }
}

impl std::error::Error for PrintError {}

/// Formats `report` as the text shown for an uncaught raised value, for the runtime whose code `code` describes. The value
/// itself is limited to `limit` bytes.
///
/// The first line is `error:` and the message of an error object, or `uncaught:` and the written form of any other value. Each call of the trace follows on a line of its own, innermost first, as `  in name (file:line)`, where the line is that of the call or operation in progress. A procedure the compiler inlined is marked `[inlined]`, and top-level code is shown as `  at file:line`. The procedures whose frames tail calls replaced are one line, `  (...tail calls...)`.
///
/// ```text
/// error: car: wrong type of argument: 5
///   in first [inlined] (bot.rg:2)
///   in inner (bot.rg:5)
///   in main (bot.rg:9)
///   at bot.rg:12
/// ```
pub fn render_with<'gc, C: CodeInfo<'gc>>(mc: &Mutation<'gc>, code: C, report: &Report<'gc>, limit: usize) -> String {
    let (label, mode) = if matches!(report.error, Raised::Value(_)) {
        ("uncaught", Mode::Write)
    } else {
        ("error", Mode::Display)
    };
    let mut text = format!("{label}: {}", to_string_with(mc, code, report.value, mode, limit).unwrap_or_else(|_| "...".to_string()));
    for context in &report.trace.contexts {
        if context.tail_calls {
            text.push_str("\n  (...tail calls...)");
            continue;
        }
        let place = context.file.as_ref().map(|file| format!("{file}:{}", context.line));
        if context.top_level {
            // Top-level code has no name to show, so it is listed only when its position is known.
            if let Some(place) = place {
                text.push_str(&format!("\n  at {place}"));
            }
            continue;
        }
        text.push_str("\n  in ");
        text.push_str(context.procedure.as_deref().unwrap_or("(anonymous)"));
        if context.inlined {
            text.push_str(" [inlined]");
        }
        if let Some(place) = place {
            text.push_str(&format!(" ({place})"));
        }
    }
    if report.trace.truncated {
        text.push_str("\n  ...");
    }
    text
}

/// Returns the printer of Scheme for the runtime whose code `C` describes, for interpolated strings. It writes a value as
/// `display` does.
pub const fn printer<C: for<'gc> CodeInfo<'gc> + Default>() -> PrinterDef {
    PrinterDef { name: "scheme", display: display_part::<C> }
}

fn display_part<'gc, C: for<'c> CodeInfo<'c> + Default>(mc: &Mutation<'gc>, value: Value<'gc>, limit: usize, _: &mut Fuel, out: &mut String) -> Result<(), Fault> {
    print_with(mc, C::default(), value, Mode::Display, limit, out).map_err(|error| match error {
        PrintError::TooLong => Fault::Str(StrError::TooLong),
        PrintError::Arena(error) => Fault::from(error),
    })
}

/// Returns `value` written as text in `mode`, for the runtime whose code `code` describes. Fails with
/// [`PrintError::TooLong`] if the text is longer than `limit` bytes.
pub fn to_string_with<'gc, C: CodeInfo<'gc>>(mc: &Mutation<'gc>, code: C, value: Value<'gc>, mode: Mode, limit: usize) -> Result<String, PrintError> {
    let mut out = String::new();
    print_with(mc, code, value, mode, limit, &mut out)?;
    Ok(out)
}

/// Appends `value` to `out` as text in `mode`, for the runtime whose code `code` describes. Fails with
/// [`PrintError::TooLong`] once it has appended more than `limit` bytes. The text appended up to then stays in `out`.
pub fn print_with<'gc, C: CodeInfo<'gc>>(mc: &Mutation<'gc>, code: C, value: Value<'gc>, mode: Mode, limit: usize, out: &mut String) -> Result<(), PrintError> {
    let labels = if is_container(mc, value) {
        cycles(mc, value, limit)?
    } else {
        Map::default()
    };
    let start = out.len();
    let mut printer = Printer { mc, code, mode, out: Output { text: out, full: false }, limit: start.saturating_add(limit), strings: Strings::new(mc), nums: Nums::new(mc), labels, next: 0, in_syntax: 0 };
    printer.run(value)
}

/// What a printer knows of a runtime that it is not told about: no procedures, and no objects of its own. Data prints as
/// with any runtime; a procedure prints as `#<object>`.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoCode;

impl<'gc> CodeInfo<'gc> for NoCode {
    fn procedure_name(self, _: &Mutation<'gc>, _: Value<'gc>) -> Option<Symbol<'gc>> {
        None
    }

    fn procedure_arity(self, _: &Mutation<'gc>, _: Value<'gc>) -> Option<ragwort_common_core::ExpectedArity> {
        None
    }

    fn is_procedure(self, _: &Mutation<'gc>, _: Value<'gc>) -> bool {
        false
    }

    fn object_name(self, _: &Mutation<'gc>, _: Value<'gc>) -> Option<&'static str> {
        None
    }

    fn locate(self, _: &Mutation<'gc>, _: Value<'gc>, _: usize, _: &mut Vec<ragwort_common_core::report::Entry<'gc>>) {}

    fn intrinsic_name(self, _: u16) -> Option<&'static str> {
        None
    }

    fn intrinsic_arity(self, _: u16) -> Option<ragwort_common_core::ExpectedArity> {
        None
    }
}

/// A hasher for the bits of a value. The keys are object indexes, and one multiplication mixes them well enough.
#[derive(Default)]
struct Fold(u64);

impl Hasher for Fold {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(self.0 ^ u64::from(byte));
        }
    }

    fn write_u64(&mut self, value: u64) {
        let product = u128::from(value) * 0x9e37_79b9_7f4a_7c15;
        self.0 = product as u64 ^ (product >> 64) as u64;
    }
}

type Map<V> = HashMap<u64, V, BuildHasherDefault<Fold>>;

#[derive(Clone, Copy)]
enum Label {
    /// The datum gets its label number when it is first written.
    Pending,
    Number(u64),
}

/// Returns whether `value` holds other values that the printer writes.
fn is_container<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
    Pair::of(value).is_some()
        || EveryVector::of(value).is_some()
        || Table::of(value).is_some()
        || Syntax::of(value).is_some()
        || value.downcast::<Condition>(mc).is_some()
        || value.downcast::<Struct>(mc).is_some()
}

/// Returns the `i`th of the values held by `value` that the printer writes, or `None` if there are no more.
fn child<'gc>(mc: &Mutation<'gc>, value: Value<'gc>, i: usize) -> Option<Value<'gc>> {
    if let Some(pair) = Pair::of(value) {
        return [pair.head(mc), pair.tail(mc)].get(i).copied();
    }
    // An external vector reads its elements from the host as the walk reaches them. If an element cannot be read because allocation fails, the vector is treated as ending there.
    if let Some(vector) = EveryVector::of(value) {
        return vector.get(mc, i).ok().flatten();
    }
    // Both slots of a removed entry hold `Value::BROKEN`. It is not a container, so the walks skip it.
    if let Some(table) = Table::of(value) {
        return table.held(mc, i);
    }
    if let Some(syntax) = Syntax::of(value) {
        return if i == 0 {
            Some(syntax.datum(mc))
        } else {
            None
        };
    }
    // Private fields are left out, as `struct->list` leaves them out.
    if let Some(made) = value.downcast::<Struct>(mc) {
        let fields = made.items(mc);
        let index = match made.kind(mc) {
            Some(kind) => Structs(mc).public_field(kind, i)?,
            None => i,
        };
        return if index < fields.len() {
            Some(fields.get(index))
        } else {
            None
        };
    }
    let condition = value.downcast::<Condition>(mc)?;
    [condition.message(mc), condition.irritants(mc)].get(i).copied()
}

/// Returns the labels for the mutable vectors, external vectors, structs and tables in `root` that a cycle leads back to. Each container that the walk visits adds at least
/// one byte to the output, so the walk fails once it has visited more than `limit` containers. Syntax objects are not counted, because nested syntax is written as its datum alone.
fn cycles<'gc>(mc: &Mutation<'gc>, root: Value<'gc>, limit: usize) -> Result<Map<Label>, PrintError> {
    let (mut on_path, mut labels) = (Map::default(), Map::default());
    let growth = Growth(mc);
    fn mutable<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        Vector::of(value).is_some() || ExternVector::of(value).is_some() || Table::of(value).is_some() || value.downcast::<Struct>(mc).is_some()
    }
    if mutable(mc, root) {
        on_path.insert(root.to_bits(), ());
    }
    let (mut path, mut walked) = (vec![(root, 0)], 0usize);
    while let Some((parent, index)) = path.last_mut() {
        let Some(item) = child(mc, *parent, *index) else {
            if mutable(mc, *parent) {
                on_path.remove(&parent.to_bits());
            }
            path.pop();
            continue;
        };
        *index += 1;
        // The tail of a pair takes the pair's place, so a long list does not make a long path. No pair is in `on_path`.
        if *index == 2 && Pair::of(*parent).is_some() {
            path.pop();
        }
        if !is_container(mc, item) {
            continue;
        }
        if mutable(mc, item) {
            // A labelled container is written in full once and as its label after that, so it is not walked again.
            if on_path.contains_key(&item.to_bits()) || labels.contains_key(&item.to_bits()) {
                growth.map(&labels)?;
                labels.insert(item.to_bits(), Label::Pending);
                continue;
            }
            growth.map(&on_path)?;
            on_path.insert(item.to_bits(), ());
        }
        walked += usize::from(Syntax::of(item).is_none());
        if walked > limit {
            return Err(PrintError::TooLong);
        }
        growth.stack(&path, 1)?;
        path.push((item, 0));
    }
    Ok(labels)
}

/// Checks that the printer's own tables can grow. They are outside the arena and grow with the data, which a script chose. A
/// growing table holds its old memory and twice as much new memory at once, and that must fit what [`Mutation::fits`] allows.
struct Growth<'m, 'gc>(&'m Mutation<'gc>);

impl Growth<'_, '_> {
    /// Checks that `stack` can take `more` items.
    fn stack<T>(&self, stack: &Vec<T>, more: usize) -> Result<(), PrintError> {
        self.check(stack.len() + more > stack.capacity(), stack.capacity(), size_of::<T>())
    }

    /// Checks that `map` can take one more entry.
    fn map<V>(&self, map: &Map<V>) -> Result<(), PrintError> {
        // A map keeps a byte for each entry, and an eighth of its entries free.
        self.check(map.len() == map.capacity(), map.capacity(), size_of::<(u64, V)>() + 4)
    }

    fn check(&self, grows: bool, capacity: usize, item: usize) -> Result<(), PrintError> {
        if grows && !self.0.fits(capacity.saturating_mul(3 * item)) {
            return Err(PrintError::Arena(Error::OutOfMemory));
        }
        Ok(())
    }
}

/// The text that the printer writes. An allocation that fails would abort the runtime, so text that the heap has no room for is left
/// out, and `full` is set.
struct Output<'a> {
    text: &'a mut String,
    full: bool,
}

impl Output<'_> {
    fn len(&self) -> usize {
        self.text.len()
    }

    fn push(&mut self, character: char) {
        if self.has_room(character.len_utf8()) {
            self.text.push(character);
        }
    }

    fn push_str(&mut self, text: &str) {
        if self.has_room(text.len()) {
            self.text.push_str(text);
        }
    }

    fn has_room(&mut self, bytes: usize) -> bool {
        if self.text.try_reserve(bytes).is_err() {
            self.full = true;
        }
        !self.full
    }

    /// Fails if some text was left out.
    fn check(&self) -> Result<(), PrintError> {
        if self.full {
            return Err(PrintError::Arena(Error::OutOfMemory));
        }
        Ok(())
    }
}

impl fmt::Write for Output<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

/// At least as many pieces as the printer adds to its work stack for one piece that it takes off.
const MOST_WORK: usize = 8;

/// A piece of output that is still to be written. The work stack is popped from its end, so pieces are pushed in reverse order.
enum Work<'gc> {
    Value(Value<'gc>),
    Text(&'static str),
    /// The description of a fault, which can name an argument. See [`Fault::describe`].
    Fault(Fault),
    /// The rest of a list, after an item.
    Tail(Value<'gc>),
    /// The items of a vector or the fields of a struct, from index `at` on.
    Items(Value<'gc>, usize),
    /// The entries of a table from entry number `at` on. The flag is true if an entry was already written, so the next entry needs a space before it.
    Entries(Table<'gc>, usize, bool),
    /// Marks the end of the datum of the outermost syntax object.
    LeaveSyntax,
    /// Switches the printer to the given mode for the work that follows.
    Mode(Mode),
}

struct Printer<'a, 'gc, C> {
    mc: &'a Mutation<'gc>,
    /// What the printer knows of the runtime's procedures and objects.
    code: C,
    mode: Mode,
    out: Output<'a>,
    /// The maximum length, in bytes, that `out` can grow to.
    limit: usize,
    strings: Strings<'a, 'gc>,
    nums: Nums<'a, 'gc>,
    labels: Map<Label>,
    next: u64,
    /// Nonzero while the value being written is inside a syntax object. A syntax object inside another is written as
    /// its datum alone.
    in_syntax: usize,
}

impl<'gc, C: CodeInfo<'gc>> Printer<'_, 'gc, C> {
    fn run(&mut self, value: Value<'gc>) -> Result<(), PrintError> {
        let mut work = vec![Work::Value(value)];
        let growth = Growth(self.mc);
        while let Some(next) = work.pop() {
            growth.stack(&work, MOST_WORK)?;
            match next {
                Work::Value(value) => self.value(value, &mut work)?,
                Work::Text(text) => self.out.push_str(text),
                Work::Fault(fault) => {
                    let _ = write!(self.out, "{}", fault.describe());
                }
                Work::Tail(rest) => {
                    if let Some(pair) = Pair::of(rest).filter(|_| !self.labels.contains_key(&rest.to_bits())) {
                        self.out.push(' ');
                        work.extend([Work::Tail(pair.tail(self.mc)), Work::Value(pair.head(self.mc))]);
                    } else if rest != Value::NULL {
                        self.out.push_str(" . ");
                        work.push(Work::Value(rest));
                    }
                }
                Work::Items(of, at) => {
                    if let Some(item) = child(self.mc, of, at) {
                        if at > 0 {
                            self.out.push(' ');
                        }
                        work.extend([Work::Items(of, at + 1), Work::Value(item)]);
                    }
                }
                Work::Entries(table, mut at, written) => {
                    // Both slots of a removed entry hold `Value::BROKEN`. Such an entry is skipped.
                    while table.held(self.mc, 2 * at) == Some(Value::BROKEN) {
                        at += 1;
                    }
                    if let (Some(key), Some(value)) = (table.held(self.mc, 2 * at), table.held(self.mc, 2 * at + 1)) {
                        let open = if written {
                            " ("
                        } else {
                            "("
                        };
                        self.out.push_str(open);
                        work.extend([Work::Entries(table, at + 1, true), Work::Text(")"), Work::Value(value), Work::Text(" . "), Work::Value(key)]);
                    }
                }
                Work::LeaveSyntax => self.in_syntax -= 1,
                Work::Mode(mode) => self.mode = mode,
            }
            self.out.check()?;
            if self.out.len() > self.limit {
                return Err(PrintError::TooLong);
            }
        }
        Ok(())
    }

    fn value(&mut self, value: Value<'gc>, work: &mut Vec<Work<'gc>>) -> Result<(), PrintError> {
        let mc = self.mc;
        if !self.labels.is_empty()
            && let Some(label) = self.labels.get_mut(&value.to_bits())
        {
            match *label {
                Label::Number(number) => return Ok(write!(self.out, "#{number}#")?),
                Label::Pending => {
                    *label = Label::Number(self.next);
                    write!(self.out, "#{}=", self.next)?;
                    self.next += 1;
                }
            }
        }
        if let Some(pair) = Pair::of(value) {
            self.out.push('(');
            work.extend([Work::Text(")"), Work::Tail(pair.tail(mc)), Work::Value(pair.head(mc))]);
        } else if EveryVector::of(value).is_some() {
            self.out.push_str("#(");
            work.extend([Work::Text(")"), Work::Items(value, 0)]);
        } else if let Some(table) = Table::of(value) {
            self.out.push_str("#table(");
            work.extend([Work::Text(")"), Work::Entries(table, 0, false)]);
        } else if let Some(syntax) = Syntax::of(value) {
            self.syntax(syntax, work);
        } else if let Some(condition) = value.downcast::<Condition>(mc) {
            self.condition(condition, work)?;
        } else if let Some(made) = value.downcast::<Struct>(mc)
            && let Some(kind) = made.kind(mc)
            && Structs(mc).type_flags(kind).contains(TypeFlags::VARIANT)
        {
            // A variant is written as it is made: `(Some 1)`, or `None` without fields.
            if made.items(mc).is_empty() {
                self.type_name(Some(kind.name(mc)));
            } else {
                self.out.push('(');
                self.type_name(Some(kind.name(mc)));
                self.out.push(' ');
                work.extend([Work::Text(")"), Work::Items(value, 0)]);
            }
        } else if let Some(made) = value.downcast::<Struct>(mc) {
            self.out.push_str("#(struct:");
            self.type_name(made.kind(mc).map(|kind| kind.name(mc)));
            if child(mc, value, 0).is_some() {
                self.out.push(' ');
            }
            work.extend([Work::Text(")"), Work::Items(value, 0)]);
        } else if let Some(kind) = value.downcast::<StructType>(mc) {
            self.out.push_str("#<struct-type:");
            self.type_name(Some(kind.name(mc)));
            self.out.push('>');
        } else {
            self.atom(value)?;
        }
        Ok(())
    }

    /// Writes the name of a struct type as plain text, never between `|`s.
    fn type_name(&mut self, name: Option<Value<'gc>>) {
        if let Some(name) = name.and_then(Symbol::of) {
            let _ = write!(self.out, "{}", string::display(&self.strings, name.name(self.mc)));
        }
    }

    fn syntax(&mut self, syntax: Syntax<'gc>, work: &mut Vec<Work<'gc>>) {
        let datum = syntax.datum(self.mc);
        if self.in_syntax == 0 {
            self.out.push_str("#<syntax ");
            self.in_syntax += 1;
            work.extend([Work::Text(">"), Work::LeaveSyntax]);
        }
        if let Some(SyntaxKind::Abbreviation(abbreviation)) = syntax.kind(self.mc) {
            self.out.push_str(prefix(abbreviation));
        }
        work.push(Work::Value(datum));
    }

    fn condition(&mut self, condition: Gc<'gc, Condition>, work: &mut Vec<Work<'gc>>) -> Result<(), PrintError> {
        let mc = self.mc;
        let Some(&Failure { fault, operation }) = condition.failure(mc) else {
            self.out.push_str("#<error>");
            return Ok(());
        };
        // An operation that ran for its first value is called by that value's name, and the value is not listed.
        let (name, irritants) = Reports(mc, self.code).subject(operation, condition.irritants(mc));
        let message = condition.message(mc);
        if self.mode == Mode::Display
            && fault == Fault::Arity
            && message == Value::VOID
            && let Raised::Arity { operation, procedure, expected, given } = Reports(mc, self.code).decode(Value::object(mc, condition))
        {
            if let Some(name) = operation.and_then(|operation| Reports(mc, self.code).operation_name(operation)) {
                self.out.push_str(name);
                self.out.push_str(": ");
            } else if let Some(name) = procedure.and_then(|proc| Reports(mc, self.code).named(proc)) {
                self.symbol(name, false)?;
                self.out.push_str(": ");
            }
            self.out.push_str(fault.message());
            match expected {
                Some(expected) => {
                    let _ = write!(self.out, " ({expected}, got {given})");
                }
                None => {
                    let _ = write!(self.out, " (got {given})");
                }
            }
            return Ok(());
        }
        if self.mode == Mode::Display {
            // The irritants are written even when the condition is displayed, so that a string irritant keeps its quotes.
            work.extend([Work::Mode(Mode::Display), Work::Tail(irritants), Work::Mode(Mode::Write)]);
            if irritants != Value::NULL {
                work.push(Work::Text(":"));
            }
        } else {
            self.out.push_str("#<error ");
            work.extend([Work::Text(">"), Work::Tail(irritants)]);
        }
        // A fault raised by the VM has no message of its own and is described by its kind.
        if message == Value::VOID {
            work.push(Work::Fault(fault));
        } else {
            work.push(Work::Value(message));
        }
        match name {
            Some(Name::Operation(name)) => work.extend([Work::Text(": "), Work::Text(name)]),
            Some(Name::Symbol(name)) => work.extend([Work::Text(": "), Work::Value(name.value(mc))]),
            None => {}
        }
        Ok(())
    }

    fn atom(&mut self, value: Value<'gc>) -> Result<(), PrintError> {
        let mc = self.mc;
        let write = self.mode != Mode::Display;
        if let Some(fixnum) = value.as_fixnum() {
            write!(self.out, "{fixnum}")?;
        } else if let Some(text) = self.strings.string(value) {
            if write {
                self.write_string(text, '"')?;
            } else {
                // One byte more than still fits is enough to exceed the limit.
                let most = self.room().saturating_add(1);
                write!(self.out, "{}", string::display_prefix(&self.strings, text, most))?;
            }
        } else if let Some(symbol) = Symbol::of(value) {
            self.symbol(symbol, write)?;
        } else if let Some(keyword) = Keyword::of(value) {
            let name = self.copy(keyword.symbol(self.mc).name(self.mc))?;
            self.out.push_str("#:");
            let bars = name.is_empty() || name.bytes().any(ends_name) || name.chars().any(|character| character.is_control() || character.is_whitespace());
            if write && bars {
                self.write_text(&name, '|')
            } else {
                self.out.push_str(&name)
            }
        } else if let Some(character) = value.as_char() {
            if write {
                self.write_char(character);
            } else {
                self.out.push(character);
            }
        } else if let Some((offset, _)) = value.as_cursor() {
            write!(self.out, "#<string-cursor {offset}>")?;
        } else if let Some(number) = self.nums.number(value) {
            self.number(number)?;
        } else if let Some(bytes) = Bytevectors::new(mc).bytevector(value) {
            self.out.push_str("#u8(");
            // Each byte takes at least one character of output. Copy out only as many bytes as could still fit.
            let shown = bytes.len(mc).min(self.room().saturating_add(1));
            for (i, byte) in bytes.bytes(mc, 0, shown).iter().enumerate() {
                if i > 0 {
                    self.out.push(' ');
                }
                write!(self.out, "{byte}")?;
            }
            self.out.push(')');
        } else if let Some(external) = ExternalRef::of(value) {
            // An external reference is written as the name of its kind, which the host chose.
            write!(self.out, "#<{}>", external.name(mc))?;
        } else if let Some(name) = Reports(mc, self.code).procedure_name(value) {
            self.out.push_str("#<procedure ");
            self.symbol(name, false)?;
            self.out.push('>');
        } else if let Some(name) = self.code.object_name(mc, value) {
            self.out.push_str("#<");
            self.out.push_str(name);
            self.out.push('>');
        } else {
            self.out.push_str(match value {
                Value::NULL => "()",
                Value::TRUE => "#t",
                Value::FALSE => "#f",
                Value::NIL => "#nil",
                Value::NONE => "#none",
                Value::VOID => "#<void>",
                Value::UNDEFINED => "#<undefined>",
                Value::UNSUPPLIED => "#<unsupplied>",
                Value::VALUES => "#<values>",
                _ if value.downcast::<WeakRef>(mc).is_some() => "#<weak>",
                _ if value.downcast::<EphemeronTable>(mc).is_some() => "#<ephemeron-table>",
                _ if value.downcast::<StringBuilder>(mc).is_some() => "#<string-builder>",
                _ if value.downcast::<StringBuffer>(mc).is_some() => "#<string-buffer>",
                _ => "#<object>",
            });
        }
        Ok(())
    }

    fn number(&mut self, number: ragwort_common_types::num::Number<'gc>) -> Result<(), PrintError> {
        // The conversion of a bignum is quadratic, so one that cannot fit is refused before it is converted. Each digit
        // below the first is at least 19 characters.
        let least = self.nums.digits(number).saturating_sub(1).saturating_mul(19);
        if usize::try_from(least).unwrap_or(usize::MAX) > self.room() {
            return Err(PrintError::TooLong);
        }
        self.out.push_str(&Complexes(&self.nums).to_string(number, 10)?);
        Ok(())
    }

    fn symbol(&mut self, symbol: Symbol<'gc>, write: bool) -> Result<(), PrintError> {
        let name = self.copy(symbol.name(self.mc))?;
        if write && self.needs_bars(&name) {
            self.write_text(&name, '|');
        } else {
            self.out.push_str(&name);
        }
        Ok(())
    }

    /// Returns whether the parser would read `name` as something other than the identifier with that name.
    fn needs_bars(&self, name: &str) -> bool {
        name.is_empty()
            || name == "."
            || name.starts_with('#')
            || name.bytes().any(ends_name)
            || name.chars().any(|character| character.is_control() || character.is_whitespace())
            || starts_numeric(name)
            || is_dotted(name) && !might_be_number(name)
            || might_be_number(name) && Complexes(&self.nums).parse(name).map_or(true, |parsed| parsed.is_some())
    }

    fn write_string(&mut self, text: ragwort_common_types::string::Str<'gc>, quote: char) -> Result<(), PrintError> {
        let shown = self.copy(text)?;
        self.write_text(&shown, quote);
        Ok(())
    }

    /// Returns a copy of `text`, or of its start if it is too long to print.
    fn copy(&self, text: ragwort_common_types::string::Str<'gc>) -> Result<String, PrintError> {
        // Each byte of text takes at least one byte of output. Copy out only as many bytes as could still fit.
        let most = self.room().saturating_add(1);
        let mut copied = String::new();
        let mut out = Output { text: &mut copied, full: false };
        if out.has_room(string::byte_len(&self.strings, text).min(most)) {
            write!(out, "{}", string::display_prefix(&self.strings, text, most))?;
        }
        out.check()?;
        Ok(copied)
    }

    /// Returns the number of bytes that can still be written before the output exceeds its limit.
    fn room(&self) -> usize {
        self.limit.saturating_sub(self.out.len())
    }

    /// Writes `text` between two `quote` characters. A character that would not read back is written as an escape.
    fn write_text(&mut self, text: &str, quote: char) {
        self.out.push(quote);
        // The characters between two escapes are copied as one block.
        let mut copied = 0;
        for (at, character) in text.char_indices() {
            if character != '\\' && character != quote && !unseen(character) {
                continue;
            }
            self.out.push_str(&text[copied..at]);
            copied = at + character.len_utf8();
            match character {
                '\\' => self.out.push_str("\\\\"),
                _ if character == quote => {
                    self.out.push('\\');
                    self.out.push(character);
                }
                '\n' => self.out.push_str("\\n"),
                '\t' => self.out.push_str("\\t"),
                '\r' => self.out.push_str("\\r"),
                '\x07' => self.out.push_str("\\a"),
                '\x08' => self.out.push_str("\\b"),
                '\0' => self.out.push_str("\\0"),
                _ => _ = write!(self.out, "\\x{:x};", character as u32),
            }
        }
        self.out.push_str(&text[copied..]);
        self.out.push(quote);
    }

    fn write_char(&mut self, character: char) {
        let name = match character {
            '\x07' => "alarm",
            '\x08' => "backspace",
            '\x7f' => "delete",
            '\x1b' => "escape",
            '\n' => "newline",
            '\0' => "null",
            '\r' => "return",
            ' ' => "space",
            '\t' => "tab",
            // A zero-width joiner or a variation selector shows nothing on its own either, so it is written by code point.
            _ if unseen(character) || character.is_whitespace() || character == '\u{200d}' || ('\u{fe00}'..='\u{fe0f}').contains(&character) => {
                _ = write!(self.out, "#\\x{:x}", character as u32);
                return;
            }
            _ => {
                self.out.push_str("#\\");
                self.out.push(character);
                return;
            }
        };
        self.out.push_str("#\\");
        self.out.push_str(name);
    }
}

/// Returns whether `character` is invisible when written. Such characters are control characters, noncharacters, and format characters that
/// only affect layout, such as zero-width spaces and direction marks. The zero-width joiner and the variation
/// selectors are excluded, because emoji sequences contain them.
fn unseen(character: char) -> bool {
    let code = character as u32;
    character.is_control()
        || (0xFDD0..=0xFDEF).contains(&code)
        || code & 0xFFFE == 0xFFFE
        || matches!(code, 0xAD | 0x200B | 0x200C | 0x200E | 0x200F | 0x202A..=0x202E | 0x2060..=0x2064 | 0x2066..=0x206F | 0xFEFF | 0xFFF9..=0xFFFB)
}

/// Returns the text that `abbreviation` is written as.
fn prefix(abbreviation: Abbreviation) -> &'static str {
    match abbreviation {
        Abbreviation::Quote => "'",
        Abbreviation::Quasiquote => "`",
        Abbreviation::Unquote => ",",
        Abbreviation::UnquoteSplicing => ",@",
        Abbreviation::Syntax => "#'",
        Abbreviation::Quasisyntax => "#`",
        Abbreviation::Unsyntax => "#,",
        Abbreviation::UnsyntaxSplicing => "#,@",
        // The keys and values follow as a list.
        Abbreviation::Table => "#table",
        Abbreviation::Interpolate => "#~",
    }
}
