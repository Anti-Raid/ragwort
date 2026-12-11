//! Printers that write values as text for interpolated strings.
//!
//! The VM has no printer of its own. Each language gives one as a static [`PrinterDef`], as an intrinsic group gives its operations as a static
//! [`IntrinsicTable`](crate::IntrinsicTable). The expander puts the printer of the module's language into the code of each interpolated string, as a
//! [`Printer`] object. So the printer is chosen when the code is compiled. Code inlined into a module of another language keeps its own printer.
//!
//! - `(string-interpolate printer part ...)` joins the parts into one string. A part that is a string is used as it is. The printer writes
//!   any other part as text.
//! - Code compiled without a printer, such as a library that belongs to no language, passes `#f`. It then uses the arena's printer, which
//!   the embedder sets with [`Printers::set_arena`]. Without that, every part must be a string.
//! - The printed text is limited. Its limit is the smallest of the longest string, the room left in the arena's budget, and the text that
//!   the remaining fuel pays for. Text past the limit fails with out of fuel, out of memory or too long, after whichever limit it hit. The VM
//!   charges fuel for the bytes printed. So a printer is safe even if it charges nothing itself.
//! - An image names a printer by [`PrinterDef::name`]. The loader finds it again among the printers it is given. See [`crate::image::Registry`].

use ragwort_types::gc::{Gc, Mutation, Value};

use crate::{Fault, Fuel};
use crate::objects::{Printer, PrinterFields};

/// Appends `value` to `out` as text, as the language's `display` writes it. Fails with a [`Fault::Str`] of
/// [`StrError::TooLong`](ragwort_types::string::StrError::TooLong) once it has appended more than `limit` bytes. The VM charges fuel for the
/// bytes appended. The printer charges `fuel` for any other work it does.
pub type DisplayFn = for<'gc> fn(&Mutation<'gc>, Value<'gc>, usize, &mut Fuel, &mut String) -> Result<(), Fault>;

/// A language's printer. It is static, and shared by every arena.
#[derive(Debug)]
pub struct PrinterDef {
    /// The printer's name. An image names the printer by it, so it must differ from the names of other printers.
    pub name: &'static str,
    pub display: DisplayFn,
}

/// Printer objects and the arena printer: `Printers(mc).of(value)`.
#[derive(Clone, Copy)]
pub struct Printers<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Printers<'_, 'gc> {
    /// Returns a new [`Printer`] object for `printer`. Code holds it as a constant.
    pub fn make(self, printer: &'static PrinterDef) -> Result<Value<'gc>, ragwort_types::gc::OutOfMemory> {
        let mc = self.0;
        Ok(Value::object(mc, Printer::new(mc, mc.frozen(printer)?)?))
    }

    /// Sets the arena's printer. Code compiled without a printer of its own writes values with it.
    pub fn set_arena(self, printer: &'static PrinterDef) -> Result<(), ragwort_types::gc::OutOfMemory> {
        let mc = self.0;
        mc.set_printer(self.make(printer)?);
        Ok(())
    }

    /// Returns the arena's printer, if the embedder set one with [`Printers::set_arena`].
    pub fn of_arena(self) -> Option<&'static PrinterDef> {
        let mc = self.0;
        self.of(mc.printer())
    }

    /// Returns the printer that `value` holds, if `value` is a [`Printer`] object.
    pub fn of(self, value: Value<'gc>) -> Option<&'static PrinterDef> {
        let mc = self.0;
        let printer: Gc<'gc, Printer> = value.downcast(mc)?;
        printer.printer(mc).copied()
    }
}

