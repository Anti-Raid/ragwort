//! Loading source in the runtime, and turning its values into text. See `docs/wasm-abi/compiled-programs-and-loading.md`,
//! section 4.20.

use std::fmt;

use ragwort_wasm_engine::layout::{PRINT_MODE_DISPLAY, PRINT_MODE_WRITE, VALUE_FALSE, VALUE_NULL, VALUE_TRUE, WORK_PER_FUEL};

use crate::host::base::{Export, GcRef, Slot, Word, objects};
use crate::host::options::CompilerOptions;
use crate::host::{Fault, Host, MAX_INLINE_ITEMS, Raised, Root};

/// The longest text that [`Host::render_error`] gives for a value, in bytes, so that a large value does not hide the traceback.
pub const REPORT_LIMIT: u32 = 1 << 16;

/// What [`Host::load`] did.
#[derive(Debug)]
pub enum Loaded {
    Compiled(Chunk),
    /// The source did not read, expand or compile. The value is an error object: see [`Host::load_problem`].
    Failed(Root),
}

/// What [`Host::expand`] did.
#[derive(Debug)]
pub enum Expanded {
    /// The module as data: lists, as `docs/EXPANDED-MODULES.md` describes them. [`expanded::Module::read`](crate::host::expanded::Module::read) turns them into Rust types.
    Data(Root),
    /// The source did not read or expand. The value is an error object: see [`Host::load_problem`].
    Failed(Root),
}

/// A module that compiled, and whose top-level forms have not run.
#[derive(Debug)]
pub struct Chunk {
    /// The module. Its variables have no values until its forms have run, so no other module may require it before that.
    pub module: Root,
    /// A procedure without parameters that runs the forms in order and returns what the last one returns. It is on top of the stack after
    /// the load. Call it once, with [`Host::run_in_coroutine`]: a second call would run the forms again, on the same variables. Keep it with [`Host::root_slot`] to
    /// call it later.
    pub procedure: Slot,
    /// A list of strings, each `file:line:column: warning: message`: see [`Host::read_strings`].
    pub warnings: Root,
}

/// Why a source did not load. Displayed as `file:line:column: message`, or as `file: message` if the problem has no place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadProblem {
    pub file: String,
    pub message: String,
    pub place: Option<Place>,
}

/// A part of a source file: the line and column where it starts, both from 1, and the bytes where it starts and ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    pub line: u32,
    pub column: u32,
    pub start: u32,
    pub end: u32,
}

impl fmt::Display for LoadProblem {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}:", self.file)?;
        if let Some(place) = self.place {
            write!(formatter, "{}:{}:", place.line, place.column)?;
        }
        write!(formatter, " {}", self.message)
    }
}

/// How [`Host::print`] writes a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrintMode {
    /// As source text, like `write`: a string has its quotes.
    Write,
    /// As text to read, like `display`.
    Display,
}

impl Host<'_> {
    /// Sets the fuel that is left for the runtime's work: loading, running, and the host's own operations.
    pub fn set_fuel(&mut self, fuel: u64) -> Result<(), Fault> {
        self.base.call_status(Export::SetWork, &[fuel.saturating_mul(WORK_PER_FUEL)])?;
        Ok(())
    }

    /// Sets how later loads compile. A new runtime has [`CompilerOptions::DEFAULT`].
    pub fn set_compiler_options(&mut self, options: &CompilerOptions) -> Result<(), Fault> {
        self.base.write(self.base.addresses().compiler_options, &options.record())
    }

    /// Pushes a string with the text `text`, and returns its slot. May collect.
    ///
    /// Does not call the runtime for a text of up to 7 bytes. A longer one needs one call: the runtime reuses a string of the
    /// arena that has this text, or makes one.
    pub fn push_string(&mut self, text: &str) -> Result<Slot, Fault> {
        if let Some(string) = Word::short_string(text) {
            return self.base.push_args(&[string]);
        }
        self.base.write_scratch(text.as_bytes())?;
        self.base.call_push(Export::StringFromScratch, &[text.len() as u64])
    }

    /// Pushes a string for each text of `texts`, in order, and returns the slot of the first one. May collect. The others follow
    /// it: the string of `texts[1]` is at `first.above(1)`. Pushes nothing if it fails.
    ///
    /// Calls the runtime at most once, so it is faster than a [`Host::push_string`] for each if two or more texts are longer than
    /// 7 bytes. With only one such text it is slightly slower.
    ///
    /// ```
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Fault, Host, Shape};
    ///
    /// /// Pushes a table with the fields `name` and `topic`. `channel` is `host.new_shape(&["name", "topic"])?`, made once.
    /// fn push_channel(host: &mut Host<'_>, channel: &Shape, name: &str, topic: &str) -> Result<Slot, Fault> {
    ///     let first = host.push_strings(&[name, topic])?;
    ///     host.push_shaped_table(channel, &[first, first.above(1)])
    /// }
    /// ```
    pub fn push_strings(&mut self, texts: &[&str]) -> Result<Slot, Fault> {
        let mut few = [Word::from_u32(0); MAX_INLINE_ITEMS];
        if let Some(words) = few.get_mut(..texts.len())
            && Self::short_strings(texts, words)
        {
            return self.base.push_args(words);
        }
        let len = self.base.write_scratch_texts(texts)?;
        let first = self.base.call_status(Export::StringsFromScratch, &[texts.len() as u64, u64::from(len)])?;
        Ok(Slot::new(first))
    }

    /// Stores the strings of `texts` in `words`, which must be as long, and returns true if every text is short enough for a
    /// [`Word::short_string`].
    fn short_strings(texts: &[&str], words: &mut [Word]) -> bool {
        for (text, word) in texts.iter().zip(words) {
            let Some(string) = Word::short_string(text) else { return false };
            *word = string;
        }
        true
    }

    /// Pushes the symbol `name`, and returns its slot. May collect.
    pub fn push_symbol(&mut self, name: &str) -> Result<Slot, Fault> {
        self.base.write_scratch(name.as_bytes())?;
        self.base.call_push(Export::InternFromScratch, &[name.len() as u64])
    }

    /// Pushes a new empty table, and returns its slot. May collect.
    pub fn push_table(&mut self) -> Result<Slot, Fault> {
        self.base.call_push(Export::MakeTable, &[])
    }

    /// Stores the value at `value` under the key at `key` in the table at `table`. May collect.
    pub fn table_set(&mut self, table: Slot, key: Slot, value: Slot) -> Result<(), Fault> {
        let mut args = [0; 3];
        for (arg, slot) in args.iter_mut().zip([table, key, value]) {
            *arg = self.base.slot(slot)?.word().bits();
        }
        self.base.call_status(Export::TableSet, &args)?;
        Ok(())
    }

    /// Returns a copy of the text of the string at `slot`, or [`Fault::WrongType`] if it is no string. [`Word::short_text`] reads one
    /// of up to 7 bytes without a copy, and [`objects::FlatString`] one of up to 512.
    pub fn read_string(&mut self, slot: Slot) -> Result<String, Fault> {
        let string = self.base.slot(slot)?.word();
        self.text(string)
    }

    /// Pushes a string with the value at `slot` as text, and returns its slot. May collect.
    ///
    /// Each byte of the text spends work. Fails with [`Fault::OutOfFuel`] or [`Fault::OutOfMemory`] if the fuel or the arena has no
    /// room for the whole text.
    pub fn push_print(&mut self, slot: Slot, mode: PrintMode) -> Result<Slot, Fault> {
        let mode = match mode {
            PrintMode::Write => PRINT_MODE_WRITE,
            PrintMode::Display => PRINT_MODE_DISPLAY,
        };
        let value = self.base.slot(slot)?.word().bits();
        self.base.call_push(Export::Print, &[value, u64::from(mode)])
    }

    /// Returns the value at `slot` as text. Like [`Host::push_print`], but copies the text and leaves nothing on the stack.
    pub fn print(&mut self, slot: Slot, mode: PrintMode) -> Result<String, Fault> {
        let text = self.push_print(slot, mode)?;
        let copied = self.read_string(text);
        self.base.pop_args(1)?;
        copied
    }

    /// Returns the texts of the strings in the proper list at `slot`, or [`Fault::WrongType`] if an item is no string.
    pub fn read_strings(&mut self, slot: Slot) -> Result<Vec<String>, Fault> {
        let list = self.base.slot(slot)?.word();
        let mut texts = Vec::new();
        for string in self.items(list)? {
            texts.push(self.text(string)?);
        }
        Ok(texts)
    }

    /// Returns the report of `raised`, as a host shows it: the message and irritants of an error object, or any other value written,
    /// and then the calls that led to the raise. A value over [`REPORT_LIMIT`] bytes is shown as `...`. May collect.
    pub fn render_raised(&mut self, raised: &Raised) -> Result<String, Fault> {
        let [value, trace] = self.raised_words(raised)?;
        self.text_from(Export::RenderError, &[value, trace, u64::from(REPORT_LIMIT)])
    }

    /// Returns the report of the error object at `slot`, as [`Host::render_raised`] does. The report of any other value shows no calls.
    /// May collect.
    pub fn render_error(&mut self, slot: Slot) -> Result<String, Fault> {
        let raised = self.base.slot(slot)?.word().bits();
        self.text_from(Export::RenderError, &[raised, VALUE_FALSE, u64::from(REPORT_LIMIT)])
    }

    /// Pushes the calls that led to `raised`, innermost first, as `error-object-traceback` does, and returns their slot: a list of
    /// `(name file line)`, with `#f` for what is not known. May collect.
    pub fn push_traceback(&mut self, raised: &Raised) -> Result<Slot, Fault> {
        let words = self.raised_words(raised)?;
        self.base.call_push(Export::Traceback, &words)
    }

    /// Returns the value and the trace of `raised`, as the runtime's exports take them.
    fn raised_words(&self, raised: &Raised) -> Result<[u64; 2], Fault> {
        let value = self.read_root(&raised.value)?.word().bits();
        let trace = match &raised.trace {
            Some(trace) => self.read_root(trace)?.word().bits(),
            None => VALUE_FALSE,
        };
        Ok([value, trace])
    }

    /// Returns the message of the error object at `slot`, a string, or [`Fault::WrongType`] if it is no error object. The value is
    /// not rooted: see [`BaseHost::call_value`].
    ///
    /// [`BaseHost::call_value`]: crate::host::base::BaseHost::call_value
    pub fn error_message(&mut self, slot: Slot) -> Result<GcRef<'_>, Fault> {
        let error = self.base.slot(slot)?.word().bits();
        self.base.call_value(Export::ErrorMessage, &[error])
    }

    /// Returns the list of the irritants of the error object at `slot`, or [`Fault::WrongType`] if it is no error object. The value
    /// is not rooted: see [`BaseHost::call_value`].
    ///
    /// [`BaseHost::call_value`]: crate::host::base::BaseHost::call_value
    pub fn error_irritants(&mut self, slot: Slot) -> Result<GcRef<'_>, Fault> {
        let error = self.base.slot(slot)?.word().bits();
        self.base.call_value(Export::ErrorIrritants, &[error])
    }

    /// Returns what the error object at `slot` says. It must be the one of a [`Loaded::Failed`]. May collect.
    pub fn load_problem(&mut self, slot: Slot) -> Result<LoadProblem, Fault> {
        let top = self.base.stack_top()?;
        let problem = self.load_problem_above(slot);
        let popped = self.base.pop_to(top);
        let problem = problem?;
        popped?;
        Ok(problem)
    }

    /// Does the work of [`Host::load_problem`], and leaves what it pushed on the stack.
    ///
    /// The irritants of the error are the file and, if the problem has a place, its line, its column, and the bytes where it starts
    /// and ends.
    fn load_problem_above(&mut self, slot: Slot) -> Result<LoadProblem, Fault> {
        let message = self.error_message(slot)?.word();
        let message = self.text(message)?;
        let irritants = self.error_irritants(slot)?.word();
        self.base.push_args(&[irritants])?;
        let irritants = self.items(irritants)?;
        let [file, numbers @ ..] = &irritants[..] else { return Err(Fault::WrongType) };
        let file = self.text(*file)?;
        let mut place = Vec::new();
        for number in numbers {
            let number = number.as_fixnum().and_then(|number| u32::try_from(number).ok());
            place.push(number.ok_or(Fault::WrongType)?);
        }
        let place = match place[..] {
            [line, column, start, end] => Some(Place { line, column, start, end }),
            [] => None,
            _ => return Err(Fault::WrongType),
        };
        Ok(LoadProblem { file, message, place })
    }

    /// Compiles the module `name` from `files`, each a file name and its text. Runs none of its top-level forms, but the macros that it
    /// uses run. May collect.
    ///
    /// Leaves one value on the stack: the [`Chunk::procedure`] that runs the forms, unless the load failed.
    ///
    /// A `require` looks a module up by its name in the table at `libraries`. The module also sees what the modules of `implicit`
    /// provide, without requiring them.
    ///
    /// Fails with [`Fault::OutOfFuel`] or [`Fault::OutOfMemory`] if a limit stops the load. Inside a [host function](crate::host::HostCall), it fails with [`Fault::TooDeep`] past
    /// [`MAX_NESTED_RUNS`](crate::host::MAX_NESTED_RUNS).
    pub fn load(&mut self, name: &str, files: &[(&str, &str)], libraries: Slot, implicit: &[&Root]) -> Result<Loaded, Fault> {
        self.check_depth()?;
        let top = self.base.stack_top()?;
        match self.load_above(name, files, libraries, implicit) {
            Ok(Loaded::Compiled(chunk)) => {
                // The procedure is on top.
                self.base.move_down(top, 1)?;
                Ok(Loaded::Compiled(Chunk { procedure: top, ..chunk }))
            }
            failed => {
                let popped = self.base.pop_to(top);
                let failed = failed?;
                popped?;
                Ok(failed)
            }
        }
    }

    /// Expands a module and returns its code as data, for a program that checks or shows code. Compiles and runs none of its forms, but the macros that it uses run. May
    /// collect. The arguments, and how it fails, are those of [`Host::load`]. A module that it requires must have been loaded and run.
    pub fn expand(&mut self, name: &str, files: &[(&str, &str)], libraries: Slot, implicit: &[&Root]) -> Result<Expanded, Fault> {
        self.check_depth()?;
        let top = self.base.stack_top()?;
        let expanded = self.expand_above(name, files, libraries, implicit);
        let popped = self.base.pop_to(top);
        let expanded = expanded?;
        popped?;
        Ok(expanded)
    }

    /// Does the work of [`Host::expand`], and leaves what it pushed on the stack.
    fn expand_above(&mut self, name: &str, files: &[(&str, &str)], libraries: Slot, implicit: &[&Root]) -> Result<Expanded, Fault> {
        let (done, value) = self.compile_with(Export::ExpandModule, name, files, libraries, implicit)?;
        let value = self.root_word(value)?;
        if done {
            Ok(Expanded::Data(value))
        } else {
            Ok(Expanded::Failed(value))
        }
    }

    /// Calls `export` with a module's description. Returns whether it worked, and its result or its error, which the stack keeps alive. Leaves what it pushed on the stack.
    fn compile_with(&mut self, export: Export, name: &str, files: &[(&str, &str)], libraries: Slot, implicit: &[&Root]) -> Result<(bool, Word), Fault> {
        let name = self.push_string(name)?;
        let empty = self.base.push_args(&[Word::from_bits(VALUE_NULL)])?;
        let mut sources = empty;
        for (file, text) in files.iter().rev() {
            let file = self.push_string(file)?;
            let text = self.push_string(text)?;
            let source = self.push_cons(file, text)?;
            sources = self.push_cons(source, sources)?;
        }
        let mut modules = empty;
        for module in implicit.iter().rev() {
            let module = self.push_root(module)?;
            modules = self.push_cons(module, modules)?;
        }
        let mut args = [0; 4];
        for (arg, slot) in args.iter_mut().zip([name, sources, libraries, modules]) {
            *arg = self.base.slot(slot)?.word().bits();
        }
        let result = self.call_running(export, &args)?;
        let pair = self.base.view_cells::<objects::Pair>(result)?.ok_or(Fault::Malformed)?;
        Ok((pair.head().word().bits() == VALUE_TRUE, pair.tail().word()))
    }

    /// Does the work of [`Host::load`], and leaves what it pushed on the stack.
    fn load_above(&mut self, name: &str, files: &[(&str, &str)], libraries: Slot, implicit: &[&Root]) -> Result<Loaded, Fault> {
        let (done, rest) = self.compile_with(Export::LoadModule, name, files, libraries, implicit)?;
        if !done {
            return Ok(Loaded::Failed(self.root_word(rest)?));
        }
        // The list on the stack keeps the vector `#(module procedure warnings)` alive.
        let vector = self.base.value(rest)?.view_cells::<objects::Vector>()?.ok_or(Fault::Malformed)?;
        let mut parts = [rest; 3];
        for (part, index) in parts.iter_mut().zip(0..) {
            *part = vector.item(index).ok_or(Fault::Malformed)?.word();
        }
        let [module, procedure, warnings] = parts;
        let module = self.root_word(module)?;
        let warnings = self.root_word(warnings)?;
        let procedure = self.base.push_args(&[procedure])?;
        Ok(Loaded::Compiled(Chunk { module, procedure, warnings }))
    }

    /// Pushes the value that `module` provides as `name`, and returns its slot, or `None` if it provides no value of that name. May
    /// collect.
    ///
    /// `module` is the one of a [`Chunk`] whose forms ran. The value is the one that the variable has now. Fails with [`Fault::WrongType`] if
    /// `module` is no module.
    pub fn push_provided(&mut self, module: &Root, name: &str) -> Result<Option<Slot>, Fault> {
        let name = self.push_string(name)?;
        let found = self.provided(module, name);
        self.base.pop_to(name)?;
        match found? {
            // A pop never collects, so the value is still there.
            Some(value) => Ok(Some(self.base.push_args(&[value])?)),
            None => Ok(None),
        }
    }

    /// Pushes the value of the variable `slot` of `module`, and returns where it is, or `None` if the module has no such variable. The number of a variable is its position in
    /// [`expanded::Module::variables`](crate::host::expanded::Module::variables), also for a variable that the module does not provide. One that has no value
    /// yet gives a value of the kind [`Kind::Object`].
    ///
    /// `module` is the one of a [`Chunk`]. Fails with [`Fault::WrongType`] if it is no module.
    pub fn push_variable(&mut self, module: &Root, slot: u32) -> Result<Option<Slot>, Fault> {
        let Some(variables) = self.read_root(module)?.view_cells::<objects::Module>()? else { return Err(Fault::WrongType) };
        let Some(value) = variables.item(slot as usize) else { return Ok(None) };
        let value = value.word();
        Ok(Some(self.base.push_args(&[value])?))
    }

    /// Returns the value that `module` provides as the string at `name`.
    fn provided(&mut self, module: &Root, name: Slot) -> Result<Option<Word>, Fault> {
        let name = self.base.slot(name)?.word().bits();
        let module = self.read_root(module)?.word().bits();
        let found = self.base.call_value(Export::ModuleGet, &[module, name])?;
        Ok(found.view_cells::<objects::Pair>()?.map(|found| found.tail().word()))
    }

    /// Calls `export`, which returns a string, and returns its text.
    fn text_from(&mut self, export: Export, args: &[u64]) -> Result<String, Fault> {
        let string = self.base.call_value(export, args)?.word();
        self.text(string)
    }

    /// Returns the text of `string`, or [`Fault::WrongType`] if it is no string.
    fn text(&mut self, string: Word) -> Result<String, Fault> {
        if let Some(text) = string.short_text()? {
            return Ok(text.to_string());
        }
        if let Some(flat) = self.base.value(string)?.view_cells::<objects::FlatString>()? {
            return Ok(flat.text()?.to_string());
        }
        // The runtime keeps a longer text outside the arena.
        let len = self.base.call_status(Export::StringToScratch, &[string.bits()])?;
        Ok(std::str::from_utf8(self.base.scratch(len)?).map_err(|_| Fault::Malformed)?.to_string())
    }
}
