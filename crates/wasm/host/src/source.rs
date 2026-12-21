//! Loading source inside the runtime from the host: `gc_load_module` with its libraries and implicit modules, printing a value,
//! rendering an error object, and reading a module's variable by name. See `docs/wasm-abi/compiled-programs-and-loading.md`,
//! section 4.20, and `docs/wasm-abi/values-and-errors.md`, section 2.
//!
//! Every value that outlives the step it was made in goes to a root slot, as a [`WasmHandle`]. The exports are called with the
//! host state free, since a load or a printer can run compiled code, whose host calls borrow it.

use ragwort_common_core::Fault;
use ragwort_common_core::host::HostCx;
use ragwort_common_types::gc::Value;
use ragwort_wasm_compiler::CompilerOptions;
use ragwort_wasm_layout::{
    COMPILER_OPTIONS_ABORT_TRIALS, COMPILER_OPTIONS_BYTES, COMPILER_OPTIONS_CP0, COMPILER_OPTIONS_FLAGS, COMPILER_OPTIONS_OWN_INLINE_LIMIT,
    COMPILER_OPTIONS_PASSES, ERROR_SENTINEL, OWN_INLINE_NO_LIMIT, PRINT_DISPLAY, PRINT_WRITE,
};

use crate::backend::{Wasm, WasmRuntime, WasmSession};
use crate::cx::fault_of;
use crate::engine::{Access, Engine, Export};
use crate::state::WasmHandle;

/// The longest text that [`WasmRuntime::print`] and the messages of a load give, in bytes.
pub const PRINT_LIMIT: u32 = 1 << 16;

/// What a load with [`WasmRuntime::load_source`] gave.
pub enum Loaded {
    /// Every top-level form ran. `last` is the value of the last one, and `warnings` are the compile's, as
    /// `file:line:column: warning: message`.
    Ran { module: WasmHandle, last: WasmHandle, warnings: Vec<String> },
    /// A top-level form raised `raised`, which nothing caught. The forms before it ran. `message` is its rendered report.
    Raised { raised: WasmHandle, message: String },
    /// The source did not read, expand or compile. `message` is `file:line:column: problem`, and `span` the byte offsets where
    /// the problem's source starts and ends, if it has a place.
    Failed { message: String, span: Option<(u32, u32)> },
}

/// Returns the compiler options record of `options`, as `gc_load_module` reads it at `gc_compiler_options_addr()`.
fn options_record(options: &CompilerOptions) -> [u8; COMPILER_OPTIONS_BYTES as usize] {
    let flags = if options.abort_trials {
        COMPILER_OPTIONS_ABORT_TRIALS
    } else {
        0
    };
    // The largest limit would read as none; one less is as good as none.
    let limit = match options.own_inline_limit {
        Some(limit) => limit.min(OWN_INLINE_NO_LIMIT - 1),
        None => OWN_INLINE_NO_LIMIT,
    };
    let words = [
        (COMPILER_OPTIONS_PASSES, u32::from(options.passes.bits())),
        (COMPILER_OPTIONS_CP0, u32::from(options.cp0.bits())),
        (COMPILER_OPTIONS_FLAGS, flags),
        (COMPILER_OPTIONS_OWN_INLINE_LIMIT, limit),
    ];
    let mut record = [0; COMPILER_OPTIONS_BYTES as usize];
    for (offset, word) in words {
        let start = offset as usize;
        record[start..start + 4].copy_from_slice(&word.to_le_bytes());
    }
    record
}

impl<E: Engine> WasmRuntime<E> {
    /// Makes an empty table for the libraries that loads require, in a root slot.
    pub fn make_libraries(&mut self) -> Result<WasmHandle, Fault> {
        self.step(|session| {
            session.with_cx(|cx| {
                let table = cx.table(&[])?;
                let value = cx.table_value(table);
                cx.root(value)
            })
        })?
    }

    /// Records `module` under `name` in `libraries`, so that later loads can require it.
    pub fn add_to_libraries(&mut self, libraries: &WasmHandle, name: &str, module: &WasmHandle) -> Result<(), Fault> {
        self.step(|session| {
            session.with_cx(|cx| {
                let table = cx.root_value(libraries)?;
                let table = cx.as_table(table).ok_or(Fault::WrongType)?;
                let key = cx.string(name)?;
                let key = cx.str_value(key);
                let value = cx.root_value(module)?;
                cx.table_set(table, key, value)
            })
        })?
    }

    /// Gives the runtime `fuel` units of fuel. The steps of the host, such as [`WasmRuntime::print`], spend it too, so a run that
    /// used up its fuel leaves none for them.
    pub fn set_fuel(&mut self, fuel: u64) -> Result<(), Fault> {
        self.step(|session| Wasm::<E>::set_fuel(session, fuel))
    }

    /// Loads the module `name` from `files`, each a file name and its text, with `gc_load_module`. Its `require`s resolve in
    /// `libraries` (see [`WasmRuntime::make_libraries`]), and it sees the modules of `implicit` without requiring them. The load
    /// has `fuel` units of fuel for reading, expanding, compiling and running.
    ///
    /// Fails with [`Fault::OutOfFuel`] or [`Fault::OutOfMemory`] when a limit stops the load, and with [`Fault::Cancelled`]
    /// when the runtime's cancel token stopped it.
    pub fn load_source(&mut self, name: &str, files: &[(&str, &str)], libraries: &WasmHandle, implicit: &[&WasmHandle], fuel: u64) -> Result<Loaded, Fault> {
        self.load_source_with(name, files, libraries, implicit, fuel, &CompilerOptions::DEFAULT)
    }

    /// Like [`WasmRuntime::load_source`], compiling with `options`, which it writes to the runtime's compiler options record.
    pub fn load_source_with(
        &mut self,
        name: &str,
        files: &[(&str, &str)],
        libraries: &WasmHandle,
        implicit: &[&WasmHandle],
        fuel: u64,
        options: &CompilerOptions,
    ) -> Result<Loaded, Fault> {
        let token = self.state().borrow().cancel.clone();
        let loaded = self.step(|session| {
            Wasm::<E>::set_fuel(session, fuel);
            let (instance, state) = session.parts();
            let address = state.borrow().compiler_options;
            instance.write(address, &options_record(options)).map_err(|_| Fault::Malformed)?;
            load_in(session, name, files, libraries, implicit)
        })?;
        // Inside a load, a cancel stops the run as the end of the allowance does. The token tells them apart.
        let cancelled = match &token {
            Some(token) => token.is_cancelled(),
            None => false,
        };
        if cancelled && loaded.is_err() {
            return Err(Fault::Cancelled);
        }
        loaded
    }

    /// Returns the text of `value`, as `write` writes it (`write` true) or as `display` does, at most [`PRINT_LIMIT`] bytes.
    pub fn print(&mut self, value: &WasmHandle, write: bool) -> Result<String, Fault> {
        let mode = if write {
            PRINT_WRITE
        } else {
            PRINT_DISPLAY
        };
        self.step(|session| {
            let bits = session.with_cx(|cx| cx.root_value(value))?.bits();
            text_of(session, Export::Print, &[bits, u64::from(mode), u64::from(PRINT_LIMIT)])
        })?
    }

    /// Returns the value of the variable `name` of `module`, or `None` if the module has no such variable.
    pub fn module_get(&mut self, module: &WasmHandle, name: &str) -> Result<Option<WasmHandle>, Fault> {
        self.step(|session| {
            let module = session.with_cx(|cx| cx.root_value(module))?.bits();
            let name = session.with_cx(|cx| {
                let name = cx.string(name)?;
                Ok::<u64, Fault>(cx.str_value(name).bits())
            })?;
            let found = call(session, Export::ModuleGet, &[module, name])?;
            if found == Value::FALSE.to_bits() {
                return Ok(None);
            }
            // `(#t . value)`. Nothing allocates between the export and the root slot.
            let value = call(session, Export::Cdr, &[found])?;
            let handle = session.with_cx(|cx| {
                let value = cx.value_from_bits(value);
                cx.root(value)
            })?;
            Ok(Some(handle))
        })?
    }
}

/// Calls `export` with `args`, which returns a value, or [`ERROR_SENTINEL`] with a status.
fn call<E: Engine>(session: &mut WasmSession<'_, '_, E>, export: Export, args: &[u64]) -> Result<u64, Fault> {
    let (instance, state) = session.parts();
    let error_word = state.borrow().last_error_word;
    let mut result = [0];
    instance.call(export, args, &mut result).map_err(|_| Fault::Malformed)?;
    if result[0] != ERROR_SENTINEL {
        return Ok(result[0]);
    }
    let mut word = [0; 4];
    instance.read(error_word, &mut word).map_err(|_| Fault::Malformed)?;
    Err(fault_of(i64::from(i32::from_le_bytes(word))))
}

/// Calls `export`, which returns a string, and reads its text.
fn text_of<E: Engine>(session: &mut WasmSession<'_, '_, E>, export: Export, args: &[u64]) -> Result<String, Fault> {
    let text = call(session, export, args)?;
    session.with_cx(|cx| {
        let text = cx.value_from_bits(text);
        let text = cx.as_str(text).ok_or(Fault::WrongType)?;
        cx.str_text(text)
    })
}

/// Holds `bits` until the step ends, so a collection keeps them.
fn keep<E: Engine>(session: &mut WasmSession<'_, '_, E>, bits: u64) -> Result<u64, Fault> {
    session.with_cx(|cx| cx.keep_bits(bits))
}

/// Makes the arguments of a load, calls `gc_load_module` and sorts out its result, in one step.
fn load_in<E: Engine>(session: &mut WasmSession<'_, '_, E>, name: &str, files: &[(&str, &str)], libraries: &WasmHandle, implicit: &[&WasmHandle]) -> Result<Loaded, Fault> {
    // Outside a host call, the context keeps each value that it makes until the step ends, so a collection inside the load
    // keeps the arguments.
    let name = session.with_cx(|cx| {
        let name = cx.string(name)?;
        Ok::<u64, Fault>(cx.str_value(name).bits())
    })?;
    let mut sources = Vec::with_capacity(files.len());
    for (file, text) in files {
        let (file, text) = session.with_cx(|cx| {
            let file = cx.string(file)?;
            let text = cx.string(text)?;
            Ok::<(u64, u64), Fault>((cx.str_value(file).bits(), cx.str_value(text).bits()))
        })?;
        let pair = call(session, Export::Cons, &[file, text])?;
        sources.push(keep(session, pair)?);
    }
    let (sources, table, implicit) = session.with_cx(|cx| {
        let mut items = Vec::with_capacity(sources.len());
        for bits in &sources {
            items.push(cx.value_from_bits(*bits));
        }
        let sources = cx.list(&items)?;
        let table = cx.root_value(libraries)?;
        let mut modules = Vec::with_capacity(implicit.len());
        for module in implicit {
            modules.push(cx.root_value(module)?);
        }
        let implicit = cx.list(&modules)?;
        Ok::<(u64, u64, u64), Fault>((sources.bits(), table.bits(), implicit.bits()))
    })?;
    let result = call(session, Export::LoadModule, &[name, sources, table, implicit])?;
    // The result is held nowhere a collection sees, so it is kept before anything else allocates.
    keep(session, result)?;
    let tag = call(session, Export::Car, &[result])?;
    let rest = call(session, Export::Cdr, &[result])?;
    if tag == Value::TRUE.to_bits() {
        let module = call(session, Export::VectorRef, &[rest, 0])?;
        let last = call(session, Export::VectorRef, &[rest, 1])?;
        let warnings = call(session, Export::VectorRef, &[rest, 2])?;
        let (module, last, warnings) = session.with_cx(|cx| {
            let module = cx.root(cx.value_from_bits(module))?;
            let last = cx.root(cx.value_from_bits(last))?;
            let mut texts = Vec::new();
            if let Some(items) = cx.list_items(cx.value_from_bits(warnings))? {
                for item in items {
                    let text = cx.as_str(item).ok_or(Fault::WrongType)?;
                    texts.push(cx.str_text(text)?);
                }
            }
            Ok::<(WasmHandle, WasmHandle, Vec<String>), Fault>((module, last, texts))
        })?;
        return Ok(Loaded::Ran { module, last, warnings });
    }
    keep(session, rest)?;
    if tag != Value::FALSE.to_bits() {
        let (message, span) = located(session, rest)?;
        return Ok(Loaded::Failed { message, span });
    }
    let message = text_of(session, Export::RenderError, &[rest, u64::from(PRINT_LIMIT)])?;
    {
        let raised = session.with_cx(|cx| {
            let raised = cx.value_from_bits(rest);
            cx.root(raised)
        })?;
        Ok(Loaded::Raised { raised, message })
    }
}

/// Formats the error object `error` of a source that did not compile as `file:line:column: problem`, as the bytecode back end
/// did, with the byte offsets of the problem's source. Its irritants are the file and, if the error has a place, its line,
/// column, start and end.
fn located<E: Engine>(session: &mut WasmSession<'_, '_, E>, error: u64) -> Result<(String, Option<(u32, u32)>), Fault> {
    let problem = text_of(session, Export::ErrorMessage, &[error])?;
    let irritants = call(session, Export::ErrorIrritants, &[error])?;
    session.with_cx(|cx| {
        let items = cx.list_items(cx.value_from_bits(irritants))?.unwrap_or_default();
        let mut place = Vec::with_capacity(items.len());
        let mut offsets = Vec::with_capacity(2);
        for item in items {
            if let Some(text) = cx.as_str(item) {
                place.push(cx.str_text(text)?);
            } else if let Some(number) = cx.as_integer(item) {
                if place.len() < 3 {
                    place.push(number.to_string());
                } else {
                    offsets.push(u32::try_from(number).map_err(|_| Fault::Malformed)?);
                }
            }
        }
        let span = match offsets[..] {
            [start, end] => Some((start, end)),
            _ => None,
        };
        if place.is_empty() {
            return Ok((problem, span));
        }
        Ok((format!("{}: {problem}", place.join(":")), span))
    })
}
