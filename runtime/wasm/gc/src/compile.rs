//! In-runtime Scheme expansion and compilation: expands and compiles modules inside the Wasm GC arena, running
//! phase-1 compile-time code and macro transformers through [`crate::calls`].

use std::cell::Cell;
use std::ptr::NonNull;

use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::module::Modules;
use ragwort_common_core::failure::Failure;
use ragwort_common_core::objects::{Condition, Module};
use ragwort_common_core::host::{HostDef, HostFlags};
use ragwort_common_core::{ExpectedArity, Fault};
use ragwort_compiler::front::module::{Import, Loaded, ModuleError, Resolver};
use ragwort_compiler::front::table_types::TypesError;
use ragwort_compiler::front::{Callable, CompileError};
use ragwort_compiler::lite::LiteCompiler;
use crate::coroutines::lite;
use ragwort_wasm_layout::lite::{LiteBody, LiteSlots};

use crate::coroutines::lite::Functions;
use ragwort_compiler::{Compiler, RuntimeAccess, WasmCompiler};
use ragwort_common_types::gc::{Charge, Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, Str, Strings};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::{Syntax, SyntaxItems, SyntaxSession};
use ragwort_common_types::table::{Shape, Table};
use ragwort_common_types::vector::{Vector, Vectors};
use ragwort_scheme::{Error, Located, Source, expand_with, load_with};
use ragwort_compiler::wasm::ProgramValue;
use ragwort_compiler::wasm::{CompilerOptions, Cp0Passes, Passes};

use crate::calls::{Called, call, link, load, released};
use crate::coroutines::records::forms_procedure;
use crate::{
    ERR_DUPLICATE, ERR_INVALID_ARG, ERR_NEEDS_COLLECTION, ERR_NOT_FOUND, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, LOADS, SMALL,
    code, report_u64, room, set_last_error, with_arena_mut,
};

thread_local! {
    /// The host call declarations that [`set_hosts`] gave, by which loads compile calls of host functions. Set once for the
    /// life of the instance.
    static HOSTS: Cell<Option<&'static [&'static [HostDef]]>> = const { Cell::new(None) };
    /// The position of the host call whose name the last [`set_hosts`] refused, for [`host_clash`].
    static CLASH: Cell<Option<u32>> = const { Cell::new(None) };
    /// The compiler options record, which the host writes in place and each load reads.
    static OPTIONS: OptionsRecord = const { OptionsRecord::new() };
}

/// The compiler options record of `ragwort_wasm_layout::CompilerOptionsRecord`, with cells, since the host writes it.
#[repr(C)]
pub(crate) struct OptionsRecord {
    passes: Cell<u32>,
    cp0: Cell<u32>,
    flags: Cell<u32>,
    own_inline_limit: Cell<u32>,
}

const _: () = {
    assert!(std::mem::offset_of!(OptionsRecord, passes) == ragwort_wasm_layout::COMPILER_OPTIONS_PASSES as usize);
    assert!(std::mem::offset_of!(OptionsRecord, cp0) == ragwort_wasm_layout::COMPILER_OPTIONS_CP0 as usize);
    assert!(std::mem::offset_of!(OptionsRecord, flags) == ragwort_wasm_layout::COMPILER_OPTIONS_FLAGS as usize);
    assert!(std::mem::offset_of!(OptionsRecord, own_inline_limit) == ragwort_wasm_layout::COMPILER_OPTIONS_OWN_INLINE_LIMIT as usize);
    assert!(size_of::<OptionsRecord>() == ragwort_wasm_layout::COMPILER_OPTIONS_BYTES as usize);
};

// The words of the record of `CompilerOptions::DEFAULT`.
const DEFAULT_PASSES: u32 = Passes::all().bits() as u32;
const DEFAULT_CP0: u32 = Cp0Passes::all().bits() as u32;

impl OptionsRecord {
    /// Returns the record of [`CompilerOptions::DEFAULT`].
    const fn new() -> Self {
        OptionsRecord {
            passes: Cell::new(DEFAULT_PASSES),
            cp0: Cell::new(DEFAULT_CP0),
            flags: Cell::new(0),
            own_inline_limit: Cell::new(ragwort_wasm_layout::OWN_INLINE_NO_LIMIT),
        }
    }

    /// Writes the defaults.
    fn reset(&self) {
        self.passes.set(DEFAULT_PASSES);
        self.cp0.set(DEFAULT_CP0);
        self.flags.set(0);
        self.own_inline_limit.set(ragwort_wasm_layout::OWN_INLINE_NO_LIMIT);
    }

    /// Returns the options that the record holds. Fails with `ERR_INVALID_ARG` for a bit that names no pass, part or flag.
    fn options(&self) -> Result<CompilerOptions, i32> {
        let passes = u16::try_from(self.passes.get()).ok().and_then(Passes::from_bits).ok_or(ERR_INVALID_ARG)?;
        let cp0 = u16::try_from(self.cp0.get()).ok().and_then(Cp0Passes::from_bits).ok_or(ERR_INVALID_ARG)?;
        let flags = self.flags.get();
        let tier = ragwort_wasm_layout::COMPILER_OPTIONS_LITE | ragwort_wasm_layout::COMPILER_OPTIONS_AUTO;
        let known = ragwort_wasm_layout::COMPILER_OPTIONS_ABORT_TRIALS | ragwort_wasm_layout::COMPILER_OPTIONS_NO_UNSAFE | tier;
        if flags & !known != 0 || flags & tier == ragwort_wasm_layout::COMPILER_OPTIONS_AUTO {
            return Err(ERR_INVALID_ARG);
        }
        let abort_trials = flags & ragwort_wasm_layout::COMPILER_OPTIONS_ABORT_TRIALS != 0;
        let limit = self.own_inline_limit.get();
        let own_inline_limit = if limit == ragwort_wasm_layout::OWN_INLINE_NO_LIMIT {
            None
        } else {
            Some(limit)
        };
        Ok(CompilerOptions { passes, cp0, abort_trials, own_inline_limit, call_loops: false })
    }
}

/// How a load compiles its forms.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tier {
    Compiled,
    Bytecode,
    /// Bytecode that `gch_hot_code` can compile.
    Auto,
}

impl Tier {
    /// Returns the tier that the compiler options record asks for.
    fn wanted() -> Self {
        let flags = OPTIONS.with(|record| record.flags.get());
        if flags & ragwort_wasm_layout::COMPILER_OPTIONS_AUTO != 0 || lite::COMPILE_AT_LOAD {
            Tier::Auto
        } else if flags & ragwort_wasm_layout::COMPILER_OPTIONS_LITE != 0 {
            Tier::Bytecode
        } else {
            Tier::Compiled
        }
    }
}

/// Returns the byte address of the compiler options record, which `gch_init` fills with the defaults and the host may write
/// before each load. It is a static, so its address never changes. See `docs/wasm-abi/compiled-programs-and-loading.md`, section
/// 4.20.
pub fn compiler_options_addr() -> u32 {
    OPTIONS.with(|record| record.passes.as_ptr() as usize as u32)
}

/// Writes the default compiler options into the record, for `gch_init`.
pub(crate) fn reset_compiler_options() {
    OPTIONS.with(OptionsRecord::reset);
}

/// Returns the host call declarations of the instance: none until [`set_hosts`] gave them.
pub(crate) fn hosts() -> Callable {
    Callable::new(HOSTS.with(Cell::get).unwrap_or(&[]))
}

/// Takes the declarations of the host's host calls, so that source loaded with [`load_module`] can call them by name. `decls`
/// is a vector of libraries in the order that the host numbers them; each library is a vector of entries, and each entry a
/// vector of `host_decl.items` items: the name (a string), the arity kind (`host_arity.*`), its two numbers, and the flags.
/// Fails with `ERR_INVALID_ARG` if the instance has declarations already, if a name repeats an earlier one, or if there are
/// more than 65,536 entries; with `ERR_TYPE` for a malformed entry. See
/// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
///
/// The declarations live for the life of the instance, outside the arena, so the instance takes them only once.
pub fn set_hosts(decls: u64) -> i32 {
    CLASH.with(|cell| cell.set(None));
    if HOSTS.with(Cell::get).is_some() {
        set_last_error(ERR_INVALID_ARG);
        return -ERR_INVALID_ARG;
    }
    let read = released(|mc| read_hosts(mc, Value::from_bits(decls)));
    let made = match read {
        Ok(libraries) => leak_hosts(libraries),
        Err(status) => Err(status),
    };
    match made {
        Ok(hosts) => {
            HOSTS.with(|cell| cell.set(Some(hosts)));
            set_last_error(crate::OK);
            crate::OK
        }
        Err(status) => {
            set_last_error(status);
            -status
        }
    }
}

/// Returns the position of the host call whose name the last [`set_hosts`] refused as an earlier call's, counted over the entries of every library in order, so the host can name it. Fails with `ERR_NOT_FOUND` if that
/// call refused no name.
pub fn host_clash() -> i32 {
    match CLASH.with(Cell::get) {
        Some(position) => {
            set_last_error(crate::OK);
            position as i32
        }
        None => {
            set_last_error(ERR_NOT_FOUND);
            -ERR_NOT_FOUND
        }
    }
}

/// A host call declaration as [`set_hosts`] reads it, before it is made to live for the instance.
struct ReadDecl {
    name: String,
    arity: ExpectedArity,
    flags: HostFlags,
}

/// Reads the declarations of [`set_hosts`] out of the arena.
fn read_hosts<'gc>(mc: &Mutation<'gc>, decls: Value<'gc>) -> Result<Vec<Vec<ReadDecl>>, i32> {
    let libraries = Vector::of(decls).ok_or(ERR_TYPE)?.items(mc);
    let mut read = Vec::with_capacity(libraries.len());
    let mut entries = 0usize;
    for library in 0..libraries.len() {
        let entries_of = Vector::of(libraries.get(library)).ok_or(ERR_TYPE)?.items(mc);
        let mut decls = Vec::with_capacity(entries_of.len());
        for entry in 0..entries_of.len() {
            entries += 1;
            if entries > usize::from(u16::MAX) + 1 {
                return Err(ERR_INVALID_ARG);
            }
            decls.push(read_decl(mc, entries_of.get(entry))?);
        }
        read.push(decls);
    }
    Ok(read)
}

/// Reads one entry of [`set_hosts`].
fn read_decl<'gc>(mc: &Mutation<'gc>, entry: Value<'gc>) -> Result<ReadDecl, i32> {
    let items = Vector::of(entry).ok_or(ERR_TYPE)?.items(mc);
    if items.len() != ragwort_wasm_layout::HOST_DECL_ITEMS as usize {
        return Err(ERR_TYPE);
    }
    let strings = Strings::new(mc);
    let name = strings.string(items.get(0)).ok_or(ERR_TYPE)?;
    // A name is no longer than the longest string the arena holds, and the arena charged it when the host made it.
    let name = string::to_string(&strings, name);
    let first = items.get(2).as_fixnum().ok_or(ERR_TYPE)?;
    let second = items.get(3).as_fixnum().ok_or(ERR_TYPE)?;
    let kind = u32::try_from(items.get(1).as_fixnum().ok_or(ERR_TYPE)?).map_err(|_| ERR_TYPE)?;
    let arity = if kind == ragwort_wasm_layout::HOST_ARITY_EXACTLY {
        ExpectedArity::Exactly(count(first)?)
    } else if kind == ragwort_wasm_layout::HOST_ARITY_RANGE {
        ExpectedArity::Range { min: count(first)?, max: count(second)? }
    } else if kind == ragwort_wasm_layout::HOST_ARITY_AT_LEAST {
        ExpectedArity::AtLeast(count(first)?)
    } else if kind == ragwort_wasm_layout::HOST_ARITY_EVEN {
        ExpectedArity::Even
    } else if kind == ragwort_wasm_layout::HOST_ARITY_ONE_OF {
        let at_least = if second == -1 {
            None
        } else {
            Some(count(second)?)
        };
        ExpectedArity::OneOf { counts: count(first)?, at_least }
    } else {
        return Err(ERR_TYPE);
    };
    let flags = u8::try_from(items.get(4).as_fixnum().ok_or(ERR_TYPE)?).ok().and_then(HostFlags::from_bits).ok_or(ERR_TYPE)?;
    Ok(ReadDecl { name, arity, flags })
}

/// Returns `value` as a count of arguments.
fn count(value: i64) -> Result<u32, i32> {
    u32::try_from(value).map_err(|_| ERR_TYPE)
}

/// Makes the declarations live for the life of the instance, and refuses names that a program could not call.
fn leak_hosts(libraries: Vec<Vec<ReadDecl>>) -> Result<&'static [&'static [HostDef]], i32> {
    let mut leaked: Vec<&'static [HostDef]> = Vec::with_capacity(libraries.len());
    for library in libraries {
        let mut defs = Vec::with_capacity(library.len());
        for decl in library {
            let name: &'static str = Box::leak(decl.name.into_boxed_str());
            defs.push(HostDef { name, arity: decl.arity, flags: decl.flags });
        }
        leaked.push(Box::leak(defs.into_boxed_slice()));
    }
    let hosts: &'static [&'static [HostDef]] = Box::leak(leaked.into_boxed_slice());
    if let Some(name) = Callable::new(hosts).clash() {
        CLASH.with(|cell| cell.set(Some(position_of(hosts, name))));
        return Err(ERR_INVALID_ARG);
    }
    Ok(hosts)
}

/// Returns the position of the first host call named `name`, counted over the entries of every library in order.
fn position_of(hosts: &[&[HostDef]], name: &str) -> u32 {
    let mut position = 0;
    for library in hosts {
        for def in library.iter() {
            if def.name == name {
                return position;
            }
            position += 1;
        }
    }
    position
}

/// Refunds the charge of a compiler's open module when a load's compile ends, however it ends.
struct ReleaseOpen<'a, 'gc> {
    compiler: &'a Compiler<'a>,
    mc: &'a Mutation<'gc>,
}

impl Drop for ReleaseOpen<'_, '_> {
    fn drop(&mut self) {
        self.compiler.release(self.mc);
    }
}

/// The compiler's access to this runtime. It runs compile-time thunks (`ProgramValue` via `load`) and macro
/// transformers (closures via `call`).
pub(crate) struct Access;

impl Access {
    /// Runs `procedure` with `args`. Fails with a runtime status.
    fn call<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<Called<'gc>, i32> {
        if ProgramValue::of(mc, procedure).is_some() {
            let symbols = Symbols::of_arena(mc).map_err(code)?;
            let name = symbols.intern_str(&Strings::new(mc), "<compile>").map_err(code)?;
            let empty = Modules(mc).make(name, &[]).map_err(code)?;
            load(mc, procedure, Value::object(mc, empty))
        } else {
            let list = Pairs::new(mc).list(args).map_err(code)?;
            call(mc, procedure, list)
        }
    }
}

/// The expander that a running macro transformer gets its input from, as a pointer to a `&mut dyn SyntaxItems`. The intrinsics that open a syntax object are exports, which the
/// transformer's code calls, so there is no other way to hand it to them.
#[derive(Clone, Copy)]
struct Items(NonNull<()>);

thread_local! {
    /// The expander of the innermost transformer that runs. [`Access::run`] sets it.
    static ITEMS: Cell<Option<Items>> = const { Cell::new(None) };
}

impl Items {
    /// Has the expander make the items of `syntax`.
    #[allow(unsafe_code)]
    fn open<'gc>(_mc: &Mutation<'gc>, syntax: Syntax<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        // Nothing may get the expander again while it works.
        let running = ITEMS.take().ok_or(OutOfMemory)?;
        // SAFETY: `Access::run` made the pointer from a `&mut dyn SyntaxItems` that it owns, and takes it out of `ITEMS` before it returns, so the reference is alive. It does not use the
        // reference itself in between, and `ITEMS` is empty while this one exists, so there is no other. The runtime has one thread. The lifetime differs only in name: the
        // expander and `syntax` belong to the one arena of the runtime, and nothing is freed or moved while a load runs.
        let items = unsafe { running.0.cast::<&mut dyn SyntaxItems<'gc>>().as_mut() };
        let datum = items.items_of(syntax);
        ITEMS.set(Some(running));
        datum
    }
}

impl RuntimeAccess for Access {
    fn run<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>], fuel: &mut u64, items: Option<&mut dyn SyntaxItems<'gc>>) -> Result<Called<'gc>, Fault> {
        let outer = mc.begin_work(fuel.saturating_mul(PER_FUEL));
        let ran = match items {
            Some(mut items) => {
                let running = Items(NonNull::from(&mut items).cast());
                let outer_items = ITEMS.replace(Some(running));
                let outer_open = mc.set_syntax_items(Some(Items::open));
                let ran = Self::call(mc, procedure, args);
                mc.set_syntax_items(outer_open);
                ITEMS.set(outer_items);
                ran
            }
            None => Self::call(mc, procedure, args),
        };
        let spent = mc.end_work(outer);
        *fuel = fuel.saturating_sub(spent.div_ceil(PER_FUEL));
        ran.map_err(|status| match status {
            ERR_OUT_OF_WORK => Fault::OutOfFuel,
            ERR_OUT_OF_MEMORY => Fault::OutOfMemory,
            _ => Fault::Malformed,
        })
    }

    fn program_of<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>> {
        LiteCompiler::templates_of(mc, procedure).or_else(|| crate::coroutines::records::debug::program_of(mc, procedure))
    }

    fn take_slots(&self, count: u32) -> Option<LiteSlots> {
        Functions::take(count)
    }

    fn publish(&self, body: &LiteBody) {
        with_arena_mut((), |rt| rt.stacks.publish(body));
    }
}

/// The arguments of [`load_module`] and [`expand_module`], copied out of the arena.
struct Inputs<'gc> {
    name: String,
    /// Each file and its name.
    files: Vec<(SyntaxSession, String)>,
    libraries: Option<Table<'gc>>,
    implicit: Vec<Gc<'gc, Module>>,
    /// Charges the texts while they are in use.
    _texts: Charge<'gc>,
}

impl<'gc> Inputs<'gc> {
    fn read(mc: &Mutation<'gc>, [name, sources, libraries, implicit]: [u64; 4]) -> Result<Self, i32> {
        let strings = Strings::new(mc);
        let name = strings.string(Value::from_bits(name)).ok_or(ERR_TYPE)?;
        let sources = source_files(mc, name, Value::from_bits(sources))?;
        // The texts are copied out of the arena while the load reads them.
        let mut texts = mc.charge();
        let mut bytes = string::byte_len(&strings, name);
        for (file, text) in &sources {
            bytes = bytes.saturating_add(string::byte_len(&strings, *file)).saturating_add(string::byte_len(&strings, *text));
        }
        texts.grow(bytes).map_err(code)?;
        let mut files = Vec::with_capacity(sources.len());
        for (file, text) in &sources {
            let file_name = string::to_string(&strings, *file);
            let text = string::to_string(&strings, *text);
            files.push((SyntaxSession::named(mc, &file_name, &text).map_err(code)?, file_name));
        }
        let implicit = implicit_modules(mc, Value::from_bits(implicit))?;
        let libraries = Value::from_bits(libraries);
        let libraries = if libraries == Value::FALSE {
            None
        } else {
            Some(Table::of(libraries).ok_or(ERR_TYPE)?)
        };
        Ok(Self { name: string::to_string(&strings, name), files, libraries, implicit, _texts: texts })
    }

    fn sessions(&self) -> Vec<&SyntaxSession> {
        self.files.iter().map(|(session, _)| session).collect()
    }

    /// Returns the description of the module. `sessions` are those of [`Inputs::sessions`].
    fn source<'s>(&'s self, sessions: &'s [&'s SyntaxSession], options: CompilerOptions) -> Source<'s, 'gc> {
        let no_unsafe = OPTIONS.with(|record| record.flags.get()) & ragwort_wasm_layout::COMPILER_OPTIONS_NO_UNSAFE != 0;
        Source { name: &self.name, callable: hosts(), printer: None, files: sessions, implicit: &self.implicit, inline_own: options.inlines_own(), no_unsafe }
    }

    /// Returns the `(#nil . error)` for `failed`, or fails with the status of a limit that stopped the load.
    fn failed(&self, mc: &Mutation<'gc>, failed: &Located) -> Result<u64, i32> {
        let status = load_error_status(&failed.error);
        if status != ERR_INVALID_ARG {
            return Err(status);
        }
        // A module-wide error, with no file of its own, is placed in the first file.
        let (session, file_name) = &self.files[failed.file.unwrap_or(0).min(self.files.len() - 1)];
        load_error(mc, &failed.error, file_name, session)
    }
}

/// Resolves required library names from an optional Scheme [`Table`] mapping library name strings to [`Module`]s.
struct TableResolver<'gc>(Option<Table<'gc>>);

impl<'gc> Resolver<'gc> for TableResolver<'gc> {
    fn resolve(&mut self, mc: &Mutation<'gc>, name: &str, _from: Value<'gc>) -> Option<Gc<'gc, Module>> {
        let table = self.0?;
        let key = string::from_str(&Strings::new(mc), name).ok()?.value();
        let found = table.get(mc, key).ok()??;
        found.downcast::<Module>(mc)
    }
}

/// Returns `(#nil . error)` for a read, expand or compile error of the module named `name` from `session`: an error object
/// of kind `syntax` whose message says what went wrong and whose irritants are the name, line and column where it starts,
/// then the byte offsets where its source starts and ends, or the name alone when the error has no position. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
fn load_error<'gc>(mc: &Mutation<'gc>, error: &Error, name: &str, session: &SyntaxSession) -> Result<u64, i32> {
    let (message, start, end) = match error {
        Error::Read(error) => (error.kind.to_string(), error.start, error.end),
        Error::Expand(error) => (error.kind.to_string(), error.start, error.end),
        Error::Compile(error) => (error.to_string(), 0, 0),
    };
    let strings = Strings::new(mc);
    let message = string::from_str(&strings, &message).map_err(code)?.value();
    let mut irritants = vec![string::from_str(&strings, name).map_err(code)?.value()];
    if start != 0 || end != 0 {
        let source = session.source(mc).map_err(|_| ERR_INVALID_ARG)?;
        if let Some(location) = source.location(mc, start) {
            for number in [location.line, location.column, start, end] {
                irritants.push(Value::fixnum(i64::from(number)).ok_or(crate::ERR_OUT_OF_BOUNDS)?);
            }
        }
    }
    let pairs = Pairs::new(mc);
    let irritants = pairs.list(&irritants).map_err(code)?;
    let failure = mc.frozen(Failure { fault: Fault::Syntax, operation: None }).map_err(code)?;
    let condition = Condition::new(mc, failure, message, irritants, Value::FALSE).map_err(code)?;
    let pair = pairs.cons(Value::NIL, Value::object(mc, condition)).map_err(code)?;
    Ok(pair.value(mc).to_bits())
}

/// Maps a module load error to a Wasm GC runtime status code.
/// Returns the options that the host set for loads.
pub(crate) fn load_options() -> Result<CompilerOptions, i32> {
    OPTIONS.with(OptionsRecord::options)
}

/// Returns the runtime status for a compile that failed.
pub(crate) fn compile_error_status(error: CompileError) -> i32 {
    load_error_status(&Error::Compile(error))
}

fn load_error_status(error: &Error) -> i32 {
    match error.read_arena() {
        Some(ragwort_common_types::Error::OutOfMemory) => return ERR_OUT_OF_MEMORY,
        Some(ragwort_common_types::Error::OutOfWork) => return ERR_OUT_OF_WORK,
        _ => {}
    }
    match error {
        Error::Expand(e) => match e.kind {
            ragwort_scheme::ExpandErrorKind::MacroOutOfFuel
            | ragwort_scheme::ExpandErrorKind::Arena(ragwort_common_types::Error::OutOfWork) => ERR_OUT_OF_WORK,
            ragwort_scheme::ExpandErrorKind::Arena(ragwort_common_types::Error::OutOfMemory) => ERR_OUT_OF_MEMORY,
            _ => ERR_INVALID_ARG,
        },
        Error::Compile(CompileError::OutOfFuel) => ERR_OUT_OF_WORK,
        Error::Compile(CompileError::OutOfMemory | CompileError::TooLarge) => ERR_OUT_OF_MEMORY,
        _ => ERR_INVALID_ARG,
    }
}

/// Expands, compiles and links the Scheme module named `name` (a string) from `sources`: a string, the one file of the
/// module, which takes the module's name, or a list of `(file-name . text)` pairs of strings, the files of the module in order.
/// `require`s resolve in `libraries`, a table from library name strings to `Module`s, or `#f` for none. `implicit` is a list of
/// `Module`s that the module sees without requiring them, as a language's prelude, or `()` or `#f` for none. It compiles with the
/// options of the compiler options record ([`compiler_options_addr`]) as it is when the load starts; a bit that names nothing
/// fails the load with `ERR_INVALID_ARG`.
///
/// Returns `(#t . #(module procedure warnings))`, where `procedure` takes no arguments, runs the top-level forms in order and
/// returns what the last one did, and `warnings` is the list of the compile's warnings as strings
/// (`file:line:column: warning: message`); or `(#nil . error)` for a read, expand or compile error (see `load_error`). Fails with a
/// runtime status (`ERR_TYPE`, `ERR_OUT_OF_MEMORY`, `ERR_OUT_OF_WORK`) on invalid arguments or when a limit stops the load.
///
/// Reading, expanding and compiling run with the runtime released ([`released`]), where nothing collects. The host then links the
/// forms from outside it, so a collection that moves nothing can run between them; the module, the warnings and the forms stay in a
/// frame that the root `LOADS` holds until the load ends.
pub fn load_module(name: u64, sources: u64, libraries: u64, implicit: u64) -> u64 {
    let options = match OPTIONS.with(OptionsRecord::options) {
        Ok(options) => options,
        Err(status) => return report_u64(Err(status)),
    };
    let tier = Tier::wanted();
    let args = match crate::begin_run([name, sources, libraries, implicit]) {
        Ok(args) => args,
        Err(status) => return report_u64(Err(status)),
    };
    let compiled = released(|mc| {
        let inputs = Inputs::read(mc, args)?;
        let sessions = inputs.sessions();
        let src = inputs.source(&sessions, options);
        let compiler = compiler_with(options, tier);
        let _release = ReleaseOpen { compiler: &compiler, mc };
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        let loaded = match load_with(mc, symbols, &src, &mut TableResolver(inputs.libraries), &compiler) {
            Ok(loaded) => loaded,
            Err(failed) => return inputs.failed(mc, &failed).map(Some),
        };
        push_frame(mc, &compiler, loaded)?;
        Ok(None)
    });
    let made = match compiled {
        Ok(None) => {
            let linked = link_forms(tier);
            pop_frame();
            linked
        }
        Ok(Some(failed)) => Ok(failed),
        Err(status) => Err(status),
    };
    if let Err(status) = made {
        set_last_error(status);
    }
    report_u64(made)
}

/// Expands a module as [`load_module`] does with the same arguments, but compiles and runs none of its forms.
///
/// Returns `(#t . data)`, where `data` is the module as lists: see `docs/EXPANDED-MODULES.md`. Returns `(#nil . error)` or fails as a load does.
pub fn expand_module(name: u64, sources: u64, libraries: u64, implicit: u64) -> u64 {
    let options = match OPTIONS.with(OptionsRecord::options) {
        Ok(options) => options,
        Err(status) => return report_u64(Err(status)),
    };
    let tier = Tier::wanted();
    let args = match crate::begin_run([name, sources, libraries, implicit]) {
        Ok(args) => args,
        Err(status) => return report_u64(Err(status)),
    };
    let expanded = released(|mc| {
        let inputs = Inputs::read(mc, args)?;
        let sessions = inputs.sessions();
        let src = inputs.source(&sessions, options);
        // It compiles the macros of the module.
        let compiler = compiler_with(options, tier);
        let _release = ReleaseOpen { compiler: &compiler, mc };
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        match expand_with(mc, symbols, &src, &mut TableResolver(inputs.libraries), &compiler) {
            Ok(data) => Ok(Pairs::new(mc).cons(Value::TRUE, data).map_err(code)?.value(mc).to_bits()),
            Err(failed) => inputs.failed(mc, &failed),
        }
    });
    if let Err(status) = expanded {
        set_last_error(status);
    }
    report_u64(expanded)
}

/// Makes the module named `name` (a string) of the table types in the top `count` slots below `sp`, deepest first, and pops them. The module defines and provides each
/// type as a `define-table-type` form does, so programs that require it use the types in calls and in patterns. For an enum, which all its variants must follow in order, it
/// does what an `enum` form does. If `constructors` is 0, the forms are those with `#:no-constructor`. Its code has run when this returns the module.
///
/// Fails with `ERR_TYPE` if a slot holds no type, or if an enum and its variants are not together, and with `ERR_DUPLICATE` if two of the types have the same name.
pub fn type_module(name: u64, count: u32, constructors: u32) -> u64 {
    let options = match OPTIONS.with(OptionsRecord::options) {
        Ok(options) => options,
        Err(status) => return report_u64(Err(status)),
    };
    let tier = Tier::wanted();
    let types = crate::intrinsics::vector(count);
    if types == crate::ERROR_SENTINEL {
        return crate::ERROR_SENTINEL;
    }
    let [name, types] = match crate::begin_run([name, types]) {
        Ok(args) => args,
        Err(status) => return report_u64(Err(status)),
    };
    let compiled = released(|mc| {
        let strings = Strings::new(mc);
        let name = string::to_string(&strings, strings.string(Value::from_bits(name)).ok_or(ERR_TYPE)?);
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        let name = symbols.intern_str(&strings, &name).map_err(code)?;
        let items = Vector::of(Value::from_bits(types)).ok_or(ERR_TYPE)?.items(mc);
        let mut kinds = Vec::with_capacity(items.len());
        for index in 0..items.len() {
            kinds.push(Shape::of_type(mc, items.get(index)).ok_or(ERR_TYPE)?);
        }
        let compiler = compiler_with(options, tier);
        let _release = ReleaseOpen { compiler: &compiler, mc };
        let loaded = Loaded::of_types(mc, symbols, name, &kinds, constructors != 0, &compiler).map_err(|error| match error {
            TypesError::Module(ModuleError::OutOfMemory) => ERR_OUT_OF_MEMORY,
            TypesError::Module(ModuleError::Duplicate) => ERR_DUPLICATE,
            TypesError::Module(ModuleError::Type) => ERR_TYPE,
            TypesError::Module(_) => ERR_INVALID_ARG,
            TypesError::Compile(error) => load_error_status(&Error::Compile(error)),
        })?;
        push_frame(mc, &compiler, loaded)
    });
    let made = compiled.and_then(|()| {
        // The frame keeps the module while its code runs.
        let ran = link_forms(tier).and_then(run_forms);
        pop_frame();
        ran
    });
    if let Err(status) = made {
        set_last_error(status);
    }
    report_u64(made)
}

/// Runs the forms of a module whose load returned `loaded`, as [`load_module`] does, and returns the module. The forms are those of [`type_module`], which only
/// define variables.
fn run_forms(loaded: u64) -> Result<u64, i32> {
    released(|mc| {
        let parts = Pair::of(Value::from_bits(loaded)).and_then(|pair| Vector::of(pair.tail(mc))).ok_or(ERR_INVALID_ARG)?.items(mc);
        let (module, procedure) = (parts.get(0), parts.get(1));
        match call(mc, procedure, Value::NULL)? {
            Called::Returned(_) => Ok(module.to_bits()),
            _ => Err(ERR_INVALID_ARG),
        }
    })
}

/// Returns the compiler of a load.
fn compiler_with(options: CompilerOptions, tier: Tier) -> Compiler<'static> {
    match tier {
        Tier::Compiled => Compiler::Wasm(WasmCompiler::new(&Access, options)),
        Tier::Bytecode => Compiler::Lite(LiteCompiler::new(&Access, options, false)),
        Tier::Auto => Compiler::Lite(LiteCompiler::new(&Access, CompilerOptions { call_loops: true, ..options }, true)),
    }
}

/// Finishes the compile of `loaded` and keeps the module, its warnings and its forms in a new frame of the root `LOADS`, for [`link_forms`].
fn push_frame<'gc>(mc: &Mutation<'gc>, compiler: &Compiler<'_>, loaded: Loaded<'gc>) -> Result<(), i32> {
    // The last runtime forms are still in the open module, which must be finished before they can run.
    if let Err(error) = compiler.finish(mc) {
        return Err(load_error_status(&Error::Compile(error)));
    }
    let mut warnings = Vec::with_capacity(loaded.warnings.len());
    for warning in &loaded.warnings {
        let text = warning.describe(mc);
        mc.spend_work(text.len() as u64).map_err(|_| ERR_OUT_OF_WORK)?;
        warnings.push(string::from_str(&Strings::new(mc), &text).map_err(code)?.value());
    }
    let warnings = Pairs::new(mc).list(&warnings).map_err(code)?;
    let mut items = Vec::with_capacity(FRAME_FORMS + loaded.thunks.len());
    items.push(Value::object(mc, loaded.module));
    items.push(warnings);
    items.extend(loaded.thunks);
    let frame = Vectors::new(mc).from_slice(&items).map_err(code)?;
    let frames = Pairs::new(mc).cons(frame.value(mc), mc.root(LOADS)).map_err(code)?;
    mc.set_root(LOADS, frames.value(mc));
    Ok(())
}

/// Returns the files of a load's `sources`, each as its name and its text: one file named `name` for a string, or the
/// `(file-name . text)` pairs of a list. A load needs at least one file.
fn source_files<'gc>(mc: &Mutation<'gc>, name: Str<'gc>, sources: Value<'gc>) -> Result<Vec<(Str<'gc>, Str<'gc>)>, i32> {
    let strings = Strings::new(mc);
    if let Some(text) = strings.string(sources) {
        return Ok(vec![(name, text)]);
    }
    let mut files = Vec::new();
    let mut rest = sources;
    while let Some(pair) = Pair::of(rest) {
        mc.spend_work(1).map_err(|_| ERR_OUT_OF_WORK)?;
        let file = Pair::of(pair.head(mc)).ok_or(ERR_TYPE)?;
        let file_name = strings.string(file.head(mc)).ok_or(ERR_TYPE)?;
        let text = strings.string(file.tail(mc)).ok_or(ERR_TYPE)?;
        files.push((file_name, text));
        rest = pair.tail(mc);
    }
    if rest != Value::NULL || files.is_empty() {
        return Err(ERR_TYPE);
    }
    Ok(files)
}

/// Returns the modules of a load's `implicit` list, which may also be `#f` for none.
fn implicit_modules<'gc>(mc: &Mutation<'gc>, implicit: Value<'gc>) -> Result<Vec<Gc<'gc, Module>>, i32> {
    let mut modules = Vec::new();
    if implicit == Value::FALSE {
        return Ok(modules);
    }
    let mut rest = implicit;
    while let Some(pair) = Pair::of(rest) {
        mc.spend_work(1).map_err(|_| ERR_OUT_OF_WORK)?;
        modules.push(pair.head(mc).downcast::<Module>(mc).ok_or(ERR_TYPE)?);
        rest = pair.tail(mc);
    }
    if rest != Value::NULL {
        return Err(ERR_TYPE);
    }
    Ok(modules)
}

/// Reads the variable that `module`, a `Module`, provides as `name`, a string, as it is now. Returns `(#t . value)`, or `#f` if
/// the module provides no value of that name: no export, a macro, a compile-time variable, a table type's name for `match` only, or
/// a variable not defined yet. An export the module passes on reads the variable of the module that defines it. Fails with
/// `ERR_TYPE` if `module` is not a `Module` or `name` not a string. See `docs/wasm-abi/compiled-programs-and-loading.md`,
/// section 4.20.
pub fn module_get(module: u64, name: u64) -> u64 {
    crate::with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let module = Value::from_bits(module).downcast::<Module>(mc).ok_or(ERR_TYPE)?;
        let strings = Strings::new(mc);
        let name = strings.string(Value::from_bits(name)).ok_or(ERR_TYPE)?;
        mc.spend_work(string::byte_len(&strings, name) as u64).map_err(|_| ERR_OUT_OF_WORK)?;
        let name = string::to_string(&strings, name);
        let Some(value) = Import::named(mc, module, &name).and_then(|import| import.value(mc)) else { return Ok(Value::FALSE) };
        Ok(Pairs::new(mc).cons(Value::TRUE, value).map_err(code)?.value(mc))
    })
}

/// The item of a load's frame that holds its module.
const FRAME_MODULE: usize = 0;
/// The item of a load's frame that holds the list of the compile's warnings, as strings.
const FRAME_WARNINGS: usize = 1;
/// The first item of a load's frame that holds a form: a program value, and once it is linked the closure of its body. The forms
/// follow in order.
const FRAME_FORMS: usize = 2;

/// Links the forms of the newest load's frame in order, and returns what [`load_module`] returns for them.
/// The forms of the lite tier need no linking.
fn link_forms(tier: Tier) -> Result<u64, i32> {
    if tier != Tier::Compiled {
        if lite::COMPILE_AT_LOAD {
            lite::compile_forms(FRAME_FORMS)?;
        } else if tier == Tier::Auto {
            lite::watch()?;
        }
        return load_result();
    }
    let count = with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| rt.arena.mutate(|mc| frame(mc).map(|frame| frame.items(mc).len())))?;
    for index in FRAME_FORMS..count {
        let (program, module) = with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
            rt.arena.mutate(|mc| {
                let items = frame(mc)?.items(mc);
                Ok((items.get(index).to_bits(), items.get(FRAME_MODULE).to_bits()))
            })
        })?;
        // No borrow of the runtime is held here: the exports that the host calls to link borrow it.
        let closure = link(program, module)?;
        with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
            rt.arena.mutate(|mc| {
                frame(mc)?.items(mc).set(mc, index, Value::from_bits(closure));
                Ok::<(), i32>(())
            })
        })?;
    }
    load_result()
}

/// Returns the vector on top of the root [`LOADS`].
pub(crate) fn top_frame<'gc>(mc: &Mutation<'gc>) -> Result<Vector<'gc>, i32> {
    frame(mc)
}

/// Returns the frame of the newest load.
fn frame<'gc>(mc: &Mutation<'gc>) -> Result<Vector<'gc>, i32> {
    let frames = Pair::of(mc.root(LOADS)).ok_or(ERR_INVALID_ARG)?;
    Vector::of(frames.head(mc)).ok_or(ERR_INVALID_ARG)
}

/// Drops the frame of the newest load.
pub(crate) fn pop_frame() {
    with_arena_mut((), |rt| {
        rt.arena.mutate(|mc| {
            if let Some(frames) = Pair::of(mc.root(LOADS)) {
                mc.set_root(LOADS, frames.tail(mc));
            }
        });
    });
}

/// Makes `(#t . #(module procedure warnings))` from the newest load's frame, whose forms are linked. It collects first if a
/// collection is due, keeping the frame, which a root holds.
fn load_result() -> Result<u64, i32> {
    // The exports that linked the forms recorded their own arguments, which a collection here must not keep.
    crate::start_call();
    with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        let mut made = rt.arena.mutate(result_pair);
        if made == Err(ERR_NEEDS_COLLECTION) {
            made = rt.collect_for_call().and_then(|()| rt.arena.mutate(result_pair));
        }
        made
    })
}

/// Makes the pair of [`load_result`] in one mutation.
fn result_pair(mc: &Mutation<'_>) -> Result<u64, i32> {
    let items = frame(mc)?.items(mc);
    let count = items.len() - FRAME_FORMS;
    room(mc, 3 * SMALL + Pairs::room(count))?;
    mc.spend_work(count as u64).map_err(code)?;
    let mut forms = Vec::with_capacity(count);
    for index in FRAME_FORMS..items.len() {
        forms.push(items.get(index));
    }
    let pairs = Pairs::new(mc);
    let forms = pairs.list(&forms).map_err(code)?;
    let procedure = forms_procedure(mc, forms)?;
    let result = Vectors::new(mc).from_slice(&[items.get(FRAME_MODULE), procedure, items.get(FRAME_WARNINGS)]).map_err(code)?;
    let pair = pairs.cons(Value::TRUE, result.value(mc)).map_err(code)?;
    Ok(pair.value(mc).to_bits())
}

#[cfg(test)]
#[path = "tests/compile.rs"]
mod tests;
