//! In-runtime Scheme expansion and compilation: expands and compiles modules inside the Wasm GC arena, running
//! phase-1 compile-time code and macro transformers through [`crate::calls`] (`ragwort.host_code`) with live
//! in-arena constants (`Constant::Live`).

use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::module::Modules;
use ragwort_common_core::objects::Module;
use ragwort_common_core::{Fault, Outcome, Runner};
use ragwort_common_front::module::Resolver;
use ragwort_common_front::{BackendCompile, Callable, CompileError, Compiled, Lowered, ir, module};
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_types::table::Table;
use ragwort_common_types::vector::{Vector, Vectors};
use ragwort_modules_core::{Error, Source, load_with};
use ragwort_wasm_compiler::codegen::{ProgramValue, compile_form};

use crate::calls::{Called, call, load, released, run_load};
use crate::{
    ERR_INVALID_ARG, ERR_NEEDS_COLLECTION, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, LOADS, SMALL, WasmCaseClosure,
    WasmClosure, WasmContinuation, code, report_u64, room, set_last_error, with_arena_mut,
};

/// A [`BackendCompile`] that compiles forms into live [`ProgramValue`]s in the runtime's own arena, and runs
/// compile-time expressions and macro transformers through `ragwort.host_code`.
pub struct LiveBackend;

impl BackendCompile for LiveBackend {
    fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        _module: Option<Gc<'gc, Module>>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        compile_form(mc, self, form, names, unit, None, true)
    }

    fn runner(&self, _segment: usize, fuel: u64) -> Box<dyn Runner> {
        Box::new(LiveRunner { fuel, pending: None })
    }

    fn is_transformer<'gc>(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        value.downcast::<WasmClosure>(mc).is_some()
            || value.downcast::<WasmCaseClosure>(mc).is_some()
            || value.downcast::<WasmContinuation>(mc).is_some()
    }

    fn template_pool<'gc>(&self, _mc: &Mutation<'gc>, _procedure: Value<'gc>) -> Option<Value<'gc>> {
        None
    }

    fn image_types(&self) -> ragwort_common_front::image::Types {
        ragwort_common_front::image::Types::default()
    }

    fn object_kinds(&self) -> &'static [Kind] {
        &crate::KINDS
    }
}

/// Pending call stored in [`LiveRunner`] between [`Runner::start`] and [`Runner::run`].
///
/// Safe to store as raw value bits because [`LiveRunner`] only runs inside [`released`], where the arena holds a
/// nested mutation open and never collects.
struct Pending {
    procedure: u64,
    args: Vec<u64>,
}

/// Runs compile-time thunks (`ProgramValue` via `host_code(LOAD)`) and macro transformers (closures via
/// `host_code(CALL)`) inside the Wasm runtime.
struct LiveRunner {
    fuel: u64,
    pending: Option<Pending>,
}

impl Runner for LiveRunner {
    fn start<'gc>(&mut self, _mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<(), Fault> {
        self.pending = Some(Pending {
            procedure: procedure.to_bits(),
            args: args.iter().map(|v| v.to_bits()).collect(),
        });
        Ok(())
    }

    fn run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Outcome<'gc>, Fault> {
        let pending = self.pending.take().ok_or(Fault::NotPending)?;
        let procedure = Value::from_bits(pending.procedure);
        let limit = self.fuel.saturating_mul(PER_FUEL);
        let outer = mc.begin_work(limit);
        let ran = if ProgramValue::of(mc, procedure).is_some() {
            let symbols = Symbols::of_arena(mc)?;
            let name = symbols.intern_str(&Strings::new(mc), "<compile>")?;
            let empty = Modules(mc).make(name, &[])?;
            load(mc, procedure, Value::object(mc, empty))
        } else {
            let args: Vec<Value<'gc>> = pending.args.into_iter().map(Value::from_bits).collect();
            let list = Pairs::new(mc).list(&args)?;
            call(mc, procedure, list)
        };
        let spent = mc.end_work(outer);
        self.fuel = self.fuel.saturating_sub(spent.div_ceil(PER_FUEL));
        match ran {
            Ok(Called::Returned(value)) => Ok(Outcome::Done(value)),
            Ok(Called::Raised(raised)) => Ok(Outcome::Raised(raised)),
            Err(ERR_OUT_OF_WORK) => Err(Fault::OutOfFuel),
            Err(ERR_OUT_OF_MEMORY) => Err(Fault::OutOfMemory),
            Err(_) => Err(Fault::Malformed),
        }
    }

    fn fuel(&self) -> u64 {
        self.fuel
    }

    fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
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

/// Maps a module load error to a Wasm GC runtime status code.
fn load_error_status(error: Error) -> i32 {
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

/// Expands, compiles, links, and runs a Scheme module named `name` (a string) from `source` (a string), resolving
/// `require`s from `libraries` (a table mapping library name strings to `Module` objects, or `#f` for none).
///
/// Returns `(#t . (module . last_value))` if all top-level forms succeed, or `(#f . raised)` if a top-level form
/// raises an uncaught exception. Fails with a runtime status (`ERR_TYPE`, `ERR_INVALID_ARG`, `ERR_OUT_OF_MEMORY`,
/// `ERR_OUT_OF_WORK`) on invalid arguments or read/expand/compile errors.
///
/// Reading, expanding and compiling run with the runtime released ([`released`]), where nothing collects. The forms then run
/// from outside it, so a collection inside the step can run while they do; the module, the forms and the last value stay in a
/// frame that the root `LOADS` holds until the load ends.
pub fn load_module(name: u64, source: u64, libraries: u64) -> u64 {
    let compiled = released(|mc| {
        let strings = Strings::new(mc);
        let name_str = strings.string(Value::from_bits(name)).ok_or(ERR_TYPE)?;
        let source_str = strings.string(Value::from_bits(source)).ok_or(ERR_TYPE)?;
        // The texts are copied out of the arena while the load reads them.
        let mut texts = mc.charge();
        texts.grow(string::byte_len(&strings, name_str).saturating_add(string::byte_len(&strings, source_str))).map_err(code)?;
        let name_text = string::to_string(&strings, name_str);
        let source_text = string::to_string(&strings, source_str);
        let libraries_val = Value::from_bits(libraries);
        let libraries = if libraries_val == Value::FALSE {
            None
        } else {
            Some(Table::of(libraries_val).ok_or(ERR_TYPE)?)
        };
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        let session = SyntaxSession::named(mc, &name_text, &source_text).map_err(code)?;
        let files = [&session];
        let src = Source { name: &name_text, callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let mut resolver = TableResolver(libraries);
        let loaded = load_with(mc, symbols, &src, &mut resolver, &LiveBackend).map_err(|failed| load_error_status(failed.error))?;
        let mut items = Vec::with_capacity(FRAME_FORMS + loaded.thunks.len());
        items.push(Value::object(mc, loaded.module));
        items.push(Value::VOID);
        items.extend(loaded.thunks);
        let frame = Vectors::new(mc).from_slice(&items).map_err(code)?;
        let frames = Pairs::new(mc).cons(frame.value(mc), mc.root(LOADS)).map_err(code)?;
        mc.set_root(LOADS, frames.value(mc));
        Ok(())
    });
    let made = match compiled {
        Ok(()) => {
            let ran = run_forms();
            pop_frame();
            ran
        }
        Err(status) => Err(status),
    };
    if let Err(status) = made {
        set_last_error(status);
    }
    report_u64(made)
}

/// The item of a load's frame that holds its module.
const FRAME_MODULE: usize = 0;
/// The item of a load's frame that holds the value of the last form that ran, or the value that a form raised.
const FRAME_LAST: usize = 1;
/// The first item of a load's frame that holds a form, as a program value. The forms follow in order.
const FRAME_FORMS: usize = 2;

/// Runs the forms of the newest load's frame in order, and returns `(#t . (module . last))`, or `(#f . raised)` once a form
/// raised.
fn run_forms() -> Result<u64, i32> {
    let count = with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| rt.arena.mutate(|mc| frame(mc).map(|frame| frame.items(mc).len())))?;
    for index in FRAME_FORMS..count {
        let (program, module) = with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
            rt.arena.mutate(|mc| {
                let items = frame(mc)?.items(mc);
                Ok((items.get(index).to_bits(), items.get(FRAME_MODULE).to_bits()))
            })
        })?;
        // No borrow of the runtime is held here: the exports of the run borrow it.
        let (returned, value) = run_load(program, module)?;
        with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
            rt.arena.mutate(|mc| {
                frame(mc)?.items(mc).set(mc, FRAME_LAST, Value::from_bits(value));
                Ok::<(), i32>(())
            })
        })?;
        if !returned {
            return load_result(false);
        }
    }
    load_result(true)
}

/// Returns the frame of the newest load.
fn frame<'gc>(mc: &Mutation<'gc>) -> Result<Vector<'gc>, i32> {
    let frames = Pair::of(mc.root(LOADS)).ok_or(ERR_INVALID_ARG)?;
    Vector::of(frames.head(mc)).ok_or(ERR_INVALID_ARG)
}

/// Drops the frame of the newest load.
fn pop_frame() {
    with_arena_mut((), |rt| {
        rt.arena.mutate(|mc| {
            if let Some(frames) = Pair::of(mc.root(LOADS)) {
                mc.set_root(LOADS, frames.tail(mc));
            }
        });
    });
}

/// Makes what [`load_module`] returns from the newest load's frame: `(#t . (module . last))` if every form `ran`, else
/// `(#f . raised)`. It collects first if the step is due, keeping the frame, which a root holds.
fn load_result(ran: bool) -> Result<u64, i32> {
    // The exports of the run recorded their own arguments, which a collection here must not keep.
    crate::start_call();
    with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        let mut made = rt.arena.mutate(|mc| result_pair(mc, ran));
        if made == Err(ERR_NEEDS_COLLECTION) {
            made = rt.collect_for_call().and_then(|()| rt.arena.mutate(|mc| result_pair(mc, ran)));
        }
        made
    })
}

/// Makes the pair of [`load_result`] in one mutation.
fn result_pair(mc: &Mutation<'_>, ran: bool) -> Result<u64, i32> {
    room(mc, 2 * SMALL)?;
    let items = frame(mc)?.items(mc);
    let last = items.get(FRAME_LAST);
    let pairs = Pairs::new(mc);
    if ran {
        let result = pairs.cons(items.get(FRAME_MODULE), last).map_err(code)?;
        let pair = pairs.cons(Value::TRUE, result.value(mc)).map_err(code)?;
        Ok(pair.value(mc).to_bits())
    } else {
        let pair = pairs.cons(Value::FALSE, last).map_err(code)?;
        Ok(pair.value(mc).to_bits())
    }
}
