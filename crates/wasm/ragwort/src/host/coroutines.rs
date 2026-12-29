//! Running code on coroutines from the host. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.

use std::iter;

use ragwort_wasm_engine::layout::{
    PROGRAM_CODE_BYTES,
    COROUTINE_STATE_CLOSING, COROUTINE_STATE_RUNNING, COROUTINE_STATE_SUSPENDED, COROUTINE_STATE_WAITING, RUN_STATUS_HOST_YIELDED,
    RUN_STATUS_RAISED, RUN_STATUS_RETURNED, RUN_STATUS_YIELDED, VALUE_FALSE, VALUE_VOID,
};

use crate::host::base::{Export, Slot, Word, objects};
use crate::host::{Args, Fault, Host, Root};

/// How deep [host function](crate::host::HostCall)s can run code inside each other. Every level uses native stack, and a runtime whose
/// native stack overflows is broken.
pub const MAX_NESTED_RUNS: u32 = 16;

/// How a run of a coroutine ended.
///
/// The values of a run are on top of the stack, as many as the program chose. They stay there until the host pops them, or its [`Host`] is
/// made anew: keep one with [`Host::root_slot`].
#[derive(Debug)]
pub enum RunResult {
    /// The coroutine's procedure returned these values, so the coroutine is dead.
    Returned(Args),
    /// The coroutine yielded these values, with `co/yield` or [`Reply::Yield`](crate::host::Reply::Yield). [`Host::resume`] goes on
    /// with it.
    Yielded(Args),
    /// A host function yielded these values to the host with [`Reply::HostYield`](crate::host::Reply::HostYield), in the coroutine or in
    /// one that it resumed. [`Host::resume`] goes on with it, and gives that function's call its result.
    HostYielded(Args),
    /// The code raised a value, and nothing caught it.
    Raised(Raised),
}

/// A value that code raised and nothing caught. [`Host::render_raised`] returns its report.
#[derive(Debug)]
pub struct Raised {
    pub value: Root,
    /// The calls that led to the raise, in the runtime's own form: see [`Host::push_traceback`]. `None` for an error object, which holds
    /// its own.
    pub trace: Option<Root>,
}

impl Host<'_> {
    /// Returns the coroutine that stands for the main program: see [`BaseHost::main_coroutine`]. May collect.
    ///
    /// [`BaseHost::main_coroutine`]: crate::host::base::BaseHost::main_coroutine
    pub fn main_coroutine(&mut self) -> Result<Root, Fault> {
        let main = self.base.main_coroutine()?.word();
        self.root_word(main)
    }

    /// Returns a new coroutine with nothing to run, for [`Host::run_in_coroutine`]. May collect.
    pub fn new_coroutine(&mut self) -> Result<Root, Fault> {
        let co = self.base.call_value(Export::MakeCoroutine, &[VALUE_VOID, 0])?.word();
        self.root_word(co)
    }

    /// Checks that code can run on the coroutine `co` now. Inside a [host function](crate::host::HostCall), the coroutine that called
    /// it runs already, and so do those that wait for that one.
    pub fn check_free(&self, co: &Root) -> Result<(), Fault> {
        if self.state.runs() == 0 {
            return Ok(());
        }
        let state = self.read_root(co)?.view_cells::<objects::WasmCoroutine>()?.ok_or(Fault::WrongType)?.state();
        // The main coroutine is always marked as running.
        if matches!(state, COROUTINE_STATE_RUNNING | COROUTINE_STATE_CLOSING) {
            return Err(Fault::Busy);
        }
        self.check_depth()
    }

    /// Checks that one more [host function](crate::host::HostCall) may run code inside those that do.
    pub fn check_depth(&self) -> Result<(), Fault> {
        if self.state.runs() > MAX_NESTED_RUNS {
            return Err(Fault::TooDeep);
        }
        Ok(())
    }

    /// Returns whether the coroutine `co` yielded, to the host or not, so that [`Host::resume`] goes on with it.
    ///
    /// Fails with [`Fault::WrongType`] if `co` is no coroutine.
    pub fn is_suspended(&self, co: &Root) -> Result<bool, Fault> {
        let state = self.read_root(co)?.view_cells::<objects::WasmCoroutine>()?.ok_or(Fault::WrongType)?.state();
        Ok(matches!(state, COROUTINE_STATE_SUSPENDED | COROUTINE_STATE_WAITING))
    }

    /// Goes on with the coroutine `co`, where its `co/yield` or its call of a host function returns the top `nargs` slots, until it yields
    /// again or ends. Takes those slots off the stack, also if it fails. May collect.
    ///
    /// A coroutine that has nothing to go on with, such as a dead one or the main one, gives [`RunResult::Raised`], as `co/resume` raises
    /// in a program. So does one that waits for the host inside another one: resume the outer one. Fails with
    /// [`Fault::OutOfFuel`] or [`Fault::OutOfMemory`] if a limit stops the code. The coroutine is dead then.
    ///
    /// Inside a [host function](crate::host::HostCall), fails with [`Fault::Busy`] if `co` is running, and with [`Fault::TooDeep`] past
    /// [`MAX_NESTED_RUNS`].
    pub fn resume(&mut self, co: &Root, nargs: u32) -> Result<RunResult, Fault> {
        if let Err(fault) = self.check_free(co) {
            self.base.pop_args(nargs)?;
            return Err(fault);
        }
        let co = self.read_root(co)?.word().bits();
        self.run(Export::ResumeCoroutine, &[co, u64::from(nargs)])
    }

    /// Goes on with the coroutine `co` by raising `error` where it yielded, so the guards of the program can catch it. Runs it
    /// until it yields again or ends, as `co/resume-error` does in a program. May collect.
    ///
    /// [`RunResult::Raised`] holds `error` itself if nothing caught it. Otherwise the results and the failures are those of
    /// [`Host::resume`]. A new coroutine runs none of its code: it fails with `error`.
    ///
    /// `error` can be any value. [`Host::new_error`] makes an error object.
    pub fn resume_error(&mut self, co: &Root, error: &Root) -> Result<RunResult, Fault> {
        self.check_free(co)?;
        let co = self.read_root(co)?.word().bits();
        let error = self.read_root(error)?.word().bits();
        self.run(Export::ResumeCoroutineError, &[co, error])
    }

    /// Ends what the coroutine `co` was doing, so that it is ready for [`Host::run_in_coroutine`]. It keeps its stack. May collect.
    ///
    /// If `co` had yielded, the `after` thunks of its `dynamic-wind`s run first, so a reset can use fuel and run any code of the
    /// program. Returns the value that such a thunk raised, if one did. The coroutine is reset all the same.
    ///
    /// Fails with [`Fault::WrongType`] if `co` is no coroutine, or the main one. Inside a [host function](crate::host::HostCall), it
    /// fails as [`Host::resume`] does.
    pub fn reset(&mut self, co: &Root) -> Result<Option<Raised>, Fault> {
        self.check_free(co)?;
        let co = self.read_root(co)?.word().bits();
        match self.run(Export::RunClose, &[co, VALUE_FALSE])? {
            RunResult::Raised(raised) => Ok(Some(raised)),
            RunResult::Returned(values) | RunResult::Yielded(values) | RunResult::HostYielded(values) => {
                self.base.pop_to(values.first())?;
                Ok(None)
            }
        }
    }

    /// Returns the items of the proper list at `slot`.
    pub fn read_list(&mut self, slot: Slot) -> Result<Vec<Root>, Fault> {
        let list = self.base.slot(slot)?.word();
        let mut roots = Vec::new();
        for item in self.items(list)? {
            roots.push(self.root_word(item)?);
        }
        Ok(roots)
    }

    /// Calls the procedure below the top `nargs` slots with them as its arguments, in the coroutine `co`: a procedure of a program, or the
    /// [`Chunk::procedure`](crate::host::Chunk::procedure) of a load. Takes the procedure and the arguments off the stack, also if it fails.
    /// May collect.
    ///
    /// Code in the main coroutine ([`Host::main_coroutine`]) cannot yield. Any other coroutine may be new, dead or reset. One that is
    /// suspended fails the call with [`Fault::Suspended`] and stays as it is: end what it was doing with [`Host::reset`] first.
    ///
    /// A procedure that does not take that many arguments gives [`RunResult::Raised`]. Fails with
    /// [`Fault::WrongType`], and leaves `co` as it is, if there is no procedure below the arguments. The other failures are those of
    /// [`Host::resume`].
    ///
    /// ```
    /// use ragwort::host::{Fault, Host, Root, RunResult};
    ///
    /// /// Calls `on-message`, which `module` provides, with `text`.
    /// fn on_message(host: &mut Host<'_>, module: &Root, co: &Root, text: &str) -> Result<Option<RunResult>, Fault> {
    ///     if host.push_provided(module, "on-message")?.is_none() {
    ///         return Ok(None);
    ///     }
    ///     host.push_string(text)?;
    ///     Ok(Some(host.run_in_coroutine(co, 1)?))
    /// }
    /// ```
    pub fn run_in_coroutine(&mut self, co: &Root, nargs: u32) -> Result<RunResult, Fault> {
        if let Err(fault) = self.check_depth() {
            self.base.pop_args(nargs.saturating_add(1))?;
            return Err(fault);
        }
        let word = self.read_root(co)?.word();
        self.run_word(co, word, nargs)
    }

    /// Calls `procedure` with `args` in the coroutine `co`. Does the same as pushing them with [`Host::push_root`] and then calling
    /// [`Host::run_in_coroutine`], but looks memory up only once for all of them. May collect.
    ///
    /// ```
    /// use ragwort::host::{Fault, Host, Root, RunResult};
    ///
    /// /// Returns what `procedure` makes of `event`, unless it raises or yields.
    /// fn handled(host: &mut Host<'_>, co: &Root, procedure: &Root, event: &Root) -> Result<Option<Root>, Fault> {
    ///     let RunResult::Returned(values) = host.call(co, procedure, &[event])? else { return Ok(None) };
    ///     let first = host.root_slot(values.at(0)?)?;
    ///     host.base_mut().pop_to(values.first())?;
    ///     Ok(Some(first))
    /// }
    /// ```
    pub fn call(&mut self, co: &Root, procedure: &Root, args: &[&Root]) -> Result<RunResult, Fault> {
        self.check_depth()?;
        let nargs = u32::try_from(args.len()).map_err(|_| Fault::OutOfMemory)?;
        let roots = self.state.roots();
        let mut stack = self.base.stack()?;
        // A push never collects, so the coroutine is still there after it.
        let word = stack.root(roots.slot(co)?)?;
        let pushed = iter::once(procedure).chain(args.iter().copied());
        if stack.push_roots(args.len() + 1, pushed.map(|root| roots.slot(root)))?.is_none() {
            let mut words = Vec::with_capacity(args.len() + 1);
            for root in iter::once(procedure).chain(args.iter().copied()) {
                words.push(self.read_root(root)?.word());
            }
            self.base.push_args(&words)?;
        }
        self.run_word(co, word, nargs)
    }

    /// Does the work of [`Host::run_in_coroutine`] for the coroutine `word`, the value of `co`.
    fn run_word(&mut self, co: &Root, word: Word, nargs: u32) -> Result<RunResult, Fault> {
        match self.run(Export::RunInCoroutine, &[word.bits(), u64::from(nargs)]) {
            // The runtime refuses a coroutine that runs and one that is suspended in the same way.
            Err(Fault::Busy) if self.is_suspended(co)? => Err(Fault::Suspended),
            ended => ended,
        }
    }

    /// Compiles the functions of [`Tier::Auto`](crate::host::Tier::Auto) that ran the most since the last call, together with those that they call. Returns `None`
    /// if there are none. Give the result to [`Host::install_code`].
    pub fn hot_code(&mut self) -> Result<Option<Root>, Fault> {
        let made = self.call_running(Export::HotCode, &[])?;
        let mut hot = None;
        if self.base.slot(made)?.word() != Word::from_bits(VALUE_FALSE) {
            hot = Some(self.root_slot(made)?);
        }
        self.base.pop_args(1)?;
        Ok(hot)
    }

    /// Returns the Wasm modules of `hot`, which [`Host::hot_code`] returned. [`Host::install_code`] compiles them to machine code, which takes most of its
    /// time. To do that on another thread, call [`Engine::prepare_code`](ragwort_wasm_engine::Engine::prepare_code) there for each of them, and install `hot`
    /// after that. Scripts can run in between.
    pub fn hot_modules(&mut self, hot: &Root) -> Result<Vec<Vec<u8>>, Fault> {
        let mut programs = Vec::new();
        for form in self.vector_items(self.read_root(hot)?.word())? {
            programs.push(*self.vector_items(form)?.first().ok_or(Fault::Malformed)?);
        }
        let mut modules = Vec::with_capacity(programs.len());
        for program in programs {
            let len = self.base.call_status(Export::ProgramCode, &[program.bits()])?;
            modules.push(self.base.scratch(len)?.get(PROGRAM_CODE_BYTES as usize..).ok_or(Fault::Malformed)?.to_vec());
        }
        Ok(modules)
    }

    fn vector_items(&self, vector: Word) -> Result<Vec<Word>, Fault> {
        let vector = self.base.value(vector)?.view_cells::<objects::Vector>()?.ok_or(Fault::Malformed)?;
        let mut items = Vec::new();
        while let Some(item) = vector.item(items.len()) {
            items.push(item.word());
        }
        Ok(items)
    }

    /// Has the functions of `hot` run as compiled code from their next call on.
    pub fn install_code(&mut self, hot: &Root) -> Result<(), Fault> {
        let hot = self.read_root(hot)?.word().bits();
        let outer = self.state.runs();
        self.state.set_runs(outer + 1);
        let installed = self.base.call_status(Export::InstallCode, &[hot]);
        self.state.set_runs(outer);
        installed.map(|_| ())
    }

    /// Calls `export`, which may run compiled code, and pushes the value that it returns. The host functions that the code calls can tell from
    /// [`State::runs`](crate::host::State::runs) that it runs.
    pub fn call_running(&mut self, export: Export, args: &[u64]) -> Result<Slot, Fault> {
        let outer = self.state.runs();
        self.state.set_runs(outer + 1);
        let result = self.base.call_push(export, args);
        self.state.set_runs(outer);
        result
    }

    /// Calls `export`, which runs compiled code and returns how that ended. Leaves its values on the stack.
    fn run(&mut self, export: Export, args: &[u64]) -> Result<RunResult, Fault> {
        let outer = self.state.runs();
        self.state.set_runs(outer + 1);
        let how = self.base.call_status(export, args);
        self.state.set_runs(outer);
        let how = how? as i32;
        let (first, count) = self.base.results()?;
        let values = Args::new(first, count);
        match how {
            RUN_STATUS_RETURNED => Ok(RunResult::Returned(values)),
            RUN_STATUS_YIELDED => Ok(RunResult::Yielded(values)),
            RUN_STATUS_HOST_YIELDED => Ok(RunResult::HostYielded(values)),
            RUN_STATUS_RAISED => {
                let raised = self.raised(values);
                self.base.pop_to(first)?;
                Ok(RunResult::Raised(raised?))
            }
            _ => Err(Fault::Malformed),
        }
    }

    /// Returns what a run raised, which left the value and its trace in `values`.
    fn raised(&mut self, values: Args) -> Result<Raised, Fault> {
        let value = self.root_slot(values.at(0)?)?;
        let trace = values.at(1)?;
        let trace = if self.base.slot(trace)?.word().bits() == VALUE_FALSE {
            None
        } else {
            Some(self.root_slot(trace)?)
        };
        Ok(Raised { value, trace })
    }
}
