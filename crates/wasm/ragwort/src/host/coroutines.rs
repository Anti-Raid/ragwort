//! Running code on coroutines from the host. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.

use ragwort_wasm_engine::layout::{
    COROUTINE_STATE_CLOSING, COROUTINE_STATE_RUNNING, COROUTINE_STATE_SUSPENDED, COROUTINE_STATE_WAITING, VALUE_FALSE, VALUE_NIL,
    VALUE_NONE, VALUE_NULL, VALUE_TRUE, VALUE_VOID,
};

use crate::host::base::{Export, Kind, Slot, Word, objects};
use crate::host::{Fault, Host, Root};

/// How deep [host function](crate::host::HostCall)s can run code inside each other. Every level uses native stack, and a runtime whose
/// native stack overflows is broken.
pub const MAX_NESTED_RUNS: u32 = 16;

/// How a run of a coroutine ended.
///
/// The values of a run are a list, as the program chooses how many there are: see [`Host::read_list`].
#[derive(Debug)]
pub enum Resumed {
    /// The coroutine's procedure returned these values, so the coroutine is dead.
    Returned(Root),
    /// The coroutine yielded these values, with `co/yield` or [`Reply::Yield`](crate::host::Reply::Yield). [`Host::resume`] goes on
    /// with it.
    Yielded(Root),
    /// A host function yielded these values to the host with [`Reply::HostYield`](crate::host::Reply::HostYield), in the coroutine or in
    /// one that it resumed. [`Host::resume`] goes on with it, and gives that function's call its result.
    HostYielded(Root),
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
        let state = self.read_root(co)?.view_cells::<objects::WasmCoroutine>()?.ok_or(Fault::WrongType)?.state();
        if self.state.runs() == 0 {
            return Ok(());
        }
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

    /// Goes on with the coroutine `co`, where its `co/yield` or its call of a host function returns `values`, until it yields again or
    /// ends. May collect.
    ///
    /// A coroutine that has nothing to go on with, such as a dead one or the main one, gives [`Resumed::Raised`], as `co/resume` raises
    /// in a program. So does one that waits for the host inside another one: resume the outer one. Fails with
    /// [`Fault::OutOfFuel`] or [`Fault::OutOfMemory`] if a limit stops the code. The coroutine is dead then.
    ///
    /// Inside a [host function](crate::host::HostCall), fails with [`Fault::Busy`] if `co` is running, and with [`Fault::TooDeep`] past
    /// [`MAX_NESTED_RUNS`].
    pub fn resume(&mut self, co: &Root, values: &[&Root]) -> Result<Resumed, Fault> {
        self.check_free(co)?;
        let top = self.base.stack_top()?;
        let resumed = self.resume_above(co, values);
        let popped = self.base.pop_to(top);
        let resumed = resumed?;
        popped?;
        Ok(resumed)
    }

    /// Goes on with the coroutine `co` by raising `error` where it yielded, so the guards of the program can catch it. Runs it
    /// until it yields again or ends, as `co/resume-error` does in a program. May collect.
    ///
    /// [`Resumed::Raised`] holds `error` itself if nothing caught it. Otherwise the results and the failures are those of
    /// [`Host::resume`]. A new coroutine runs none of its code: it fails with `error`.
    ///
    /// `error` can be any value. [`Host::new_error`] makes an error object.
    pub fn resume_error(&mut self, co: &Root, error: &Root) -> Result<Resumed, Fault> {
        self.check_free(co)?;
        let top = self.base.stack_top()?;
        let co = self.read_root(co)?.word().bits();
        let error = self.read_root(error)?.word().bits();
        let resumed = self.run(Export::RunCoroutineError, &[co, error]);
        let popped = self.base.pop_to(top);
        let resumed = resumed?;
        popped?;
        Ok(resumed)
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
        let top = self.base.stack_top()?;
        let raised = self.close(co, Word::from_bits(VALUE_FALSE));
        let popped = self.base.pop_to(top);
        let raised = raised?;
        popped?;
        Ok(raised)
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

    /// Calls the procedure at `procedure` with the values at `args` in the coroutine `co`: one of a program, or the
    /// [`Chunk::procedure`](crate::host::Chunk::procedure) of a load. May collect.
    ///
    /// Code in the main coroutine ([`Host::main_coroutine`]) cannot yield. Any other coroutine may be new, dead or reset. One that is
    /// suspended fails the call with [`Fault::Suspended`] and stays as it is: end what it was doing with [`Host::reset`] first.
    ///
    /// A procedure that does not take that many arguments gives [`Resumed::Raised`]. Fails with
    /// [`Fault::WrongType`], and leaves `co` as it is, if there is no procedure at `procedure`. The other failures are those of
    /// [`Host::resume`].
    ///
    /// ```
    /// use ragwort::host::{Fault, Host, Resumed, Root};
    ///
    /// /// Calls `on-message`, which `module` provides, with `text`.
    /// fn on_message(host: &mut Host<'_>, module: &Root, co: &Root, text: &str) -> Result<Option<Resumed>, Fault> {
    ///     let Some(handler) = host.push_provided(module, "on-message")? else { return Ok(None) };
    ///     let text = host.push_string(text)?;
    ///     Ok(Some(host.run_in_coroutine(co, handler, &[text])?))
    /// }
    /// ```
    pub fn run_in_coroutine(&mut self, co: &Root, procedure: Slot, args: &[Slot]) -> Result<Resumed, Fault> {
        self.check_free(co)?;
        if self.is_suspended(co)? {
            return Err(Fault::Suspended);
        }
        let top = self.base.stack_top()?;
        let resumed = self.run_above(co, procedure, args);
        let popped = self.base.pop_to(top);
        let resumed = resumed?;
        popped?;
        Ok(resumed)
    }

    /// Does the work of [`Host::run_in_coroutine`], and leaves what it pushed on the stack.
    fn run_above(&mut self, co: &Root, procedure: Slot, args: &[Slot]) -> Result<Resumed, Fault> {
        if self.base.slot(procedure)?.kind() != Kind::Procedure {
            return Err(Fault::WrongType);
        }
        let mut list = self.base.push_args(&[Word::from_bits(VALUE_NULL)])?;
        for arg in args.iter().rev() {
            list = self.push_cons(*arg, list)?;
        }
        let main = self.base.main_coroutine()?.word();
        let procedure = self.base.slot(procedure)?.word();
        if self.read_root(co)?.word() == main {
            let list = self.base.slot(list)?.word().bits();
            return self.run(Export::RunProcedure, &[procedure.bits(), list]);
        }
        if let Some(raised) = self.close(co, procedure)? {
            return Ok(Resumed::Raised(raised));
        }
        self.resume_with(co, list)
    }

    /// Does the work of [`Host::resume`], and leaves what it pushed on the stack.
    fn resume_above(&mut self, co: &Root, values: &[&Root]) -> Result<Resumed, Fault> {
        let mut list = self.base.push_args(&[Word::from_bits(VALUE_NULL)])?;
        for value in values.iter().rev() {
            let value = self.push_root(value)?;
            list = self.push_cons(value, list)?;
        }
        self.resume_with(co, list)
    }

    /// Resumes the coroutine `co` with the items of the list at `list`.
    fn resume_with(&mut self, co: &Root, list: Slot) -> Result<Resumed, Fault> {
        let list = self.base.slot(list)?.word().bits();
        let co = self.read_root(co)?.word().bits();
        self.run(Export::RunCoroutine, &[co, list])
    }

    /// Closes the coroutine `co`, or resets it to the procedure `renew` unless that is `#f`. Returns the value that an `after` thunk
    /// raised. Leaves what it pushed on the stack.
    fn close(&mut self, co: &Root, renew: Word) -> Result<Option<Raised>, Fault> {
        let co = self.read_root(co)?.word().bits();
        match self.run(Export::RunClose, &[co, renew.bits()])? {
            Resumed::Raised(raised) => Ok(Some(raised)),
            _ => Ok(None),
        }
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

    /// Calls `export`, which runs compiled code and returns a list of how that ended and the values. Leaves the list on the stack.
    fn run(&mut self, export: Export, args: &[u64]) -> Result<Resumed, Fault> {
        let ended = self.call_running(export, args)?;
        let ended = self.base.view_cells::<objects::Pair>(ended)?.ok_or(Fault::Malformed)?;
        let how = ended.head().word().bits();
        let values = ended.tail();
        if how == VALUE_FALSE {
            let raised = values.view_cells::<objects::Pair>()?.ok_or(Fault::Malformed)?;
            let value = raised.head().word();
            let trace = raised.tail().view_cells::<objects::Pair>()?.ok_or(Fault::Malformed)?.head().word();
            // The list on the stack keeps the trace alive.
            let value = self.root_word(value)?;
            let trace = if trace.bits() == VALUE_FALSE {
                None
            } else {
                Some(self.root_word(trace)?)
            };
            return Ok(Resumed::Raised(Raised { value, trace }));
        }
        let values = values.word();
        let values = self.root_word(values)?;
        match how {
            VALUE_TRUE => Ok(Resumed::Returned(values)),
            VALUE_NIL => Ok(Resumed::Yielded(values)),
            VALUE_NONE => Ok(Resumed::HostYielded(values)),
            _ => Err(Fault::Malformed),
        }
    }
}
