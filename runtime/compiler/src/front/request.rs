//! VM runtime requests that alter control flow, invoke procedures, or manipulate continuations,
//! requiring execution by the outer VM loop. A request reads argument registers from the caller's
//! frame, reifies the return continuation onto the chain, and executes. Dynamic state queries that only inspect task state without modifying continuations (such
//! as `mark-value`) are handled directly by the inner loop as
//! [machine operations](crate::front::MachineOp).
//!
//! Requests implement control operations (marks and continuations modeled after
//! Racket), exception handling, `dynamic-wind` unwind/rewind trampolines, and coroutine resumption and
//! yielding.

use ragwort_common_core::ExpectedArity;
use ragwort_common_types::Named;

#[repr(u16)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Named)]
pub enum Request {
    /// `(apply f x ... list)`: invokes `f` with positional arguments `x ...` followed by the unpacked
    /// elements of `list`. Elements are bound to fixed parameters with any remaining elements collected
    /// into a rest list. Executed directly as a call in the inner loop when arguments are already laid out
    /// in registers.
    #[name("apply")] Apply,
    /// `(receive consumer producer arg ...)`: calls `producer` with `arg ...`, then calls `consumer`
    /// with the values it returned. The compiler emits the call itself. The request itself runs only when its
    /// arguments are spread from a list.
    #[name("receive")] Receive,
    /// `(collect producer arg ...)`: calls `producer` with `arg ...` and returns the values it
    /// returned as one list. The compiler emits the call itself, as it does for `receive`.
    #[name("collect")] Collect,
    /// `(take-values count producer arg ...)`: calls `producer` with `arg ...` and takes exactly `count` values from it. Only
    /// the compiler makes it, as the value of a hidden variable, and `Prim::Taken` reads each value. It never runs
    /// as a request.
    #[name("take-values")] Take,
    /// `(with-mark key value f arg ...)`: invokes `f` with arguments `arg ...`, attaching a continuation
    /// mark pairing `key` with `value` to the call's continuation. In tail position, replaces any existing
    /// mark for `key` in the current frame to preserve constant stack space.
    #[name("with-mark")] WithMark,
    /// `(call/cc f)`: captures the escape continuation up to the base of the running task and calls `(f
    /// k)`. Invoking `k` replaces the current continuation up to the base of the running task after executing
    /// intervening `after` and `before` winders.
    #[name("call/cc")] CallCc,
    /// `(call/ec f)`: calls `(f k)` with escape continuation `k`, as in Racket. Calling `k` returns its arguments from `call/ec`,
    /// after the `after` winders in between run. `k` can be called only until `call/ec` returns. A later call fails with
    /// [`Fault::ContinuationUsed`](ragwort_common_core::Fault::ContinuationUsed). `call/ec` pushes a prompt with a tag of its own, and calling `k` aborts to it, so no frames are
    /// saved for `k`.
    #[name("call/ec")] CallEc,
    /// `(raise obj)`: raises `obj`. The innermost guard catches it. If no guard does, executes all dynamic-wind `after` thunks;
    /// for coroutines, fails the coroutine and reraises in its resumer; for the root task, ends the run with the raised value.
    #[name("raise")] Raise,
    /// `(co/resume co arg ...)`: resumes pending coroutine `co` until it yields, finishes, or raises an
    /// unhandled exception. Passes `arg ...` to initialize the coroutine procedure or as the return values
    /// of its suspended `co/yield`. Returns the yielded or returned values; if the coroutine fails,
    /// reraises the unhandled condition at the call site.
    #[name("co/resume")] Resume,
    /// `(co/resume-list co arg ...)`: resumes `co` as [`Request::Resume`] does, and returns the values as one list. Only the
    /// compiler makes it.
    #[name("co/resume-list")] ResumeList,
    /// `(co/yield v ...)`: suspends the active coroutine and returns values `v ...` from the enclosing
    /// `co/resume`. If invoked in the root task, raises an error. When resumed, returns the arguments passed to
    /// `co/resume`.
    #[name("co/yield")] Yield,
    /// `(co/yield-to tag v)`: suspends the active coroutine and those around it, up to the nearest one that catches `tag`. Its
    /// `co/resume` returns a resumption, `tag` and `v`. `co/resume` of the resumption goes on here and returns its other arguments. A
    /// resumption works once. Raises `unhandled-effect` if no coroutine catches `tag`.
    #[name("co/yield-to")] YieldTo,
    /// `(co/resume-error co obj)`: resumes pending coroutine `co` by raising `obj` inside it, at the
    /// `co/yield` it is suspended in. If the coroutine catches `obj`, this returns as `co/resume` does.
    /// If it does not, the coroutine fails and `obj` is raised at the call site. A coroutine that has
    /// not started fails without running its body.
    #[name("co/resume-error")] ResumeError,
    /// `(co/close co)`: ends suspended coroutine `co` without running the rest of its body. The `after`
    /// thunks of the `dynamic-wind` calls it is suspended in run first, innermost first. Returns void.
    /// A coroutine that is already dead or failed is left as it is. An `after` thunk that raises with
    /// no handler fails the coroutine, and the value is raised at the call site. `co/yield` fails
    /// while a coroutine is being closed.
    #[name("co/close")] Close,
    /// `(co/reset co thunk)`: closes `co` as `co/close` does, then makes it pending again with
    /// procedure `thunk` as its body. Returns `co`. If an `after` thunk raises with no handler, the
    /// value is raised at the call site, and `co` is still made pending with the new body.
    #[name("co/reset")] Reset,
    /// `(co/finally co f)`: makes `f` a finalizer of coroutine `co`: whoever resumes or closes `co` calls it once `co` has
    /// ended, before the resume or the close returns. It gets `'finished` and the returned values, `'error` and the raised
    /// value, or `'cancelled` for a coroutine that `co/close` or `co/reset` ended. The finalizer added last runs first. One that
    /// raises replaces the outcome, and the others do not run. Returns void. Fails for a coroutine that has ended or is being
    /// closed, and for the main one.
    #[name("co/finally")] Finally,
    /// `(debug-info [co] level options)` or `(debug-info procedure options)`: returns what a level of a task's stack runs, or
    /// what a procedure is, one value for each letter of `options`, as Luau's `debug.info` does. The module `debug` describes the levels.
    #[name("debug-info")] DebugInfo,
    /// `(debug-traceback [co] [message [level]])`: returns a string with one line for each level of a task's stack, as Luau's
    /// `debug.traceback` does. The module `debug` describes the levels.
    #[name("debug-traceback")] DebugTraceback,
    /// `(raise-again obj trace)`: raises `obj` as [`Request::Raise`] does, with the calls that
    /// [`MachineOp::CaughtTrace`](crate::front::MachineOp::CaughtTrace) gave when a guard caught it. Only the compiler makes it, so a program
    /// cannot make up calls.
    #[name("raise-again")] RaiseAgain,
}

impl Request {
    /// Returns the expected argument arity of this request.
    pub fn expected_arity(self) -> ExpectedArity {
        use ExpectedArity::*;
        match self {
            Request::Apply | Request::Receive | Request::Take => AtLeast(2),
            Request::WithMark => AtLeast(3),
            Request::YieldTo | Request::ResumeError | Request::Reset | Request::Finally | Request::RaiseAgain => Exactly(2),
            Request::CallCc | Request::CallEc | Request::Raise | Request::Close => Exactly(1),
            Request::Resume | Request::ResumeList | Request::Collect => AtLeast(1),
            Request::Yield => AtLeast(0),
            Request::DebugInfo => Range { min: 2, max: 3 },
            Request::DebugTraceback => Range { min: 0, max: 3 },
        }
    }

    /// Returns whether the request captures a continuation: `call/cc` or `call/ec`.
    #[inline]
    pub fn captures_continuation(self) -> bool {
        matches!(self, Request::CallCc | Request::CallEc)
    }

    /// Returns whether the request accepts `args` arguments; bytecode supplying any other argument count
    /// is malformed.
    #[inline]
    pub fn takes(self, args: usize) -> bool {
        self.expected_arity().takes(args)
    }

    /// Returns whether the request returns all values of what it runs as one list.
    #[inline]
    pub fn makes_list(self) -> bool {
        matches!(self, Request::Collect | Request::ResumeList)
    }

    /// Returns whether `rg/intr/apply` can name the request. Only requests whose procedures take a rest list need a spread form.
    /// The others are spread with `apply` of their procedure, so backends need no spread path for them.
    #[inline]
    pub fn spreads(self) -> bool {
        matches!(self, Request::Resume | Request::ResumeList | Request::Yield)
    }

    /// Returns the number of leading operands the request reads itself. The operands after them are passed on to a procedure or returned.
    #[inline]
    pub fn fixed(self) -> usize {
        match self {
            Request::Yield | Request::DebugInfo | Request::DebugTraceback => 0,
            Request::Apply
            | Request::Collect
            | Request::CallCc
            | Request::CallEc
            | Request::Raise
            | Request::Resume
            | Request::ResumeList
            | Request::Close => 1,
            Request::Receive | Request::Take | Request::YieldTo | Request::ResumeError | Request::Reset | Request::Finally | Request::RaiseAgain => 2,
            Request::WithMark => 3,
        }
    }
}
