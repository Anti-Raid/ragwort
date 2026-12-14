//! VM runtime requests that alter control flow, invoke procedures, or manipulate continuations,
//! requiring execution by the outer VM loop. A request reads argument registers from the caller's
//! frame, reifies the return continuation onto the chain, and executes, producing a `ragwort_bytecode_vm::machine::Then`
//! directive. Dynamic state queries that only inspect task state without modifying continuations (such
//! as `mark-value`) are handled directly by the inner loop as
//! [machine operations](crate::MachineOp).
//!
//! Requests implement delimited control operations (prompts, marks, and continuations modeled after
//! Racket), exception handling, `dynamic-wind` unwind/rewind trampolines, and coroutine resumption and
//! yielding. The default prompt tag handler is provided by the prelude.

use ragwort_common_types::{Wire, named};


named! {
    #[repr(u16)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
    pub enum Request {
        /// `(apply f x ... list)`: invokes `f` with positional arguments `x ...` followed by the unpacked
        /// elements of `list`. Elements are bound to fixed parameters with any remaining elements collected
        /// into a rest list. Executed directly as a call in the inner loop when arguments are already laid out
        /// in registers.
        Apply = "apply",
        /// `(receive consumer producer arg ...)`: calls `producer` with `arg ...`, then calls `consumer`
        /// with the values it returned. The compiler emits a call followed by
        /// `ragwort_bytecode_core::Op::CallReceived` for it. The request itself runs only when its
        /// arguments are spread from a list.
        Receive = "receive",
        /// `(collect producer arg ...)`: calls `producer` with `arg ...` and returns the values it
        /// returned as one list. The compiler emits a call followed by
        /// `ragwort_bytecode_core::Op::LoadValues` for it, as it does for `receive`.
        Collect = "collect",
        /// `(take-values count producer arg ...)`: calls `producer` with `arg ...` and takes exactly `count` values from it. Only
        /// the compiler makes it, as the value of a hidden variable, and `Intrinsic::Taken` reads each value. It never runs
        /// as a request: the compiler emits a call followed by `ragwort_bytecode_core::Op::TakeValues`.
        Take = "take-values",
        /// `(with-mark key value f arg ...)`: invokes `f` with arguments `arg ...`, attaching a continuation
        /// mark pairing `key` with `value` to the call's continuation. In tail position, replaces any existing
        /// mark for `key` in the current frame to preserve constant stack space.
        WithMark = "with-mark",
        /// `(call-with-prompt tag handler f arg ...)`: evaluates `(f arg ...)` delimited by a continuation
        /// prompt for `tag`. Aborting to `tag` removes the delimited continuation and invokes `handler` in its
        /// place.
        CallWithPrompt = "call-with-prompt",
        /// `(abort tag value ...)`: unwinds `after` winders up to the nearest prompt matching `tag`, discards
        /// the delimited continuation and the prompt, and invokes the prompt's handler with `value ...`
        /// (implementing `abort-current-continuation`).
        Abort = "abort",
        /// `(capture tag f)`: captures the delimited continuation up to the nearest prompt matching `tag` and
        /// invokes `f` with it as a composable continuation procedure, which when called reinstates the
        /// captured frames atop the caller's continuation.
        Capture = "capture",
        /// `(compose k v ...)`: composes continuation `k` directly onto the current continuation and delivers
        /// values `v ...` to it, bypassing the `before` winders normally executed when invoking `k` as a
        /// procedure.
        ComposeContinuation = "compose-continuation",
        /// `(call/cc f)`: captures the escape continuation up to the nearest default prompt and calls `(f
        /// k)`. Invoking `k` replaces the current continuation up to the default prompt after executing
        /// intervening `after` and `before` winders.
        CallCc = "call/cc",
        /// `(call/ec f)`: calls `(f k)` with escape continuation `k`, as in Racket. Calling `k` returns its arguments from `call/ec`,
        /// after the `after` winders in between run. `k` can be called only until `call/ec` returns. A later call fails with
        /// [`Fault::ContinuationUsed`](crate::Fault::ContinuationUsed). `call/ec` pushes a prompt with a tag of its own, and calling `k` aborts to it, so no frames are
        /// saved for `k`.
        CallEc = "call/ec",
        /// `(call/1cc f)`: calls `(f k)` with one-shot continuation `k`, as in Chez Scheme. `k` behaves as a continuation from `call/cc`,
        /// but it can be used once: by calling it, or by returning from `f`. Using it again fails with [`Fault::ContinuationUsed`](crate::Fault::ContinuationUsed). Its
        /// frames are taken back in place, never copied. A continuation captured later by `call/cc` makes `k` a multi-shot continuation.
        /// A call with no frames of its own, as in tail position at the bottom of the stack, gives `k` of kind `prompts::ONCE`. Then
        /// only a second call of `k` fails, not a call after a return.
        CallOneShot = "call/1cc",
        /// `(raise obj)`: raises `obj`. The innermost guard catches it. If no guard does, executes all dynamic-wind `after` thunks;
        /// for coroutines, fails the coroutine and reraises in its resumer; for the root task, terminates with
        /// `ragwort_bytecode_vm::Outcome::Raised`.
        Raise = "raise",
        /// `(co/resume co arg ...)`: resumes pending coroutine `co` until it yields, finishes, or raises an
        /// unhandled exception. Passes `arg ...` to initialize the coroutine procedure or as the return values
        /// of its suspended `co/yield`. Returns the yielded or returned values; if the coroutine fails,
        /// reraises the unhandled condition at the call site.
        Resume = "co/resume",
        /// `(co/yield v ...)`: suspends the active coroutine and returns values `v ...` from the enclosing
        /// `co/resume`. If invoked in the root task, terminates execution with
        /// `ragwort_bytecode_vm::Outcome::Yielded`. When resumed, returns the arguments passed to
        /// `co/resume`.
        Yield = "co/yield",
        /// `(co/resume-error co obj)`: resumes pending coroutine `co` by raising `obj` inside it, at the
        /// `co/yield` it is suspended in. If the coroutine catches `obj`, this returns as `co/resume` does.
        /// If it does not, the coroutine fails and `obj` is raised at the call site. A coroutine that has
        /// not started fails without running its body.
        ResumeError = "co/resume-error",
        /// `(co/close co)`: ends suspended coroutine `co` without running the rest of its body. The `after`
        /// thunks of the `dynamic-wind` calls it is suspended in run first, innermost first. Returns void.
        /// A coroutine that is already dead or failed is left as it is. An `after` thunk that raises with
        /// no handler fails the coroutine, and the value is raised at the call site. `co/yield` fails
        /// while a coroutine is being closed.
        Close = "co/close",
        /// `(co/reset co thunk)`: closes `co` as `co/close` does, then makes it pending again with
        /// procedure `thunk` as its body. Returns `co`. If an `after` thunk raises with no handler, the
        /// value is raised at the call site, and `co` is still made pending with the new body.
        Reset = "co/reset",
        /// `(keyword-apply f kws vals arg ... list)`: calls `f` with keyword arguments defined by sorted symbol
        /// list `kws` and matching value list `vals`, followed by positional arguments `arg ...` and the
        /// unpacked elements of `list`. See `ragwort_bytecode_vm::keyword`.
        KeywordApply = "keyword-apply",
        /// `(debug-info [co] level options)` or `(debug-info procedure options)`: returns what a level of a task's stack runs, or
        /// what a procedure is, one value for each letter of `options`, as Luau's `debug.info` does. The module `debug` describes the levels.
        DebugInfo = "debug-info",
        /// `(debug-traceback [co] [message [level]])`: returns a string with one line for each level of a task's stack, as Luau's
        /// `debug.traceback` does. The module `debug` describes the levels.
        DebugTraceback = "debug-traceback",
    }
}

impl Request {
    /// Returns the expected argument arity of this request.
    pub fn expected_arity(self) -> crate::ExpectedArity {
        use crate::ExpectedArity::*;
        match self {
            Request::Apply | Request::Receive | Request::Take => AtLeast(2),
            Request::WithMark | Request::CallWithPrompt => AtLeast(3),
            Request::Capture | Request::ResumeError | Request::Reset => Exactly(2),
            Request::CallCc | Request::CallEc | Request::CallOneShot | Request::Raise | Request::Close => Exactly(1),
            Request::Abort | Request::Resume | Request::ComposeContinuation | Request::Collect => AtLeast(1),
            Request::Yield => AtLeast(0),
            Request::KeywordApply => AtLeast(4),
            Request::DebugInfo => Range { min: 2, max: 3 },
            Request::DebugTraceback => Range { min: 0, max: 3 },
        }
    }

    /// Returns whether the request captures a continuation: `call/cc`, `call/ec` or `call/1cc`.
    #[inline]
    pub fn captures_continuation(self) -> bool {
        matches!(self, Request::CallCc | Request::CallEc | Request::CallOneShot)
    }

    /// Returns whether the request accepts `args` arguments; bytecode supplying any other argument count
    /// is malformed.
    #[inline]
    pub fn takes(self, args: usize) -> bool {
        self.expected_arity().takes(args)
    }

    /// Returns the number of leading operands the request reads itself. The operands after them are passed on to a procedure or returned.
    #[inline]
    pub fn fixed(self) -> usize {
        match self {
            Request::Yield | Request::DebugInfo | Request::DebugTraceback => 0,
            Request::Apply
            | Request::Collect
            | Request::Abort
            | Request::ComposeContinuation
            | Request::CallCc
            | Request::CallEc
            | Request::CallOneShot
            | Request::Raise
            | Request::Resume
            | Request::Close => 1,
            Request::Receive | Request::Take | Request::Capture | Request::ResumeError | Request::Reset => 2,
            Request::WithMark | Request::CallWithPrompt | Request::KeywordApply => 3,
        }
    }
}
