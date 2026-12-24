//! The finalizers of a coroutine: the procedures that `co/finally` adds, which the program that resumed or closed the coroutine
//! calls once it has ended. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.17.
//!
//! They run as the thunks of winders do, as steps of a jump. The jump holds the finalizers that have not run yet, their arguments,
//! and what the resume or the close does after the last one. Each step makes a new jump, so a continuation that a finalizer
//! captured can be thrown to more than once.

use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::Symbols;

use super::*;

/// How a coroutine ended.
#[derive(Clone, Copy)]
pub(super) enum Ended<'gc> {
    /// Its body returned `value`: one value, or `VALUES` with the values in the list `list`.
    Finished { value: Value<'gc>, list: Value<'gc> },
    /// Nothing in it caught this raised value.
    Error(Value<'gc>),
    /// `co/close` or `co/reset` ended it, and returns `returned`.
    Cancelled { returned: Value<'gc> },
}

/// What a jump through finalizers does next.
pub(super) enum Finalizing<'gc> {
    /// Returns the window's `value` into the record at this byte offset.
    At(i32),
    /// Goes on as this raise.
    GoesOn(Gc<'gc, WasmJump>),
}

/// Implements `(co/finally co finalizer)`. A coroutine that has ended or is being closed, and the main one, raise `not-pending`.
pub fn coroutine_finally(co: u64, finalizer: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.add_finalizer(mc, Value::from_bits(co), Value::from_bits(finalizer)));
        report(result)
    })
}

impl Runtime {
    /// Returns whether the running coroutine has finalizers.
    pub(crate) fn has_finalizers(&mut self) -> bool {
        let Runtime { arena, stacks, .. } = self;
        arena.mutate(|mc| {
            let co = Value::from_bits(stacks.current).downcast::<WasmCoroutine>(mc);
            co.is_some_and(|co| co.finalizers(mc) != Value::NULL)
        })
    }

    /// Ends the running coroutine, whose body returned `value`, as `gc_coroutine_finish` does, and calls its finalizers.
    pub(crate) fn finish_finalized(&mut self, value: u64) -> i32 {
        let mut list = Value::NULL.to_bits();
        if value == Value::VALUES.to_bits() {
            list = match self.listed_values() {
                Ok(list) => list,
                Err(status) => return report(Err(status)),
            };
        }
        let Runtime { arena, stacks, .. } = self;
        let result = arena.mutate(|mc| {
            let co = Value::from_bits(stacks.current).downcast::<WasmCoroutine>(mc).ok_or(ERR_INVALID_ARG)?;
            let ended = Ended::Finished { value: Value::from_bits(value), list: Value::from_bits(list) };
            let finalize = Stacks::take_finalizers(mc, co, ended)?.ok_or(ERR_INVALID_ARG)?;
            stacks.leave(mc, CORO_DEAD)?;
            stacks.jump(mc, finalize)
        });
        report(result)
    }
}

impl Stacks {
    fn add_finalizer<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, finalizer: Value<'gc>) -> Result<i32, i32> {
        let made = co.downcast::<WasmCoroutine>(mc).filter(|_| Kind::of_in(finalizer, &KINDS) == Kind::Procedure);
        let Some(made) = made else {
            let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
            return self.jump(mc, jump);
        };
        let ended = matches!(made.state(mc), CORO_CLOSING | CORO_DEAD | CORO_FAILED);
        if ended || co.to_bits() == self.main_coro {
            let jump = make_raise(mc, fault_condition(mc, Fault::NotPending)?)?;
            return self.jump(mc, jump);
        }
        note_allocated(MADE);
        let finalizers = Pairs::new(mc).cons(finalizer, made.finalizers(mc)).map_err(code)?;
        made.set_finalizers(mc, finalizers.value(mc));
        self.window.value.set(Value::VOID.to_bits());
        i32::try_from(self.window.frame.get()).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Takes the finalizers of `co`, which ends as `ended` says, and returns the jump that calls them. Returns `None` if it has
    /// none.
    pub(super) fn take_finalizers<'gc>(
        mc: &Mutation<'gc>,
        co: Gc<'gc, WasmCoroutine>,
        ended: Ended<'gc>,
    ) -> Result<Option<Gc<'gc, WasmJump>>, i32> {
        let finalizers = co.finalizers(mc);
        if finalizers == Value::NULL {
            return Ok(None);
        }
        note_allocated(2 * MADE);
        let pairs = Pairs::new(mc);
        let (name, rest, kind, delivered) = match ended {
            Ended::Finished { value: Value::VALUES, list } => ("finished", list, JumpKind::Finalize, Value::VALUES),
            Ended::Finished { value, .. } => ("finished", pairs.list(&[value]).map_err(code)?, JumpKind::Finalize, value),
            Ended::Error(raised) => ("error", pairs.list(&[raised]).map_err(code)?, JumpKind::FinalizeRaise, raised),
            Ended::Cancelled { returned } => ("cancelled", Value::NULL, JumpKind::Finalize, returned),
        };
        let arguments = pairs.cons(Self::name(mc, name)?, rest).map_err(code)?;
        let jump = make_jump(mc, kind, finalizers, delivered, arguments.value(mc))?;
        co.set_finalizers(mc, Value::NULL);
        Ok(Some(jump))
    }

    /// Puts the finalizers of `inner`, which `co` resumed and which ends with it, before those of `co`. They get `'cancelled`,
    /// however `co` ends.
    pub(super) fn adopt_finalizers<'gc>(
        mc: &Mutation<'gc>,
        co: Gc<'gc, WasmCoroutine>,
        inner: Gc<'gc, WasmCoroutine>,
    ) -> Result<(), i32> {
        let finalizers = inner.finalizers(mc);
        if finalizers == Value::NULL {
            return Ok(());
        }
        let pairs = Pairs::new(mc);
        let arguments = pairs.list(&[Self::name(mc, "cancelled")?]).map_err(code)?;
        let mut items = ScratchVec::new(mc);
        for finalizer in pairs.elements(finalizers) {
            mc.spend_work(1).map_err(code)?;
            // `inner` was being closed itself, and adopted this one.
            let mut item = finalizer;
            if Pair::of(finalizer).is_none() {
                item = pairs.cons(finalizer, arguments).map_err(code)?.value(mc);
            }
            items.push(item).map_err(code)?;
        }
        note_allocated(items.len() * 2 * MADE);
        let adopted = pairs.list_with_tail(items.iter().copied(), co.finalizers(mc)).map_err(code)?;
        co.set_finalizers(mc, adopted);
        inner.set_finalizers(mc, Value::NULL);
        Ok(())
    }

    fn name<'gc>(mc: &Mutation<'gc>, name: &str) -> Result<Value<'gc>, i32> {
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        Ok(symbols.intern_str(&Strings::new(mc), name).map_err(code)?.value(mc))
    }

    /// Goes on with `jump`, a [`JumpKind::Finalize`] or [`JumpKind::FinalizeRaise`]: calls the next finalizer, or does what comes
    /// after the last one.
    pub(super) fn finalize<'gc>(&mut self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>) -> Result<Finalizing<'gc>, i32> {
        let delivered = jump.delivered(mc);
        let raises = jump.kind(mc) == JumpKind::FinalizeRaise as u32;
        if let Some(finalizers) = Pair::of(jump.target(mc)) {
            let kind = if raises {
                JumpKind::FinalizeRaise
            } else {
                JumpKind::Finalize
            };
            let next = make_jump(mc, kind, finalizers.tail(mc), delivered, jump.list(mc))?;
            next.set_trace(mc, jump.trace(mc));
            let mut thunk = finalizers.head(mc);
            let mut arguments = jump.list(mc);
            if let Some(adopted) = Pair::of(thunk) {
                thunk = adopted.head(mc);
                arguments = adopted.tail(mc);
            }
            let winders = Value::from_bits(self.window.winders.get());
            let at = self.run_thunk(mc, next, Step { thunk, arguments, during: winders, after: winders })?;
            return Ok(Finalizing::At(at));
        }
        if raises {
            let raise = make_raise(mc, delivered)?;
            raise.set_trace(mc, jump.trace(mc));
            return Ok(Finalizing::GoesOn(raise));
        }
        self.window.value.set(delivered.to_bits());
        if delivered == Value::VALUES {
            let arguments = Pair::of(jump.list(mc)).ok_or(ERR_TYPE)?;
            self.put_list(mc, arguments.tail(mc))?;
        }
        let at = i32::try_from(self.window.frame.get()).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        Ok(Finalizing::At(at))
    }
}
