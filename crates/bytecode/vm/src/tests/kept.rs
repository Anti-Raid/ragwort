//! A typed handle keeps a string past the host call that made it, across steps and a collection, without copying it.

use std::any::Any;
use std::cell::RefCell;

use ragwort_common_types::string::{Strings, from_str};

use super::*;
use crate::host::{AsStr, HostCx, Kept, host_call};

thread_local! {
    /// The string that `keep-text` kept, as a `Kept<C::Handle, AsStr>` of the back end that ran it.
    static KEPT: RefCell<Option<Box<dyn Any>>> = const { RefCell::new(None) };
}

#[host_call(crate = crate::host, name = "keep-text")]
fn keep_text<'gc, C: HostCx<'gc>>(cx: &mut C, text: C::Str) -> Result<(), Fault> {
    let kept = cx.handle(text)?;
    KEPT.with(|slot| *slot.borrow_mut() = Some(Box::new(kept)));
    Ok(())
}

/// Returns the kept string after checking its length and text.
#[host_call(crate = crate::host, name = "kept-text")]
fn kept_text<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Str, Fault> {
    let kept = KEPT.with(|slot| slot.borrow_mut().take()).ok_or(Fault::NotPending)?;
    let kept = kept.downcast::<Kept<C::Handle, AsStr>>().map_err(|_| Fault::WrongType)?;
    let text = cx.handle_value(&kept)?;
    assert_eq!(cx.str_len(text)?, 16);
    assert_eq!(cx.str_text(text)?, "kept, not copied");
    Ok(text)
}

#[derive(HostLibrary)]
#[host_library(crate = crate::host)]
enum Keeping {
    #[host(KeepText)] Keep,
    #[host(KeptText)] Kept,
}

static KEEPING: [HostLib; 1] = [HostLib::of::<Keeping>()];

/// Runs `code` with the [`Keeping`] library to its end, in one step.
fn run_keeping<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Result<Outcome<'gc>, Fault> {
    let mut machine = Machine::start(mc, MIN_SEGMENT, closure(mc, code), &[])?;
    machine.set_hosts(&KEEPING);
    to_end(mc, &mut machine)
}

#[test]
fn a_kept_string_comes_back_as_the_same_string() {
    KEPT.with(|slot| *slot.borrow_mut() = None);
    let mut arena = Arena::new(1 << 24, 1);
    arena.mutate(|mc| {
        let text = from_str(&Strings::new(mc), "kept, not copied").unwrap().value();
        mc.set_root(0, text);
        let keep = [Op::LoadConst { dst: 2, index: 0 }, Op::TailCallHost { base: 2, args: 1, host: Keeping::Keep as u16 }];
        let code = module(mc, &[text], &[(0, &[], &keep)])[0];
        assert_eq!(run_keeping(mc, code), Ok(Outcome::Done(Value::VOID)));
    });
    arena.collect();
    arena.mutate(|mc| {
        let kept = [Op::TailCallHost { base: 2, args: 0, host: Keeping::Kept as u16 }];
        let code = module(mc, &[], &[(0, &[], &kept)])[0];
        // The same object comes back, so nothing copied it.
        assert_eq!(run_keeping(mc, code), Ok(Outcome::Done(mc.root(0))));
    });
}
