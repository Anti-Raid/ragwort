//! The compiler with the VM is the bytecode back end: [`Backend`] for [`Compiler`].

use ragwort_common_front::{Backend, Ran};
use ragwort_common_types::gc::{Handle, Value};
use ragwort_bytecode_vm::{Fault, Machine, Outcome, Session};

use crate::Compiler;

impl Backend for Compiler {
    type Value<'gc> = Value<'gc>;
    type Handle = Handle;
    type Session<'s, 'gc>
        = Session<'s, 'gc>
    where
        'gc: 's;
    type Cx<'s, 'gc>
        = ragwort_bytecode_vm::VmCx<'s, 'gc>
    where
        'gc: 's;

    fn handle<'gc>(session: &mut Self::Session<'_, 'gc>, value: Self::Value<'gc>) -> Result<Self::Handle, Fault> {
        Ok(Handle::new(session.mc, value)?)
    }

    fn value<'gc>(session: &mut Self::Session<'_, 'gc>, handle: &Self::Handle) -> Result<Self::Value<'gc>, Fault> {
        // A handle of another arena is no value of this one.
        handle.get(session.mc).map_err(|_| Fault::WrongType)
    }

    fn make_coroutine<'gc>(session: &mut Self::Session<'_, 'gc>, body: Self::Value<'gc>) -> Result<Self::Value<'gc>, Fault> {
        Machine::make_coroutine(session.mc, body)
    }

    fn resume<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>, values: &[Self::Value<'gc>]) -> Result<Ran<'gc, Self>, Fault> {
        let outcome = session.machine.resume_coroutine(session.mc, coroutine, values)?;
        Ok(ran(session.machine, outcome))
    }

    fn raise_in<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>, raised: Self::Value<'gc>) -> Result<Ran<'gc, Self>, Fault> {
        let outcome = session.machine.raise_in_coroutine(session.mc, coroutine, raised)?;
        Ok(ran(session.machine, outcome))
    }

    fn run<'gc>(session: &mut Self::Session<'_, 'gc>) -> Result<Ran<'gc, Self>, Fault> {
        let outcome = session.machine.run(session.mc)?;
        Ok(ran(session.machine, outcome))
    }

    fn close<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>) -> Result<Ran<'gc, Self>, Fault> {
        let outcome = session.machine.close_coroutine(session.mc, coroutine)?;
        Ok(ran(session.machine, outcome))
    }

    fn kill<'gc>(session: &mut Self::Session<'_, 'gc>, coroutine: Self::Value<'gc>, fuel: u64) -> Result<Ran<'gc, Self>, Fault> {
        let outcome = session.machine.kill_coroutine(session.mc, coroutine, fuel)?;
        Ok(ran(session.machine, outcome))
    }

    fn fuel(session: &Self::Session<'_, '_>) -> u64 {
        session.machine.fuel()
    }

    fn set_fuel(session: &mut Self::Session<'_, '_>, fuel: u64) {
        session.machine.set_fuel(fuel);
    }
}

/// Returns how a run of `machine` that ended with `outcome` ended.
fn ran<'gc>(machine: &Machine, outcome: Outcome<'gc>) -> Ran<'gc, Compiler> {
    match outcome {
        Outcome::Done(value) => Ran::Done(value),
        Outcome::Raised(value) => Ran::Raised(value),
        Outcome::Yielded(values) => Ran::Yielded { values, host: machine.host_yielded() },
        Outcome::Paused => Ran::Paused,
    }
}
