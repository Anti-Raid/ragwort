use super::*;

use crate::engine::{Engine, HostAccess, Trap};

/// An engine whose runtime answers only `gc_layout_stamp`, with `stamp`. Every other export traps.
struct FakeEngine {
    stamp: u64,
}

struct FakeInstance {
    stamp: u64,
}

impl Engine for FakeEngine {
    type Module = ();
    type Instance = FakeInstance;
    type Code = ();
    type Cx<'a> = &'a mut FakeInstance;

    fn cx(instance: &mut FakeInstance) -> &mut FakeInstance {
        instance
    }

    fn load(&self, _bytes: &[u8]) -> Result<(), EngineError> {
        Ok(())
    }

    fn load_code(_runtime: &mut &mut FakeInstance, _bytes: &[u8]) -> Result<(), EngineError> {
        Ok(())
    }

    fn link_code(_runtime: &mut &mut FakeInstance, _module: &(), _base: u32, _slots: u32) -> Result<(), EngineError> {
        Err(EngineError::Module("no compiled code".to_string()))
    }

    fn call_code(_runtime: &mut &mut FakeInstance, _code: &(), name: &str, _args: &[u64]) -> Result<u64, Trap> {
        Err(Trap::other(format!("{name} is not faked")))
    }
}

impl HostEngine for FakeEngine {
    fn instantiate(&self, _runtime: &(), _hosts: HostDispatch, _state: Rc<RefCell<HostState>>, _links: Links<Self>) -> Result<FakeInstance, EngineError> {
        Ok(FakeInstance { stamp: self.stamp })
    }
}

impl HostAccess for FakeInstance {}

impl Access for FakeInstance {
    fn memory(&self) -> Result<&[u8], Trap> {
        Err(Trap::other("no memory"))
    }

    fn memory_mut(&mut self) -> Result<&mut [u8], Trap> {
        Err(Trap::other("no memory"))
    }

    fn call(&mut self, export: Export, _args: &[u64], results: &mut [u64]) -> Result<(), Trap> {
        if export != Export::LayoutStamp {
            return Err(Trap::other(format!("{} is not faked", export.name())));
        }
        results[0] = self.stamp;
        Ok(())
    }

    fn trapped(&self) -> Option<&str> {
        None
    }
}

#[test]
fn a_runtime_with_another_stamp_is_refused_at_load() {
    let host = crate::layout::STAMP;
    let engine = FakeEngine { stamp: host ^ 1 };
    let refused = WasmRuntime::new(&engine, &[], 1 << 20, HostDispatch::NONE).err();
    assert_eq!(refused, Some(EngineError::Stamp { runtime: host ^ 1, host }));
    let message = refused.map(|error| error.to_string()).unwrap_or_default();
    assert!(message.contains("layout stamp") && message.contains("build both from one source"), "{message}");
}

#[test]
fn a_runtime_with_this_stamp_gets_past_the_check() {
    let engine = FakeEngine { stamp: crate::layout::STAMP };
    // The fake traps at `gc_init`, the first call after the check.
    let error = WasmRuntime::new(&engine, &[], 1 << 20, HostDispatch::NONE).err();
    assert_eq!(error, Some(EngineError::Trap(Trap::other("gc_init is not faked"))));
}
