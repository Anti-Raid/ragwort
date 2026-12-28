//! What the runtime relies on when it asks the host to link a module.

use std::rc::Rc;

use ragwort_wasm_engine::layout::STATUS_NOT_INITIALIZED;
use ragwort_wasm_engine::{Access, Engine, HostCallbacks};
use ragwort_wasm_wasmtime::Wasmtime;

use super::support::{runtime, shared};
use crate::host::base::{Addresses, Export, records};
use crate::host::{Code, HostFunctions};

const HEAP: u32 = 4 << 20;
/// How many root slots the runtime starts with.
const ROOTS: u32 = 64;

/// Instantiates the runtime with `code`, without starting it.
fn instance(code: &Rc<Code<Wasmtime>>) -> <Wasmtime as Engine>::Instance {
    let (engine, module) = shared();
    let callbacks: Rc<Code<Wasmtime>> = Rc::clone(code);
    engine.instantiate(module, callbacks).expect("the runtime is instantiated")
}

#[test]
fn modules_go_above_the_functions_of_the_runtime() {
    let code = Rc::new(Code::new(HostFunctions::new()));
    let mut instance = instance(&code);
    let own = Wasmtime::table_size(&Wasmtime::cx(&mut instance)).expect("the runtime has a table");
    assert!(own > 0);

    let mut results = [0];
    instance.call(Export::Init, &[u64::from(HEAP), u64::from(ROOTS), 1], &mut results).expect("the arena starts");
    let addresses = Addresses::read(&mut instance).expect("the runtime has started");
    code.start(&mut Wasmtime::cx(&mut instance), addresses).expect("the code starts");
    assert_eq!(code.state().linked().take_slots(1).expect("the table has room"), own);
}

/// The runtime takes every other result for a table slot.
#[test]
fn a_module_that_cannot_be_linked_gives_a_negative_status() {
    let code = Rc::new(Code::new(HostFunctions::new()));
    let mut instance = instance(&code);
    let linked = code.host_link(&mut Wasmtime::cx(&mut instance), 0, 0);
    assert_eq!(linked, -STATUS_NOT_INITIALIZED);
}

#[test]
fn each_runtime_hashes_with_a_seed_of_its_own() {
    let mut seeds = Vec::new();
    for _ in 0..3 {
        let mut runtime = runtime(HEAP);
        let mut host = runtime.host().expect("the runtime works");
        let address = host.base_mut().call(Export::HintEpochAddr, &[]).expect("the address") as u32;
        seeds.push(host.base().view_record_at::<records::TableReads>(address).expect("the record").seed());
    }
    assert!(seeds[0] != seeds[1] && seeds[1] != seeds[2] && seeds[0] != seeds[2], "{seeds:?}");
}
