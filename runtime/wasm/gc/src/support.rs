//! The table slots of the support functions, which `ragwort-compiler` generates and `scripts/build-wasm-gc.sh` merges into this module.
//!
//! A function pointer is a slot of the function table on wasm32. Taking the address of an imported function makes the linker reserve a slot
//! for it, so no slot number is written down anywhere.

use ragwort_wasm_layout::Support;

#[cfg(target_arch = "wasm32")]
#[allow(unsafe_code)]
#[link(wasm_import_module = "support")]
// SAFETY: the names and signatures are those that `SupportModule` exports. `wasm-merge` refuses a name or a signature that does not match.
unsafe extern "C" {
    safe fn support_return_to_host(record: u32, value: u64) -> u64;
    safe fn support_raise_to_host(record: u32, value: u64) -> u64;
    safe fn support_start(record: u32, value: u64) -> u64;
    safe fn support_finish(record: u32, value: u64) -> u64;
    safe fn support_escape_exit(record: u32, value: u64) -> u64;
    safe fn support_wind(record: u32, value: u64) -> u64;
    safe fn support_apply(record: u32, value: u64) -> u64;
    safe fn support_yield_to_host(record: u32, value: u64) -> u64;
    safe fn support_host_yield_to_host(record: u32, value: u64) -> u64;
    safe fn support_next_form(record: u32, value: u64) -> u64;
    safe fn support_underflow(record: u32, value: u64) -> u64;
    safe fn support_run_forms(this: u64) -> u64;
    safe fn support_enter_resume(a: u64, b: u64) -> u64;
    safe fn support_enter_raise_in(a: u64, b: u64) -> u64;
    safe fn support_enter_close(a: u64, b: u64) -> u64;
    safe fn support_enter_call(a: u64, b: u64) -> u64;
    safe fn support_continue_run(a: u64, b: u64) -> u64;
}

/// Returns the slot of `which` in the function table.
#[cfg(target_arch = "wasm32")]
pub(crate) fn support(which: Support) -> u32 {
    let function = match which {
        Support::ReturnToHost => support_return_to_host as *const (),
        Support::RaiseToHost => support_raise_to_host as *const (),
        Support::Start => support_start as *const (),
        Support::Finish => support_finish as *const (),
        Support::EscapeExit => support_escape_exit as *const (),
        Support::Wind => support_wind as *const (),
        Support::Apply => support_apply as *const (),
        Support::YieldToHost => support_yield_to_host as *const (),
        Support::HostYieldToHost => support_host_yield_to_host as *const (),
        Support::NextForm => support_next_form as *const (),
        Support::Underflow => support_underflow as *const (),
        Support::RunForms => support_run_forms as *const (),
        Support::EnterResume => support_enter_resume as *const (),
        Support::EnterRaiseIn => support_enter_raise_in as *const (),
        Support::EnterClose => support_enter_close as *const (),
        Support::EnterCall => support_enter_call as *const (),
        Support::ContinueRun => support_continue_run as *const (),
    };
    function.addr() as u32
}

/// The slot that a native build, which has no compiled code, gives the first support function.
#[cfg(not(target_arch = "wasm32"))]
const FIRST: u32 = 100;

/// Returns the slot of `which` in the function table.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn support(which: Support) -> u32 {
    FIRST + which as u32
}

/// Returns the slot of the support function with number `which`, or 0 if there is none. The support functions call it for the records that
/// they write.
pub fn support_slot(which: u32) -> u32 {
    match Support::ALL.get(which as usize) {
        Some(which) => support(*which),
        None => 0,
    }
}
