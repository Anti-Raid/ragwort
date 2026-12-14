//! Appends this build's layout descriptor and index of intrinsics to the runtime module as its `ragwort.layout` and
//! `ragwort.intrinsics` custom sections, so an offline compiler can read them without running the runtime.
//! `scripts/build-wasm-gc.sh` runs it on the asset.
//!
//! Usage: `ragwort-layout-section <in.wasm> <out.wasm>`.

use std::process::ExitCode;

use ragwort_wasm_intrinsics::intrinsic_index::{self, IntrinsicIndex};
use ragwort_vm_core::layout::{Descriptor, SECTION};

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().collect();
    let [_, input, output] = arguments.as_slice() else {
        eprintln!("usage: ragwort-layout-section <in.wasm> <out.wasm>");
        return ExitCode::FAILURE;
    };
    let mut module = match std::fs::read(input) {
        Ok(module) => module,
        Err(error) => {
            eprintln!("{input}: {error}");
            return ExitCode::FAILURE;
        }
    };
    if Descriptor::from_module(&module).is_some() {
        eprintln!("{input}: already has a {SECTION} section");
        return ExitCode::FAILURE;
    }
    if IntrinsicIndex::from_module(&module).is_some() {
        eprintln!("{input}: already has a {} section", intrinsic_index::SECTION);
        return ExitCode::FAILURE;
    }
    ragwort_wasm_intrinsics::descriptor().append_to(&mut module);
    ragwort_wasm_intrinsics::index().append_to(&mut module);
    if let Err(error) = std::fs::write(output, module) {
        eprintln!("{output}: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
