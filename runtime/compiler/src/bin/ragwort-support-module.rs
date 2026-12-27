//! Writes the module of the support functions ([`SupportModule`]). `scripts/build-wasm-gc.sh` merges it into the runtime.
//!
//! Usage: `ragwort-support-module <out.wasm>`.

use std::process::ExitCode;

use ragwort_compiler::wasm::SupportModule;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().collect();
    let [_, output] = arguments.as_slice() else {
        eprintln!("usage: ragwort-support-module <out.wasm>");
        return ExitCode::FAILURE;
    };
    if let Err(error) = std::fs::write(output, SupportModule::bytes()) {
        eprintln!("{output}: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
