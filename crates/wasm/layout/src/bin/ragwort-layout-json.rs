//! Writes this build's layout as JSON ([`ragwort_wasm_layout::layout_json`]), for a host or compiler that cannot use the
//! Rust crates. `scripts/build-wasm-gc.sh` writes it next to the asset.
//!
//! Usage: `ragwort-layout-json <out.json>`.

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().collect();
    let [_, output] = arguments.as_slice() else {
        eprintln!("usage: ragwort-layout-json <out.json>");
        return ExitCode::FAILURE;
    };
    if let Err(error) = std::fs::write(output, ragwort_wasm_layout::layout_json()) {
        eprintln!("{output}: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
