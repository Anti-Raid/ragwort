//! Appends this build's index of intrinsics to the runtime module as its `ragwort.intrinsics` custom section, so an
//! offline compiler can read it without running the runtime. `scripts/build-wasm-gc.sh` runs it on the asset.
//!
//! Usage: `ragwort-intrinsics-section <in.wasm> <out.wasm>`.

use std::process::ExitCode;

use ragwort_common_intrinsics::intrinsic_index::{self, IntrinsicIndex};

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().collect();
    let [_, input, output] = arguments.as_slice() else {
        eprintln!("usage: ragwort-intrinsics-section <in.wasm> <out.wasm>");
        return ExitCode::FAILURE;
    };
    let mut module = match std::fs::read(input) {
        Ok(module) => module,
        Err(error) => {
            eprintln!("{input}: {error}");
            return ExitCode::FAILURE;
        }
    };
    if IntrinsicIndex::from_module(&module).is_some() {
        eprintln!("{input}: already has a {} section", intrinsic_index::SECTION);
        return ExitCode::FAILURE;
    }
    append_custom_section(&mut module, intrinsic_index::SECTION, &ragwort_common_intrinsics::index().to_bytes());
    if let Err(error) = std::fs::write(output, module) {
        eprintln!("{output}: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

/// Appends `content` to a Wasm module as a custom section named `name`.
fn append_custom_section(module: &mut Vec<u8>, name: &str, content: &[u8]) {
    let mut section = Vec::new();
    write_leb(&mut section, name.len() as u32);
    section.extend(name.as_bytes());
    section.extend(content);
    module.push(0);
    write_leb(module, section.len() as u32);
    module.extend(section);
}

fn write_leb(bytes: &mut Vec<u8>, mut value: u32) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        if value == 0 {
            bytes.push(byte);
            return;
        }
        bytes.push(byte | 0x80);
    }
}
