//! Declares the most memory the wasm module may grow to, so that a runaway allocation traps inside the instance instead
//! of growing toward the 4 GiB that wasm32 allows. Exports the function table too, and lets it grow.

use std::env;

/// Region size in mebibytes when `RAGWORT_REGION_MB` is not set. It matches the types crate's default.
const REGION_MB: u64 = 64;

/// Mebibytes of Rust heap allowed past the arena when `RAGWORT_WASM_HEAP_MB` is not set.
const HEAP_MB: u64 = 64;

/// The most memory wasm32 can address, in mebibytes.
const WASM32_MB: u64 = 4096;

fn main() {
    println!("cargo:rerun-if-env-changed=RAGWORT_REGION_MB");
    println!("cargo:rerun-if-env-changed=RAGWORT_WASM_HEAP_MB");
    if env::var("CARGO_CFG_TARGET_ARCH").as_deref() != Ok("wasm32") {
        return;
    }
    let region = mebibytes("RAGWORT_REGION_MB", REGION_MB);
    let heap = mebibytes("RAGWORT_WASM_HEAP_MB", HEAP_MB);
    // An arena reserves twice its region for objects, and its page records take under a twentieth of that.
    let arena = 2 * region + (2 * region).div_ceil(20);
    let most = (arena + heap).min(WASM32_MB);
    // Whole mebibytes are whole wasm pages, as the linker requires.
    println!("cargo:rustc-link-arg-cdylib=--max-memory={}", most << 20);
    // Compiled code goes into the runtime's own table, so that the runtime can call it.
    println!("cargo:rustc-link-arg-cdylib=--export-table");
    println!("cargo:rustc-link-arg-cdylib=--growable-table");
    // The runtime limits what an arena charges for memory outside its pages by the heap that holds that memory.
    println!("cargo:rustc-env=RAGWORT_WASM_HEAP_BYTES={}", heap << 20);
}

/// Reads a size in mebibytes from `variable`, or `default` if it is unset or not a number.
fn mebibytes(variable: &str, default: u64) -> u64 {
    match env::var(variable) {
        Ok(setting) => setting.trim().parse().unwrap_or(default),
        Err(_) => default,
    }
}
