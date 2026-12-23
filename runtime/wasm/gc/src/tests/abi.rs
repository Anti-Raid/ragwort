//! The export reference in `docs/wasm-abi/exports.md` against the exports that `abi.rs` declares.

use super::*;

/// Every export has exactly one row in the tables of the reference, and every row names an export.
#[test]
fn the_export_reference_has_one_row_for_each_export() {
    let reference = include_str!("../../../../../docs/wasm-abi/exports.md");
    let mut rows = Vec::new();
    for line in reference.lines() {
        let Some(row) = line.strip_prefix("| `") else { continue };
        if !row.starts_with("gc_") && !row.starts_with("gch_") {
            continue;
        }
        let (name, cells) = row.split_once("` | ").expect("the name is a cell of its own");
        let (_, cells) = cells.split_once("` | ").expect("the signature is a cell of its own");
        let (caller, _) = cells.split_once(" | ").expect("the caller is a cell of its own");
        assert!(["host", "host (optional)", "compiled code", "both"].contains(&caller), "{name} is called by {caller:?}");
        rows.push(name.to_string());
    }
    let mut exports = Vec::new();
    for group in EXPORTS {
        for export in group {
            exports.push(export.name.to_string());
        }
    }
    rows.sort();
    exports.sort();
    assert_eq!(rows, exports);
}
