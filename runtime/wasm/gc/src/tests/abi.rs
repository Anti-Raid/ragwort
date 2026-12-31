//! The export references in `docs/split/host/exports.md` and `docs/split/internal/exports-and-intrinsics.md`
//! against the exports that `abi.rs` declares.

use super::*;

/// Every export but those of the intrinsics has exactly one row across the host and internal export references,
/// and every row names an export. The host reference has the ones that a host calls, by their prefix.
#[test]
fn the_export_reference_has_one_row_for_each_export() {
    let host = include_str!("../../../../../docs/split/host/exports.md");
    let internal = include_str!("../../../../../docs/split/internal/exports-and-intrinsics.md");
    let mut rows = Vec::new();
    for (reference, check_need, prefixes) in [(host, true, &["gc_", "gch_"][..]), (internal, false, &["gcc_"])] {
        for line in reference.lines() {
            let Some(row) = line.strip_prefix("| `") else { continue };
            if !["gc_", "gch_", "gcc_"].iter().any(|prefix| row.starts_with(prefix)) {
                continue;
            }
            let (name, cells) = row.split_once("` | ").expect("the name is a cell of its own");
            assert!(prefixes.iter().any(|prefix| name.starts_with(prefix)), "{name} is in the wrong reference");
            let (_, cells) = cells.split_once("` | ").expect("the signature is a cell of its own");
            if check_need {
                let (need, _) = cells.split_once(" | ").expect("the need column is a cell of its own");
                assert!(["required", "required*", "optional"].contains(&need), "{name} has need {need:?}");
            }
            rows.push(name.to_string());
        }
    }
    let mut exports = Vec::new();
    for group in EXPORTS {
        for export in group {
            if !export.name.starts_with("gci_") {
                exports.push(export.name.to_string());
            }
        }
    }
    rows.sort();
    exports.sort();
    assert_eq!(rows, exports);
}

/// The table of the intrinsics has a row for each, in the order of their declarations, with the numbers of arguments it takes.
#[test]
fn the_intrinsic_reference_has_one_row_for_each_intrinsic() {
    let reference = include_str!("../../../../../docs/split/internal/exports-and-intrinsics.md");
    let mut rows = Vec::new();
    for line in reference.lines() {
        if line.starts_with("| `gci_") {
            rows.push(line.to_string());
        }
    }
    let mut expected = Vec::new();
    for intrinsic in ragwort_common_intrinsics::Intrinsic::ALL {
        let shape = ragwort_common_core::arity::Shape::of(intrinsic.def().arity);
        let (least, most) = (shape.required, shape.required + shape.optional);
        let arguments = if intrinsic.def().arity == ragwort_common_core::arity::Shape::EVEN {
            "an even number".to_string()
        } else if shape.rest {
            format!("{least} or more")
        } else if least == most {
            least.to_string()
        } else {
            format!("{least} to {most}")
        };
        expected.push(format!("| `{}` | {arguments} |", intrinsic.export()));
    }
    assert_eq!(rows, expected, "write these rows:\n{}", expected.join("\n"));
}

/// Each export of the runtime asset returns what its [`Signature`] says.
#[test]
fn every_export_returns_one_result() {
    let asset = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");
    let bytes = std::fs::read(asset).expect("the runtime asset: build it with scripts/build-wasm-gc.sh");
    // The type numbers of all functions, the imported ones first, as an export counts them.
    let (mut types, mut functions, mut exported) = (Vec::new(), Vec::new(), std::collections::HashMap::new());
    for payload in wasmparser::Parser::new(0).parse_all(&bytes) {
        match payload.expect("a wasm module") {
            wasmparser::Payload::TypeSection(section) => {
                for ty in section.into_iter_err_on_gc_types() {
                    types.push(ty.expect("a function type"));
                }
            }
            wasmparser::Payload::ImportSection(section) => {
                for import in section.into_imports() {
                    if let wasmparser::TypeRef::Func(ty) = import.expect("an import").ty {
                        functions.push(ty);
                    }
                }
            }
            wasmparser::Payload::FunctionSection(section) => {
                for ty in section {
                    functions.push(ty.expect("a function"));
                }
            }
            wasmparser::Payload::ExportSection(section) => {
                for export in section {
                    let export = export.expect("an export");
                    if export.kind == wasmparser::ExternalKind::Func {
                        exported.insert(export.name.to_string(), export.index);
                    }
                }
            }
            _ => {}
        }
    }
    for signature in EXPORTS.into_iter().flatten() {
        let index = exported[signature.name];
        let results = types[functions[index as usize] as usize].results();
        let expected = match signature.returns {
            Returns::Plain => results.len() <= 1,
            Returns::Value | Returns::Number => results == [wasmparser::ValType::I64],
        };
        assert!(expected, "{} returns {results:?}", signature.name);
    }
}
