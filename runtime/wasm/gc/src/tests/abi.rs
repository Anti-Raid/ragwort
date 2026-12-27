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
