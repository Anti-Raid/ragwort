use super::Export;

/// The prefix of an export says who calls it: a host calls `gch_` and `gc_` exports. One that no host calls has the prefix `gcc_`.
#[test]
fn a_host_calls_the_exports_with_its_prefixes() {
    let reference = include_str!("../../../../../docs/split/host/exports.md");
    let (mut rows, mut shared) = (Vec::new(), Vec::new());
    for line in reference.lines() {
        let Some((name, _)) = line.strip_prefix("| `").and_then(|row| row.split_once('`')) else { continue };
        rows.push(name);
        if name.starts_with("gc_") {
            shared.push(name);
        }
    }
    let mut called = Vec::new();
    for export in Export::ALL {
        let name = export.name();
        assert!(name.starts_with("gch_") || name.starts_with("gc_"), "{name}");
        assert!(rows.contains(&name), "{name} has no row in the host's reference");
        called.push(name);
    }
    for name in shared {
        assert!(called.contains(&name), "no host calls {name}");
    }
}
