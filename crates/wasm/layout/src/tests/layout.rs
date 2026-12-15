use super::*;

use ragwort_common_core::kind::Kind;

#[test]
fn the_runtime_kinds_name_its_procedures_and_coroutines() {
    assert_eq!(kind_of_type_in(ObjectLayout::of::<objects::WasmClosure>().number, &KINDS), Kind::Procedure);
    assert_eq!(kind_of_type_in(ObjectLayout::of::<objects::WasmContinuation>().number, &KINDS), Kind::Procedure);
    assert_eq!(kind_of_type_in(ObjectLayout::of::<objects::WasmCoroutine>().number, &KINDS), Kind::Coroutine);
    assert_eq!(kind_of_type_in(PAIR.number, &KINDS), Kind::Pair);
}

#[test]
fn the_stamp_is_the_hash_of_the_facts_and_covers_each_one() {
    let facts = facts();
    assert_eq!(stamp(), hash(&stamp_bytes(&facts)));
    for position in 0..facts.len() {
        let mut changed = facts.clone();
        changed[position].value ^= 1;
        assert_ne!(hash(&stamp_bytes(&changed)), stamp(), "the value of {}", facts[position].name);
        let mut renamed = facts.clone();
        renamed[position].name.push('_');
        assert_ne!(hash(&stamp_bytes(&renamed)), stamp(), "the name of {}", facts[position].name);
    }
    let intrinsics = i128::from(ragwort_common_intrinsics::index().hash());
    assert!(facts.iter().any(|fact| fact.name == "intrinsics" && fact.value == intrinsics));
}

#[test]
fn every_fact_has_its_own_name() {
    let facts = facts();
    for (position, fact) in facts.iter().enumerate() {
        assert!(!fact.name.is_empty() && !fact.name.contains(['"', '\\']), "{fact:?}");
        assert!(fact.name != "format" && fact.name != "stamp", "{fact:?}");
        for other in &facts[position + 1..] {
            assert_ne!(fact.name, other.name);
        }
    }
}

#[test]
fn the_json_has_the_format_the_stamp_and_every_fact_in_order() {
    let json = layout_json();
    let mut lines = json.lines();
    assert_eq!(lines.next(), Some("{"));
    assert_eq!(lines.next(), Some(format!("  \"format\": {JSON_FORMAT},").as_str()));
    assert_eq!(lines.next(), Some(format!("  \"stamp\": \"{:#018x}\",", stamp()).as_str()));
    let facts = facts();
    for (position, fact) in facts.iter().enumerate() {
        let comma = if position + 1 < facts.len() {
            ","
        } else {
            ""
        };
        let line = lines.next().expect("a line per fact");
        let small = format!("  \"{}\": {}{comma}", fact.name, fact.value);
        let large = format!("  \"{}\": \"{:#018x}\"{comma}", fact.name, fact.value as u64);
        assert!(line == small || line == large, "{line}");
        // Values past 2^53 lose bits in JavaScript, so they are strings.
        assert_eq!(line == small, fact.value.unsigned_abs() < 1 << 53, "{line}");
    }
    assert_eq!(lines.next(), Some("}"));
    assert_eq!(lines.next(), None);
}
