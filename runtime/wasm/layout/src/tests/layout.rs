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
    let intrinsics = i128::from(Intrinsic::index_hash());
    assert!(facts.iter().any(|fact| fact.name == "intrinsics" && fact.value == intrinsics));
}

#[test]
fn every_fact_has_its_own_name() {
    let mut facts = facts();
    facts.extend(intrinsic_facts());
    for (position, fact) in facts.iter().enumerate() {
        assert!(!fact.name.is_empty() && !fact.name.contains(['"', '\\', ',', ':']), "{fact:?}");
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
    let mut facts = facts();
    facts.extend(intrinsic_facts());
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

/// Returns the value of the fact `name`.
fn fact(facts: &[Fact], name: &str) -> u64 {
    for fact in facts {
        if fact.name == name {
            return fact.value as u64;
        }
    }
    panic!("no fact {name}");
}

#[test]
fn the_flonum_facts_encode_and_decode_inline_flonums_as_the_runtime_does() {
    let facts = facts();
    let mask = fact(&facts, "flonum_mask");
    let rotate = fact(&facts, "flonum.rotate") as u32;
    let base = fact(&facts, "flonum.special_base");
    let step = fact(&facts, "flonum.special_step");
    let count = fact(&facts, "flonum.specials");
    let mut specials = Vec::new();
    for position in 0..count {
        specials.push(fact(&facts, &format!("flonum.special.{position}")));
    }
    let doubles = [
        0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 3.25, -1e10, 1e-70, 1e70, 1e-80, 1e80, 1e300, 5e-324, f64::INFINITY, f64::NEG_INFINITY,
        f64::NAN, -f64::NAN, f64::from_bits(0x7FF8_0000_0000_0001), f64::MAX, f64::MIN_POSITIVE, std::f64::consts::PI,
    ];
    for double in doubles {
        let bits = double.to_bits();
        // The algorithm of `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.14, from the facts only.
        let below = bits >> (63 - rotate) & 1;
        let elided = bits >> (64 - rotate) & 0b11;
        let mut encoded = None;
        if elided == 2 - below {
            let word = bits.rotate_left(rotate) | mask;
            if word.wrapping_sub(base) > step * (count - 1) {
                encoded = Some(word);
            }
        } else {
            for (position, special) in specials.iter().enumerate() {
                if *special == bits {
                    encoded = Some(base + step * position as u64);
                }
            }
        }
        assert_eq!(encoded, Value::inline_flonum(double).map(Value::to_bits), "{double:e}");
        let Some(word) = encoded else { continue };
        let offset = word.wrapping_sub(base);
        let decoded = if offset <= step * (count - 1) {
            specials[(offset / step) as usize]
        } else {
            (word & !mask | (2 - (word >> 63))).rotate_right(rotate)
        };
        assert_eq!(decoded, bits, "{double:e}");
    }
}
