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
    let start = format!("{{\n  \"format\": {JSON_FORMAT},\n  \"stamp\": \"{:#018x}\",\n  \"objects\": {{\n", stamp());
    assert!(json.starts_with(&start), "{}", &json[..200]);
    // The facts follow the records, which end with the first closing brace at this depth after their key.
    let (_, rest) = json.split_once("\n  \"records\": {").expect("the records");
    let (_, rest) = rest.split_once("\n  },\n").expect("the end of the records");
    let mut lines = rest.lines();
    let mut facts = facts();
    facts.extend(intrinsic_facts());
    for (position, fact) in facts.iter().enumerate() {
        let comma = if position + 1 < facts.len() {
            ","
        } else {
            ""
        };
        let line = lines.next().expect("a line per fact");
        let start = format!("  \"{}\": {{ \"type\": \"{}\", \"value\": ", fact.name, fact.ty);
        let small = format!("{start}{} }}{comma}", fact.value);
        let large = format!("{start}\"{:#018x}\" }}{comma}", fact.value as u64);
        assert!(line == small || line == large, "{line}");
        // Values past 2^53 lose bits in JavaScript, so they are strings.
        assert_eq!(line == small, fact.value.unsigned_abs() < 1 << 53, "{line}");
    }
    assert_eq!(lines.next(), Some("}"));
    assert_eq!(lines.next(), None);
}

#[test]
fn the_json_gives_the_fields_of_objects_and_records_as_they_are_declared() {
    let json = layout_json();
    let pair = format!(
        "    \"pair\": {{
      \"number\": {},
      \"fields\": {{
        \"head\": {{ \"offset\": 8, \"type\": \"value\" }},
        \"tail\": {{ \"offset\": 16, \"type\": \"value\" }}
      }},
      \"header\": {{
        \"length\": {{ \"shift\": 32, \"bits\": 32 }}
      }}
    }},
",
        PAIR.number
    );
    assert!(json.contains(&pair));
    let instance = format!(
        "    \"struct\": {{
      \"number\": {},
      \"fields\": {{
        \"kind\": {{ \"offset\": 8, \"type\": \"ref\", \"to\": \"struct_type\" }}
      }},
      \"items\": {{ \"offset\": 16, \"type\": \"value\" }}
    }},
",
        STRUCT.number
    );
    assert!(json.contains(&instance));
    let area = "    \"scratch\": {
      \"bytes\": 8,
      \"fields\": {
        \"base\": { \"offset\": 0, \"type\": \"u32\" },
        \"len\": { \"offset\": 4, \"type\": \"u32\" }
      }
    },
";
    assert!(json.contains(area));
}

#[test]
fn every_object_that_a_field_refers_to_is_described() {
    let mut names = std::collections::HashSet::new();
    let mut numbers = std::collections::HashSet::new();
    let mut targets = Vec::new();
    for object in OBJECTS.into_iter().flatten() {
        assert!(names.insert(object.name) && numbers.insert(object.layout.number), "{} is there twice", object.name);
        assert_eq!(object.fields.len(), object.layout.fields as usize, "{}: a field of one word each", object.name);
        assert_eq!(object.items.is_some(), object.layout.items, "{}", object.name);
        for (position, field) in object.fields.iter().enumerate() {
            assert_eq!(field.index, position, "{}.{}", object.name, field.name);
        }
        for ty in object.fields.iter().map(|field| field.ty).chain(object.items) {
            if let FieldType::Reference(target) | FieldType::Weak(target) = ty {
                targets.push((object.name, target.expect("a type with a fixed number")));
            }
        }
    }
    for (name, target) in targets {
        assert!(numbers.contains(&target), "{name} refers to type {target}, which is not described");
    }
}

#[test]
fn the_stamp_covers_every_part_of_an_object_and_a_record() {
    const HEAD: FieldLayout = DATA_OBJECTS[0].fields[0];
    const BASE: RecordField = RECORDS[0].fields[0];
    static FIELDS: [FieldLayout; 9] = [
        HEAD,
        FieldLayout { name: "had", ..HEAD },
        FieldLayout { index: 1, ..HEAD },
        FieldLayout { ty: FieldType::Private, ..HEAD },
        FieldLayout { ty: FieldType::Reference(Some(1)), ..HEAD },
        FieldLayout { ty: FieldType::Reference(Some(2)), ..HEAD },
        FieldLayout { ty: FieldType::Weak(Some(1)), ..HEAD },
        FieldLayout { ty: FieldType::Word("u32"), ..HEAD },
        FieldLayout { ty: FieldType::Word("u64"), ..HEAD },
    ];
    static RECORD_FIELDS: [RecordField; 5] = [
        BASE,
        RecordField { name: "bass", ..BASE },
        RecordField { offset: 4, ..BASE },
        RecordField { ty: RecordType::Value, ..BASE },
        RecordField { ty: RecordType::Word("u64"), ..BASE },
    ];
    let pair = DATA_OBJECTS[0];
    let hash = pair.hash(ConstHash::START).finish();
    let mut others = vec![ObjectDescription { name: "pear", ..pair }, ObjectDescription { items: Some(FieldType::Value), ..pair }];
    others.push(ObjectDescription { layout: VECTOR, ..pair });
    others.push(ObjectDescription { fields: &pair.fields[1..], ..pair });
    const LENGTH: HeaderLayout = DATA_OBJECTS[0].header[0];
    static HEADERS: [HeaderLayout; 2] = [HeaderLayout { name: "size", ..LENGTH }, HeaderLayout { part: HeaderPart::Bits, ..LENGTH }];
    others.push(ObjectDescription { header: &[], ..pair });
    for header in &HEADERS {
        others.push(ObjectDescription { header: std::slice::from_ref(header), ..pair });
    }
    let mut hashes = std::collections::HashSet::from([hash]);
    for field in &FIELDS {
        let other = ObjectDescription { fields: std::slice::from_ref(field), ..pair };
        assert!(hashes.insert(other.hash(ConstHash::START).finish()), "{field:?}");
    }
    for other in others {
        assert!(hashes.insert(other.hash(ConstHash::START).finish()), "{other:?}");
    }

    let window = RECORDS[0];
    let mut hashes = std::collections::HashSet::from([window.hash(ConstHash::START).finish()]);
    for field in &RECORD_FIELDS {
        let other = RecordDescription { fields: std::slice::from_ref(field), ..window };
        assert!(hashes.insert(other.hash(ConstHash::START).finish()), "{field:?}");
    }
    for other in [RecordDescription { name: "door", ..window }, RecordDescription { bytes: 8, ..window }] {
        assert!(hashes.insert(other.hash(ConstHash::START).finish()), "{other:?}");
    }
    // The facts hold the hashes, and the stamp covers every fact.
    let facts = facts();
    assert_eq!((fact(&facts, "object_layouts"), fact(&facts, "record_layouts")), (OBJECTS_HASH, RECORDS_HASH));
}

#[test]
fn every_fact_fits_its_type() {
    let mut facts = facts();
    facts.extend(intrinsic_facts());
    for fact in &facts {
        let fits = match fact.ty {
            "bool" => (0..=1).contains(&fact.value),
            "u8" => u8::try_from(fact.value).is_ok(),
            "u16" => u16::try_from(fact.value).is_ok(),
            "u32" => u32::try_from(fact.value).is_ok(),
            "u64" => u64::try_from(fact.value).is_ok(),
            "i32" => i32::try_from(fact.value).is_ok(),
            "i64" => i64::try_from(fact.value).is_ok(),
            other => panic!("{} is of the unknown type {other}", fact.name),
        };
        assert!(fits, "{} is {}, which is no {}", fact.name, fact.value, fact.ty);
    }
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
