use super::*;

#[test]
fn a_descriptor_reads_back_from_its_bytes() {
    let descriptor = Descriptor::current();
    assert_eq!(Descriptor::parse(&descriptor.to_bytes()), Some(descriptor.clone()));
    assert_eq!(descriptor.get(Key::IndexMask), Some(INDEX_MASK));
    assert_eq!(ObjectEntry::unpack(descriptor.get(Key::Pair).unwrap_or(0)).layout, PAIR);
    assert_eq!(descriptor.all(Key::KindOfClass).len(), Class::ALL.len());
}

#[test]
fn bytes_with_another_magic_format_or_length_do_not_parse() {
    let bytes = Descriptor::current().to_bytes();
    let mut magic = bytes.clone();
    magic[0] = b'x';
    let mut format = bytes.clone();
    format[4] = 2;
    assert_eq!(Descriptor::parse(&magic), None);
    assert_eq!(Descriptor::parse(&format), None);
    assert_eq!(Descriptor::parse(&bytes[..bytes.len() - 1]), None);
    assert_eq!(Descriptor::parse(&[bytes.as_slice(), &[0]].concat()), None);
    assert_eq!(Descriptor::parse(&bytes[..11]), None);
}

#[test]
fn unknown_keys_survive_a_round_trip() {
    let mut descriptor = Descriptor::current();
    descriptor.push(0xFFFF_0000, 7);
    let read = Descriptor::parse(&descriptor.to_bytes());
    assert_eq!(read.as_ref().and_then(|read| read.all(Key::TagMask).first().copied()), Some(TAG_MASK));
    assert_eq!(read, Some(descriptor));
}

#[test]
fn the_custom_section_is_found_among_other_sections() {
    // A module with a type section and another custom section before the descriptor.
    let mut module = b"\0asm\x01\0\0\0".to_vec();
    module.extend([1, 4, 1, 0x60, 0, 0]);
    module.extend([0, 4, 3, b'a', b'b', b'c']);
    let descriptor = Descriptor::current();
    descriptor.append_to(&mut module);
    assert_eq!(Descriptor::from_module(&module), Some(descriptor));
    assert_eq!(Descriptor::from_module(&module[..module.len() - 1]), None);
    assert_eq!(Descriptor::from_module(b"\0asm\x01\0\0\0"), None);
    assert_eq!(Descriptor::from_module(b"not wasm"), None);
}

#[test]
fn a_kind_run_starts_wherever_the_kind_changes() {
    let descriptor = Descriptor::current();
    let runs = descriptor.all(Key::KindOfTypes);
    assert_eq!(runs.first().map(|run| run >> 8), Some(0));
    for number in 0..=KIND_TYPES {
        let mut kind = None;
        for &run in &runs {
            if run >> 8 <= u64::from(number) {
                kind = Some((run & 0xFF) as u8);
            }
        }
        assert_eq!(kind, Some(kind_of_type(number).number()), "type {number}");
    }
}
