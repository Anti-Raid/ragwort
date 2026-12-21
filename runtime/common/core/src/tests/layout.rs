use super::*;

/// Returns a module with a type section, a custom section `other`, and a custom section `name` holding `content`.
fn module_with(name: &str, content: &[u8]) -> Vec<u8> {
    let mut module = b"\0asm\x01\0\0\0".to_vec();
    module.extend([1, 4, 1, 0x60, 0, 0]);
    module.extend([0, 4, 3, b'a', b'b', b'c']);
    let payload_len = 1 + name.len() + content.len();
    module.extend([0, payload_len as u8, name.len() as u8]);
    module.extend(name.as_bytes());
    module.extend(content);
    module
}

#[test]
fn the_custom_section_is_found_among_other_sections() {
    let module = module_with("wanted", b"xyz");
    assert_eq!(custom_section(&module, "wanted"), Some(&b"xyz"[..]));
    // The section `other` is named `abc`, so no section has that name.
    assert_eq!(custom_section(&module, "other"), None);
    assert_eq!(custom_section(&module[..module.len() - 1], "wanted"), None);
    assert_eq!(custom_section(b"\0asm\x01\0\0\0", "wanted"), None);
    assert_eq!(custom_section(b"not wasm", "wanted"), None);
}

#[test]
fn a_fifth_leb_byte_must_fit_in_four_bits() {
    assert_eq!(read_leb(&[0xFF, 0xFF, 0xFF, 0xFF, 0x0F]), Some((u32::MAX, &[][..])));
    assert_eq!(read_leb(&[0xFF, 0xFF, 0xFF, 0xFF, 0x1F]), None);
    assert_eq!(read_leb(&[0x80, 0x80, 0x80, 0x80, 0x70]), None);
}

#[test]
fn the_hash_is_fnv_1a() {
    assert_eq!(hash(b""), 0xcbf2_9ce4_8422_2325);
    assert_eq!(hash(b"a"), 0xaf63_dc4c_8601_ec8c);
}
