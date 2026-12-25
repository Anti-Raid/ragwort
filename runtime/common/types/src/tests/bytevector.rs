use crate::gc::Arena;

use super::*;

#[test]
fn bytes_pack_and_read_back() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let h = Bytevectors::new(mc);
        let bytes: Vec<u8> = (0..19).map(|i| i * 13).collect();
        let v = AnyBytevector::Mutable(h.from_slice(&bytes).unwrap());
        assert_eq!(v.to_vec(mc), bytes);
        assert_eq!((v.len(mc), v.get(mc, 18), v.get(mc, 19)), (19, Some(234), None));
        let made = h.make(11, 7).unwrap();
        assert!(made.set(mc, 9, 200));
        assert!(!made.set(mc, 11, 1));
        let made = AnyBytevector::Mutable(made);
        assert_eq!(made.to_vec(mc), [7, 7, 7, 7, 7, 7, 7, 7, 7, 200, 7]);
        let literal = h.immutable_from_slice(&[7, 7, 7, 7, 7, 7, 7, 7, 7, 200, 7]).unwrap();
        assert!(made.same_bytes(mc, literal) && !literal.is_mutable());
        assert!(h.mutable(literal.value(mc)).is_none());
        assert!(!literal.same_bytes(mc, h.immutable_from_slice(&[7; 11]).unwrap()));
        assert!(h.make(0, 1).unwrap().value(mc) != h.make(0, 1).unwrap().value(mc));
        assert_eq!(h.bytevector(Value::NULL), None);
    });
}

#[test]
fn integers_of_up_to_8_bytes_read_and_write_at_any_offset() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let h = Bytevectors::new(mc);
        let model: Vec<u8> = (0..20u32).map(|i| (i * 37 + 5) as u8).collect();
        let v = h.from_slice(&model).unwrap();
        for size in 1..=8 {
            for at in 0..=model.len() {
                let mut want = [0; 8];
                let fits = at + size <= model.len();
                if fits {
                    want[..size].copy_from_slice(&model[at..at + size]);
                }
                let got = AnyBytevector::Mutable(v).get_uint(mc, at, size);
                let expected = if fits {
                    Some(u64::from_le_bytes(want))
                } else {
                    None
                };
                assert_eq!(got, expected, "{size} at {at}");
                let mut wrote = model.clone();
                let value = 0x0123_4567_89ab_cdef_u64.rotate_left(at as u32);
                if fits {
                    wrote[at..at + size].copy_from_slice(&value.to_le_bytes()[..size]);
                }
                assert_eq!(v.set_uint(mc, at, size, value), fits);
                assert_eq!(AnyBytevector::Mutable(v).to_vec(mc), wrote, "{size} at {at}");
                for (i, &b) in model.iter().enumerate() {
                    assert!(v.set(mc, i, b));
                }
            }
        }
        assert!(!v.set_uint(mc, usize::MAX, 2, 0));
        assert_eq!(AnyBytevector::Mutable(v).get_uint(mc, usize::MAX, 2), None);
    });
}

/// Bytes outside the arena are read like any other bytes. They stay there while the bytevector
/// is reachable, through moving collections. Their store is dropped once the bytevector is unreachable.
#[test]
fn bytes_outside_the_arena_live_while_a_bytevector_reads_them() {
    let bytes: Vec<u8> = (0..203u32).map(|i| (i * 7 % 128) as u8).collect();
    let mut arena = Arena::new(4 << 20, 1);
    arena.set_evacuate_all(true);
    arena.mutate(|mc| {
        let h = Bytevectors::new(mc);
        let strings = crate::string::Strings::new(mc);
        let text = strings.stored(std::str::from_utf8(&bytes).unwrap()).unwrap();
        let v = strings.utf8_of(text, 0, bytes.len()).unwrap();
        assert!(v.is_external() && !v.is_mutable() && h.mutable(v.value(mc)).is_none());
        assert_eq!(AnyBytevector::of(v.value(mc)), Some(v));
        mc.set_root(0, v.value(mc));
    });
    arena.collect();
    arena.collect();
    arena.mutate(|_| {});
    assert_eq!(arena.frozen_values(), 1);
    arena.mutate(|mc| {
        let h = Bytevectors::new(mc);
        let v = AnyBytevector::of(mc.root(0)).unwrap();
        assert_eq!((v.len(mc), v.get(mc, 202), v.get(mc, 203)), (203, Some(bytes[202]), None));
        assert_eq!(v.to_vec(mc), bytes);
        let copy = AnyBytevector::Mutable(h.from_slice(&bytes).unwrap());
        assert!(v.same_bytes(mc, copy) && copy.same_bytes(mc, v));
        for (start, end) in [(0, 0), (0, 203), (3, 9), (8, 16), (13, 203), (200, 203)] {
            assert_eq!(*v.bytes(mc, start, end), bytes[start..end]);
            assert_eq!(*copy.bytes(mc, start, end), bytes[start..end], "{start}..{end}");
        }
        for (at, size) in [(0, 8), (5, 8), (199, 4), (200, 3), (202, 1)] {
            assert_eq!(v.get_uint(mc, at, size), copy.get_uint(mc, at, size), "{size} at {at}");
        }
        assert_eq!(v.get_uint(mc, 200, 4), None);
        mc.set_root(0, crate::gc::Value::FALSE);
    });
    arena.collect();
    arena.collect();
    arena.mutate(|_| {});
    assert_eq!(arena.frozen_values(), 0, "the store went with its bytevector");
}

/// The header holds how many bytes of the last word are unused, and it moves with the object.
#[test]
fn every_length_survives_a_move() {
    let mut arena = Arena::new(4 << 20, 1);
    arena.mutate(|mc| {
        let bytevectors = Bytevectors::new(mc);
        let mut made = Vec::new();
        for len in 0..=17u8 {
            let bytes: Vec<u8> = (1..=len).collect();
            made.push(bytevectors.from_slice(&bytes).unwrap().value(mc));
            made.push(bytevectors.immutable_from_slice(&bytes).unwrap().value(mc));
            made.push(bytevectors.make(usize::from(len), 9).unwrap().value(mc));
        }
        mc.set_root(0, crate::pair::Pairs::new(mc).list(&made).unwrap());
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let pairs = crate::pair::Pairs::new(mc);
        for (position, value) in pairs.elements(mc.root(0)).enumerate() {
            let len = position / 3;
            let bytes: Vec<u8> = match position % 3 {
                2 => vec![9; len],
                _ => (1..=len as u8).collect(),
            };
            let bytevector = AnyBytevector::of(value).unwrap();
            assert_eq!((bytevector.len(mc), bytevector.to_vec(mc)), (len, bytes));
            assert_eq!((bytevector.get(mc, len), bytevector.is_mutable()), (None, position % 3 != 1));
        }
        assert_eq!(pairs.list_len(mc.root(0)), Some(54));
    });
}

#[test]
fn any_range_is_written_at_any_offset() {
    let mut arena = Arena::new(16 << 20, 1);
    let bytes: Vec<u8> = (1..=27).collect();
    for start in 0..=bytes.len() {
        arena.mutate(|mc| {
            let bytevectors = Bytevectors::new(mc);
            let source = bytevectors.immutable_from_slice(&bytes).unwrap();
            for end in start..=bytes.len() {
                for at in 0..=28 {
                    let target = bytevectors.make(27, 0xee).unwrap();
                    let fits = at + end - start <= 27;
                    let mut want = vec![0xee; 27];
                    if fits {
                        want[at..at + end - start].copy_from_slice(&bytes[start..end]);
                    }
                    assert_eq!(target.write(mc, at, source, start..end), fits, "{start}..{end} at {at}");
                    assert_eq!(AnyBytevector::Mutable(target).to_vec(mc), want, "{start}..{end} at {at}");
                }
            }
        });
        arena.collect();
    }
    arena.mutate(|mc| {
        let bytevectors = Bytevectors::new(mc);
        let source = bytevectors.immutable_from_slice(&bytes).unwrap();
        let target = bytevectors.make(40, 0).unwrap();
        assert!(!target.write(mc, usize::MAX, source, 0..1));
        assert!(!target.write(mc, 0, source, 20..28));
        assert!(!target.write(mc, 0, source, Range { start: 2, end: 1 }));
        assert_eq!(AnyBytevector::Mutable(target).to_vec(mc), [0; 40]);
    });
}
