use std::borrow::Cow;

use ragwort_common_types::gc::Arena;
use ragwort_common_types::string::{self as text, ExternalText, Strings};

use super::{Error, RagwortString, TextBuffer};

#[test]
fn text_is_borrowed_or_copied() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let strings = Strings::new(mc);
        let mut buffer = TextBuffer::new();
        // A short string is packed into the arena's words, and copied.
        let short = text::from_str(&strings, "héllo").unwrap();
        let short = RagwortString::known(mc, short.value()).unwrap();
        assert_eq!(short.text(mc, &mut buffer).unwrap(), "héllo");
        assert_eq!((short.len(mc).unwrap(), short.byte_len(mc).unwrap(), short.is_rope(mc).unwrap()), (5, 6, false));
        // A long string is text outside the arena, and borrowed.
        let words = "ab".repeat(1000);
        let long = strings.external(ExternalText::new(words.clone())).unwrap();
        let long_handle = RagwortString::known(mc, long.value()).unwrap();
        assert_eq!(long_handle.text(mc, &mut buffer).unwrap(), words);
        // Two short strings concatenate into a flat string.
        let left = text::from_str(&strings, "abcdefgh").unwrap();
        let right = text::from_str(&strings, "ijklmnop").unwrap();
        let joined = RagwortString::known(mc, text::concat(&strings, left, right).unwrap().value()).unwrap();
        assert_eq!(joined.text(mc, &mut buffer).unwrap(), "abcdefghijklmnop");
        // A long rope is flattened once.
        let long_rope = RagwortString::known(mc, text::concat(&strings, long, left).unwrap().value()).unwrap();
        assert!(long_rope.is_rope(mc).unwrap());
        assert_eq!(long_rope.text(mc, &mut buffer).unwrap(), format!("{words}abcdefgh"));
        assert_eq!(long_rope.flatten(mc).unwrap().text(mc, &mut buffer).unwrap(), format!("{words}abcdefgh"));
        assert_eq!(long_rope.to_text(mc).unwrap(), format!("{words}abcdefgh"));
    });
}

/// A join of up to 512 bytes is copied into one flat string. A longer one is a rope, which is flattened once when it is read.
#[test]
fn short_joins_are_flat_and_long_joins_are_ropes() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let strings = Strings::new(mc);
        let mut buffer = TextBuffer::new();
        let half = text::from_str(&strings, &"a".repeat(256)).unwrap();
        let full = text::concat(&strings, half, half).unwrap();
        let full = RagwortString::known(mc, full.value()).unwrap();
        assert_eq!((full.byte_len(mc).unwrap(), full.is_rope(mc).unwrap()), (512, false));
        assert_eq!(full.text(mc, &mut buffer).unwrap(), "a".repeat(512));
        let one = text::from_str(&strings, "b").unwrap();
        let over = text::concat(&strings, full.get(mc).unwrap(), one).unwrap();
        let over = RagwortString::known(mc, over.value()).unwrap();
        assert_eq!((over.byte_len(mc).unwrap(), over.is_rope(mc).unwrap()), (513, true));
        let expected = format!("{}b", "a".repeat(512));
        assert_eq!(over.pieces(mc).unwrap().collect::<Vec<_>>(), vec![Cow::Borrowed("a".repeat(512).as_str()), Cow::Borrowed("b")]);
        assert_eq!(over.text(mc, &mut buffer).unwrap(), expected);
        // Flattened, the rope forwards to its flat copy and reads as one flat string.
        assert!(!over.is_rope(mc).unwrap());
        assert_eq!(over.text(mc, &mut buffer).unwrap(), expected);
        assert_eq!(over.pieces(mc).unwrap().collect::<Vec<_>>(), vec![Cow::Borrowed(expected.as_str())]);
        // A short substring of the rope is flat.
        let part = text::substring(&strings, over.get(mc).unwrap(), 500, 513).unwrap();
        let part = RagwortString::known(mc, part.value()).unwrap();
        assert!(!part.is_rope(mc).unwrap());
        assert_eq!(part.text(mc, &mut buffer).unwrap(), "aaaaaaaaaaaab");
    });
}

#[test]
fn a_rope_is_read_in_pieces() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let strings = Strings::new(mc);
        let words = "xy".repeat(500);
        let long = strings.external(ExternalText::new(words.clone())).unwrap();
        let short = text::from_str(&strings, "tail").unwrap();
        let rope = text::concat(&strings, long, short).unwrap();
        let rope = text::concat(&strings, short, rope).unwrap();
        let handle = RagwortString::known(mc, rope.value()).unwrap();
        let pieces: Vec<_> = handle.pieces(mc).unwrap().collect();
        assert_eq!(pieces, vec![Cow::Borrowed("tail"), Cow::Borrowed(words.as_str()), Cow::Borrowed("tail")]);
        // The long piece is borrowed, and the short ones are copies.
        assert!(matches!(pieces[1], Cow::Borrowed(_)));
        assert!(matches!(pieces[0], Cow::Owned(_)));
        // A flat string is one piece.
        assert_eq!(RagwortString::known(mc, short.value()).unwrap().pieces(mc).unwrap().collect::<Vec<_>>(), vec![Cow::Borrowed("tail")]);
    });
}

/// Flattening a rope is work of the run. With too little fuel left it fails as out of fuel, not as out of memory, and the rope
/// stays a rope.
#[test]
fn a_flatten_that_the_fuel_cannot_pay_for_is_out_of_fuel() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let strings = Strings::new(mc);
        let mut buffer = TextBuffer::new();
        let words = "ab".repeat(1000);
        let long = strings.external(ExternalText::new(words.clone())).unwrap();
        let tail = text::from_str(&strings, "abcdefgh").unwrap();
        let rope = RagwortString::known(mc, text::concat(&strings, long, tail).unwrap().value()).unwrap();
        let outer = mc.begin_work(100);
        assert_eq!(rope.text(mc, &mut buffer).err(), Some(Error::OutOfFuel));
        assert_eq!(rope.flatten(mc).err(), Some(Error::OutOfFuel));
        let _ = mc.end_work(outer);
        assert!(rope.is_rope(mc).unwrap());
        assert_eq!(rope.text(mc, &mut buffer).unwrap(), format!("{words}abcdefgh"));
    });
}

/// A string is made from Rust text of any length and reads back as the same text.
#[test]
fn a_string_is_made_from_rust_text() {
    let arena = Arena::new(1 << 22, 0);
    arena.mutate(|mc| {
        let long = "wörd ".repeat(400);
        for contents in ["", "héllo", "a string that is longer than a value word", long.as_str()] {
            let made = RagwortString::new(mc, contents).unwrap();
            assert_eq!(made.to_text(mc).unwrap(), contents);
            assert_eq!((made.byte_len(mc).unwrap(), made.len(mc).unwrap(), made.is_rope(mc).unwrap()), (contents.len(), contents.chars().count(), false));
        }
        // The copy is not work of the run.
        let outer = mc.begin_work(100);
        assert_eq!(RagwortString::new(mc, &long).unwrap().to_text(mc).unwrap(), long);
        assert_eq!(mc.work_left(), 100);
        let _ = mc.end_work(outer);
    });
}
