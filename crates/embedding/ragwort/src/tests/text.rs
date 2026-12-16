use ragwort_common_types::gc::Arena;
use ragwort_common_types::string::{self as text, ExternalText, Strings};

use super::{RagwortString, TextBuffer};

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
        assert_eq!((short.len(mc).unwrap(), short.byte_len(mc).unwrap()), (5, 6));
        // A long string is text outside the arena, and borrowed.
        let words = "ab".repeat(1000);
        let long = strings.external(ExternalText::new(words.clone())).unwrap();
        let long_handle = RagwortString::known(mc, long.value()).unwrap();
        assert_eq!(long_handle.text(mc, &mut buffer).unwrap(), words);
        // Two short strings concatenate into a short string.
        let left = text::from_str(&strings, "abcdefgh").unwrap();
        let right = text::from_str(&strings, "ijklmnop").unwrap();
        let joined = RagwortString::known(mc, text::concat(&strings, left, right).unwrap().value()).unwrap();
        assert_eq!(joined.text(mc, &mut buffer).unwrap(), "abcdefghijklmnop");
        // A long concatenation is a long string like any other, and borrowed.
        let long_join = RagwortString::known(mc, text::concat(&strings, long, left).unwrap().value()).unwrap();
        assert_eq!(long_join.text(mc, &mut buffer).unwrap(), format!("{words}abcdefgh"));
        assert!(strings.as_str(long_join.get(mc).unwrap()).is_some());
        assert_eq!(long_join.to_text(mc).unwrap(), format!("{words}abcdefgh"));
        // A short substring of it is copied into the arena.
        let part = RagwortString::known(mc, text::substring(&strings, long_join.get(mc).unwrap(), 1995, 2005).unwrap().value()).unwrap();
        assert_eq!(part.text(mc, &mut buffer).unwrap(), "babababcde");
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
            assert_eq!((made.byte_len(mc).unwrap(), made.len(mc).unwrap()), (contents.len(), contents.chars().count()));
        }
        // The copy is not work of the run.
        let outer = mc.begin_work(100);
        assert_eq!(RagwortString::new(mc, &long).unwrap().to_text(mc).unwrap(), long);
        assert_eq!(mc.work_left(), 100);
        let _ = mc.end_work(outer);
    });
}
