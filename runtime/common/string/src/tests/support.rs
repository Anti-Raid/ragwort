use std::cell::{Cell, OnceCell};

use crate::*;

/// The range of characters that a random text draws from, named by the number of bytes that its widest characters took in a fixed-width string.
/// `One` is up to U+00FF, `Two` is up to U+FFFF, and `Four` is every character.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Width {
    One,
    Two,
    Four,
}

pub struct Rng(pub u64);

impl Rng {
    pub fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.u64() % n as u64) as usize
    }

    pub fn char(&mut self, widest: Width) -> char {
        let (lo, hi) = match (widest, self.below(4)) {
            (_, 0 | 1) => (0x20, 0x7F),
            (Width::One, _) => (0xA0, 0x100),
            (Width::Two, 2) => (0xA0, 0x100),
            (Width::Two, _) => (0x100, 0xD800),
            (Width::Four, 2) => (0x100, 0xD800),
            (Width::Four, _) => (0x1_0000, 0x11_0000),
        };
        char::from_u32(lo + self.below((hi - lo) as usize) as u32).expect("no surrogates")
    }

    /// Returns random text. Most texts are short and some are long. About half of the characters are ASCII, and the rest go up to a randomly chosen width.
    pub fn text(&mut self) -> Vec<char> {
        let len = match self.below(10) {
            0 => 0,
            1..=6 => self.below(40),
            7 | 8 => self.below(600),
            _ => self.below(3000),
        };
        let widest = [Width::One, Width::Two, Width::Four][self.below(3)];
        (0..len).map(|_| self.char(widest)).collect()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TestStr(usize);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TestError {
    Str(StrError),
}

impl From<StrError> for TestError {
    fn from(e: StrError) -> Self {
        Self::Str(e)
    }
}

enum Node {
    Slice(Box<[u8]>, usize),
    Packed { words: Box<[Cell<u64>]>, len: usize, chars: usize },
    Inline(Inline),
    External(Box<dyn External>, usize),
}

pub struct TestHost {
    nodes: Box<[OnceCell<Node>]>,
    used: Cell<usize>,
    /// The number of flat strings created. It selects the layout: of every three flat strings, one is packed, one is inline if it fits, and one is stored in slices.
    flats: Cell<usize>,
}

impl TestHost {
    pub fn new() -> Self {
        Self::with_capacity(1 << 18)
    }

    pub fn with_capacity(strings: usize) -> Self {
        Self { nodes: (0..strings).map(|_| OnceCell::new()).collect(), used: Cell::new(0), flats: Cell::new(0) }
    }

    fn push(&self, node: Node) -> TestStr {
        let at = self.used.get();
        self.nodes.get(at).expect("test host is full").set(node).ok().expect("set once");
        self.used.set(at + 1);
        TestStr(at)
    }

    pub fn external(&self, text: impl External) -> Result<TestStr, TestError> {
        check_external(text.text())?;
        let chars = text.text().chars().count();
        Ok(self.push(Node::External(Box::new(text), chars)))
    }

    /// Asserts that `s` is valid UTF-8 and has the number of characters that it reports.
    pub fn check(&self, s: TestStr) {
        let StrView { units, chars } = self.view(s);
        let mut bytes = vec![0; units.len()];
        units.copy_to(&mut bytes);
        assert_eq!(std::str::from_utf8(&bytes).expect("a string is UTF-8").chars().count(), chars, "the number of characters");
        assert_eq!(units.count_chars(), chars);
    }
}

impl Host for TestHost {
    type Str = TestStr;
    type Error = TestError;

    fn view(&self, s: TestStr) -> StrView<'_> {
        match self.nodes[s.0].get().expect("made by this host") {
            Node::Slice(bytes, chars) => StrView { units: Units::Slice(bytes), chars: *chars },
            Node::Packed { words, len, chars } => StrView { units: Units::Packed(Packed::new(words, *len)), chars: *chars },
            Node::Inline(inline) => StrView { units: Units::Inline(*inline), chars: inline.chars() },
            Node::External(text, chars) => StrView { units: Units::Slice(text.text().as_bytes()), chars: *chars },
        }
    }

    fn flat(&self, bytes: usize, chars: usize, init: impl FnOnce(UnitsMut<'_>)) -> Result<TestStr, TestError> {
        /// Asserts that the library wrote valid UTF-8 with the number of characters that it gave.
        fn checked(written: &[u8], chars: usize) {
            let text = std::str::from_utf8(written).expect("the library writes UTF-8");
            assert_eq!(text.chars().count(), chars, "the number of characters of {text:?}");
        }
        self.flats.set(self.flats.get() + 1);
        if self.flats.get() % 3 == 1 && bytes <= 8 {
            let inline = Inline::filled(bytes, init);
            checked(&inline.word().to_le_bytes()[..bytes], chars);
            return Ok(self.push(Node::Inline(inline)));
        }
        if self.flats.get().is_multiple_of(3) {
            let words: Box<[Cell<u64>]> = (0..bytes.div_ceil(8)).map(|_| Cell::new(0)).collect();
            init(UnitsMut::Packed(PackedMut::new(&words, bytes)));
            let mut written = vec![0; bytes];
            Units::Packed(Packed::new(&words, bytes)).copy_to(&mut written);
            checked(&written, chars);
            // Set the bits past the last byte, to check that readers ignore them.
            let used = bytes % 8 * 8;
            if let Some(last) = words.last().filter(|_| used > 0) {
                last.set(last.get() | u64::MAX << used);
            }
            return Ok(self.push(Node::Packed { words, len: bytes, chars }));
        }
        let mut written = vec![0; bytes];
        init(UnitsMut::Slice(&mut written));
        checked(&written, chars);
        Ok(self.push(Node::Slice(written.into(), chars)))
    }
}

/// Returns `text` in two representations: in the host's heap and external.
pub fn shapes(h: &TestHost, text: &[char]) -> Vec<TestStr> {
    vec![from_chars(h, text.iter().copied()).unwrap(), h.external(ExternalText::new(text.iter().collect::<String>())).unwrap()]
}
