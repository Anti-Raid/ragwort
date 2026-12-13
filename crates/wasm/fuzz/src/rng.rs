//! The random numbers of the fuzzer.

/// A SplitMix64 generator. Equal seeds give equal sequences on every platform, so a seed names a case.
pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Seeds a generator from the bytes of a case, so a saved case replays without its seed.
    pub fn of_bytes(bytes: &[u8]) -> Self {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for byte in bytes {
            hash = (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3);
        }
        Self::new(hash)
    }

    pub fn number(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        mixed ^ (mixed >> 31)
    }

    /// Returns a number below `bound`, or 0 if `bound` is 0.
    pub fn below(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        (self.number() % bound as u64) as usize
    }

    /// Returns `true` once in `count` calls, on average.
    pub fn one_in(&mut self, count: usize) -> bool {
        self.below(count) == 0
    }

    /// The input of the case named by a seed.
    pub fn case_bytes(seed: u64, max_len: usize) -> Vec<u8> {
        let mut rng = Rng::new(seed);
        let len = 1024 + rng.below(max_len.saturating_sub(1024) + 1);
        let mut bytes = Vec::with_capacity(len);
        for _ in 0..len {
            bytes.push(rng.number() as u8);
        }
        bytes
    }
}
