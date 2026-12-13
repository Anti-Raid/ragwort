use crate::check::{Verdict, check};
use crate::rng::Rng;
use crate::run::Engines;

/// A few seeds pass, and most of them make a usable module.
#[test]
fn a_few_seeds_pass() {
    let engines = Engines::new().unwrap();
    let mut rejected = 0;
    for seed in 0..12 {
        let bytes = Rng::case_bytes(seed, 8192);
        match check(&bytes, &engines) {
            Verdict::Passed | Verdict::Inconclusive => {}
            Verdict::Rejected(_) => rejected += 1,
            Verdict::Finding(finding) => panic!("seed {seed}: {}: {}", finding.rule, finding.detail),
        }
    }
    assert!(rejected < 6, "{rejected} of 12 seeds rejected");
}
