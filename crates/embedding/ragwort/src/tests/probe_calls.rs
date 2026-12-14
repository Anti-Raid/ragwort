use crate::{Limits, ModuleBuilder, Procedure, Ragwort, SCHEME};
use ragwort_types::gc::Value as Raw;
use ragwort_vm::{Machine, Outcome};

#[test]
fn probe_calls_in_separate_steps() {
    let limits = Limits { heap: 64 << 20, fuel: u64::MAX / 4, cleanup_fuel: 100_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
    let bundle = Ragwort::build_bundle(&[&SCHEME], 64 << 20).expect("bundle");
    let ragwort = Ragwort::new(bundle, limits).expect("runtime");
    let text = "(require scheme) (provide f) (define f #f) (set! f (lambda (x) (+ x 1)))";
    let (module, _) = ModuleBuilder::new("m").file("m.rg", text).run(&ragwort).expect("module");
    let f: Procedure = module.get("f").expect("f");
    let raw = ragwort.raw();
    let groups = raw.groups;
    let mut machine = raw
        .step(|mc| {
            let mut machine = Machine::start(mc, groups, 0, f.value(mc).expect("f"), &[Raw::fixnum(0).expect("0")]).expect("start");
            while let Ok(Outcome::Paused) = machine.run(mc) {}
            machine
        })
        .expect("step");
    let mut samples = Vec::new();
    for round in 0..1_000_000_i64 {
        let used = raw
            .step(|mc| {
                machine.restart(mc, f.value(mc).expect("f"), &[Raw::fixnum(round).expect("round")]).expect("restart");
                loop {
                    match machine.run(mc).expect("run") {
                        Outcome::Done(_) => break,
                        Outcome::Paused => {}
                        _ => panic!("unexpected outcome"),
                    }
                }
                mc.used()
            })
            .expect("step");
        if round % 200_000 == 0 {
            samples.push((round, used));
        }
    }
    eprintln!("PROBE used bytes by round: {samples:?}");
}
