//! The command of the fuzzer. See the crate's documentation.

use std::fs;
use std::panic::{self, AssertUnwindSafe, PanicHookInfo};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use ragwort_wasm_fuzz::check::{Finding, Verdict, check};
use ragwort_wasm_fuzz::rng::Rng;
use ragwort_wasm_fuzz::run::{Engines, HOST_PANIC};

const USAGE: &str = "usage: ragwort-wasm-fuzz [--seed N] [--cases N] [--jobs N] [--size BYTES] [--out DIR] [--timeout SECONDS] [--verbose]
       ragwort-wasm-fuzz --file CASE.bin";

/// Wasmtime's stack-overflow handling needs room beyond the Wasm stack limit.
const WORKER_STACK: usize = 16 << 20;

/// Marks a worker that is between cases.
const IDLE: u64 = u64::MAX;

struct Options {
    seed: u64,
    cases: u64,
    jobs: u64,
    /// The longest generated input.
    size: usize,
    out: PathBuf,
    /// How long one case may run before it counts as a hang.
    timeout: Duration,
    verbose: bool,
    /// A saved input to run again, in place of generated ones.
    file: Option<PathBuf>,
}

impl Options {
    fn parse(arguments: &[String]) -> Result<Self, String> {
        let mut options = Options {
            seed: 1,
            cases: 1_000,
            jobs: 1,
            size: 16 << 10,
            out: PathBuf::from("wasm-fuzz-out"),
            timeout: Duration::from_secs(30),
            verbose: false,
            file: None,
        };
        let mut rest = arguments.iter();
        while let Some(flag) = rest.next() {
            if flag == "--verbose" {
                options.verbose = true;
                continue;
            }
            let value = rest.next().ok_or_else(|| format!("{flag}: missing value"))?;
            match flag.as_str() {
                "--seed" => options.seed = Self::number(flag, value)?,
                "--cases" => options.cases = Self::number(flag, value)?,
                "--jobs" => options.jobs = Self::number(flag, value)?.max(1),
                "--size" => options.size = Self::number(flag, value)? as usize,
                "--out" => options.out = PathBuf::from(value),
                "--timeout" => options.timeout = Duration::from_secs(Self::number(flag, value)?),
                "--file" => options.file = Some(PathBuf::from(value)),
                _ => return Err(format!("{flag}: unknown option")),
            }
        }
        Ok(options)
    }

    fn number(flag: &str, value: &str) -> Result<u64, String> {
        value.parse().map_err(|_| format!("{flag}: {value} is not a number"))
    }
}

/// What a worker is doing, for the hang watchdog.
struct Progress {
    /// The seed of the running case, or `IDLE`.
    seed: AtomicU64,
    /// Milliseconds since the session began, when the running case began.
    started: AtomicU64,
}

#[derive(Default)]
struct Tally {
    passed: u64,
    inconclusive: u64,
    rejected: u64,
    findings: u64,
}

/// Runs one case, turning a panic other than the intended host panic into a finding.
fn guarded_check(bytes: &[u8], engines: &Engines) -> Verdict {
    match panic::catch_unwind(AssertUnwindSafe(|| check(bytes, engines))) {
        Ok(verdict) => verdict,
        Err(payload) => {
            let message = match payload.downcast_ref::<&str>() {
                Some(text) => (*text).to_owned(),
                None => match payload.downcast_ref::<String>() {
                    Some(text) => text.clone(),
                    None => "a panic without a message".to_owned(),
                },
            };
            Verdict::Finding(Finding { rule: "panic", detail: message })
        }
    }
}

/// Keeps the intended host panic quiet. Every other panic is printed, since it may be a finding.
fn panic_hook(info: &PanicHookInfo<'_>) {
    if info.payload().downcast_ref::<&str>() == Some(&HOST_PANIC) {
        return;
    }
    eprintln!("{info}");
}

fn save(out: &Path, name: &str, contents: &[u8]) {
    if let Err(error) = fs::write(out.join(name), contents) {
        eprintln!("{}: {error}", out.join(name).display());
    }
}

fn worker(index: u64, options: &Options, engines: &Engines, progress: &Progress, session: Instant, tally: &Mutex<Tally>) {
    let mut case = index;
    while case < options.cases {
        let seed = options.seed.wrapping_add(case);
        let bytes = Rng::case_bytes(seed, options.size);
        save(&options.out, &format!("current-{index}.bin"), &bytes);
        progress.started.store(session.elapsed().as_millis() as u64, Ordering::SeqCst);
        progress.seed.store(seed, Ordering::SeqCst);
        let verdict = guarded_check(&bytes, engines);
        progress.seed.store(IDLE, Ordering::SeqCst);
        let mut counts = match tally.lock() {
            Ok(counts) => counts,
            Err(poisoned) => poisoned.into_inner(),
        };
        match verdict {
            Verdict::Passed => counts.passed += 1,
            Verdict::Inconclusive => counts.inconclusive += 1,
            Verdict::Rejected(reason) => {
                counts.rejected += 1;
                if options.verbose {
                    println!("seed {seed}: rejected: {reason}");
                }
            }
            Verdict::Finding(finding) => {
                counts.findings += 1;
                println!("seed {seed}: {}: {}", finding.rule, finding.detail);
                save(&options.out, &format!("{}-{seed}.bin", finding.rule), &bytes);
            }
        }
        if options.verbose {
            println!("seed {seed} done");
        }
        case += options.jobs;
    }
}

fn run_file(path: &Path, engines: &Engines) -> ExitCode {
    let bytes = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            return ExitCode::FAILURE;
        }
    };
    match guarded_check(&bytes, engines) {
        Verdict::Passed => {
            println!("passed");
            ExitCode::SUCCESS
        }
        Verdict::Inconclusive => {
            println!("inconclusive: a stack overflow cut the comparison short");
            ExitCode::SUCCESS
        }
        Verdict::Rejected(reason) => {
            println!("rejected: {reason}");
            ExitCode::SUCCESS
        }
        Verdict::Finding(finding) => {
            println!("{}: {}", finding.rule, finding.detail);
            ExitCode::FAILURE
        }
    }
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let options = match Options::parse(&arguments) {
        Ok(options) => options,
        Err(message) => {
            eprintln!("{message}\n{USAGE}");
            return ExitCode::FAILURE;
        }
    };
    panic::set_hook(Box::new(panic_hook));
    let engines = match Engines::new() {
        Ok(engines) => engines,
        Err(message) => {
            eprintln!("engines: {message}");
            return ExitCode::FAILURE;
        }
    };
    if let Some(path) = &options.file {
        return run_file(path, &engines);
    }
    if let Err(error) = fs::create_dir_all(&options.out) {
        eprintln!("{}: {error}", options.out.display());
        return ExitCode::FAILURE;
    }

    let session = Instant::now();
    let tally = Mutex::new(Tally::default());
    let mut progress = Vec::new();
    for _ in 0..options.jobs {
        progress.push(Progress { seed: AtomicU64::new(IDLE), started: AtomicU64::new(0) });
    }
    let hung = thread::scope(|scope| {
        let mut handles = Vec::new();
        for (index, slot) in progress.iter().enumerate() {
            let builder = thread::Builder::new().name(format!("fuzz-{index}")).stack_size(WORKER_STACK);
            let options = &options;
            let engines = &engines;
            let tally = &tally;
            let spawned = builder.spawn_scoped(scope, move || worker(index as u64, options, engines, slot, session, tally));
            match spawned {
                Ok(handle) => handles.push(handle),
                Err(error) => eprintln!("worker {index}: {error}"),
            }
        }
        loop {
            let mut running = false;
            for handle in &handles {
                running |= !handle.is_finished();
            }
            if !running {
                return None;
            }
            let now = session.elapsed().as_millis() as u64;
            for (index, slot) in progress.iter().enumerate() {
                let seed = slot.seed.load(Ordering::SeqCst);
                let started = slot.started.load(Ordering::SeqCst);
                if seed != IDLE && now.saturating_sub(started) > options.timeout.as_millis() as u64 {
                    return Some((index, seed));
                }
            }
            thread::sleep(Duration::from_millis(200));
        }
    });
    if let Some((index, seed)) = hung {
        println!("seed {seed}: hang: worker {index} ran longer than {:?}; its input is current-{index}.bin", options.timeout);
        std::process::exit(2);
    }
    let counts = match tally.into_inner() {
        Ok(counts) => counts,
        Err(poisoned) => poisoned.into_inner(),
    };
    println!(
        "{} cases in {:.1?}: {} passed, {} inconclusive, {} rejected, {} findings",
        options.cases, session.elapsed(), counts.passed, counts.inconclusive, counts.rejected, counts.findings
    );
    if counts.findings == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
