//! The command of the fuzzer. See the crate's documentation.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::time::Duration;

use ragwort::Limits;
use ragwort_fuzz::generate::Generator;
use ragwort_fuzz::names::Names;
use ragwort_fuzz::rng::Rng;
use ragwort_fuzz::run::{Report, Runner};

const USAGE: &str = "usage: ragwort-fuzz [--seed N] [--cases N] [--generator calls|control|text|mutate] [--corpus DIR] [--out DIR]
                    [--fuel N] [--compile-fuel N] [--heap BYTES] [--slow SECONDS] [--timeout SECONDS] [--print] [--verbose]
       ragwort-fuzz --file CASE.rg [--fuel N] [--compile-fuel N] [--heap BYTES]";

/// A corpus file larger than this is left out. A mutated large file mostly fails the same way as a small one, slowly.
const MAX_CORPUS_FILE: u64 = 64 << 10;

struct Options {
    seed: u64,
    cases: u64,
    /// The one generator to use. Without it, the cases take the generators in turn.
    generator: Option<Generator>,
    corpus: Option<PathBuf>,
    out: PathBuf,
    limits: Limits,
    slow: Duration,
    /// How long to wait for a case before it counts as a hang.
    timeout: Duration,
    /// Print each case instead of running it.
    print: bool,
    /// Print how each case ended.
    verbose: bool,
    /// A saved case to run again, in place of generated ones.
    file: Option<PathBuf>,
}

impl Options {
    fn parse(arguments: &[String]) -> Result<Self, String> {
        let mut options = Options {
            seed: 1,
            cases: 1_000,
            generator: None,
            corpus: None,
            out: PathBuf::from("fuzz-out"),
            limits: Limits { heap: 16 << 20, fuel: 200_000, cleanup_fuel: 20_000, compile_fuel: 2_000_000, depth: Limits::DEPTH },
            slow: Duration::from_secs(2),
            timeout: Duration::from_secs(20),
            print: false,
            verbose: false,
            file: None,
        };
        let mut rest = arguments.iter();
        while let Some(flag) = rest.next() {
            if flag == "--print" {
                options.print = true;
                continue;
            }
            if flag == "--verbose" {
                options.verbose = true;
                continue;
            }
            let value = rest.next().ok_or_else(|| format!("{flag}: missing value"))?;
            match flag.as_str() {
                "--seed" => options.seed = Self::number(flag, value)?,
                "--cases" => options.cases = Self::number(flag, value)?,
                "--generator" => options.generator = Some(Generator::named(value).ok_or_else(|| format!("{value}: unknown generator"))?),
                "--corpus" => options.corpus = Some(PathBuf::from(value)),
                "--out" => options.out = PathBuf::from(value),
                "--file" => options.file = Some(PathBuf::from(value)),
                "--fuel" => options.limits.fuel = Self::number(flag, value)?,
                "--compile-fuel" => options.limits.compile_fuel = Self::number(flag, value)?,
                "--heap" => options.limits.heap = Self::number(flag, value)? as usize,
                "--slow" => options.slow = Duration::from_secs(Self::number(flag, value)?),
                "--timeout" => options.timeout = Duration::from_secs(Self::number(flag, value)?),
                _ => return Err(format!("{flag}: unknown option")),
            }
        }
        Ok(options)
    }

    fn number(flag: &str, value: &str) -> Result<u64, String> {
        value.parse().map_err(|_| format!("{flag}: {value} is not a number"))
    }

    /// Returns the generator of case `index`.
    fn generator_of(&self, index: u64) -> Generator {
        match self.generator {
            Some(generator) => generator,
            None => Generator::ALL[(index % Generator::ALL.len() as u64) as usize],
        }
    }
}

/// Adds the text of every `.rg` file under `folder` to `texts`, in the order of the file names, so that a seed picks the same file
/// each time.
fn read_corpus(folder: &Path, texts: &mut Vec<String>) -> Result<(), String> {
    let mut paths = Vec::new();
    for entry in fs::read_dir(folder).map_err(|error| format!("{}: {error}", folder.display()))? {
        paths.push(entry.map_err(|error| format!("{}: {error}", folder.display()))?.path());
    }
    paths.sort();
    for path in paths {
        if path.is_dir() {
            read_corpus(&path, texts)?;
        } else if path.extension().is_some_and(|extension| extension == "rg") && fs::metadata(&path).is_ok_and(|file| file.len() <= MAX_CORPUS_FILE) {
            // A file that is not UTF-8 is left out.
            if let Ok(text) = fs::read_to_string(&path) {
                texts.push(text);
            }
        }
    }
    Ok(())
}

/// Runs the cases it receives, on a thread of its own. So the main thread can give up on a case that hangs.
fn work(limits: Limits, slow: Duration, cases: Receiver<String>, reports: Sender<Report>) {
    let runner = Runner::new(limits, slow);
    for text in cases {
        if reports.send(runner.run(&text)).is_err() {
            return;
        }
    }
}

/// Counts the endings of a session.
#[derive(Default)]
struct Counts {
    endings: Vec<(&'static str, u64)>,
    findings: u64,
}

impl Counts {
    fn add(&mut self, ending: &'static str) {
        match self.endings.iter_mut().find(|(name, _)| *name == ending) {
            Some((_, count)) => *count += 1,
            None => self.endings.push((ending, 1)),
        }
    }

    fn print(&self) {
        let mut line = String::new();
        for (ending, count) in &self.endings {
            line.push_str(&format!("{ending}: {count}, "));
        }
        println!("{line}findings: {}", self.findings);
    }
}

/// Runs the saved case `file` again and prints how it ends.
fn replay(options: &Options, file: &Path) -> Result<ExitCode, String> {
    let text = fs::read_to_string(file).map_err(|error| format!("{}: {error}", file.display()))?;
    let report = Runner::new(options.limits, options.slow).run(&text);
    println!("{}: {} ({:.3} s)", report.ending, report.detail, report.elapsed.as_secs_f64());
    match report.finding {
        Some(finding) => {
            println!("{}: {finding:?}", finding.rule());
            Ok(ExitCode::from(1))
        }
        None => Ok(ExitCode::SUCCESS),
    }
}

fn fuzz(options: &Options) -> Result<ExitCode, String> {
    if let Some(file) = &options.file {
        return replay(options, file);
    }
    let names = Names::scheme();
    let mut corpus = Vec::new();
    if let Some(folder) = &options.corpus {
        read_corpus(folder, &mut corpus)?;
    }
    if !options.print {
        fs::create_dir_all(&options.out).map_err(|error| format!("{}: {error}", options.out.display()))?;
    }
    let (send_case, cases) = mpsc::channel();
    let (send_report, reports) = mpsc::channel();
    let (limits, slow) = (options.limits, options.slow);
    std::thread::Builder::new()
        .name("fuzz".to_owned())
        // The runtime must not need a deep native stack, so the worker gets a small one.
        .stack_size(1 << 20)
        .spawn(move || work(limits, slow, cases, send_report))
        .map_err(|error| format!("worker thread: {error}"))?;
    let mut counts = Counts::default();
    for index in 0..options.cases {
        let seed = options.seed.wrapping_add(index);
        let generator = options.generator_of(index);
        let text = generator.program(&mut Rng::new(seed), &names, &corpus);
        if options.print {
            println!(";; seed {seed}, generator {}\n{text}", generator.name());
            continue;
        }
        // The case is on disk before it runs, in case the run aborts the process.
        let current = options.out.join("current.rg");
        let header = format!(";; seed {seed}, generator {}\n", generator.name());
        fs::write(&current, format!("{header}{text}")).map_err(|error| format!("{}: {error}", current.display()))?;
        send_case.send(text.clone()).map_err(|_| "the worker thread stopped".to_owned())?;
        let report = match reports.recv_timeout(options.timeout) {
            Ok(report) => report,
            Err(RecvTimeoutError::Timeout) => {
                let kept = options.out.join(format!("hang-{}-{seed}.rg", generator.name()));
                fs::write(&kept, format!("{header}{text}")).map_err(|error| format!("{}: {error}", kept.display()))?;
                counts.print();
                println!("hang: seed {seed}, generator {}: kept as {}", generator.name(), kept.display());
                println!("the run cannot be stopped: start again with --seed {}", seed.wrapping_add(1));
                return Ok(ExitCode::from(2));
            }
            Err(RecvTimeoutError::Disconnected) => return Err(format!("the worker thread stopped at seed {seed}")),
        };
        counts.add(report.ending);
        if options.verbose || options.cases == 1 {
            let detail = report.detail.lines().next().unwrap_or_default();
            println!("seed {seed}, generator {}: {} ({:.3} s) {detail}", generator.name(), report.ending, report.elapsed.as_secs_f64());
        }
        if let Some(finding) = &report.finding {
            counts.findings += 1;
            let kept = options.out.join(format!("{}-{}-{seed}.rg", finding.rule(), generator.name()));
            fs::write(&kept, format!("{header};; {finding:?}\n{text}")).map_err(|error| format!("{}: {error}", kept.display()))?;
            println!("{}: seed {seed}, generator {}: {finding:?}", finding.rule(), generator.name());
        }
    }
    if options.print {
        return Ok(ExitCode::SUCCESS);
    }
    counts.print();
    if counts.findings > 0 {
        return Ok(ExitCode::from(1));
    }
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let options = match Options::parse(&arguments) {
        Ok(options) => options,
        Err(problem) => {
            eprintln!("{problem}\n{USAGE}");
            return ExitCode::from(64);
        }
    };
    match fuzz(&options) {
        Ok(code) => code,
        Err(problem) => {
            eprintln!("{problem}");
            ExitCode::from(70)
        }
    }
}
