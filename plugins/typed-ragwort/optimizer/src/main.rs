//! The command `ragwort-optimizer`.
#![forbid(unsafe_code)]

use std::io::Write;
use std::path::Path;
use std::process::ExitCode;

use ragwort_optimizer::{Cache, Compiled, Report, Session, Verdict};

const USAGE: &str = "\
usage: ragwort-optimizer check [--runtime file] [--no-cache] [name=path ...] main.rg

Checks the types of main.rg. Give each module that it requires as name=path, in the order in which they require each other. Those are checked too, and then run, since their macros
can be needed.

The compiled runtime is kept in your cache folder, so later starts are faster. --no-cache compiles it again and keeps nothing.";

/// The runtime file of this repository.
const RUNTIME: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");

/// What the command line asks for.
struct Command {
    runtime: String,
    /// Whether the compiled runtime is kept in a file.
    cache: bool,
    /// The names and paths of the modules. The last one is the module to check.
    modules: Vec<(String, String)>,
}

impl Command {
    fn read(arguments: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut arguments = arguments;
        if arguments.next().as_deref() != Some("check") {
            return Err(USAGE.to_string());
        }
        let (mut runtime, mut cache, mut modules, mut main) = (RUNTIME.to_string(), true, Vec::new(), None);
        while let Some(argument) = arguments.next() {
            if main.is_some() {
                return Err(format!("unexpected `{argument}` after the module to check"));
            }
            if argument == "--runtime" {
                runtime = arguments.next().ok_or("`--runtime` needs a file")?;
            } else if argument == "--no-cache" {
                cache = false;
            } else if argument.starts_with("--") {
                return Err(format!("unknown option `{argument}`\n\n{USAGE}"));
            } else if let Some((name, path)) = argument.split_once('=') {
                modules.push((name.to_string(), path.to_string()));
            } else {
                main = Some(argument);
            }
        }
        let path = main.ok_or(USAGE)?;
        let name = Path::new(&path).file_stem().map(|stem| stem.to_string_lossy().into_owned()).ok_or_else(|| format!("`{path}` is no file"))?;
        modules.push((name, path));
        Ok(Self { runtime, cache, modules })
    }

    /// Runs the command, and returns whether all modules are right.
    fn run(&self) -> Result<bool, String> {
        let asset = std::fs::read(&self.runtime).map_err(|error| format!("cannot read {}: {error}", self.runtime))?;
        let compiled = match Cache::of_user().filter(|_| self.cache) {
            Some(cache) => Compiled::cached(&asset, &cache),
            None => Compiled::new(&asset),
        };
        let compiled = compiled.map_err(|error| error.to_string())?;
        let mut session = Session::start(&compiled).map_err(|error| error.to_string())?;
        let last = self.modules.len() - 1;
        let mut reports = Vec::with_capacity(self.modules.len());
        for (index, (name, path)) in self.modules.iter().enumerate() {
            let source = std::fs::read_to_string(path).map_err(|error| format!("cannot read {path}: {error}"))?;
            let report = if index == last {
                session.check(name, path, &source)
            } else {
                session.add(name, path, &source)
            };
            let report = report.map_err(|error| format!("{path}: {error}"))?;
            let is_wrong = report.is_wrong();
            reports.push(report);
            // The modules after a wrong one cannot be expanded, or would give the same mistake again.
            if is_wrong {
                break;
            }
        }
        // Without typed code, there are no types to break.
        let has_types = reports.iter().any(|report| report.verdict != Verdict::Untyped);
        for report in &mut reports {
            if !has_types {
                report.dangers.clear();
            }
            // A closed pipe is no reason to fail.
            let _written = writeln!(std::io::stdout(), "{report}");
        }
        Ok(!reports.iter().any(Report::is_wrong))
    }
}

fn main() -> ExitCode {
    match Command::read(std::env::args().skip(1)).and_then(|command| command.run()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(message) => {
            let _written = writeln!(std::io::stderr(), "{message}");
            ExitCode::from(2)
        }
    }
}
