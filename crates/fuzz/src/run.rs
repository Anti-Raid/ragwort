//! Runs a case and checks the rules.

use std::cell::{Cell, RefCell};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;
use std::sync::Once;
use std::time::{Duration, Instant};

use ragwort::{Bundle, Error, Limits, Module, ModuleBuilder, Ragwort, SCHEME};

thread_local! {
    /// The message and position of the last panic of a run on this thread.
    static PANIC: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Whether this thread is inside [`Runner::run`].
    static RUNNING: Cell<bool> = const { Cell::new(false) };
}

/// Sets the panic hook once for the process.
static HOOK: Once = Once::new();

/// A stand-in for the command line's module `repl`, which programs of a corpus print with. It prints nothing.
const REPL: &str = "(provide display write newline) (define display (lambda (value) #f)) (define write (lambda (value) #f)) (define newline (lambda () #f))";

/// A rule that a run broke.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Finding {
    /// The run panicked, with this message.
    Panic(String),
    /// The run took this long, which is more than its fuel should allow.
    Slow(Duration),
    /// The run stopped with an error that is not one of the program: a fault of the executor, or an error of the embedding.
    Fault(String),
    /// The run ended in a way that should leave the runtime usable, and the runtime did not run the next program.
    Unusable(String),
}

impl Finding {
    /// Returns the name of the rule, for the name of a saved case.
    pub fn rule(&self) -> &'static str {
        match self {
            Finding::Panic(_) => "panic",
            Finding::Slow(_) => "slow",
            Finding::Fault(_) => "fault",
            Finding::Unusable(_) => "unusable",
        }
    }
}

/// How a run ended.
#[derive(Clone, Debug)]
pub struct Report {
    /// The kind of ending, for the counts of a session: `ok`, `raised`, `compile error`, `out of fuel`, ...
    pub ending: &'static str,
    /// The message of the error that ended the run, or nothing.
    pub detail: String,
    pub elapsed: Duration,
    pub finding: Option<Finding>,
}

impl Report {
    fn new(ending: &'static str, detail: String, finding: Option<Finding>) -> Self {
        Self { ending, detail, elapsed: Duration::ZERO, finding }
    }
}

/// Runs cases, each in a runtime of its own.
pub struct Runner {
    bundle: Rc<Bundle>,
    limits: Limits,
    /// A run that takes longer is reported as [`Finding::Slow`].
    slow: Duration,
}

impl Runner {
    /// Makes a runner for the calling thread. It wraps the panic hook: the panic of a run is kept for its report and not
    /// printed. Any other panic goes to the hook that was set before.
    ///
    /// # Panics
    ///
    /// Panics if Scheme's libraries do not build.
    pub fn new(limits: Limits, slow: Duration) -> Self {
        HOOK.call_once(|| {
            let previous = std::panic::take_hook();
            std::panic::set_hook(Box::new(move |panic| {
                if RUNNING.get() {
                    PANIC.with(|slot| *slot.borrow_mut() = Some(panic.to_string()));
                } else {
                    previous(panic);
                }
            }));
        });
        let bundle = Ragwort::build_bundle(&[&SCHEME], 64 << 20).expect("Scheme's libraries build");
        Self { bundle: Rc::new(bundle), limits, slow }
    }

    /// Runs the program `text` and checks the rules.
    pub fn run(&self, text: &str) -> Report {
        let started = Instant::now();
        RUNNING.set(true);
        let ran = catch_unwind(AssertUnwindSafe(|| self.checked(text)));
        RUNNING.set(false);
        let mut report = match ran {
            Ok(report) => report,
            Err(_) => {
                let message = PANIC.with(|slot| slot.borrow_mut().take()).unwrap_or_else(|| "no message".to_owned());
                Report::new("panic", message.clone(), Some(Finding::Panic(message)))
            }
        };
        report.elapsed = started.elapsed();
        if report.finding.is_none() && report.elapsed > self.slow {
            report.finding = Some(Finding::Slow(report.elapsed));
        }
        report
    }

    /// Runs `text` in a new runtime and checks every rule but the time.
    fn checked(&self, text: &str) -> Report {
        let ragwort = match Ragwort::new(Rc::clone(&self.bundle), self.limits) {
            Ok(ragwort) => ragwort,
            Err(error) => return Report::new("no runtime", error.to_string(), Some(Finding::Fault(error.to_string()))),
        };
        let repl = match ModuleBuilder::new("repl").file("repl.rg", REPL).run(&ragwort) {
            Ok((repl, _)) => repl,
            Err(error) => return Report::new("no runtime", error.to_string(), Some(Finding::Fault(error.to_string()))),
        };
        let (ending, usable, detail) = match Self::program(text, &repl).run(&ragwort) {
            Ok(_) => ("ok", true, String::new()),
            Err(error @ Error::Compile(_)) => ("compile error", true, error.to_string()),
            Err(error @ Error::Raised { .. }) => ("raised", true, error.to_string()),
            // The exits of a run out of fuel may not finish, and the runtime is then unusable by design.
            Err(error @ Error::OutOfFuel) => ("out of fuel", false, error.to_string()),
            Err(error @ Error::OutOfMemory) => ("out of memory", false, error.to_string()),
            // A panic does not get here, so this is a run out of fuel whose exits did not finish in the cleanup fuel.
            Err(error @ Error::Poisoned) => ("cleanup out of fuel", false, error.to_string()),
            Err(error) => return Report::new("fault", error.to_string(), Some(Finding::Fault(error.to_string()))),
        };
        if usable {
            match Self::program("1", &repl).run(&ragwort) {
                // The program's own module can hold most of the heap, and it stays alive.
                Ok(_) | Err(Error::OutOfMemory) => {}
                Err(error) => return Report::new(ending, detail, Some(Finding::Unusable(format!("after {ending}: {error}")))),
            }
        }
        Report::new(ending, detail, None)
    }

    fn program(text: &str, repl: &Module) -> ModuleBuilder {
        ModuleBuilder::new("main").file("main.rg", text.to_owned()).require(repl)
    }
}
