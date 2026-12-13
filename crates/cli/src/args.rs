//! Parses the command line.
//!
//! ```text
//! ragwort [name=folder]... entry.rg            runs entry.rg
//! ragwort [name=folder]...                     opens a REPL
//! ragwort compile [name=folder]... [entry.rg]  compiles, and prints the bytecode
//! ragwort compile -o file [name=folder]...     compiles, and saves an image
//! ```
//!
//! # Images
//!
//! `compile -o core.img core=lib/core` compiles and runs the modules that it names and saves them
//! to `core.img`. `--image core.img` works with any of the commands and starts from the modules that the image
//! holds. So `ragwort --image core.img bot.rg` runs `bot.rg` without compiling `core` again.
//!
//! - A module in an image has already run. It does not run again when the image is loaded. So
//!   an effect of running it, such as writing a line, happens once, when the image is made.
//! - `compile --image core.img -o more.img extra=lib/extra` makes an image that holds both `core` and `extra`.
//! - An image works only with the build of `ragwort` that made it.
//!
//! # Output
//!
//! `--show` writes the value of each top-level form of the entry point as it runs, as the REPL does.
//!
//! # Memory
//!
//! `--heap size` sets the program's memory limit, which defaults to the capacity of the object region (64 MiB unless `ragwort` was built with another). The size is a whole number of bytes with an optional binary unit suffix: `--heap 16m` allows 16 MiB, and `k` and `g` select KiB and GiB.
//!
//! - The limit covers every object and every value the program holds outside the object region, such as source text and compiled code.
//! - A program that exceeds the limit stops with an out-of-memory error.
//!
//! # Modules
//!
//! `name=folder` makes the files in `folder` the module `name`. Code requires the module by that
//! name: `ragwort lib/text=src/text main.rg` lets `main.rg` use `(require lib/text)`.
//!
//! - The name can be omitted: `=lib/text` means `lib/text=lib/text`.
//! - A source file ends in `.rg` and is written in Scheme. Other files are ignored. The files of a folder make up one module and
//!   are read in the order of their names.

#[cfg(test)]
#[path = "tests/args.rs"]
mod tests;

use std::path::{Path, PathBuf};

use ragwort_compiler::{CompilerOptions, Cp0Passes, Passes};

pub const USAGE: &str = "\
usage:
  ragwort [name=folder]... entry.rg            run entry.rg
  ragwort [name=folder]...                     open a REPL
  ragwort compile [name=folder]... [entry.rg]  compile, and print the bytecode
  ragwort compile -o file [name=folder]...     compile, and save the modules as an image

  name=folder   the files in folder are the module `name`; `=folder` names it as the folder
  --image file  start from the modules an image holds
  --heap size   limit the program's memory, such as `--heap 16m` (k, m and g are binary units)
  --show        write the value of each top-level form of the entry point
  --no-cp0 parts  turn off parts of the first optimizer, such as `inline,fold`, or `all`
                 (parts: inline, wrappers, beta, fold, rewrite, facts, branches, propagate; the program runs the same)
  --no-pass names skip optional compiler passes, such as `licm,merge`, or `all`
                 (passes: split, cp0, escapes, locals, prune, types, contify, cases, merge, licm; the program runs the same)
  --abort-trials  abort every inlining trial (checks the compiler; same code as `--no-cp0 inline,wrappers`)
";

/// A module that the command line names. Its files are the source files in `folder`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleDir {
    pub name: String,
    pub folder: PathBuf,
}

/// The command that the command line asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    Help,
    /// Runs `entry`, or opens a REPL if there is no `entry`.
    Run { from: Source, entry: Option<PathBuf> },
    /// Compiles the modules and `entry`, and prints their bytecode.
    Compile { from: Source, entry: Option<PathBuf> },
    /// Compiles the modules, and saves them to the file as an image.
    Save { from: Source, to: PathBuf },
}

/// The sources of a command's modules: an image if the command starts from one, and module folders.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Source {
    /// The memory limit given by `--heap`, in bytes.
    pub heap: Option<usize>,
    pub image: Option<PathBuf>,
    /// Whether `--show` asks for the value of each top-level form.
    pub show: bool,
    /// The compiler's settings, as `--no-pass`, `--no-cp0` and `--abort-trials` give them.
    pub options: CompilerOptions,
    pub modules: Vec<ModuleDir>,
}

/// Returns whether the file at `path` is a source file, judged by its extension `.rg`.
pub fn is_source(path: &Path) -> bool {
    path.extension().is_some_and(|extension| extension == "rg")
}

/// Parses a memory size such as `16m`: a whole number of bytes with an optional binary unit suffix `k`, `m` or `g`. Returns `None` for zero, for a malformed size, and for a size that overflows `usize`.
fn size(text: &str) -> Option<usize> {
    let (digits, shift) = match text.char_indices().last()? {
        (at, 'k' | 'K') => (&text[..at], 10),
        (at, 'm' | 'M') => (&text[..at], 20),
        (at, 'g' | 'G') => (&text[..at], 30),
        _ => (text, 0),
    };
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    let count: usize = digits.parse().ok()?;
    count.checked_mul(1 << shift).filter(|&bytes| bytes > 0)
}

/// Parses the passes that `--no-pass` names: `all`, or names joined by commas.
fn pass_names(text: &str) -> Result<Passes, String> {
    if text == "all" {
        return Ok(Passes::all());
    }
    let mut passes = Passes::empty();
    for name in text.split(',') {
        // The flags are named in capitals, and the command line spells them in lower case.
        let Some(pass) = Passes::from_name(&name.to_ascii_uppercase()).filter(|_| name == name.to_ascii_lowercase()) else {
            return Err(format!("`{name}` is not an optional pass: use `split`, `cp0`, `escapes`, `locals`, `prune`, `types`, `contify`, `cases`, `merge`, `licm` or `all`"));
        };
        passes |= pass;
    }
    Ok(passes)
}

/// Parses the parts of cp0 that `--no-cp0` names: `all`, or names joined by commas.
fn cp0_parts(text: &str) -> Result<Cp0Passes, String> {
    if text == "all" {
        return Ok(Cp0Passes::all());
    }
    let mut parts = Cp0Passes::empty();
    for name in text.split(',') {
        // The flags are named in capitals, and the command line spells them in lower case.
        let Some(part) = Cp0Passes::from_name(&name.to_ascii_uppercase()).filter(|_| name == name.to_ascii_lowercase()) else {
            return Err(format!("`{name}` is not a part of cp0: use `inline`, `wrappers`, `beta`, `fold`, `rewrite`, `facts`, `branches`, `propagate` or `all`"));
        };
        parts |= part;
    }
    Ok(parts)
}

/// Parses `args`, the arguments after the program's name, into a command. Returns an error message if the arguments are invalid.
pub fn parse(args: impl IntoIterator<Item = String>) -> Result<Command, String> {
    let mut args = args.into_iter().peekable();
    let compile = args.next_if(|arg| arg == "compile").is_some();
    let mut modules: Vec<ModuleDir> = Vec::new();
    let (mut entry, mut image, mut output, mut heap) = (None, None, None, None);
    let mut show = false;
    let mut cp0 = Cp0Passes::all();
    let mut passes = Passes::all();
    let mut abort_trials = false;
    while let Some(arg) = args.next() {
        if arg == "-h" || arg == "--help" {
            return Ok(Command::Help);
        }
        if arg == "--image" || arg == "-o" {
            let file = if arg == "-o" {
                &mut output
            } else {
                &mut image
            };
            if file.is_some() {
                return Err(format!("`{arg}` is given twice"));
            }
            *file = Some(PathBuf::from(args.next().ok_or_else(|| format!("`{arg}` needs a file"))?));
            continue;
        }
        if arg == "--heap" {
            if heap.is_some() {
                return Err("`--heap` is given twice".to_string());
            }
            let text = args.next().ok_or("`--heap` needs a size")?;
            heap = Some(size(&text).ok_or_else(|| format!("`{text}` is not a size such as `16m`"))?);
            continue;
        }
        if arg == "--show" {
            show = true;
            continue;
        }
        if arg == "--abort-trials" {
            abort_trials = true;
            continue;
        }
        if arg == "--no-pass" {
            let names = args.next().ok_or("`--no-pass` needs passes such as `licm,merge`, or `all`")?;
            passes = passes.difference(pass_names(&names)?);
            continue;
        }
        if arg == "--no-cp0" {
            let parts = args.next().ok_or("`--no-cp0` needs parts such as `inline,fold`, or `all`")?;
            cp0 = cp0.difference(cp0_parts(&parts)?);
            continue;
        }
        if arg.starts_with('-') {
            return Err(format!("unknown option `{arg}`"));
        }
        if entry.is_some() {
            return Err(format!("`{arg}` comes after the entry point, which is last"));
        }
        let Some((name, folder)) = arg.split_once('=') else {
            if !is_source(Path::new(&arg)) {
                return Err(format!("`{arg}` is neither `name=folder` nor a `.rg` file"));
            }
            entry = Some(PathBuf::from(arg));
            continue;
        };
        if folder.is_empty() {
            return Err(format!("`{arg}` names no folder"));
        }
        let name = if name.is_empty() {
            folder.trim_end_matches('/')
        } else {
            name
        };
        if modules.iter().any(|module| module.name == name) {
            return Err(format!("the module `{name}` is given twice"));
        }
        modules.push(ModuleDir { name: name.to_string(), folder: PathBuf::from(folder) });
    }
    let from = Source { heap, image, show, options: CompilerOptions { passes, cp0, abort_trials }, modules };
    match (compile, output) {
        (false, Some(_)) => Err("`-o` goes with `compile`".to_string()),
        (false, None) => Ok(Command::Run { from, entry }),
        (true, _) if from.modules.is_empty() && entry.is_none() => Err("`compile` needs a module or an entry point".to_string()),
        (true, Some(_)) if entry.is_some() => Err("an image holds modules, which have run: give the entry point when you run it".to_string()),
        (true, Some(to)) => Ok(Command::Save { from, to }),
        (true, None) => Ok(Command::Compile { from, entry }),
    }
}
