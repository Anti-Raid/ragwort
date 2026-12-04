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
//! # Compilers
//!
//! The REPL compiles its input with the quick compiler (`ragwort-quick`), which compiles fast and does not optimize. `--quick` compiles the
//! modules and the entry point with it too. The two compilers share no code past the front end, so a program that runs differently
//! with `--quick` points at a bug in one of them. The libraries of Scheme are always compiled by the full compiler.
//!
//! `--show` writes the value of each top-level form of the entry point as it runs, as the REPL does, so that runs with and without
//! `--quick` can be compared by their output.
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
//! - A file that ends in `.rg` is Scheme, and a file that ends in `.rgn` is native ragwort. Other files
//!   are ignored. The files of a folder make up one module and are read in the order of their names.

#[cfg(test)]
#[path = "tests/args.rs"]
mod tests;

use std::path::{Path, PathBuf};

use ragwort_modules_core::Language;

pub const USAGE: &str = "\
usage:
  ragwort [name=folder]... entry.rg            run entry.rg
  ragwort [name=folder]...                     open a REPL
  ragwort compile [name=folder]... [entry.rg]  compile, and print the bytecode
  ragwort compile -o file [name=folder]...     compile, and save the modules as an image

  name=folder   the files in folder are the module `name`; `=folder` names it as the folder
  --image file  start from the modules an image holds
  --heap size   limit the program's memory, such as `--heap 16m` (k, m and g are binary units)
  --quick       compile with the quick compiler, as the REPL does
  --show        write the value of each top-level form of the entry point
  .rg files are Scheme, .rgn files are native ragwort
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
    /// Whether `--quick` asks for the quick compiler.
    pub quick: bool,
    /// Whether `--show` asks for the value of each top-level form.
    pub show: bool,
    pub modules: Vec<ModuleDir>,
}

/// Returns the language of the file at `path`, judged by its extension, or `None` if the file is not a source file.
pub fn language(path: &Path) -> Option<Language> {
    match path.extension()?.to_str()? {
        "rg" => Some(Language::Scheme),
        "rgn" => Some(Language::Native),
        _ => None,
    }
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

/// Parses `args`, the arguments after the program's name, into a command. Returns an error message if the arguments are invalid.
pub fn parse(args: impl IntoIterator<Item = String>) -> Result<Command, String> {
    let mut args = args.into_iter().peekable();
    let compile = args.next_if(|arg| arg == "compile").is_some();
    let mut modules: Vec<ModuleDir> = Vec::new();
    let (mut entry, mut image, mut output, mut heap) = (None, None, None, None);
    let (mut quick, mut show) = (false, false);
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
        if arg == "--quick" {
            quick = true;
            continue;
        }
        if arg == "--show" {
            show = true;
            continue;
        }
        if arg.starts_with('-') {
            return Err(format!("unknown option `{arg}`"));
        }
        if entry.is_some() {
            return Err(format!("`{arg}` comes after the entry point, which is last"));
        }
        let Some((name, folder)) = arg.split_once('=') else {
            if language(Path::new(&arg)).is_none() {
                return Err(format!("`{arg}` is neither `name=folder` nor a `.rg` or `.rgn` file"));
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
    let from = Source { heap, image, quick, show, modules };
    match (compile, output) {
        (false, Some(_)) => Err("`-o` goes with `compile`".to_string()),
        (false, None) => Ok(Command::Run { from, entry }),
        (true, _) if from.modules.is_empty() && entry.is_none() => Err("`compile` needs a module or an entry point".to_string()),
        (true, Some(_)) if entry.is_some() => Err("an image holds modules, which have run: give the entry point when you run it".to_string()),
        (true, Some(to)) => Ok(Command::Save { from, to }),
        (true, None) => Ok(Command::Compile { from, entry }),
    }
}
