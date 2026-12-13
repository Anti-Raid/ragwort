use std::path::PathBuf;

use super::*;

fn parsed(args: &[&str]) -> Result<Command, String> {
    parse(args.iter().map(|arg| arg.to_string()))
}

fn dir(name: &str, folder: &str) -> ModuleDir {
    ModuleDir { name: name.into(), folder: folder.into() }
}

fn from(modules: Vec<ModuleDir>) -> Source {
    Source { heap: None, show: false, options: CompilerOptions::DEFAULT, image: None, modules }
}

#[test]
fn the_command_line_names_modules_then_an_entry_point() {
    assert_eq!(parsed(&[]), Ok(Command::Run { from: from(vec![]), entry: None }));
    assert_eq!(parsed(&["main.rg"]), Ok(Command::Run { from: from(vec![]), entry: Some(PathBuf::from("main.rg")) }));
    let modules = vec![dir("lib/text", "src/text"), dir("lib/foo", "lib/foo"), dir("up", "../up")];
    let args = ["lib/text=src/text", "=lib/foo/", "up=../up", "bot/main.rg"];
    assert_eq!(parsed(&args), Ok(Command::Run { from: from(modules.clone()), entry: Some(PathBuf::from("bot/main.rg")) }));
    assert_eq!(parsed(&args[..3]), Ok(Command::Run { from: from(modules.clone()), entry: None }));
    assert_eq!(parsed(&["compile", "lib/text=src/text", "=lib/foo/", "up=../up"]), Ok(Command::Compile { from: from(modules), entry: None }));
    assert_eq!(parsed(&["compile", "main.rg"]), Ok(Command::Compile { from: from(vec![]), entry: Some(PathBuf::from("main.rg")) }));
    assert_eq!(parsed(&["--help"]), Ok(Command::Help));
    assert_eq!(parsed(&["a=b", "-h"]), Ok(Command::Help));
}

#[test]
fn the_command_line_names_images() {
    let core = Source { heap: None, show: false, options: CompilerOptions::DEFAULT, image: Some(PathBuf::from("core.img")), modules: vec![] };
    assert_eq!(parsed(&["--image", "core.img", "bot.rg"]), Ok(Command::Run { from: core.clone(), entry: Some(PathBuf::from("bot.rg")) }));
    assert_eq!(parsed(&["--image", "core.img"]), Ok(Command::Run { from: core.clone(), entry: None }));
    assert_eq!(parsed(&["compile", "--image", "core.img", "bot.rg"]), Ok(Command::Compile { from: core, entry: Some(PathBuf::from("bot.rg")) }));
    let saved = Command::Save { from: from(vec![dir("core", "lib/core")]), to: PathBuf::from("core.img") };
    assert_eq!(parsed(&["compile", "-o", "core.img", "core=lib/core"]), Ok(saved.clone()));
    assert_eq!(parsed(&["compile", "core=lib/core", "-o", "core.img"]), Ok(saved));
    let more = Source { heap: None, show: false, options: CompilerOptions::DEFAULT, image: Some(PathBuf::from("core.img")), modules: vec![dir("extra", "lib/extra")] };
    assert_eq!(parsed(&["compile", "--image", "core.img", "-o", "more.img", "extra=lib/extra"]), Ok(Command::Save { from: more, to: PathBuf::from("more.img") }));
}

#[test]
fn a_command_line_that_is_wrong_says_how() {
    for (args, part) in [
        (&["compile"][..], "needs a module or an entry point"),
        (&["main.rg", "a=b"], "after the entry point"),
        (&["main.rg", "other.rg"], "after the entry point"),
        (&["main.txt"], "neither"),
        (&["main"], "neither"),
        (&["a="], "names no folder"),
        (&["a=b", "a=c"], "given twice"),
        (&["=b", "b=c"], "given twice"),
        (&["--fast"], "unknown option"),
        (&["--image"], "needs a file"),
        (&["compile", "a=b", "-o"], "needs a file"),
        (&["--image", "a.img", "--image", "b.img"], "given twice"),
        (&["-o", "a.img", "a=b"], "goes with `compile`"),
        (&["compile", "-o", "a.img"], "needs a module"),
        (&["compile", "-o", "a.img", "a=b", "main.rg"], "give the entry point when you run it"),
    ] {
        let error = parsed(args).unwrap_err();
        assert!(error.contains(part), "{args:?}: {error}");
    }
}

#[test]
fn a_source_file_ends_in_rg() {
    assert!(is_source(Path::new("a/main.rg")));
    assert!(!is_source(Path::new("main.rgn")));
    assert!(!is_source(Path::new("notes.md")));
    assert!(!is_source(Path::new("rg")));
}

#[test]
fn the_command_line_sets_the_memory_limit() {
    fn limited(heap: usize) -> Source {
        Source { heap: Some(heap), show: false, options: CompilerOptions::DEFAULT, image: None, modules: vec![] }
    }
    assert_eq!(parsed(&["--heap", "16m", "bot.rg"]), Ok(Command::Run { from: limited(16 << 20), entry: Some(PathBuf::from("bot.rg")) }));
    assert_eq!(parsed(&["--heap", "512K"]), Ok(Command::Run { from: limited(512 << 10), entry: None }));
    assert_eq!(parsed(&["compile", "--heap", "1g", "main.rg"]), Ok(Command::Compile { from: limited(1 << 30), entry: Some(PathBuf::from("main.rg")) }));
    assert_eq!(parsed(&["--heap", "4096"]), Ok(Command::Run { from: limited(4096), entry: None }));
    for wrong in ["", "m", "0", "0m", "-1", "1.5m", "16mb", "+3", "99999999999999999999", "18446744073709551615k"] {
        assert_eq!(parsed(&["--heap", wrong]), Err(format!("`{wrong}` is not a size such as `16m`")));
    }
    assert_eq!(parsed(&["--heap"]), Err("`--heap` needs a size".to_string()));
    assert_eq!(parsed(&["--heap", "1m", "--heap", "2m"]), Err("`--heap` is given twice".to_string()));
}

#[test]
fn the_command_line_turns_off_parts_of_cp0() {
    fn with(cp0: Cp0Passes, abort_trials: bool) -> Source {
        Source { heap: None, show: false, options: CompilerOptions { passes: Passes::all(), cp0, abort_trials }, image: None, modules: vec![] }
    }
    fn run(from: Source) -> Result<Command, String> {
        Ok(Command::Run { from, entry: None })
    }
    assert_eq!(parsed(&["--no-cp0", "all"]), run(with(Cp0Passes::empty(), false)));
    assert_eq!(parsed(&["--no-cp0", "inline,fold"]), run(with(Cp0Passes::all().difference(Cp0Passes::INLINE | Cp0Passes::FOLD), false)));
    assert_eq!(parsed(&["--no-cp0", "wrappers", "--no-cp0", "propagate"]), run(with(Cp0Passes::all().difference(Cp0Passes::WRAPPERS | Cp0Passes::PROPAGATE), false)));
    assert_eq!(parsed(&["--abort-trials"]), run(with(Cp0Passes::all(), true)));
    assert_eq!(parsed(&["--no-cp0", "inline,more"]), Err("`more` is not a part of cp0: use `inline`, `wrappers`, `beta`, `fold`, `rewrite`, `facts`, `branches`, `propagate` or `all`".to_string()));
    assert_eq!(parsed(&["--no-cp0", "INLINE"]), Err("`INLINE` is not a part of cp0: use `inline`, `wrappers`, `beta`, `fold`, `rewrite`, `facts`, `branches`, `propagate` or `all`".to_string()));
    assert_eq!(parsed(&["--no-cp0"]), Err("`--no-cp0` needs parts such as `inline,fold`, or `all`".to_string()));
}

#[test]
fn the_command_line_skips_passes() {
    fn without(passes: Passes) -> Result<Command, String> {
        let options = CompilerOptions { passes: Passes::all().difference(passes), ..CompilerOptions::DEFAULT };
        Ok(Command::Run { from: Source { heap: None, show: false, options, image: None, modules: vec![] }, entry: None })
    }
    assert_eq!(parsed(&["--no-pass", "all"]), without(Passes::all()));
    assert_eq!(parsed(&["--no-pass", "licm,merge", "--no-pass", "cp0"]), without(Passes::LICM | Passes::MERGE | Passes::CP0));
    assert_eq!(parsed(&["--no-pass", "split"]), without(Passes::SPLIT));
    assert_eq!(parsed(&["--no-pass", "fold"]), Err("`fold` is not an optional pass: use `split`, `cp0`, `escapes`, `locals`, `prune`, `types`, `contify`, `cases`, `merge`, `licm` or `all`".to_string()));
    assert_eq!(parsed(&["--no-pass"]), Err("`--no-pass` needs passes such as `licm,merge`, or `all`".to_string()));
}
