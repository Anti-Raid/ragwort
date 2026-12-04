//! Measures the memory of many arenas in one process, as a bot that keeps one arena for each guild has.
//!
//! Each arena loads the libraries of Scheme from the image, then the module in `tenant_bot.rg`, without its last form. The last form handles
//! 2,000 events. The lines printed are the process's resident memory for each arena, on average, after each phase:
//!
//! - `loaded`: the libraries and the module are loaded.
//! - `loaded, trimmed`: after a collection and [`Arena::trim`].
//! - `after events`: every arena has handled its events.
//! - `after events, trimmed`: after another collection and trim.
//!
//! Each line also shows the bytes of the pages that an arena holds, and the bytes of its live objects. The resident memory is the measure
//! that counts. It depends on the system's page size, which the first line shows.
//!
//! An argument sets the number of arenas: `tenant_bench 500`. The default is 200. With `--shared`, the arenas start from a [`Libraries`]
//! built once, as a program with many arenas should. Each arena then loads a library when its code requires it, and the arenas share
//! the frozen values of the libraries, such as their instructions. The module then requires `scheme`.

use std::process::Command;
use std::time::Instant;

use ragwort_front::libraries::Libraries;
use ragwort_front::module::NoModules;
use ragwort_modules_core::libraries::{Languages, SCHEME};
use ragwort_modules_core::{File, Language, Source, load};
use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_types::syntax::SyntaxSession;
use ragwort_vm::{MIN_SEGMENT, Machine, Outcome};

/// The module that each arena loads. Its last form handles the events.
const BOT: &str = include_str!("tenant_bot.rg");

/// The limit of each arena.
const LIMIT: usize = 32 << 20;

fn run<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) {
    let mut machine = Machine::new(mc, MIN_SEGMENT, thunk, &[]).expect("machine");
    loop {
        match machine.run(mc).expect("run") {
            Outcome::Paused => {}
            Outcome::Done(_) => return,
            outcome => panic!("{outcome:?}"),
        }
    }
}

/// Returns the resident memory of this process in bytes, as `ps` reports it.
fn resident() -> usize {
    let output = Command::new("ps").args(["-o", "rss=", "-p", &std::process::id().to_string()]).output().expect("ps");
    let kilobytes: usize = String::from_utf8_lossy(&output.stdout).trim().parse().expect("a number of kilobytes");
    kilobytes * 1024
}

/// Prints the resident memory of the process by kind of mapping, from `/proc/self/smaps`. Prints nothing on a system without it.
fn breakdown(count: usize) {
    let Ok(smaps) = std::fs::read_to_string("/proc/self/smaps") else { return };
    // The resident kilobytes of the arenas' regions, of the heap that malloc grows, of other anonymous mappings, and of files.
    let (mut regions, mut heap, mut other, mut files) = (0, 0, 0, 0);
    let mut kind = "";
    for line in smaps.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if let Some(range) = fields.first().filter(|first| first.contains('-') && !first.ends_with(':')) {
            let (start, end) = range.split_once('-').expect("a range");
            let size = usize::from_str_radix(end, 16).unwrap_or(0) - usize::from_str_radix(start, 16).unwrap_or(0);
            kind = match fields.get(5) {
                Some(&"[heap]") => "heap",
                Some(path) if path.starts_with('/') => "file",
                _ if size >= LIMIT => "region",
                _ => "other",
            };
        } else if fields.first() == Some(&"Rss:") {
            let kilobytes: usize = fields[1].parse().unwrap_or(0);
            match kind {
                "heap" => heap += kilobytes,
                "file" => files += kilobytes,
                "region" => regions += kilobytes,
                _ => other += kilobytes,
            }
        }
    }
    let per = |kilobytes: usize| kilobytes as f64 / count as f64;
    println!("  per arena: {:.1} KB in arena regions, {:.1} KB malloc heap, {:.1} KB other anonymous; {:.1} MB of files in all", per(regions), per(heap), per(other), files as f64 / 1024.0);
}

fn page_size() -> String {
    let output = Command::new("getconf").arg("PAGESIZE").output().expect("getconf");
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

/// Makes an arena that holds the libraries and the module. Root 0 holds the module, and root 1 the thunk of its last form.
fn tenant() -> Arena {
    let mut arena = Arena::new(LIMIT, 2);
    arena.mutate(|mc| {
        let (symbols, libraries) = ragwort_prebuilt_scheme::load(mc).expect("the image of this build");
        let session = SyntaxSession::new(mc, BOT).expect("session");
        let files = [File { language: Language::Scheme, session: &session }];
        let source = Source { name: "bot", hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[libraries.all()], internals: false };
        let loaded = load(mc, symbols, &source, &mut NoModules).expect("load");
        let (last, first) = loaded.thunks.split_last().expect("a form");
        for &thunk in first {
            run(mc, thunk);
        }
        mc.set_root(0, Value::object(mc, loaded.module));
        mc.set_root(1, *last);
    });
    arena
}

/// Makes an arena that starts from `libraries` and holds the module. Root 0 holds the shelf, and root 1 the thunk of the module's last form.
fn shared_tenant(libraries: &Libraries) -> Arena {
    let mut arena = Arena::new(LIMIT, 2);
    arena.mutate(|mc| {
        let shelf = libraries.start(mc).expect("a shelf");
        let text = format!("(require scheme)\n{BOT}");
        let session = SyntaxSession::new(mc, &text).expect("session");
        let files = [File { language: Language::Scheme, session: &session }];
        let source = Source { name: "bot", hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[], internals: false };
        let mut resolver = libraries.resolver(shelf, None);
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver).expect("load");
        let (last, first) = loaded.thunks.split_last().expect("a form");
        for &thunk in first {
            run(mc, thunk);
        }
        mc.set_root(0, shelf.value(mc));
        mc.set_root(1, *last);
    });
    arena
}

fn report(phase: &str, base: usize, arenas: &mut [Arena]) {
    let count = arenas.len();
    let resident = resident().saturating_sub(base) / count;
    let committed = arenas.iter().map(Arena::committed_bytes).sum::<usize>() / count;
    let live = arenas.iter_mut().map(Arena::live_bytes).sum::<usize>() / count;
    println!("{phase:<24} {:>7.1} KB resident  {:>7.1} KB of pages  {:>7.1} KB live", resident as f64 / 1024.0, committed as f64 / 1024.0, live as f64 / 1024.0);
}

fn trim(arenas: &mut [Arena]) {
    for arena in arenas {
        arena.collect();
        arena.trim();
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let shared = args.iter().any(|arg| arg == "--shared");
    let count: usize = args.iter().find(|arg| *arg != "--shared").map_or(200, |arg| arg.parse().expect("a number of arenas"));
    let libraries = if shared {
        Some(Libraries::build(&Languages, &[&SCHEME], 64 << 20).expect("the libraries of Scheme"))
    } else {
        None
    };
    let mode = if shared {
        "shared libraries"
    } else {
        "an image in each arena"
    };
    println!("{count} arenas, {mode}, system pages of {} bytes", page_size());
    let base = resident();
    let mut arenas = Vec::with_capacity(count);
    for _ in 0..count {
        let arena = match &libraries {
            Some(libraries) => shared_tenant(libraries),
            None => tenant(),
        };
        arenas.push(arena);
    }
    report("loaded", base, &mut arenas);
    trim(&mut arenas);
    report("loaded, trimmed", base, &mut arenas);
    let started = Instant::now();
    for arena in &mut arenas {
        arena.mutate(|mc| run(mc, mc.root(1)));
    }
    let elapsed = started.elapsed();
    report("after events", base, &mut arenas);
    trim(&mut arenas);
    report("after events, trimmed", base, &mut arenas);
    breakdown(count);
    println!("events took {:.1} ms per arena", elapsed.as_secs_f64() * 1000.0 / count as f64);
}
