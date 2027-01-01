use std::os::unix::fs::PermissionsExt;

use super::*;

/// Returns an empty cache in a folder of its own.
fn empty(name: &str) -> Cache {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../target/cache-tests").join(format!("{name}-{}", std::process::id()));
    let _removed = std::fs::remove_dir_all(&folder);
    Cache::in_folder(&folder)
}

fn allow(path: &Path, mode: u32) {
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).expect("the permissions change");
}

fn remove(cache: &Cache) {
    std::fs::remove_dir_all(cache.file.parent().expect("a folder")).expect("the folder goes");
}

#[test]
fn the_file_is_used_for_the_same_runtime_only() {
    let cache = empty("same");
    assert_eq!(cache.read(b"runtime"), None);
    cache.write(b"runtime", b"code").expect("the file is written");
    assert_eq!(cache.read(b"runtime").as_deref(), Some(&b"code"[..]));
    for other in [&b"Runtime"[..], b"runtim", b"runtimec", b""] {
        assert_eq!(cache.read(other), None, "{other:?}");
    }
    cache.write(b"other", b"its code").expect("the file is replaced");
    assert_eq!((cache.read(b"runtime"), cache.read(b"other").as_deref()), (None, Some(&b"its code"[..])));
    assert_eq!(std::fs::read_dir(cache.file.parent().expect("a folder")).expect("the folder").count(), 1, "no other file stays");
    remove(&cache);
}

#[test]
fn a_damaged_file_is_not_used() {
    let cache = empty("damaged");
    cache.write(b"runtime", b"code").expect("the file is written");
    let right = std::fs::read(&cache.file).expect("the file");
    for position in 0..right.len() {
        let mut wrong = right.clone();
        wrong[position] ^= 1;
        std::fs::write(&cache.file, &wrong).expect("the file changes");
        assert_eq!(cache.read(b"runtime"), None, "byte {position}");
        std::fs::write(&cache.file, &right[..position]).expect("the file changes");
        assert_eq!(cache.read(b"runtime"), None, "cut at {position}");
    }
    remove(&cache);
}

#[test]
fn a_file_that_others_can_write_is_not_used() {
    let cache = empty("others");
    cache.write(b"runtime", b"code").expect("the file is written");
    let folder = cache.file.parent().expect("a folder").to_path_buf();
    for (path, private) in [(cache.file.clone(), 0o600), (folder, 0o700)] {
        for open in [0o020, 0o002] {
            allow(&path, private | open);
            assert_eq!(cache.read(b"runtime"), None, "{}", path.display());
        }
        allow(&path, private);
        assert!(cache.read(b"runtime").is_some());
    }
    remove(&cache);
}

/// The real runtime, compiled once and then read.
#[test]
fn the_runtime_comes_from_the_file() {
    let asset = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm")).expect("the runtime: run scripts/build-wasm-gc.sh");
    let cache = empty("runtime");
    for is_there in [false, true] {
        assert_eq!(cache.read(&asset).is_some(), is_there);
        let compiled = crate::Compiled::cached(&asset, &cache).expect("the runtime");
        let mut session = crate::Session::start(&compiled).expect("a session");
        let report = session.check("main", "main.rg", "(require scheme scheme/typed) (define: (f [n Int]) -> Int (+ n 1))").expect("a report");
        assert_eq!(report.verdict, crate::Verdict::Confirmed, "{report}");
    }
    // Code that the engine refuses is compiled again.
    cache.write(&asset, b"no machine code").expect("the file is replaced");
    crate::Compiled::cached(&asset, &cache).expect("the runtime");
    assert!(cache.read(&asset).is_some_and(|code| code.len() > 1000));
    remove(&cache);
}
