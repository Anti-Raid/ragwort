//! The compiled runtime in a file, so that only the first start compiles it.
//!
//! The file holds machine code that runs without a sandbox, so [`Cache::read`] only takes one that nobody else can write, and that is complete.

use std::hash::{DefaultHasher, Hasher};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

use ragwort_wasm_engine::{Engine, EngineError};
use ragwort_wasm_wasmtime::Wasmtime;

/// A file for one compiled runtime. Another runtime replaces it.
///
/// It starts with [`Cache::MARK`], the length of the runtime file, and the sum of the machine code. The runtime file follows, and then the machine code.
pub struct Cache {
    file: PathBuf,
}

impl Cache {
    const MARK: &[u8; 8] = b"ragwort1";
    const HEAD: usize = 24;

    /// Returns the cache in the user's folder for such files, or nothing if there is none.
    pub fn of_user() -> Option<Self> {
        let folder = if let Some(folder) = std::env::var_os("XDG_CACHE_HOME").map(PathBuf::from).filter(|folder| folder.is_absolute()) {
            folder
        } else {
            let home = PathBuf::from(std::env::var_os("HOME")?);
            if cfg!(target_os = "macos") {
                home.join("Library/Caches")
            } else {
                home.join(".cache")
            }
        };
        Some(Self::in_folder(&folder.join("ragwort-optimizer")))
    }

    pub fn in_folder(folder: &Path) -> Self {
        Self { file: folder.join("runtime.bin") }
    }

    /// Returns the runtime `asset` as a module of `engine`. It comes from the file if that has it, and is compiled and kept there if not.
    pub fn load(&self, engine: &Wasmtime, asset: &[u8]) -> Result<<Wasmtime as Engine>::Module, EngineError> {
        if let Some(code) = self.read(asset)
            && let Ok(module) = Self::module(engine, &code)
        {
            return Ok(module);
        }
        let code = engine.precompile_runtime(asset)?;
        // Without the file, the next start compiles again.
        let _written = self.write(asset, &code);
        Self::module(engine, &code)
    }

    /// Loads machine code that [`Cache::read`] returned or that `engine` just made.
    #[allow(unsafe_code)]
    fn module(engine: &Wasmtime, code: &[u8]) -> Result<<Wasmtime as Engine>::Module, EngineError> {
        // SAFETY: `code` is what `precompile_runtime` returned. In a file, `write` is the only thing that puts it there: others cannot write the file or its folder, and its
        // length and sum are right. The engine refuses code of another version, processor or configuration.
        unsafe { engine.load_precompiled_runtime(code) }
    }

    /// Returns the machine code for `asset`, if the file has it and is safe to use.
    fn read(&self, asset: &[u8]) -> Option<Vec<u8>> {
        let mut file = std::fs::File::open(&self.file).ok()?;
        // The open file is checked, and not its name, which could mean another file a moment later.
        if !Self::is_private(&file.metadata().ok()?) || !Self::is_private(&self.file.parent()?.metadata().ok()?) {
            return None;
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).ok()?;
        let (head, rest) = bytes.split_at_checked(Self::HEAD)?;
        let (kept, code) = rest.split_at_checked(asset.len())?;
        if head != Self::head(asset, code) || kept != asset {
            return None;
        }
        Some(code.to_vec())
    }

    /// Writes a new file and then gives it its name, so no one reads a part of it.
    fn write(&self, asset: &[u8], code: &[u8]) -> std::io::Result<()> {
        let folder = self.file.parent().ok_or(std::io::ErrorKind::NotFound)?;
        Self::make_folder(folder)?;
        let new = folder.join(format!("runtime-{}.new", std::process::id()));
        let result = Self::create(&new).and_then(|mut file| {
            file.write_all(&Self::head(asset, code))?;
            file.write_all(asset)?;
            file.write_all(code)?;
            file.sync_all()
        });
        let result = result.and_then(|()| std::fs::rename(&new, &self.file));
        if result.is_err() {
            let _removed = std::fs::remove_file(&new);
        }
        result
    }

    fn head(asset: &[u8], code: &[u8]) -> [u8; Self::HEAD] {
        // This finds damage. It is no protection against someone who changes the file on purpose, which its permissions are.
        let mut sum = DefaultHasher::new();
        sum.write(code);
        let mut head = [0; Self::HEAD];
        head[..8].copy_from_slice(Self::MARK);
        head[8..16].copy_from_slice(&(asset.len() as u64).to_le_bytes());
        head[16..].copy_from_slice(&sum.finish().to_le_bytes());
        head
    }

    #[cfg(unix)]
    fn make_folder(folder: &Path) -> std::io::Result<()> {
        use std::os::unix::fs::DirBuilderExt;
        std::fs::DirBuilder::new().recursive(true).mode(0o700).create(folder)
    }

    #[cfg(unix)]
    fn create(path: &Path) -> std::io::Result<std::fs::File> {
        use std::os::unix::fs::OpenOptionsExt;
        std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)
    }

    /// Returns whether only the owner of the user's home folder can write this.
    #[cfg(unix)]
    fn is_private(data: &std::fs::Metadata) -> bool {
        use std::os::unix::fs::MetadataExt;
        let owner = std::env::var_os("HOME").and_then(|home| std::fs::metadata(home).ok()).map(|home| home.uid());
        data.mode() & 0o022 == 0 && owner == Some(data.uid())
    }

    /// How to tell who can write a file is only known for Unix, so nothing is kept elsewhere.
    #[cfg(not(unix))]
    fn make_folder(_: &Path) -> std::io::Result<()> {
        Err(std::io::ErrorKind::Unsupported.into())
    }

    #[cfg(not(unix))]
    fn create(_: &Path) -> std::io::Result<std::fs::File> {
        Err(std::io::ErrorKind::Unsupported.into())
    }

    #[cfg(not(unix))]
    fn is_private(_: &std::fs::Metadata) -> bool {
        false
    }
}

#[cfg(all(test, unix))]
#[path = "tests/cache.rs"]
mod tests;
